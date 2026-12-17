/* ==========================================================================
   Name Portrait Studio
   Converts a photo into a portrait made only of repeated user text.

   Pipeline:
   1. Load photo -> working canvas (max 2048px, white-flattened).
   2. Down-sample to a grid of cells (cols x rows) with progressive halving.
   3. Grayscale -> unsharp mask (facial detail) -> percentile auto-levels.
   4. Brightness -> "ink" (dark = more ink). Ink drives glyph SIZE, WEIGHT
      and OPACITY, so dark areas become dense, overlapping letters and light
      areas become tiny/sparse letters or empty paper.
   5. Draw one letter of the repeated text per cell on a separate canvas.
   ========================================================================== */
'use strict';

(() => {
    const $ = (id) => document.getElementById(id);

    const MAX_SRC = 2048;              // longest side of the working image
    const MAX_BYTES = 30 * 1024 * 1024; // upload size limit
    const MAX_PIXELS = 16e6;           // canvas area cap (safe for mobile Safari)
    const MAX_HISTORY = 8;             // variations kept in the strip
    const CUT = 0.06;                  // ink below this stays blank paper
    const FRAME_BUDGET = 14;           // ms of drawing per animation frame

    const DEFAULTS = {
        text: '', size: 12, spacing: 1, cols: 120, density: 50, detail: 0.8,
        quality: 2, font: $('font').options[0].value, fg: '#14161c', bg: '#fbfbf8',
        mode: 'mono', invert: false,
    };
    const CONTROL_IDS = ['text', 'size', 'spacing', 'cols', 'density', 'detail', 'quality', 'font', 'fg', 'bg'];

    const state = { src: null, token: 0, history: [], active: -1, busy: false, msgTimer: 0 };

    /* ---------------------------- small helpers ---------------------------- */
    const frame = () => new Promise((r) => requestAnimationFrame(() => r()));
    const clamp = (v, a, b) => Math.min(b, Math.max(a, v));

    function mulberry32(a) { // tiny seeded RNG -> each variation differs
        return () => {
            a |= 0; a = (a + 0x6d2b79f5) | 0;
            let t = Math.imul(a ^ (a >>> 15), 1 | a);
            t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
            return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
        };
    }

    function showMsg(text) {
        const m = $('msg');
        m.textContent = text; m.hidden = false;
        clearTimeout(state.msgTimer);
        state.msgTimer = setTimeout(hideMsg, 7000);
    }
    function hideMsg() { $('msg').hidden = true; }

    /** Split text into user-perceived characters (handles emoji / accents). */
    function splitText(t) {
        const s = t.replace(/\s+/g, '');
        if (window.Intl && Intl.Segmenter) {
            return [...new Intl.Segmenter(undefined, { granularity: 'grapheme' }).segment(s)].map((x) => x.segment);
        }
        return Array.from(s);
    }

    function lum(hex) {
        const n = parseInt(hex.slice(1), 16);
        return 0.2126 * (n >> 16) + 0.7152 * ((n >> 8) & 255) + 0.0722 * (n & 255);
    }

    /** Draw `img` onto a new canvas of w x h (white-flattened for transparency). */
    function drawTo(img, w, h) {
        const c = document.createElement('canvas');
        c.width = w; c.height = h;
        const x = c.getContext('2d', { willReadFrequently: true });
        x.fillStyle = '#fff'; x.fillRect(0, 0, w, h);
        x.imageSmoothingEnabled = true; x.imageSmoothingQuality = 'high';
        x.drawImage(img, 0, 0, w, h);
        return c;
    }

    /** Progressive halving gives clean area-averaged down-sampling. */
    function resample(img, sw, sh, w, h) {
        let cur = img, cw = sw, ch = sh;
        while (cw / 2 >= w && ch / 2 >= h) {
            cw = Math.max(w, Math.floor(cw / 2)); ch = Math.max(h, Math.floor(ch / 2));
            cur = drawTo(cur, cw, ch);
        }
        return drawTo(cur, w, h);
    }

    /* ------------------------------ upload flow ----------------------------- */
    async function loadFile(file) {
        if (!file) return;
        if (!/^image\/(jpeg|png|webp|gif|bmp|avif)$/i.test(file.type)) {
            return showMsg('That file isn\u2019t a supported image. Choose a JPG, PNG, WebP, GIF or BMP photo.');
        }
        if (file.size > MAX_BYTES) return showMsg('That photo is over 30 MB. Choose a smaller file.');

        const url = URL.createObjectURL(file);
        const img = new Image();
        try {
            img.src = url;
            await img.decode();
            const nw = img.naturalWidth, nh = img.naturalHeight;
            if (!nw || !nh) throw new Error('empty');
            const k = Math.min(1, MAX_SRC / Math.max(nw, nh)); // safely handle huge images
            state.src = resample(img, nw, nh, Math.max(1, Math.round(nw * k)), Math.max(1, Math.round(nh * k)));
            const p = $('preview');
            p.hidden = true; p.src = url; p.hidden = false;
            $('dropEmpty').hidden = true;
            hideMsg();
            markDirty();
        } catch (e) {
            URL.revokeObjectURL(url);
            state.src = null;
            showMsg('We couldn\u2019t read that image. It may be corrupted or too large. Try another photo.');
        }
    }

    /* --------------------------- image analysis ----------------------------- */
    function boxBlur(g, w, h) {
        const o = new Float32Array(g.length);
        for (let y = 0; y < h; y++) {
            for (let x = 0; x < w; x++) {
                let s = 0;
                for (let dy = -1; dy <= 1; dy++) {
                    const yy = clamp(y + dy, 0, h - 1);
                    for (let dx = -1; dx <= 1; dx++) s += g[yy * w + clamp(x + dx, 0, w - 1)];
                }
                o[y * w + x] = s / 9;
            }
        }
        return o;
    }

    /** Returns per-cell "ink" (0..1, 1 = darkest feature) plus cell colours. */
    function analyse(o) {
        const cellW = o.size * 0.78 * o.spacing, cellH = o.size * 0.92 * o.spacing;
        const { width: sw, height: sh } = state.src;
        const cols = o.cols;
        // rows chosen so the output keeps the photo's aspect ratio exactly
        const rows = Math.max(8, Math.round(cols * (sh / sw) * (cellW / cellH)));
        const rgb = resample(state.src, sw, sh, cols, rows).getContext('2d').getImageData(0, 0, cols, rows).data;
        const n = cols * rows;

        let g = new Float32Array(n);                       // grayscale
        for (let i = 0; i < n; i++) g[i] = 0.2126 * rgb[4 * i] + 0.7152 * rgb[4 * i + 1] + 0.0722 * rgb[4 * i + 2];

        if (o.detail > 0) {                                // unsharp mask brings out eyes, nose, lips
            const b = boxBlur(boxBlur(g, cols, rows), cols, rows);
            for (let i = 0; i < n; i++) g[i] += o.detail * (g[i] - b[i]);
        }

        const hist = new Uint32Array(256);                 // percentile auto-levels (2% .. 98%)
        for (let i = 0; i < n; i++) hist[clamp(Math.round(g[i]), 0, 255)]++;
        let lo = 0, hi = 255, acc = 0;
        for (let v = 0; v < 256; v++) { acc += hist[v]; if (acc >= n * 0.02) { lo = v; break; } }
        acc = 0;
        for (let v = 255; v >= 0; v--) { acc += hist[v]; if (acc >= n * 0.02) { hi = v; break; } }
        if (hi - lo < 10) { lo = 0; hi = 255; }

        const tone = new Float32Array(n);
        for (let i = 0; i < n; i++) {
            const l = clamp((g[i] - lo) / (hi - lo), 0, 1);
            tone[i] = o.invert ? l : 1 - l;                  // dark -> dense (flipped by Invert)
        }
        return { cols, rows, cellW, cellH, tone, rgb };
    }

    /** Boost saturation and keep colours legible against the chosen paper. */
    function tint(r, g, b, lightBg) {
        const l = 0.2126 * r + 0.7152 * g + 0.0722 * b;
        r = l + (r - l) * 1.35; g = l + (g - l) * 1.35; b = l + (b - l) * 1.35;
        const k = lightBg ? 0.82 : 1, m = lightBg ? 0 : 40;
        return `rgb(${clamp(r * k + m, 0, 255) | 0},${clamp(g * k + m, 0, 255) | 0},${clamp(b * k + m, 0, 255) | 0})`;
    }

    /* ------------------------------ rendering ------------------------------- */
    function readOptions() {
        const num = (id) => parseFloat($(id).value);
        return {
            text: $('text').value.trim(), size: num('size'), spacing: num('spacing'), cols: num('cols'),
            density: num('density'), detail: num('detail'), quality: num('quality'), font: $('font').value,
            fg: $('fg').value, bg: $('bg').value,
            mode: document.querySelector('input[name=mode]:checked').value, invert: $('invert').checked,
        };
    }

    function setBusy(b) {
        state.busy = b;
        $('loader').hidden = !b;
        $('generate').disabled = b;
        $('generate').textContent = b ? 'Generating\u2026' : 'Generate Portrait';
    }

    async function generate() {
        if (state.busy) return;
        if (!state.src) return showMsg('Add a photo first. Drop one into the upload area.');
        const o = readOptions();
        const chars = splitText(o.text);
        if (!chars.length) return showMsg('Type a name or word to build the portrait from.');
        hideMsg();

        const token = ++state.token;
        setBusy(true);
        $('pct').textContent = 'Analysing photo\u2026';
        $('dirty').hidden = true; $('generate').classList.remove('dirty');
        if (matchMedia('(max-width: 900px)').matches) $('outputCard').scrollIntoView({ behavior: 'smooth', block: 'start' });

        try {
            await frame();
            const { cols, rows, cellW, cellH, tone, rgb } = analyse(o);

            // pick a render scale that respects browser canvas limits
            let s = o.quality;
            while (cols * cellW * s * rows * cellH * s > MAX_PIXELS && s > 0.25) s -= 0.25;
            const canvas = document.createElement('canvas');
            canvas.width = Math.max(1, Math.round(cols * cellW * s));
            canvas.height = Math.max(1, Math.round(rows * cellH * s));
            const ctx = canvas.getContext('2d');
            ctx.fillStyle = o.bg; ctx.fillRect(0, 0, canvas.width, canvas.height);
            mountCanvas(canvas);                              // watch it being drawn

            const cw = canvas.width / cols, chh = canvas.height / rows;
            const n = cols * rows, nChars = chars.length;
            const gamma = 1.9 - (o.density / 100) * 1.4;      // higher density -> more ink in midtones
            const lvl = new Uint8Array(n), alpha = new Float32Array(n);
            for (let i = 0; i < n; i++) {
                const t = Math.max(0, (tone[i] - CUT) / (1 - CUT));
                if (t > 0) {
                    lvl[i] = Math.round((0.2 + 1.35 * Math.pow(t, gamma)) * 10); // glyph size level 2..16
                    alpha[i] = 0.3 + 0.7 * Math.pow(t, 0.6);
                }
            }

            const seed = (Math.random() * 4294967296) >>> 0, rng = mulberry32(seed);
            const start = Math.floor(rng() * nChars);
            const color = o.mode === 'color', lightBg = lum(o.bg) > 140;
            ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
            if (!color) ctx.fillStyle = o.fg;

            const drawRow = (r) => {
                for (let L = 2; L <= 16; L++) {                 // one font change per size level
                    let fontSet = false;
                    for (let c = 0; c < cols; c++) {
                        const i = r * cols + c;
                        if (lvl[i] !== L) continue;
                        if (!fontSet) { ctx.font = `${L >= 10 ? 700 : 400} ${(o.size * s * L) / 10}px ${o.font}`; fontSet = true; }
                        ctx.globalAlpha = alpha[i];
                        if (color) ctx.fillStyle = tint(rgb[4 * i], rgb[4 * i + 1], rgb[4 * i + 2], lightBg);
                        const glyph = chars[(start + i + (cols % nChars === 0 ? r : 0)) % nChars];
                        ctx.fillText(glyph, (c + 0.5) * cw + (rng() - 0.5) * cw * 0.12, (r + 0.5) * chh + (rng() - 0.5) * chh * 0.12);
                    }
                }
            };

            let r = 0;
            while (r < rows) {                                // chunked so the UI never freezes
                const t0 = performance.now();
                do { drawRow(r++); } while (r < rows && performance.now() - t0 < FRAME_BUDGET);
                $('pct').textContent = `Drawing letters ${Math.round((r / rows) * 100)}%`;
                await frame();
                if (token !== state.token) return;              // cancelled by Reset
            }
            ctx.globalAlpha = 1;

            addVariation(canvas, `${canvas.width} \u00d7 ${canvas.height}px \u00b7 ${cols} \u00d7 ${rows} letters \u00b7 \u201c${o.text}\u201d` +
                (s < o.quality ? ' \u00b7 scaled to fit browser limits' : ''), o.text);
        } catch (err) {
            console.error(err);
            showMsg('Something went wrong while drawing. Try a lower resolution or output quality.');
        } finally {
            if (token === state.token) setBusy(false);
        }
    }

    /* ------------------------- output & variations -------------------------- */
    function mountCanvas(canvas) {
        const stage = $('stage');
        stage.querySelectorAll('canvas').forEach((c) => c.remove());
        $('placeholder').hidden = true;
        stage.prepend(canvas);
    }

    function thumbOf(c) {
        const k = 64 / Math.max(c.width, c.height), t = document.createElement('canvas');
        t.width = Math.max(1, Math.round(c.width * k)); t.height = Math.max(1, Math.round(c.height * k));
        t.getContext('2d').drawImage(c, 0, 0, t.width, t.height);
        return t.toDataURL('image/jpeg', 0.75);
    }

    function addVariation(canvas, meta, text) {
        state.history.push({ canvas, meta, text, thumb: thumbOf(canvas) });
        if (state.history.length > MAX_HISTORY) state.history.shift();
        showVariation(state.history.length - 1, false);
    }

    function showVariation(i, remount = true) {
        state.active = i;
        const v = state.history[i];
        if (remount) mountCanvas(v.canvas);
        $('meta').textContent = v.meta;
        $('download').disabled = false;
        const box = $('history');
        box.replaceChildren(...state.history.map((h, idx) => {
            const b = document.createElement('button');
            b.type = 'button'; b.title = `Variation ${idx + 1}`; b.setAttribute('aria-label', `Show variation ${idx + 1}`);
            if (idx === i) b.setAttribute('aria-current', 'true');
            const im = document.createElement('img'); im.src = h.thumb; im.alt = '';
            b.append(im); b.addEventListener('click', () => showVariation(idx));
            return b;
        }));
    }

    function download() {
        const v = state.history[state.active];
        if (!v) return;
        v.canvas.toBlob((blob) => {
            if (!blob) return showMsg('Couldn\u2019t create the PNG. Try a lower output quality.');
            const a = document.createElement('a');
            const slug = v.text.replace(/[^\p{L}\p{N}]+/gu, '-').replace(/^-|-$/g, '').toLowerCase() || 'portrait';
            a.href = URL.createObjectURL(blob); a.download = `${slug}-name-portrait.png`;
            document.body.append(a); a.click(); a.remove();
            setTimeout(() => URL.revokeObjectURL(a.href), 4000);
        }, 'image/png');
    }

    /* ------------------------------ reset / UI ------------------------------ */
    function reset() {
        state.token++; setBusy(false);
        state.src = null; state.history = []; state.active = -1;
        CONTROL_IDS.forEach((id) => { $(id).value = DEFAULTS[id]; });
        $('invert').checked = DEFAULTS.invert;
        document.querySelector('input[name=mode][value=mono]').checked = true;
        $('file').value = ''; $('preview').hidden = true; $('preview').removeAttribute('src'); $('dropEmpty').hidden = false;
        $('stage').querySelectorAll('canvas').forEach((c) => c.remove());
        $('placeholder').hidden = false; $('history').replaceChildren(); $('meta').textContent = '';
        $('download').disabled = true; $('dirty').hidden = true; $('generate').classList.remove('dirty');
        hideMsg(); syncOutputs(); updateTip();
    }

    function syncOutputs() {
        document.querySelectorAll('input[type=range]').forEach((r) => {
            r.previousElementSibling.textContent = r.value + (r.dataset.unit || '');
        });
    }
    function updateTip() { $('invertTip').hidden = !(lum($('bg').value) < lum($('fg').value) && !$('invert').checked); }
    function markDirty() {
        if (!state.history.length) return;
        $('dirty').hidden = false; $('generate').classList.add('dirty');
    }

    /* ------------------------------ wiring ---------------------------------- */
    const drop = $('dropzone');
    drop.addEventListener('click', () => $('file').click());
    drop.addEventListener('keydown', (e) => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); $('file').click(); } });
    $('file').addEventListener('change', (e) => loadFile(e.target.files[0]));
    ['dragenter', 'dragover'].forEach((t) => drop.addEventListener(t, (e) => { e.preventDefault(); drop.classList.add('over'); }));
    ['dragleave', 'drop'].forEach((t) => drop.addEventListener(t, (e) => { e.preventDefault(); drop.classList.remove('over'); }));
    drop.addEventListener('drop', (e) => loadFile(e.dataTransfer.files[0]));
    window.addEventListener('dragover', (e) => e.preventDefault()); // don't navigate away on stray drops
    window.addEventListener('drop', (e) => e.preventDefault());

    document.querySelector('.controls').addEventListener('input', () => { syncOutputs(); updateTip(); markDirty(); });
    $('text').addEventListener('keydown', (e) => { if (e.key === 'Enter') generate(); });
    $('generate').addEventListener('click', generate);
    $('reset').addEventListener('click', reset);
    $('download').addEventListener('click', download);

    syncOutputs();
})();