#!/usr/bin/env python3
"""Render the qwe-eg-lean v1.0.3 technical one-pager (ReportLab, US Letter), then the 300 DPI PNG.

    python3 make_onepagers.py

Writes, in the repository root:
    qwe-eg-lean-one-pager-v1.0.3.pdf / .png

Every statement and number on the page comes from the committed README.md or from the
module documentation in Semaev/. The PNG step needs pdftoppm (poppler-utils) and stamps 300 DPI.
A-tier release: technical one-pager only, no CDPS page.
"""
import shutil
import subprocess
from pathlib import Path

from reportlab.lib.pagesizes import letter
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors

pdfmetrics.registerFont(TTFont("DejaVu", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DejaVu-Bold", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))

ROOT = Path(__file__).resolve().parent
W, H = letter
LM, RM = 46, W - 46

INK = colors.HexColor("#111111")
MUT = colors.HexColor("#555555")
ACC = colors.HexColor("#0b3d91")
BAD = colors.HexColor("#d7263d")
GOOD = colors.HexColor("#1b7f3b")
HEADBG = colors.HexColor("#e8eef8")
LINE = colors.HexColor("#bbbbbb")


class Page:
    def __init__(self, out, title):
        self.c = canvas.Canvas(str(out), pagesize=letter)
        self.c.setTitle(title)
        self.c.setAuthor("Heywood Geblomi")
        self.y = H - 44

    def header(self, kicker, title, subtitle, byline):
        c = self.c
        y = self.y
        c.setFillColor(MUT); c.setFont("DejaVu-Bold", 8)
        c.drawString(LM, y, kicker)
        y -= 26
        c.setFillColor(INK); c.setFont("DejaVu-Bold", 22)
        c.drawString(LM, y, title)
        y -= 17
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11.5)
        c.drawString(LM, y, subtitle)
        y -= 14
        c.setFillColor(MUT); c.setFont("DejaVu", 9)
        c.drawString(LM, y, byline)
        y -= 10
        c.setStrokeColor(INK); c.setLineWidth(1); c.line(LM, y, RM, y)
        self.y = y

    def para(self, text, size=9, leading=11.6, font="DejaVu", color=INK, indent=0):
        c = self.c
        y = self.y
        c.setFont(font, size); c.setFillColor(color)
        line = ""
        for w in text.split():
            t = (line + " " + w).strip()
            if c.stringWidth(t, font, size) > RM - LM - indent:
                c.drawString(LM + indent, y, line); y -= leading; line = w
            else:
                line = t
        if line:
            c.drawString(LM + indent, y, line); y -= leading
        self.y = y
        return y

    def head(self, text):
        c = self.c
        y = self.y - 8
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", 11)
        c.drawString(LM, y, text)
        self.y = y - 14

    def bullets(self, items, size=8.6, leading=10.9):
        for label, text in items:
            self.bullet(label, text, size, leading)
            self.y -= 1.5

    def bullet(self, label, text, size, leading):
        c = self.c
        c.setFillColor(ACC); c.setFont("DejaVu-Bold", size)
        c.drawString(LM + 2, self.y, "\u2022")
        indent = 12
        words = []
        if label:
            words.append(("b", label))
        for w in text.split():
            words.append(("n", w))
        avail = RM - LM - indent
        line = []
        def width(parts):
            tot = 0
            for i, (k, w) in enumerate(parts):
                f = "DejaVu-Bold" if k == "b" else "DejaVu"
                tot += c.stringWidth(w, f, size)
                if i:
                    tot += c.stringWidth(" ", "DejaVu", size)
            return tot
        def draw(parts, y):
            x = LM + indent
            for i, (k, w) in enumerate(parts):
                if i:
                    x += c.stringWidth(" ", "DejaVu", size)
                f = "DejaVu-Bold" if k == "b" else "DejaVu"
                c.setFont(f, size)
                c.setFillColor(INK)
                c.drawString(x, y, w)
                x += c.stringWidth(w, f, size)
        for wd in words:
            if line and width(line + [wd]) > avail:
                draw(line, self.y); self.y -= leading; line = [wd]
            else:
                line.append(wd)
        if line:
            draw(line, self.y); self.y -= leading

    def table(self, cols, hdr, rows, rh=15, size=8.3):
        c = self.c
        y = self.y
        top = y + 4
        c.setFillColor(HEADBG); c.rect(LM, y - 4, RM - LM, rh, stroke=0, fill=1)
        c.setFillColor(INK); c.setFont("DejaVu-Bold", size)
        for x, h in zip(cols, hdr):
            c.drawString(x + 3, y, h)
        y -= rh
        for r in rows:
            for i, (x, val) in enumerate(zip(cols, r)):
                c.setFillColor(INK)
                c.setFont("DejaVu-Bold" if i == 0 else "DejaVu", size)
                c.drawString(x + 3, y, val)
            c.setStrokeColor(LINE); c.setLineWidth(0.4); c.line(LM, y - 4, RM, y - 4)
            y -= rh
        c.setStrokeColor(LINE); c.line(LM, top, RM, top)
        self.y = y - 2

    def footer(self, left, right):
        c = self.c
        y = self.y - 5
        c.setStrokeColor(LINE); c.line(LM, y, RM, y)
        y -= 11
        c.setFillColor(MUT); c.setFont("DejaVu", 7.5)
        c.drawString(LM, y, left)
        c.drawRightString(RM, y, right)
        self.y = y

    def save(self):
        print(self.c._filename, "bottom y =", round(self.y, 1))
        self.c.showPage(); self.c.save()


def stat_cards(p, items, h=62):
    c = p.c
    y = p.y
    gap = 10
    w = (RM - LM - gap * (len(items) - 1)) / len(items)
    for k, (big, l1, l2, col) in enumerate(items):
        x = LM + k * (w + gap)
        c.setFillColor(colors.HexColor("#f3f6fb")); c.rect(x, y - h, w, h, stroke=0, fill=1)
        c.setFillColor(col); c.rect(x, y - h, 4, h, stroke=0, fill=1)
        c.setFont("DejaVu-Bold", 22); c.drawString(x + 14, y - 27, big)
        c.setFillColor(INK); c.setFont("DejaVu", 8.0)
        c.drawString(x + 14, y - 41, l1)
        c.drawString(x + 14, y - 52, l2)
    p.y = y - h - 12


def main_page():
    out = ROOT / "qwe-eg-lean-one-pager-v1.0.3.pdf"
    p = Page(out, "qwe-eg-lean v1.0.3: Lean 4 verification of Eker\u00e5\u2013G\u00e4rtner / Regev lattice post-processing")
    p.header(
        "QWEEG  /  qwe-eg-lean  /  v1.0.3  /  LEAN 4 + MATHLIB",
        "QWEEG: LATTICE POST-PROCESSING IN LEAN",
        "Eker\u00e5\u2013G\u00e4rtner / Regev quantum discrete logarithms: the classical half, formalized.",
        "Heywood Geblomi  |  January 1, 2027  |  v1.0.3  |  Lean 4.36.0-rc2, Mathlib 527b85a",
    )
    p.y -= 16
    stat_cards(p, [
        ("0.937", "success bound, n = 16, K = 160", "prime order + concrete LLL solver", ACC),
        ("LLL", "reduced bases shown to exist", "\u03b3\u00b2 = 2^(n+K\u22121), by classical choice", ACC),
        ("2^(n\u22122)", "exact per-variable degree of S\u2099", "Semaev summation polynomials", ACC),
    ])
    p.para("qwe-eg-lean is a Lean 4 + Mathlib verification track for the classical post-processing and "
           "resource-budget statements of the Regev / Eker\u00e5\u2013G\u00e4rtner quantum discrete-logarithm pipeline, "
           "alongside qwe-lean. The quantum output enters only as an explicit hypothesis "
           "(QuantumOutputModel.GoodSample), never as an axiom. There are no sorries, no native_decide and no "
           "axiom declarations; the audited declarations use only propext, Classical.choice and Quot.sound.")

    p.head("What is proved")
    p.bullets([
        ("Encoding and recovery (T5, T1).",
         "For the DLP relation lattice L, the structured vector w\u2096 = (0, \u2026, 0, 1, \u2212k) lies in L if and only if "
         "x = g^k (T5_encoding_soundness). Given the oracle guarantee, recover returns a valid discrete log, "
         "up to the modulus orderOf g (T1_recovery_sound)."),
        ("Budget and success (T4, T2, T3).",
         "Run count \u2308\u221an\u2309 + 4, the error-budget equivalence, and the union-bound tail. Over i.i.d. runs, "
         "P(recover succeeds) \u2265 p^m, and \u2265 1 \u2212 C(m, t+1)(1\u2212p)^(t+1) when t bad runs are tolerated."),
        ("Discrete Gaussians.",
         "Poisson summation gives \u03c1\u2082\u209b(\u2124\u207f) \u2264 2\u207f \u03c1\u209b(\u2124\u207f). The Banaszczyk tail "
         "\u03c1\u209b(L \\ \u221an\u00b7s\u00b7B) \u2264 2^(\u2212n) \u03c1\u209b(L) is proved for every lattice L = B\u00b7\u2124\u207f, and Poisson summation "
         "for every invertible B removes the earlier \u03b2 hypothesis."),
        ("Dual cosets.",
         "A sample is close to L* modulo \u2124\u207f with probability \u2265 1 \u2212 2^(\u2212n)(1+\u03b5)/(1\u2212\u03b5) under smoothing. "
         "For an integral lattice, \u2124\u207f \u2286 L* and |L*/\u2124\u207f| = |det B|, and the classes are close to uniform."),
        ("LLL in Lean.",
         "LLL-reduced bases (\u03b4 = 3/4) exist by lexicographic minimization of a potential, and "
         "lll_approx gives \u2016b\u2c7c\u2016\u00b2 \u2264 2^(d\u22121)\u03bc\u00b2. The concrete lllSolver meets the ApproxBasisSolver contract "
         "with \u03b3\u00b2 = 2^(n+K\u22121)."),
        ("End to end.",
         "With that solver, the n = 16, K = 160 instance gives P[success] \u2265 0.937 from |im \u03c6| prime, "
         "2^11 \u2264 |im \u03c6| and ShortBasisLe. For general n, K = n(l+2) + n\u00b2 + r, and "
         "K = O(n\u00b2 + n log \u03bb) is a theorem (loss_Kn)."),
    ])

    p.head("Concrete n = 16 instances (README)")
    p.table(
        [LM, LM + 190, LM + 300, LM + 385],
        ["instance", "parameters", "P[success]", "log\u2082 D"],
        [
            ("prime order + LLL", "K = 160, \u03bb = 16", "\u2265 0.937", "244"),
            ("general-n route, l = 4, r = 10", "K = 362", "\u2265 0.93", "\u2264 1950"),
        ],
    )

    p.head("Separate library: Semaev summation polynomials (Lean core only)")
    p.para("The Semaev library imports only Lean core. It proves deg_(X_i)(S\u2099) = 2^(n\u22122) for n \u2265 3, the degree "
           "wall behind Barrier 2 of the ECDLP index-calculus analysis, with the B\u00e9zout and Macaulay degree "
           "expressions stated as definitions. For S\u2084 on y\u00b2 = x\u00b3 + b it certifies the 18-term relation Q\u2084, "
           "that the degree-4 relation lattice over \u2124 is \u2124\u00b7Q\u2084, and a unimodular rank-68 core "
           "(det = 1) whose radical is one-dimensional.", size=8.6, leading=10.9)

    p.head("Honest scope")
    p.para("This is not a classical DLP or factoring solver, and it does not formalize quantum circuit execution. "
           "The oracle guarantee that LLL/BKZ surfaces the structured vector is assumed in the early recovery "
           "theorems. The later solver is defined by classical choice: it is not executable, and no polynomial-time "
           "step count is formalized. The end-to-end results still assume ShortBasisLe (a short basis of the "
           "relation lattice) and the d_min / primality condition. With the general-n parameters the K\u00b72^(\u2212n) term "
           "is not absorbed, so the bound is non-trivial only while K \u226a 2\u207f. Nothing here establishes a "
           "complexity-theoretic lower bound, that the \u00d5(n^(3/2)) quantum gate bound is physically realized, or "
           "anything about the solvability or hardness of ECDLP.", size=8.5, leading=10.8)

    p.footer("README.md  |  Semaev/  |  github.com/HeywoodGeblomi/qwe-eg-lean", "MIT License")
    p.save()
    return out


def to_png(pdf):
    if not shutil.which("pdftoppm"):
        raise SystemExit("pdftoppm (poppler-utils) is required for the 300 DPI PNG")
    stem = pdf.parent / pdf.name[:-len(".pdf")]
    subprocess.run(["pdftoppm", "-png", "-r", "300", "-singlefile", str(pdf), str(stem)], check=True)
    png = pdf.parent / (stem.name + ".png")
    try:
        from PIL import Image
        im = Image.open(png)
        im.save(png, dpi=(300, 300))
    except ImportError:
        pass
    print("wrote", png)


if __name__ == "__main__":
    to_png(main_page())
