# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab"]
# ///
"""Typeset the addendum with Tectonic and match the original A59 page layout."""

from io import BytesIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent
SECTIONS = ("The smaller witness and its angles", "Bounds on the two energies")


def marks(number, title):
    stream = BytesIO()
    page = Canvas(stream, pagesize=(612, 792))
    left, right = 73.44, 538.56
    page.setFont("Helvetica-Bold", 9)
    page.setFillColor(HexColor("#006A68"))
    page.drawString(left, 749, "A59     /     QUANTUM ALGORITHMS")
    page.setFillColor(HexColor("#435E6A"))
    page.setFont("Helvetica", 9)
    page.drawRightString(right, 749, title)
    page.setLineWidth(0.65)
    page.setStrokeColor(HexColor("#A5BBB9"))
    for y in (740, 62):
        page.line(left, y, right, y)
    page.drawString(left, 45, "Depth-one QAOA   /   Addendum")
    page.drawRightString(right, 45, f"{number}   /   {len(SECTIONS)}")
    page.save()
    return PdfReader(stream).pages[0]


def main():
    with TemporaryDirectory() as tmp:
        subprocess.run(
            ["tectonic", "Smaller.tex", "--outdir", tmp, "--keep-logs"],
            cwd=ROOT, check=True,
        )
        log = (Path(tmp) / "Smaller.log").read_text(errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "undefined references" in line:
                raise ValueError(line)
        body = PdfReader(BytesIO((Path(tmp) / "Smaller.pdf").read_bytes()))

    writer = PdfWriter()
    for i, (page, label) in enumerate(zip(body.pages, SECTIONS, strict=True), 1):
        writer.add_page(page).merge_page(marks(i, label))
        writer.add_outline_item(title=label, page_number=i - 1)
    writer.add_metadata({
        "/Title": body.metadata.title,
        "/Author": body.metadata.author,
        "/Subject": "A59 addendum for q = 150,000 and n = 3,500",
    })
    out = ROOT / "output" / "pdf" / "A59-smaller.pdf"
    out.parent.mkdir(parents=True, exist_ok=True)
    writer.write(out)


if __name__ == "__main__":
    main()
