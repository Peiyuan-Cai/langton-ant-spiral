"""Rebuild note.pdf in a temporary directory. Requires Inkscape 1.x and pdfLaTeX."""
from collections import defaultdict
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from verify import check, load_seed, require


def table(cells):
    columns = defaultdict(list)
    for x, y in sorted(cells):
        columns[x].append(str(y))
    data = [(str(x), ", ".join(ys)) for x, ys in columns.items()]
    half = (len(data)+1)//2
    rows = []
    for i in range(half):
        xy = data[i] + (data[i+half] if i+half < len(data) else ("", ""))
        values = [("$" + s + "$" if s else "") for s in xy]
        rows.append(" & ".join(values) + r" \\")
    return "\n".join(rows)


def main():
    seed, t, k = load_seed(ROOT / "seed.json")
    report, _ = check(seed, t, k)
    require((report["count"], report["steps"], report["earliest_match"]) ==
            (173, 26154, (23449, 5143)), "Update the manuscript first")
    subprocess.run([sys.executable, ROOT / "figures/render.py"], check=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        rows = table(seed.black)
        for image in ("growth", "certificate", "edits"):
            subprocess.run(["inkscape", ROOT / f"figures/{image}.svg",
                            f"--export-filename={work}/{image}.pdf"], check=True)
        source = (HERE / "note.tex").read_text()
        (work / "note.tex").write_text(source.replace("% GENERATED TABLE", rows))
        for _ in range(2):
            subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                            "note.tex"], cwd=work, check=True)
        log = (work / "note.log").read_text(errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "Warning" in line:
                print(line)
        shutil.copy(work / "note.pdf", HERE)


if __name__ == "__main__":
    main()
