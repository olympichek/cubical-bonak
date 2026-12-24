"""Build the navigable Agda documentation in _build/html."""

import argparse
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.parse import quote, unquote

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
ENTRY = "Everything.agda"


def project_modules():
    modules = {"Everything": Path(ENTRY)}
    for extension in (".lagda.md", ".agda"):
        for path in (ROOT / "Bonak").rglob(f"*{extension}"):
            relative = path.relative_to(ROOT)
            name = relative.as_posix().removesuffix(extension).replace("/", ".")
            modules[name] = relative
    return modules


def page_file(name):
    # Agda percent-encodes module names in the names of its HTML files.
    return quote(name, safe="") + ".html"


def render(markdown, title, output, source=None):
    command = [
        "pandoc", f"--defaults={DOCS / 'pandoc.yaml'}",
        f"--template={DOCS / 'page.html'}", "--css=Agda.css", "--css=theme.css", "--css=reading.css",
        "--metadata", f"pagetitle={title}", "--output", str(output),
    ]
    env = os.environ.copy()
    if source is not None:
        env["AGDA_DOC_SOURCE"] = source.as_posix()
        command.append(f"--lua-filter={DOCS / 'source-links.lua'}")
        if source.suffix == ".md":
            command.append(f"--lua-filter={DOCS / 'agda-terms.lua'}")
    subprocess.run(command, input=markdown, text=True, encoding="utf-8", cwd=ROOT, env=env, check=True)


def module_index(modules):
    lines = ["# Module index", ""]
    lines.extend(f"- [`{name}`]({quote(page_file(name))})" for name in sorted(modules))
    return "\n".join(lines)


class Declarations(HTMLParser):
    """Agda links each declaration to its own character offset."""

    def __init__(self):
        super().__init__()
        self.links = {}
        self.target = None

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            attr = dict(attrs)
            href = attr.get("href", "")
            if "id" in attr and href.endswith("#" + attr["id"]):
                self.target = href

    def handle_data(self, text):
        if self.target:
            self.links[text] = self.target

    def handle_endtag(self, tag):
        if tag == "a":
            self.target = None


def build_viewer(site):
    # Resolve the overview links at build time so they also work from disk.
    links = {}
    for module, names in [
        ("Bonak.Truncations.Coherence.Permutahedron", "Permutahedron coh2LayerP"),
        ("Bonak.Truncations.Coherence.Hexagon", "Hexagon"),
        ("Bonak.Truncations.νGpd", "coh-frame coh2-frame"),
    ]:
        declarations = Declarations()
        declarations.feed((site / page_file(module)).read_text(encoding="utf-8"))
        for name in names.split():
            links[name] = declarations.links[name]
    template = (DOCS / "permutahedron.html").read_text(encoding="utf-8")
    (site / "permutahedron.html").write_text(
        template.replace("<!-- declarations -->", json.dumps(links)), encoding="utf-8")


def build(library_file):
    for tool in ("agda", "pandoc"):
        if shutil.which(tool) is None:
            raise SystemExit(f"Install {tool} and make it available on PATH to build the documentation.")
    build_dir = ROOT / "_build"
    build_dir.mkdir(exist_ok=True)
    destination = build_dir / "html"
    modules = project_modules()
    with tempfile.TemporaryDirectory(dir=build_dir, prefix="docs-") as temporary:
        work = Path(temporary)
        highlighted = work / "highlighted"
        args = ["agda", "-Werror", "--html", "--html-highlight=code", f"--html-dir={highlighted}"]
        if library_file:
            args.append(f"--library-file={library_file}")
        subprocess.run([*args, ENTRY], cwd=ROOT, check=True)

        site = work / "site"
        site.mkdir()
        shutil.copyfile(highlighted / "Agda.css", site / "Agda.css")
        for asset in ("theme.css", "reading.css", "dependency-licenses.txt",
                      "permutahedron.css", "permutahedron.js"):
            shutil.copyfile(DOCS / asset, site / asset)
        shutil.copytree(DOCS / "figures", site / "figures")

        for path in sorted(highlighted.iterdir()):
            if path.suffix not in {".md", ".html"}:
                continue
            name = unquote(path.stem)
            content = path.read_text(encoding="utf-8")
            if path.suffix == ".html":
                # With code-only highlighting, ordinary Agda modules are HTML fragments.
                content = f'# `{name}`\n\n<pre class="Agda">{content}</pre>\n'
            # Agda keeps blank lines before a literate fence inside the highlighted block.
            content = re.sub(r"\n[ \t\n]+</pre>", "\n</pre>", content)
            render(content, name, site / page_file(name), modules.get(name))

        for name in modules:
            if not (site / page_file(name)).is_file():
                raise SystemExit(f"Missing documentation for {name}. Check the imports in {ENTRY}.")
        build_viewer(site)
        for source, title, page in [
            ("README.md", "Cubical Bonak", "index.html"),
            ("Bonak/Truncations/README.md", "Truncations", "truncations.html"),
            ("Bonak/Truncations/Presheaf/README.md", "Presheaves", "presheaves.html"),
            ("Bonak/Parametricity/README.md", "Parametricity", "parametricity.html"),
            ("Bonak/Parametricity/TwoLTT/README.md", "Two-level type theory", "two-level.html"),
            ("Bonak/Lib/README.md", "Library", "library.html"),
            ("docs/README.md", "Documentation", "documentation.html"),
        ]:
            markdown = (ROOT / source).read_text(encoding="utf-8")
            render(markdown, title, site / page, Path(source))
        render(module_index(modules), "Module index", site / "modules.html")

        # Only replace the previous preview after all pages render successfully.
        if destination.exists():
            destination.rename(work / "previous")
        try:
            site.rename(destination)
        except OSError:
            if (work / "previous").exists():
                (work / "previous").rename(destination)
            raise
    print(f"Generated documentation for {len(modules)} project modules: {destination / 'index.html'}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library-file", type=Path, help="use an alternate Agda library registry")
    options = parser.parse_args()
    build(options.library_file.resolve() if options.library_file else None)
