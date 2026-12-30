# Regular Polygon Dissection Atlas (`site/`)

Static, data-driven web application for the open research atlas on congruent dissections of regular polygons. Ready for direct GitHub Pages deployment with zero build step and zero paid dependencies.

## Local Preview

```sh
python3 -m http.server 8765 --directory site
```

Then open `http://127.0.0.1:8765/`. The site defaults to English. Append `?lang=zh` or click `中文` in the top bar for Chinese.

## Data Architecture & Maintenance

All mathematical content is separated from the web presentation under `site/data/`:

- `data/meta.json`: formal problem statement, information cutoff date, and grading rubric.
- `data/contributors.json`: author directory, contribution roles, and primary links.
- `data/constructions.json`: explicit dissections (multiple constructions per `(n, k)` coexist cleanly).
- `data/families.json`: infinite families with declarative predicates evaluated automatically on arbitrary grid ranges.
- `data/existence.json`: existence theorems and manuscripts (`Lv.0` to `Lv.3` AI ladder and traditional human tracks).
- `data/impossibility.json`: unconditional and restricted impossibility or rigidity theorems.
- `data/open_problems.json`: general conjectures and landmark open `(n, k)` dossiers.
- `data/table_annotations.json`: transparent `Lv.0` records for table and forum entries awaiting archived proofs.
- `data/geometry/*.json`: normalized display geometries. Some are exported by `build_geometry.py`; others are redrawn from cited certificates or figures. Rounded display coordinates are not proof certificates.

After editing any JSON file, run:

```sh
python3 site/scripts/validate_data.py
python3 site/scripts/verify_geometry.py --all
python3 -B site/scripts/verify_triangle_grid.py
node site/scripts/verify_table.mjs  # Node.js 22.7+
```

See [MAINTAINING.md](MAINTAINING.md) for the full review checklist and minimal JSON templates for adding new constructions, families, proofs, or contributors.

The matrix and statistics update automatically. Theorem comparisons, filters, and detail views also read directly from these JSON files.

## GitHub Pages Deployment

[The Pages workflow](../.github/workflows/pages.yml) deploys the static application, `demo.html` and the Chinese reference chart on relevant pushes to `main`. Verification scripts and maintenance notes stay in the repository.
