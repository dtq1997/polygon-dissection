#!/usr/bin/env python3
"""Validate mathematical data files under site/data/ for schema & referential integrity."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

SITE_DIR = Path(__file__).resolve().parent.parent
DATA_DIR = SITE_DIR / "data"
COVERAGE_JS = SITE_DIR / "js" / "coverage.js"


def load_predicate_types() -> set[str]:
    text = COVERAGE_JS.read_text(encoding="utf-8")
    return set(re.findall(r'case\s+"([a-zA-Z0-9_]+)":', text))


def load_json(name: str):
    p = DATA_DIR / name
    assert p.is_file(), f"Missing data file: {p}"
    return json.loads(p.read_text(encoding="utf-8"))


def check_unique_ids(items: list[dict], label: str) -> set[str]:
    seen = set()
    for item in items:
        iid = item.get("id")
        assert iid and isinstance(iid, str), f"{label}: missing string id"
        assert iid not in seen, f"{label}: duplicate id '{iid}'"
        seen.add(iid)
    return seen


def main() -> int:
    meta = load_json("meta.json")
    contributors = load_json("contributors.json")
    constructions = load_json("constructions.json")
    families = load_json("families.json")
    existence = load_json("existence.json")
    impossibility = load_json("impossibility.json")
    open_problems = load_json("open_problems.json")
    annotations = load_json("table_annotations.json")

    assert meta.get("cutoff_date"), "meta.cutoff_date required"
    assert meta.get("default_lang") == "en", "default_lang must be 'en'"
    known_preds = load_predicate_types()
    assert known_preds, "Failed to parse predicate types from js/coverage.js"

    contrib_ids = check_unique_ids(contributors, "contributors")
    for ct in contributors:
        assert ct.get("name_en") and ct.get("name_zh"), f"{ct['id']}: missing bilingual name"
        assert ct.get("short_en") and ct.get("short_zh"), f"{ct['id']}: missing bilingual short name"
    constr_ids = check_unique_ids(constructions, "constructions")
    fam_ids = check_unique_ids(families, "families")
    ex_ids = check_unique_ids(existence, "existence")
    imp_ids = check_unique_ids(impossibility, "impossibility")
    check_unique_ids(open_problems["general_problems"], "open_problems.general_problems")

    for problem in open_problems["general_problems"]:
        pid = problem["id"]
        for field in ("title", "statement", "known"):
            assert all(problem.get(f"{field}_{lang}") for lang in ("en", "zh")), f"{pid}: missing {field}"
        assert problem.get("related_cells"), f"{pid}: no related cells"
        for n, k in problem["related_cells"]:
            assert type(n) is type(k) is int and 3 <= n <= 200 and 1 <= k <= 200, f"{pid}: invalid grid link"
        for src in problem["sources"]:
            assert all(src.get(key) for key in ("label_en", "label_zh", "url")), f"{pid}: incomplete source"

    for record in constructions + families + existence + impossibility:
        rid = record["id"]
        ids = record["contributors"]
        assert len(set(ids)) == len(ids), f"{rid}: repeated contributor"
        roles = record.get("credit_roles", {})
        if roles:
            assert set(roles) == set(ids) - {"polygon-dissection-repo"}, f"{rid}: credit and filter disagree"
            assert not (record.get("credit_en") or record.get("credit_zh")), f"{rid}: hidden roles"
            for cid, role in roles.items():
                assert all(role.get(f"role_{lang}", "").strip() for lang in ("en", "zh")), f"{rid}: missing role for {cid}"
                assert bool(role.get("name_en")) == bool(role.get("name_zh")), f"{rid}: missing translated name for {cid}"

    for c in constructions:
        assert isinstance(c["n"], int) and c["n"] >= 3, f"{c['id']}: invalid n"
        assert isinstance(c["k"], int) and c["k"] >= 1, f"{c['id']}: invalid k"
        for cid in c["contributors"]:
            assert cid in contrib_ids, f"{c['id']}: unknown contributor '{cid}'"
        for field in ("title", "principle", "license_note"):
            assert c.get(f"{field}_en") and c.get(f"{field}_zh"), f"{c['id']}: missing bilingual {field}"
        topology = c["topology"]
        if "boundary_corners" in topology or "corner_locations" in topology:
            corners = topology.get("boundary_corners")
            locations = topology.get("corner_locations")
            assert type(corners) is type(locations) is int and 3 <= locations <= corners, \
                f"{c['id']}: invalid corner counts"
        v = c["viewer"]
        if v["type"] in ("interactive", "svg", "image"):
            target = SITE_DIR / v["file"]
            assert target.is_file(), f"{c['id']}: missing viewer asset {v['file']}"
            if v["type"] == "interactive":
                geom_data = json.loads(target.read_text(encoding="utf-8"))
                if isinstance(geom_data, list):
                    assert any(g["id"] == v.get("sub_id") for g in geom_data), f"{c['id']}: sub_id not found"

    for f in families:
        for cid in f["contributors"]:
            assert cid in contrib_ids, f"{f['id']}: unknown contributor '{cid}'"
        assert f.get("predicate") and f["predicate"].get("type"), f"{f['id']}: missing predicate"
        ptype = f["predicate"]["type"]
        assert ptype in known_preds, f"{f['id']}: predicate '{ptype}' not implemented in js/coverage.js"
        for field in ("name", "statement", "scope", "method", "complexity"):
            assert f.get(f"{field}_en") and f.get(f"{field}_zh"), f"{f['id']}: missing bilingual {field}"
        for rel in f.get("relations", []):
            assert rel["target"] in fam_ids, f"{f['id']}: unknown relation target '{rel['target']}'"

    for e in existence:
        for cid in e["contributors"]:
            assert cid in contrib_ids, f"{e['id']}: unknown contributor '{cid}'"
        ptype = (e.get("predicate") or {}).get("type")
        assert ptype in known_preds, f"{e['id']}: predicate '{ptype}' not implemented in js/coverage.js"
        assert e["level"] in ("Lv.0", "Lv.1", "Lv.2", "Lv.3", "peer_reviewed", "human_preprint"), f"{e['id']}: invalid level"
        assert isinstance(e.get("covers_full_statement"), bool), f"{e['id']}: missing covers_full_statement bool"

    for imp in impossibility:
        for cid in imp["contributors"]:
            assert cid in contrib_ids, f"{imp['id']}: unknown contributor '{cid}'"
        ptype = (imp.get("predicate") or {}).get("type")
        assert ptype in known_preds, f"{imp['id']}: predicate '{ptype}' not implemented in js/coverage.js"
        assert imp["scope"] in ("unconditional", "unconditional_provisional", "restricted"), f"{imp['id']}: invalid scope"
        assert isinstance(imp.get("covers_full_statement"), bool), f"{imp['id']}: missing covers_full_statement bool"

    for rec in annotations["lv0_table_records"]:
        for cid in rec["contributors"]:
            assert cid in contrib_ids, f"{rec['id']}: unknown contributor '{cid}'"

    # Guard against accidental personal-identity leaks in visible data text
    leak_pat = re.compile(r"唐乾|Qian Tang|\bTang\b")
    for fname in (
        "meta.json",
        "contributors.json",
        "constructions.json",
        "families.json",
        "existence.json",
        "impossibility.json",
        "open_problems.json",
        "table_annotations.json",
    ):
        raw = (DATA_DIR / fname).read_text(encoding="utf-8")
        m = leak_pat.search(raw)
        assert not m, f"{fname}: disallowed personal identifier '{m.group(0)}'"

    print(
        f"PASS: {len(contrib_ids)} contributors, {len(constr_ids)} constructions, "
        f"{len(fam_ids)} families, {len(ex_ids)} existence entries, "
        f"{len(imp_ids)} impossibility theorems, "
        f"{len(open_problems['general_problems'])} general open problems, "
        f"{len(open_problems['landmark_open_cases'])} landmark open cases."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
