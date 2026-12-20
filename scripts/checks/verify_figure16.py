#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Replay exact rational subdivision and disk certificates for Figure 16."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import chain, combinations, product
import json
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "graph/sources/square-partition-figure16/figure16-normalized-witness.json"
DATA_SHA256 = "57235501adf1b2082886f5659a60a0c5e46693669f78b410f10a2a6174ad2183"
SOURCES = {
    "damian-orourke-v1.pdf": "3ed91112d1280fde3b09727747819dd8ed59656a68b6493323a244b6b47f03ac",
    "damian-orourke-cccg03.pdf": "9ecef83ad3a160048fc6a0af87388a5705d831e5b7d74e8a0318c7e69b68a8aa",
    "damian-orourke-figure-page13.svg": "9fe3565ba0d96e0a6c4e5d44667e314ba313fd82938b1d7ee4e677d5e7bc9034",
}
STRICT = Q(13, 10)
CERTIFIED = Q(163, 125)
FAILURES = (1, 2, 3, 4, 9, 10, 38, 39, 48, 52, 85, 86, 87, 88, 90, 91)
SVG_WIDTH = "3.90083"
SVG_TRANSFORM = "matrix(0.1,0,0,-0.1,0,792)"
NUMBER = r"-?\d+(?:\.\d+)?"


class InvalidCertificate(ValueError):
    """An exact check failed."""


def require(condition, message):
    if not condition:
        raise InvalidCertificate(message)


def rational(pair):
    a, b = pair
    require(type(a) is int and type(b) is int and b > 0, "invalid rational number")
    return Q(a, b)


def point(pair):
    x, y = pair
    return rational(x), rational(y)


def difference(a, b):
    return a[0] - b[0], a[1] - b[1]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def side(a, b, p):
    return cross(difference(b, a), difference(p, a))


def distance2(a, b):
    d = difference(a, b)
    return dot(d, d)


def unoriented(a, b):
    return (a, b) if a < b else (b, a)


def boundary(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def twice_area(cycle):
    return sum(cross(a, b) for a, b in boundary(cycle))


def box(cycle):
    x, y = zip(*cycle)
    return (min(x), max(x)), (min(y), max(y))


def index_cycle(cycle, size, label):
    require(isinstance(cycle, list) and len(cycle) >= 3, f"{label}: missing cycle")
    require(all(type(i) is int and 0 <= i < size for i in cycle), f"{label}: invalid vertex index")
    require(len(set(cycle)) == len(cycle), f"{label}: repeated vertex")


def convex_face(polygon, label):
    require(twice_area(polygon) > 0, f"{label}: not counterclockwise with positive area")
    require(
        all(side(a, b, p) > 0 for a, b in boundary(polygon) for p in polygon if p not in (a, b)),
        f"{label}: violates strict supporting halfplanes",
    )


def separated(poly, other):
    """An exact closed projection interval separates the two open interiors."""
    for a, b in chain(boundary(poly), boundary(other)):
        dx, dy = difference(b, a)
        n = -dy, dx
        p = [dot(n, v) for v in poly]
        q = [dot(n, v) for v in other]
        if max(p) <= min(q) or max(q) <= min(p):
            return True
    return False


def verify_geometry(data):
    """Check actual closed convex polygons tile the square, not just Euler counts."""
    vertices = [point(v) for v in data["vertices"]]
    require(len(vertices) == len(set(vertices)) == 185, "wrong distinct-vertex count")
    require(all(0 <= x <= 1 and 0 <= y <= 1 for x, y in vertices), "vertex outside the square")
    edges = [tuple(e) for e in data["edges"]]
    require(len(edges) == len(set(edges)) == 276, "wrong distinct-edge count")
    require(all(type(a) is type(b) is int and 0 <= a < b < len(vertices) for a, b in edges), "bad edge")
    outer = data["outer_cycle"]
    index_cycle(outer, len(vertices), "exterior")
    require(len(outer) == 24, "wrong exterior length")
    exterior = [unoriented(vertices[u], vertices[v]) for u, v in boundary(outer)]
    for axis, value in product((0, 1), repeat=2):
        intervals = sorted((a[1 - axis], b[1 - axis]) for a, b in exterior if a[axis] == b[axis] == value)
        require(len(intervals) == 6, "wrong exterior side segment count")
        require(intervals[0][0] == 0 and intervals[-1][1] == 1, "incomplete square side")
        require(all(a < b for a, b in intervals), "degenerate exterior edge")
        require(all(a[1] == b[0] for a, b in zip(intervals, intervals[1:])), "gap or overlap on exterior")
    require(twice_area([vertices[i] for i in outer]) == -2, "incorrect exterior orientation or area")

    cycles = [record["vertices"] for record in data["faces"]]
    require(Counter(map(len, cycles)) == {5: 56, 6: 28, 8: 4, 12: 4}, "wrong face side counts")
    require(all(len(c) >= 3 for c in cycles), "short face")
    for i, cycle in enumerate(cycles):
        index_cycle(cycle, len(vertices), f"face {i}")
    require(set(chain.from_iterable(cycles)) == set(range(len(vertices))), "unused vertex")
    uses = Counter(e for c in cycles + [outer] for e in boundary(c))
    require(set(uses) == {(x, y) for a, b in edges for x, y in ((a, b), (b, a))}, "edge incidence mismatch")
    require(set(uses.values()) == {1}, "edge does not have one incidence on each side")
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    seen, pending = {0}, [0]
    while pending:
        for i in adj[pending.pop()]:
            if i not in seen:
                seen.add(i)
                pending.append(i)
    require(len(seen) == len(vertices), "disconnected edge graph")

    polygons = [[vertices[i] for i in cycle] for cycle in cycles]
    for i, polygon in enumerate(polygons):
        convex_face(polygon, f"face {i}")
    boxes = list(map(box, polygons))
    for i, j in combinations(range(len(polygons)), 2):
        disjoint_boxes = any(b <= c or d <= a for (a, b), (c, d) in zip(boxes[i], boxes[j]))
        require(disjoint_boxes or separated(polygons[i], polygons[j]), f"faces {i} and {j}: no separating axis")
    require(sum(map(twice_area, polygons)) == 2, "face areas do not sum to one")
    # A missing point would have a relatively open neighborhood in the square because the
    # finite union is closed. That neighborhood has positive area, contradicting area one.

    points = set(vertices)
    transforms = (lambda x, y: (1 - x, y), lambda x, y: (x, 1 - y), lambda x, y: (y, x))
    misses = tuple(sum(reflect(x, y) not in points for x, y in vertices) for reflect in transforms)
    require(misses == (89, 80, 181), "unexpected vertex-reflection counts")
    return polygons


def decode_disk(disk, label):
    center = point(disk["center"])
    r = rational(disk["radius"])
    square = rational(disk["radius_squared"])
    require(r > 0 and square == r**2, f"{label}: inconsistent or nonpositive radius")
    return center, r, square


def verify_containment(polygon, record, label):
    c, r, r2 = decode_disk(record["inner"], f"{label} inner disk")
    o, radius, radius2 = decode_disk(record["outer"], f"{label} outer disk")
    for a, b in boundary(polygon):
        signed = side(a, b, c)
        require(signed >= 0, f"{label}: inner center outside supporting halfplane")
        require(signed**2 >= r2 * distance2(a, b), f"{label}: inner disk crosses a supporting line")
    require(all(distance2(o, v) <= radius2 for v in polygon), f"{label}: vertex outside outer disk")
    return r, radius


def verify_strict_failure(polygon, rec, label):
    """Return lower R and upper r via centroid and inward-normal certificates."""
    lower = rational(rec["enclosing_radius_lower"])
    upper = rational(rec["inscribed_radius_upper"])
    outer = rec["outer_support"]
    ids = outer["vertices"]
    index_cycle(ids, len(polygon), f"{label} outer support")
    ws = [rational(w) for w in outer["weights"]]
    require(len(ids) == len(ws) == 3 and min(ws) >= 0 and sum(ws) == 1, f"{label}: invalid outer weights")
    ps = [polygon[i] for i in ids]
    mean = tuple(sum(w * v[k] for w, v in zip(ws, ps)) for k in (0, 1))
    require(point(outer["center"]) == mean, f"{label}: incorrect outer centroid")
    rad2 = rational(outer["radius_squared"])
    require(all(distance2(mean, p) == rad2 for p in ps), f"{label}: not a support circle")
    require(0 < lower and lower**2 <= rad2, f"{label}: invalid enclosing radius lower bound")

    inner = rec["inner_dual"]
    ids = inner["edges"]
    index_cycle(ids, len(polygon), f"{label} inner walls")
    ws = [rational(w) for w in inner["weights"]]
    lows = [rational(x) for x in inner["edge_length_lowers"]]
    require(len(ids) == len(ws) == len(lows) == 3 and min(ws) >= 0 and max(ws) > 0, f"{label}: invalid wall weights")
    normals, offsets = [], []
    for i, low in zip(ids, lows):
        a, b = polygon[i], polygon[(i + 1) % len(polygon)]
        dx, dy = difference(b, a)
        n = -dy, dx
        require(0 < low and low**2 <= dot(n, n), f"{label}: invalid wall length lower bound")
        normals.append(n)
        offsets.append(dot(n, a))
    require(all(sum(w * n[k] for w, n in zip(ws, normals)) == 0 for k in (0, 1)), f"{label}: unbalanced normals")
    bound = -sum(w * h for w, h in zip(ws, offsets)) / sum(w * low for w, low in zip(ws, lows))
    require(0 < upper and upper == bound, f"{label}: invalid inscribed radius upper bound")
    require(lower > STRICT * upper, f"{label}: ratio lower certificate does not separate 13/10")
    return lower, upper


def verify_disks(data, polygons):
    require(len(data["faces"]) == len(polygons), "wrong number of disk-bearing faces")
    fails = []
    for i, (record, polygon) in enumerate(zip(data["faces"], polygons)):
        label = f"face {i}"
        r, radius = verify_containment(polygon, record, label)
        require(radius < CERTIFIED * r, f"{label}: ratio does not certify < 163/125")
        if radius < STRICT * r:
            require("fails_13_over_10" not in record, f"{label}: inconsistent strict-threshold classes")
        else:
            lower, upper = verify_strict_failure(polygon, record["fails_13_over_10"], label)
            require(lower <= radius and r <= upper, f"{label}: incompatible disk bounds")
            fails.append(i)
    require(tuple(fails) == FAILURES, "unexpected set of strict-threshold failures")
    return tuple(fails)


def verify_svg(path, data):
    """Optional provenance check; the SVG is not distributed with the certificate."""
    raw = path.read_bytes()
    name = "damian-orourke-figure-page13.svg"
    require(sha256(raw).hexdigest() == SOURCES[name], "source SVG hash mismatch")
    raw_edges, open_count, closed_count = Counter(), 0, 0
    for el in ET.fromstring(raw).iter():
        style = el.get("style", "")
        if not el.tag.endswith("}path") or f"stroke-width:{SVG_WIDTH};" not in style:
            continue
        if "stroke:rgb(0%,0%,100%);" not in style:
            continue
        require(el.get("transform") == SVG_TRANSFORM, "unexpected SVG transform")
        for block in re.split(r"(?=\bM )", el.get("d", "")):
            if not block.strip():
                continue
            commands = re.findall(r"([MLCZ])([^MLCZ]*)", block)
            if {kind for kind, _ in commands} == {"M", "C"}:
                continue
            require(commands and commands[0][0] == "M" and all(k == "L" for k, _ in commands[1:]), "bad SVG path")
            walk = [tuple(Q(s) for s in re.findall(NUMBER, args)) for _, args in commands]
            require(len(walk) > 1 and all(len(v) == 2 for v in walk), "bad SVG coordinate")
            open_count += walk[0] != walk[-1]
            closed_count += walk[0] == walk[-1]
            raw_edges.update(unoriented(a, b) for a, b in zip(walk, walk[1:]) if a != b)
    require((open_count, closed_count) == (4, 92), "wrong SVG subpath counts")
    require(Counter(raw_edges.values()) == {1: 68, 2: 176, 3: 32}, "wrong SVG edge counts")
    ((lx, hx), (ly, hy)) = box(set(chain.from_iterable(raw_edges)))
    require((lx, ly) == point(data["source"]["raw_bbox_min"]), "wrong SVG lower bounds")
    require((hx, hy) == point(data["source"]["raw_bbox_max"]), "wrong SVG upper bounds")

    def normalize(p):
        return (p[0] - lx) / (hx - lx), (p[1] - ly) / (hy - ly)

    vertices = [point(v) for v in data["vertices"]]
    index = {p: i for i, p in enumerate(vertices)}
    edges = {unoriented(index[normalize(a)], index[normalize(b)]) for a, b in raw_edges}
    require(edges == {tuple(e) for e in data["edges"]}, "SVG edges differ from the frozen data")


def load():
    raw = DATA.read_bytes()
    require(sha256(raw).hexdigest() == DATA_SHA256, "frozen witness hash mismatch")
    data = json.loads(raw)
    source = data["source"]
    require(data["schema"] == "figure16-rational-subdivision-v1", "unsupported dataset schema")
    require(source["input_sha256"] == SOURCES, "source hashes differ")
    require((source["figure"], source["pdf_page"]) == (16, 13), "wrong figure locator")
    require(source["svg_stroke_width"] == SVG_WIDTH and source["svg_transform"] == SVG_TRANSFORM, "wrong SVG selector")
    return data


def main(argv=None):
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--source-svg", type=Path, help="optionally replay extraction from the hashed source SVG")
    ns = parser.parse_args(argv)
    try:
        data = load()
        polygons = verify_geometry(data)
        if ns.source_svg is not None:
            verify_svg(ns.source_svg, data)
        fails = verify_disks(data, polygons)
    except (OSError, ValueError, ArithmeticError, KeyError, TypeError, ET.ParseError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print("185 vertices, 276 edges; 92 convex pieces tile the unit square, exact area 1.")
    print("All 92 pieces have circularity < 163/125; 76 have circularity < 13/10.")
    print("16 pieces have circularity > 13/10: " + ", ".join(map(str, fails)))
    print("These bounds concern only the normalized vector realization.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
