#!/usr/bin/env python3
"""Check all window inequalities with Python integers and the recorded interval witnesses."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
import json
from pathlib import Path


def term(offset, degree):
    return {(offset, degree): 1}


def combine(*terms):
    out = {}
    for multiplier, poly in terms:
        for index, coefficient in poly.items():
            out[index] = out.get(index, 0) + multiplier * coefficient
    return {i: c for i, c in out.items() if c}


def box(offset, degree, *widths):
    return combine(*(((-1)**size, term(offset-sum(subset), degree))
                     for size in range(len(widths)+1) for subset in combinations(widths, size)))


def comparisons(k, cut, mask):
    """Write all offsets relative to v=n-1-k."""
    r, t = k-1, k-4
    point = box(0, k-2, k, k)
    tail = combine((1, term(-1, k-3)), (-1, term(-k, k-3)))
    reference = combine((1, box(k, r, k-1, k-1, k-1)), (3, tail), (6, term(0, 0)))
    budget = combine((1, point), (1, box(0, k-2, k-1, k-1)), (1, box(0, k-2, k, k-1)), (-3, tail))
    if cut is None:
        core = combine((1264200, term(k-6, k-7)))
        cutoff = combine((1, reference), (-7*k*k-343*k-2401, term(k-3, k-4)),
                         (-7**5, term(k-4, k-5)), (-7**6, term(k-5, k-6)), (-1, core), (-1, term(0, 0)))
    else:
        core = term(cut, cut)
        cutoff = combine((1, reference), (-1, term(k, r)), (1, term(cut, r)), (-1, core), (-1, term(0, 0)))
    prefix = combine((k-5, term(-5, k-2)), (5-k, term(-5-k, k-2)), (-1, term(-5, r)),
                     (1, term(-k, r)), (1, term(-5-k, r)), (-1, term(-2*k, r)))
    six = combine(*((1, box(-i, k-2, k-10, k-10)) for i in range(1, 7)))
    unit = combine((k, term(-2, t))) if mask & 4 else term(-1, k-3)
    yield combine((3, point), (-10, tail))
    yield combine((10, tail), (-27, term(-1, t)))
    yield combine((8, tail), (-5, unit))
    yield cutoff
    yield combine((1, term(-3, t)), (-1, core))
    yield combine((1, tail), (-30, core))
    for price in (box(0, r, k-6, 6, k), prefix, six):
        yield combine((1, price), (-1, budget), (-1, core))
    for c in range(2, 16):
        gain = box(c, r, c-1, k-15, k-15)
        def cost(bit):
            if mask & (1 << bit):
                return combine((c*c*k, term(c-3, t)))
            return box(c, r, c, c)
        yield combine((2, gain), (-2, cost(3 if c == 2 else 2*c-2)), (2, tail), (-1, point))
        if c >= 3:
            yield combine((3, gain), (-3, cost(2*c-1)), (4, tail), (-3, point))


def binomial_row(top, length):
    values = [1]
    for j in range(1, length):
        values.append(values[-1]*(top-j+1)//j)
    return values


def check_cell(k, start, width, cut, mask):
    if start < 3*k or not (start+k+1 >= 2*k*k if cut is None else 0 <= cut <= k-3):
        raise ValueError(f"invalid core parameters at rank {k}, endpoint {start}")
    length = k if width is None else min(k, width+1)
    weights = None if width is None else binomial_row(width, length)
    rows = {}
    for polynomial in comparisons(k, cut, mask):
        delta = [0]*length
        for (offset, degree), coefficient in polynomial.items():
            if offset not in rows:
                rows[offset] = binomial_row(start+offset, k)
            row = rows[offset]
            for j in range(min(length, degree+1)):
                delta[j] += coefficient * row[degree-j]
        if weights is None:
            if min(delta) < 0:
                raise ValueError(f"negative difference at rank {k}, endpoint {start}")
        else:
            total = 0
            for d, w in zip(delta, weights):
                total += d*w
                if total < 0:
                    raise ValueError(f"negative partial sum at rank {k}, endpoint {start}")


def check_rank(row):
    k, cells = row["k"], row["cells"]
    expected = 47*k//10-k
    if not cells or cells[-1][1] is not None:
        raise ValueError(f"no infinite tail at rank {k}")
    for i, (start, width, cut, mask) in enumerate(cells):
        if start != expected or (width is None) != (i == len(cells)-1) or (width is not None and width < 0):
            raise ValueError(f"noncontiguous certificate at rank {k}, index {i}")
        check_cell(k, start, width, cut, mask)
        if width is not None:
            expected += width+1
    return len(cells)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--first", type=int, default=100)
    parser.add_argument("--last", type=int, default=999)
    args = parser.parse_args()
    if args.jobs < 1 or not 100 <= args.first <= args.last <= 999:
        parser.error("require positive jobs and 100 <= first <= last <= 999")
    data = Path(__file__).resolve().parents[1] / "verification/window-cells.jsonl"
    rows = [json.loads(s) for s in data.read_text().splitlines()]
    if [row["k"] for row in rows] != list(range(100, 1000)):
        raise ValueError("the rank table must contain each rank 100 through 999 in increasing order")
    selected = rows[args.first-100:args.last-99]
    with ProcessPoolExecutor(args.jobs) as pool:
        counts = list(pool.map(check_rank, selected))
    print(f"accepted ranks={len(selected)} cells={sum(counts)}")


if __name__ == "__main__":
    main()
