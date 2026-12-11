"""Read the DIMACS and binary LRAT inputs and reconstruct ordinary resolution chains."""
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path


@dataclass
class Resolution:
    positive: list[int]
    negative: list[int]
    chains: list
    used: list[int]
    base_count: int
    last: int


def dimacs(path: Path):
    header = None
    clauses = []
    for line in path.read_text().splitlines():
        if not line or line.startswith("c"):
            continue
        if line.startswith("p "):
            if header is not None:
                raise ValueError("duplicate DIMACS header")
            kind, tag, nv, nc = line.split()
            if (kind, tag) != ("p", "cnf"):
                raise ValueError("invalid DIMACS header")
            header = int(nv), int(nc)
        else:
            row = list(map(int, line.split()))
            if header is None or not row or row.pop() != 0:
                raise ValueError("unterminated DIMACS clause")
            if any(not (0 < abs(v) <= header[0]) for v in row):
                raise ValueError("variable outside the DIMACS header")
            clauses.append(row)
    if header is None or len(clauses) != header[1]:
        raise ValueError("incorrect DIMACS clause count")
    return header[0], clauses


def lrat_additions(path: Path):
    data = path.read_bytes()
    pos = 0

    def integer():
        nonlocal pos
        num = shift = 0
        while pos < len(data) and shift <= 28:
            byte = data[pos]
            pos += 1
            num |= (byte & 127) << shift
            if byte < 128:
                return -(num >> 1) if num & 1 else num >> 1
            shift += 7
        raise ValueError("invalid variable-length LRAT integer")

    def sequence():
        out = []
        while (item := integer()) != 0:
            out.append(item)
        return out

    while pos < len(data):
        tag = data[pos]
        pos += 1
        if tag == ord("d"):
            sequence()
        elif tag == ord("a"):
            identifier = integer()
            literals, hints = sequence(), sequence()
            if identifier <= 0 or any(i < 0 for i in hints):
                raise ValueError("expected a RUP-only LRAT certificate")
            yield identifier, literals, hints
        else:
            raise ValueError(f"unrecognized LRAT action at byte {pos-1}")


def masks(literals):
    positive = negative = 0
    for literal in literals:
        bit = 1 << (abs(literal) - 1)
        if literal > 0:
            positive |= bit
        else:
            negative |= bit
    return positive, negative


def bit_items(value):
    while value:
        bit = value & -value
        yield bit
        value ^= bit


def reconstruct(clauses, additions):
    positive = [0]
    negative = [0]
    chains = [None]
    known = {}
    aliases = {}
    for i, literals in enumerate(clauses, 1):
        p, n = masks(literals)
        positive.append(p)
        negative.append(n)
        chains.append(None)
        aliases[i] = known.setdefault((p, n), i)
    base_count = len(clauses)

    def subsumer(p, n):
        if (p, n) in known:
            return known[p, n]
        ps, ns = list(bit_items(p)), list(bit_items(n))
        for bit in ps:
            h = known.get((p ^ bit, n)) or known.get((bit, 0))
            if h:
                return h
        for bit in ns:
            h = known.get((p, n ^ bit)) or known.get((0, bit))
            if h:
                return h
        if len(ps) + len(ns) <= 18:
            for a, b in combinations(ps, 2):
                if (p ^ a ^ b, n) in known:
                    return known[p ^ a ^ b, n]
            for a, b in combinations(ns, 2):
                if (p, n ^ a ^ b) in known:
                    return known[p, n ^ a ^ b]
            for a in ps:
                for b in ns:
                    if (p ^ a, n ^ b) in known:
                        return known[p ^ a, n ^ b]
        return None

    for identifier, literals, hints in additions:
        p, n = masks(literals)
        old = subsumer(p, n)
        if old is not None:
            aliases[identifier] = old
        else:
            # Falsify the target clause, then replay unit propagation.
            true_bits, false_bits = n, p
            trail = []
            for hint in hints:
                parent = aliases[hint]
                a, b = positive[parent], negative[parent]
                if (a & true_bits) or (b & false_bits):
                    continue
                ap, an = a & ~false_bits, b & ~true_bits
                if not ap and not an:
                    break
                bit = ap | an
                if bit.bit_count() != 1 or (ap and an):
                    raise ValueError(f"nonunit hint {hint} while deriving clause {identifier}")
                trail.append((bool(ap), bit, parent))
                if ap:
                    true_bits |= bit
                else:
                    false_bits |= bit
            else:
                raise ValueError(f"no conflicting hint for clause {identifier}")

            # Walk back from the conflict. A pivot is needed only if its
            # opposite literal still occurs in the current resolvent.
            head = parent
            ap, an = positive[head], negative[head]
            ops = []
            for is_positive, bit, parent in reversed(trail):
                if not (ap & ~p) and not (an & ~n):
                    break
                index = bit.bit_length() - 1
                if is_positive:
                    if not an & bit:
                        continue
                    ap |= positive[parent] & ~bit
                    an = (an & ~bit) | negative[parent]
                    tag = 2 * index + 1
                else:
                    if not ap & bit:
                        continue
                    ap = (ap & ~bit) | positive[parent]
                    an |= negative[parent] & ~bit
                    tag = 2 * index
                ops.append((parent, tag))
                if (ap, an) in known:
                    head, ops = known[ap, an], []
            if ap & ~p or an & ~n:
                raise ValueError(f"resolution did not imply clause {identifier}")
            if ops:
                head_id = len(chains)
                positive.append(ap)
                negative.append(an)
                chains.append((head, ops))
                known[ap, an] = head_id
            else:
                head_id = head
            aliases[identifier] = head_id
        if p == 0 and n == 0:
            last = aliases[identifier]
            break
    else:
        raise ValueError("no empty clause in the proof")

    used, pending = {last}, [last]
    while pending:
        i = pending.pop()
        if i <= base_count:
            continue
        head, ops = chains[i]
        for j in [head, *(j for j, _ in ops)]:
            if j not in used:
                used.add(j)
                pending.append(j)
    return Resolution(positive, negative, chains, sorted(used), base_count, last)
