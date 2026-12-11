# Exact certificates for the rank-100 extension

This optional extension was set aside on 12 December 2026. The main release proves the complete $k\ge1000$ theorem independently of these tables. The target of the extension is the maximum and its unique isomorphism class for every integer pair with $k\ge100$ and $n\ge3k-2$. The commands below expose each level of verification.

| Check | What it establishes |
| --- | --- |
| `lake build` | Lean proves extremality for all $k\ge1000$ in the full range. For every $k\ge100$ it also proves the full conclusion on $10n\le47k$ and on $n\ge1000k^2$, subject to $n\ge3k-2$. |
| `lake env lean --run scripts/replay-window.lean 100 999` | Evaluates every certificate with exact Lean integers. The recorded execution accepted all 900 ranks and all 4,269 intervals. |
| `python3 scripts/check-window.py` | Re-evaluates the 36 polynomial inequalities in every supplied cell using a separate implementation in Python and arbitrary-precision integers. |
| `python3 scripts/certify-window.py --first 100 --last 100` | Builds a proof for one complete rank by reduction inside the Lean kernel. The output module `Range100_100` contains `extremal_rank_100` for all admissible grounds. Any single rank through 999 can be substituted in both arguments. |
| `python3 scripts/certify-window.py --jobs 1` | Generates and checks all rank proofs, then links them into the single unconditional declaration `extremal_from_100 : Tau4Covering.ExtremalFrom 100`. The [control log](../verification/kernel-controls.txt) records earlier runs at the two endpoints. The full kernel sweep was not part of v1.1.0. |

Use the pinned toolchain and run `lake exe cache get` once. The last two commands require Linux or another POSIX platform with file locking. With `--emit-only` they write inspectable Lean source without starting the arithmetic. Each worker uses one Lean thread. Set `--jobs` to an appropriate local CPU and memory budget. Successful modules survive interruptions in `.lake/window-kernel/`. The directory name fingerprints the sources, table, build configuration and pinned dependencies. Changing a proof input selects a fresh directory. [Kernel workflow](../scripts/certify-window.py) · [Execution log by rank](../verification/window-exact.txt).

## Why finitely many checks cover infinitely many ground sizes

Each cell specifies a left endpoint in $v=n-1-k$, a finite width or an infinite tail, a diversity parameter and a choice between valid bounds on the petal losses. Consecutive cells abut. The first starts at $v=\lfloor47k/10\rfloor-k$, exactly the first integer ground above the separate linear proof. The final cell has infinite width. Lean checks the endpoints, the admissibility of the diversity parameter, and all 36 inequalities before it applies the extremal theorem. [Cell definition and soundness](../Tau4Covering/WindowReplay.lean) · [Translation from counting to integer inequalities](../Tau4Covering/WindowPolynomials.lean).

After setting $x=n-1-4k$, each inequality has the form $P(x)\ge0$, with $P$ a signed integer linear combination of binomial coefficients $\binom{x+d}{r}$, of degree at most $k-1$. At an endpoint $a$, taking $i$ forward differences gives $\binom{a+d}{r-i}$ for $i\le r$, and zero beyond that. On a finite cell of width $h$, Lean proves that nonnegativity of every partial sum of $\sum_i\binom{h}{i}\Delta^iP(a)$ implies $P(a+s)\ge0$ for every integer $0\le s\le h$. On an infinite cell it checks that each difference is nonnegative. Both soundness proofs include the endpoints. [Newton expansion and interval proof](../Tau4Covering/NewtonCertificate.lean) · [Verified streaming arithmetic](../Tau4Covering/NewtonStream.lean).

The input table can be read as JSON Lines or as a typed Lean definition. Generated proof files state the cells literally and use definitional equality to match them against the Lean table. An edited JSON witness can only produce a proof if that conversion and every check succeed. [JSON Lines](../verification/window-cells.jsonl) · [Lean data](../Tau4Covering/WindowData.lean) · [Final implication](../Tau4Covering/RankConclusion.lean).
