# Empirical p-value with one dependent null score

Let `T` be a real random variable,
`D 0, …, D (n - 1)` real random variables and `g` an index, so `n ≥ 1`. Suppose that the family
`Function.update D g T`, obtained from `D` by replacing `D g` with `T`, is independent under a
measure `μ`, each member with law `ν`, where `ν` has no atoms (`ν {x} = 0` for every `x`). No
assumption is made on `D g`. Then for every `u ∈ [0, 1]`
the empirical p-value `p = empiricalPValue T D = (1 + #{h | T ≤ D h}) / (n + 1)` satisfies
`|μ(p ≤ u) - u| ≤ 2 / n`.

Independence makes `μ` a probability measure, and then the law of each member makes `ν` one; the
source assumes both, and this is derived here.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: the proof of Proposition 3.1 in Section S8.1 of the Supplement, which splits off the term of the null score from the same spectrum and uses that the remaining scores are i.i.d. with a continuous distribution function.
