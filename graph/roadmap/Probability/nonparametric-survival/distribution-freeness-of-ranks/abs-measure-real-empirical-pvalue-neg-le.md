# Lower-tail empirical p-value with one dependent null score

Under the hypotheses of
`abs_measureReal_empiricalPValue_le_sub_le`: `T` and `D 0, …, D (n - 1)` are real random
variables, `g` is an index, the family `Function.update D g T` is independent under a
measure `μ`, each member with law `ν`, where `ν` has no atoms, and no assumption is made on
`D g`. Then for every `u ∈ [0, 1]` the lower-tail p-value
`empiricalPValue (-T) (-D) = (1 + #{h | D h ≤ T}) / (n + 1)` satisfies `|μ(p ≤ u) - u| ≤ 2 / n`.

Independence makes `μ` a probability measure, and then the law of each member makes `ν` one; the
source assumes both, and this is derived here.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1, whose p-value is `[1 + ∑_h I{z_g^(T) ≥ z_h^(D)}] / (q + 1)`, and its proof in Section S8.1 of the Supplement.
