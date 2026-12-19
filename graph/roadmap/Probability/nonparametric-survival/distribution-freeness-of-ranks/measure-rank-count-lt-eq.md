# Uniform strict rank count of an i.i.d. continuous sample

Let `X 0, …, X (n - 1)` be
independent real random variables under a measure `μ`, each with law `ν`, where `ν` has no atoms
(`ν {x} = 0` for every `x`). Then for every coordinate `i`
and every natural number `k ≤ n`, the strict rank count `rankCount (X · ω) i`, the number of
coordinates `j` with `X j ω < X i ω`, is less than `k` with probability `k / n`. So the strict
rank count is uniform on `{0, …, n - 1}`.

Independence makes `μ` a probability measure, and then the law of each variable makes `ν` one; the
source assumes both, and this is derived here.

## Sources

- B. Phipson and G. K. Smyth, *Permutation p-values should never be zero: calculating exact p-values when permutations are randomly drawn*, Stat. Appl. Genet. Mol. Biol. 9 (2010), Article 39; arXiv:1603.05766, Section 2 (for a continuous statistic, the number of `m` null statistics at least the observed one is uniform on `{0, …, m}`) and Section 4.
