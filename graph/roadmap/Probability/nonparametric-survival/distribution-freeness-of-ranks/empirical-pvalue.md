# Empirical p-value against null scores

For an observed score `t` and null scores
`d : ι → ℝ` indexed by a finite type `ι`,
`empiricalPValue t d = (1 + #{h | t ≤ d h}) / (|ι| + 1)`: one plus the number of null scores at
least `t`, divided by one plus the number of null scores. The Monte Carlo permutation p-value
is the case `d b = T (g b • ω)` (`monteCarloPermutationPValue_eq_empiricalPValue`).

## Sources

- B. Phipson and G. K. Smyth, *Permutation p-values should never be zero: calculating exact p-values when permutations are randomly drawn*, Stat. Appl. Genet. Mol. Biol. 9 (2010), Article 39; arXiv:1603.05766, Section 4, the exact Monte Carlo p-value `(b + 1) / (m + 1)`, where `b` is the number of the `m` simulated statistics greater than or equal to the observed one (Section 2).
