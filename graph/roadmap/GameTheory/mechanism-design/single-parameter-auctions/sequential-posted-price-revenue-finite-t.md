# Revenue of posting the tops in any order

For independent buyers with
`IsFiniteTriangularLawWith (ν i) (v i) (q i)` (a triangular law `triLaw θ` or a point mass at
`v i ≥ 0`, with top value `v i` and top mass `q i`) and any order `σ`, posting `v` in the order `σ`
earns `∑ k, v (σ k) * q (σ k) * ∏_{j < k} (1 - q (σ j))`. No descending hypothesis is needed: the
`k`-th buyer is reached when all earlier buyers refuse, with probability `∏_{j < k} (1 - q (σ j))`,
and accepts with probability `q (σ k)`.

Jin, Lu, Tang and Xiao compute this sum for independent triangular buyers with positive finite
tops in descending order and top masses `0 < qᵢ ≤ 1`. The formula here also applies to unsorted
orders and to a point mass at zero.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”, arXiv:1804.00480v2 (2020), §2.2, the proof of Lemma 1 in Appendix B; *SIAM J. Comput.* 49(5) (2020).
