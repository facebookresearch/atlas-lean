# Halfspace Conjecture holds

The statement that there is a real `C > 0` such that for every `n > 0` and every isotropic
log-concave measure `μ` on `ℝⁿ`, `h(μ)⁻¹ ≤ C * h_H(μ)⁻¹` in `[0, ∞]` (with `0⁻¹ = ∞` and `∞⁻¹ = 0`).
Here the Cheeger coefficient `h(μ)` is the infimum of `μ⁺(A) / min(μ(A), 1 - μ(A))` over measurable
`A` with `0 < μ(A) < 1`, where `μ⁺(A) = liminf_{ε → 0⁺} (μ(A_ε) - μ(A)) / ε` and `A_ε` is the closed
`ε`-neighbourhood of `A`; `h_H(μ)` is the same infimum over the closed half-spaces
`A = {x | ⟪v, x⟫ ≤ a}` with `v ≠ 0`. A measure is isotropic log-concave when it is a probability
measure with a log-concave Lebesgue density, mean `0` and identity covariance.

The Optimization Problems catalogue (teorth/optimizationproblems), `constants/20c.md` at commit
`5ace50051c153e15ecdf7d9f588240bdd440a10b`, describes this as the KLS conjecture "in a stronger
form, that the infimum defining h_μ is attained up to constants by half-spaces".

Klartag and Lehec (2025; arXiv:2406.01324v2, §1) state the KLS conjecture, in its Poincaré form, as
their Conjecture 2, write that "Originally the conjecture by Kannan, Lovász and Simonovits [45] was
formulated in terms of a Cheeger inequality rather than a Poincaré inequality, but the two
formulations turn out to be equivalent", [45] being Kannan, Lovász and Simonovits (1995), and write
that "It is currently known that C_P(X) ≤ C · log n for an isotropic, log-concave random vector X in
ℝⁿ, see [54]", [54] being Klartag (2023).

Three unrefereed preprints claim proofs of the KLS conjecture: Z. Song and X. Zhang, An O(1) Bound
for the KLS Constant, arXiv:2610.01447 (v1 1 October 2026); P. Bizeul, B. Klartag and J. Lehec,
Presenting a proof of the Kannan-Lovasz-Simonovits conjecture, arXiv:2610.05474 (4 October 2026); K.
Balasubramanian and S. Kasiviswanathan, A Dimension-Free Bound on the Poincaré Constant of Isotropic
Log-Concave Measures, arXiv:2610.07728 (v1 6 October 2026).

## Sources

- R. Kannan, L. Lovász and M. Simonovits, Isoperimetric problems for convex bodies and a localization lemma, Discrete Comput. Geom. 13 (1995), no. 3–4, 541–559, doi:10.1007/BF02574061; B. Klartag and J. Lehec, Isoperimetric inequalities in high-dimensional convex sets, Bull. Amer. Math. Soc. 62 (2025), no. 4, 575–642, doi:10.1090/bull/1869 (quoted from arXiv:2406.01324v2, §1); B. Klartag, Logarithmic bounds for isoperimetry and slices of convex sets, Ars Inveniendi Analytica (2023), Paper No. 4, 17 pp., doi:10.15781/jsjy-0b06 (arXiv:2303.14938).
