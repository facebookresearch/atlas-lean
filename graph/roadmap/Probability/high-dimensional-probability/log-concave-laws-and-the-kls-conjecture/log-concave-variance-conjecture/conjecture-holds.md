# Log Concave Variance Conjecture (claim)

The statement that there is a real `C` such that for every `n` and every log-concave density `f` on
`ℝⁿ` (measurable, nonnegative, with `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for
`0 < t < 1`) that is integrable with `∫ f = 1` and `∫ xᵢ f = 0` for every `i`,
`∫ ‖x‖⁴ f - (∫ ‖x‖² f)² ≤ C * λ_f * ∫ ‖x‖² f`, where `λ_f = ⨆ θ, ∫ ⟨x, θ⟩² f`, the supremum over
unit vectors `θ`.

Alonso-Gutiérrez and Bastero (2018) state it as their Conjecture 1.3, the "general variance
conjecture" for centred log-concave random vectors, write that "it is not clear whether these
conjectures are equivalent since the general case is not deduced from the isotropic case", and write
that "Not many examples are known to verify these conjectures".

They obtain it from the Kannan–Lovász–Simonovits spectral gap conjecture (their Conjecture 1.2) as
"the particular case in which g(X) = |X|² but X is not necessarily isotropic".

Three unrefereed preprints claim proofs of the KLS conjecture: Z. Song and X. Zhang, An O(1) Bound
for the KLS Constant, arXiv:2610.01447v2 (4 October 2026); P. Bizeul, B. Klartag and J. Lehec,
Presenting a proof of the Kannan-Lovasz-Simonovits conjecture, arXiv:2610.05474 (4 October 2026); K.
Balasubramanian and S. Kasiviswanathan, A Dimension-Free Bound on the Poincaré Constant of Isotropic
Log-Concave Measures, arXiv:2610.07728 (v1 6 October 2026).

## Sources

- Convex Geometry and its Applications, Oberwolfach Rep. 9 (2012), no. 4, 3473–3548, doi:10.4171/owr/2012/59; D. Alonso-Gutiérrez and J. Bastero, The variance conjecture on hyperplane projections of the ℓ_p^n balls, Rev. Mat. Iberoam. 34 (2018), no. 2, 879–904, doi:10.4171/rmi/1007, §1.
