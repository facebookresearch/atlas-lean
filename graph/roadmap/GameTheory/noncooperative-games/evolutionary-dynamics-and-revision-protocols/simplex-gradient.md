# Gradient of a payoff perturbation along the probability simplex

For
`Q : (ι → ℝ) → ℝ` and a point `z`, the vector of partial derivatives
`∂Q/∂zᵢ (z) = fderiv ℝ Q z (Pi.single i 1)` minus the mean of its entries. Where `Q` is not
differentiable, Lean's `fderiv` is `0`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B, condition (7b), which uses the gradient `∇Q` of the perturbation `Q : int(𝕏) → ℝ`; reading it as the gradient along the simplex is not stated in the cited source.
