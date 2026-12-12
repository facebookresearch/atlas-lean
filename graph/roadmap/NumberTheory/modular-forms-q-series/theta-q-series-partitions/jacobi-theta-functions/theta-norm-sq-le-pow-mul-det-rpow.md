# David's upper bound for the theta function on Siegel's fundamental domain

For every
`τ ∈ 𝔉_g`, with `Y = Im τ`, and every `z ∈ ℂ^g`,
`‖θ‖²(τ, z) ≤ c_D(g) (det Y)^{1/2}`, with `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}`
(`Siegel.davidThetaConst`) and `c₀ = (g μ_g)⁻¹` (`Siegel.davidC₀`). This is
`Siegel.thetaNorm_sq_le_of_diag` with `c = c₀`, admissible by David's Lemma 6.1
(`Siegel.inv_mul_sum_le_of_mem_fundamentalDomain`), and `κ = √3/2`
(`Siegel.sqrt_three_div_two_le_im_of_mem_fundamentalDomain`). For `g = 0` the constant is `1`.

Pazuki states this bound with the constant `c(g) = (2 + (2/3^{1/4}) 2^{g³/4})^g`, citing
Graftieaux; the constant here is the constant of this proof (David's argument with
`c₀ = (g μ_g)⁻¹` and the bound `2/(1 - e^{-πcκ})` for each Gaussian sum), not Pazuki's.

## Sources

- S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160, Lemma 3.4 and its proof, p. 128, and §6, Lemme 6.1, p. 157; F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, Proposition 5.5 (ii), p. 19.
