# Whitened recovery of the components

Let `Θ` be a square matrix with columns `θᵢ`, let
`πᵢ > 0` be weights, put `M₂ = Θ diag(π) Θᵀ` and `M₃ = ∑ᵢ πᵢ θᵢ ⊗ θᵢ ⊗ θᵢ`, and let `W` be a
square matrix with `Wᵀ M₂ W = 1`. Put `vᵢ = √πᵢ Wᵀ θᵢ` (the columns of `Wᵀ Θ diag(√π)`) and
`G = M₃(W, W, W)`. Then the `vᵢ` are orthonormal, `G(vᵢ, vᵢ, vᵢ) = 1 / √πᵢ`, and
`θᵢ = G(vᵢ, vᵢ, vᵢ) (Wᵀ)⁻¹ vᵢ`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4, Algorithm 3 and the proof of Lemma 11, steps 1 and 5.
