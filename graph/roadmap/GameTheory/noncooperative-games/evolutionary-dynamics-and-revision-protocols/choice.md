# Perturbed best response choice function

For a perturbation `Q` and a payoff vector `p`,
`choice Q p` is a point `y` of the relative interior `int 𝕏` of the simplex maximizing the
perturbed payoff `z ↦ z ⬝ᵥ p - Q z` over `int 𝕏`, chosen with `Classical.choose`, when such a
point exists, and `0` otherwise.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B, equation (6). The value `0` when no maximizer exists is a convention not stated in the cited source.
