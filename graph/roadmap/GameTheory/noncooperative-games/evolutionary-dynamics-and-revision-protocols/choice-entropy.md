# The logit rule

For `μ > 0` and every payoff vector `p`, the perturbed best response of
the entropy perturbation `Q(z) = μ ∑ i, zᵢ log zᵢ` is the softmax of `p / μ`:
`choice Q p i = exp (p i / μ) / ∑ j, exp (p j / μ)`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B, the logit learning rule (5) and the perturbation `Q(x) = μ ∑ᵢ xᵢ ln xᵢ` after (7).
