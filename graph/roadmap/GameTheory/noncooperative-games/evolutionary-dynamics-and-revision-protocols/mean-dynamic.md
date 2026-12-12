# Mean dynamic of a revision protocol

For a revision protocol
`T : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → Fin n → ℝ`, where `T x p i j` is the rate at which agents
playing `i` switch to `j` at the population state `x` and payoff vector `p`, the mean dynamic has
coordinates `V i = ∑_{j ≠ i} x j * T x p j i - x i * ∑_{j ≠ i} T x p i j`: the inflow into strategy
`i` minus the outflow from it.

## Sources

- N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1, equation (EDMb); W. H. Sandholm, *Population Games and Evolutionary Dynamics* (2010), Section 4.1.2.
