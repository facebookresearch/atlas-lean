# Death Kernel const

For constant mortality `d`, `deathKernel (fun _ _ => d) b v = d · exp(−(v−b)d)`.
The identity holds for real `d,b,v`; it gives the death-time density at `v ≥ b` for a
branch born at `b` when `d ≥ 0`.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, p. 5, equation (2) (cohort death-time density).
