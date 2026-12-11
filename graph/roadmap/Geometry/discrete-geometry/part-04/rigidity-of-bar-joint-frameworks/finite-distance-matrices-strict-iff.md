# Strict inequalities do not restore rigidity

Let `V` be finite, `d : ℕ`, `G` a graph
on `V`, `ρ : V → ℝ^d` a generic configuration, and `a b : V → V → EReal` bounds with
`a i j < dist (ρ i) (ρ j) < b i j` for all vertices `i j`. Then the realizations
`q : V → ℝ^d` equivalent to `ρ` with `a i j < dist (q i) (q j) < b i j` for all `i j` have
finitely many distance matrices `fun i j ↦ dist (q i) (q j)` exactly when the realizations
equivalent to `ρ` have finitely many distance matrices.

## Sources

- S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024), Proposition 4.2.
