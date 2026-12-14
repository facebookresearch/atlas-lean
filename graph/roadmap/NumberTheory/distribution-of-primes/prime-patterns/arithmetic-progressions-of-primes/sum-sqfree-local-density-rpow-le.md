# Real tail bound

**Real tail bound** (Conlon–Fox–Zhao, pp. 22–23, Estimate (32)). For a system `L` with
`NoProportionalForms L` (every row nonzero, `∀ j, ∃ r, L j r ≠ 0`, and no two rows proportional),
the squarefree Dirichlet series `∑_d ρ(d) ∏_k d_k ^ (-1 / log R)` converges and is
`O((log R) ^ K)` for every `R ≥ exp 1`, uniformly in `w` and in shifts `b j` with
`Nat.Coprime (b j).natAbs (primorial w)` for every `j`.
The proof factors the series into local factors by the Chinese remainder theorem and compares
their product with `ζ(1 + 1 / log R) ^ K ≤ (1 + log R) ^ K`.
