# Extrapolation of the pencil differences

Let `P`, `Q` and `Π` (the argument `Pl`) be real
square matrices indexed by a finite type and `v` a real vector, with `‖Pⁿ w - Π w‖ ≤ K νⁿ ‖w‖` for
every `n : ℕ` and every vector `w`, where `0 ≤ ν < 1`. Then for every `k : ℕ` there are `c ≥ 0` and
`α₀` such that, for all `α ≥ α₀`, `j ≤ k` and `n : ℕ`,
`‖D^j_k(α + j + n) - ∑_{r=0}^{k-j} C(n, r) D^{j+r}_k(α + j + r)‖ ≤ C(n, k - j) c ν^{α/(k+1)}`, where
`D^j_k` are the iterated backward differences of `F_k(i) = [yᵏ] (P + y Q)ⁱ v`.

This is Proposition 10 at `i = α + j + n`, corrected from the source's printed coefficients: the
weight of `D^{j'}_k(α + j')` is the derived Newton coefficient `C(i - α - j, j' - j) = C(n, r)` for
`j' = j + r`, correcting the misprinted `C(i - α - k + j' - j, k - j)` of the source.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, Proposition 10.
