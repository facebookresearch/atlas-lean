# Iterated differences of the pencil coefficients

For square matrices `P`, `Q` over a
commutative ring, a vector `v` and `k, j : ℕ`, `pencilDiff P Q v k j` is the sequence
`D^j_k = backDiffʲ F_k`, where `F_k(i) = [yᵏ] (P + y Q)ⁱ v`: `D^0_k = F_k` and
`D^{j+1}_k(i) = D^j_k(i) - D^j_k(i - 1)`, with `D^j_k(-1) = 0`.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3 (the vectors `D^j_k(i)`).
