# The subgroups of prime index of `ℤ × ℤ`

Let `p` be a prime. The `p + 1` subgroups
`{(m, n) | p ∣ n}` and `{(m, n) | p ∣ m - k n}`, `0 ≤ k < p`, of `ℤ × ℤ`
(`AddSubgroup.primeIndexOfIntProd p`), that is, `ℤ(1, 0) + ℤ(0, p)` and `ℤ(p, 0) + ℤ(k, 1)`, are
exactly the subgroups of index `p`, each counted once: `i ↦ primeIndexOfIntProd p i` is a
bijection from `Option (Fin p)` onto the subgroups of index `p`.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 20, Lemma 20.2 and its proof, p. 2.
