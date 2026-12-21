# Rankin's bound for the mean square of Hecke eigenvalues, from the Rankin–Selberg bound

Let `N : ℕ`, `k ≥ 1`, and let `c : ℕ → ℂ`, not identically zero on `n ≥ 1`, satisfy the recurrence
`c (p n) + b_p c (n / p) = a_p c n` of the Hecke operators `T_p` for every prime `p ∤ N` and every
`n`, with `c (n / p)` read as `0` when `p ∤ n`
(`IsHeckeRec a b N c`), with `|b_p| = p^{k-1}` (for an eigenform of type `(k, ε)`,
`b_p = ε(p) p^{k-1}`). Suppose that `∑_n |c_n|² n^{-σ}` converges for `σ > k` and is at most
`C/(σ - k)` for `k < σ ≤ k + 1`. Then `∑_{p ∤ N} |a_p|² p^{-σ}` converges for `σ > k`, and there
is `C'` with `∑_{p ∤ N} |a_p|² p^{-σ} ≤ -log (σ - k) + C'` for `k < σ ≤ k + 1`.

The proof is the argument of the remark on Deligne–Serre's Proposition 5.1 that does not pass
through primitive forms: `c (m n) = c m Λ(n)` with `Λ` multiplicative
(`HeckeMultiplicative.exists_mul_eq_mul_heckeMult`), the Euler product of `∑ |Λ(n)|² n^{-σ}`
(`RankinEulerProduct.sum_log_le`), and Rankin's local inequality at each `p ∤ N`
(`RankinLocalFactor.le_log_tsum`).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Proposition 5.1 and (5.1.1), p. 518, and Démonstration 5.2, pp. 518–519.
