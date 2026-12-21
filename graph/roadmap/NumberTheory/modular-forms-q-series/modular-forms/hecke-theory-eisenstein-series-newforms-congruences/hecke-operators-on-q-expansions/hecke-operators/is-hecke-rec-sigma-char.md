# Twisted divisor sums satisfy the Hecke recurrence

For Dirichlet
characters `ψ` mod `u` and `φ` mod `v`, every `N` and every prime `p` (the hypothesis `p ∤ N` of
`IsHeckeRec` is not used), the twisted divisor sums
`σ(n) = EisensteinSeries.sigmaChar (k - 1) ψ φ n = ∑_{d ∣ n} ψ(n/d) φ(d) d^{k-1}` satisfy

$$\sigma(pn) + \psi(p)\varphi(p)p^{k-1}\,\sigma(n/p)
  = \bigl(\psi(p) + \varphi(p)p^{k-1}\bigr)\,\sigma(n),$$

with `σ(n/p) = 0` when `p ∤ n`. Here `k - 1` is the truncated subtraction of natural numbers and
`σ(0) = 0`. This is the form `IsHeckeRec` of `EisensteinSeries.isEigensystem_sigmaChar`, with
`σ(p) = ψ(p) + φ(p) p^{k-1}` (`EisensteinSeries.sigmaChar_prime`).

For primitive characters `ψ`, `φ` and positive weight `k`, `σ(n)`, `n ≥ 1`, is the coefficient of
`q^n` in the Eisenstein series `E_k^{ψ,φ}` of Stein, §5.3; for arbitrary data `σ` is used as an
arithmetic function. The recurrence is the one satisfied by the coefficients of a `T_p`-eigenform
with eigenvalue `ψ(p) + φ(p) p^{k-1}`. That `E_k^{ψ,φ}` is a modular form and such an eigenform is
Stein's separate result (Theorem 5.10, under its hypotheses on `ψ`, `φ` and `k`), not proved here.

## Sources

- W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics 79, AMS (2007), §5.3, Theorem 5.10 and the remark after it, p. 88 (the eigenvalue of `T_m` is the coefficient of `q^m`).
