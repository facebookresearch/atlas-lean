# Point masses of the zero-truncated Poisson law

If `N` is Poisson with mean `r > 0`, then
`Pr(N = n | N ≥ 1) = r ^ n / (n! (e^r - 1))` for every `n ≥ 1`, and `Pr(N = 0 | N ≥ 1) = 0`. Here
`r` is a nonnegative real, and `Po(r)[|Ici 1]` is the Poisson law conditioned on `N ≥ 1`.

## Sources

- derived here, from Mathlib's `Po(r)`; N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Appendix C, Eq. (C5), write the zero-truncated Poisson law in this form.
