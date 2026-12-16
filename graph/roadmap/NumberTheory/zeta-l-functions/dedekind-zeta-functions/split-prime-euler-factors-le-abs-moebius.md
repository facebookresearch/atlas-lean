# Domination of the Euler factors at split primes by `|μ| ⋆ χ_D`

Let `D` be a
fundamental discriminant, let `χ_D(n) = (D/n)` be the Kronecker symbol, let `ν_D = |μ| ⋆ χ_D` be
the Dirichlet convolution of the absolute value of the Möbius function with `χ_D`, and let `S` be a
finite set of primes `p` with `χ_D(p) = 1`.
Write `g_S(n)` for the coefficients of

$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} = \sum_{n \ge 1} g_S(n)\, n^{-s}
  \qquad (\operatorname{Re} s > 1),$$

namely `g_S(n) = 2^{ω(n)}` when all prime factors of `n ≥ 1` lie in `S` and `g_S(n) = 0`
otherwise. Then `|g_S(n)| ≤ ν_D(n)` for every `n ≥ 1`: in the notation `A ≪ B` for `|a_n| ≤ b_n`,

$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} \ll \sum_{n \ge 1} \nu_D(n)\, n^{-s}.$$

Here `ν_D` is `MetaMathlibExt.AbsMoebiusKronecker.nu D`, whose L-series is the Euler product
`∏_p (1 + p^{-s})/(1 - χ_D(p) p^{-s})` by
`MetaMathlibExt.absMoebius_mul_kroneckerSym_values_hasProd`;
`g_S` is `MetaMathlibExt.SplitPrimeEulerFactors.splitCoeff S`, and `χ_D` is the Kronecker symbol
`MetaMathlibExt.kroneckerSym D`. For `D ≠ 1` and `K = ℚ(√D)`, the factorization
`ζ_K = ζ · L(s, χ_D)` makes the right side `ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2), stated there for
imaginary `K`); that identification is not part of this statement.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, the notation `A ≪ B` (§3, p. 314) and, for two split primes, the proof of Lemme 1 of §3.5 (p. 318), "(cf. 1.4)".
