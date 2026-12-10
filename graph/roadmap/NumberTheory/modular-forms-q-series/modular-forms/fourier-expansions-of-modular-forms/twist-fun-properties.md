# The twist of a cusp form by a primitive character

Let `f` be a cusp form of weight `k`
for an arithmetic subgroup `Γ` of `GL(2, ℝ)` with `1 ∈ Γ.strictPeriods`, with `q`-expansion
coefficients `a_n = (qExpansion 1 f).coeff n`, and let `χ` be a primitive Dirichlet character
modulo `D`. Put

$$f \otimes \chi = g(\bar\chi)^{-1} \sum_{u \bmod D} \bar\chi(u)\,
  f\big|_k \begin{pmatrix} 1 & u/D \\ 0 & 1 \end{pmatrix},$$

where `g(χ̄)` is the Gauss sum of `χ̄ = χ⁻¹` for the standard additive character
`u ↦ e^{2πiu/D}` (`twistFun k f χ`). Then `f ⊗ χ` is holomorphic, vanishes at every cusp of
`SL(2, ℤ)`, and `f ⊗ χ = ∑ χ(n) a_n q^n` with `q = e^{2πiz}`.

The cusp conditions hold because each translate of `f` is a cusp form for a conjugate of `Γ` by
an element of `GL(2, ℚ)`, again an arithmetic group. The coefficients follow from
`∑_u χ̄(u) e^{2πinu/D} = χ(n) g(χ̄)`, valid for every `n` as `χ` is primitive.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631 (1985), §2.2, p. 313, which states `a_n(f ⊗ χ) = a_n(f) χ(n)` for a newform `f` of weight `2` and level `N` on `Γ₀(N)` and a quadratic `χ` of conductor `d` with `gcd(N, d²)` squarefree. The twisting operator and this proof are worked out here.
