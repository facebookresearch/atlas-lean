# The decomposition of the forms of type `(k, ε)` into cusp forms and coefficient sequences of Eisenstein type

**The decomposition of the forms of type `(k, ε)` into cusp forms and coefficient sequences of
Eisenstein type**, as an explicit hypothesis, stated on `q`-coefficients. For `N ≥ 1`, a weight
`k : ℕ` and a Dirichlet character `ε` mod `N`:

1. every form `f` of type `(k, ε)` on `Γ₀(N)` is a cusp form `g` of type `(k, ε)` plus a finite
   combination of the sequences `EisData.coeff` on the positive coefficients: for `n ≥ 1`,
   `a_n(f) = a_n(g) + ∑_i y_i c_i(n)`, where each `c_i` is `n ↦ σ^{ψ,φ}_{k-1}(n/t)` (zero unless
   `t ∣ n`) or `n ↦ σ^{ψ,φ}_{k-1}(n) - t σ^{ψ,φ}_{k-1}(n/t)`, with
   `σ^{ψ,φ}_{k-1}(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d^{max(k-1, 0)}`, for Dirichlet characters `ψ` mod `u`
   and `φ` mod `v` with `u ∣ N` and `v ∣ N`, not necessarily primitive, such that `ψ φ = ε` mod
   `N`, a factor `t ∣ N`, and either of the two sequences, freely chosen (`EisData`); the product
   `u v t` need not divide `N`;
2. the sum is direct: a cusp form of type `(k, ε)` whose positive coefficients are such a
   combination is `0`.

The proposition is stated for every `k : ℕ`. It asks for spanning by this family on the positive
coefficients and for a trivial intersection with the cusp forms; it does not ask that the sequences
be coefficients of modular forms, nor that they form a basis. As background: for `k ≥ 2`, Stein's
Theorems 5.8 and 5.9 (§5.3, p. 88) give a basis of `E_k(N, ε)` by the series `E_{k,ψ,φ}(q^t)` with
`ψ` and `φ` primitive of conductors `u` and `v`, `ψ φ = ε`, `ψ(-1) φ(-1) = (-1)^k`, `t ≥ 1` and
`u v t ∣ N`, except that in weight `2` with `ψ = φ = 1` the series are `E_2(q) - t E_2(q^t)` with
`t > 1` and `t ∣ N`. Their positive coefficients are the sequences above with `e2 = false`, and, in
that one case, with `e2 = true`. That the cusp forms of type `(k, ε)` are stable under the `T_p`,
`p ∤ N`, is not part of the hypothesis: it is `CuspForm.hasNebentypus_heckeT_and_qCoeff`.

## Sources

- W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics 79, AMS (2007), author's copy <https://wstein.org/books/modform/stein-modform.pdf>: §5.1, p. 83, for the decomposition as modules over the Hecke algebra, and §5.3, Theorems 5.8 and 5.9, p. 88, for the basis; P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.9, p. 510.
