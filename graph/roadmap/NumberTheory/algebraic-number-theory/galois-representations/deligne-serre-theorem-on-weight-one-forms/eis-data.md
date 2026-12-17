# Index data of a coefficient sequence of Eisenstein type

**Index data of a coefficient sequence of Eisenstein type** for a Dirichlet character `ε` mod
`N`: Dirichlet characters `ψ` mod `u` and `φ` mod `v` with `u ∣ N` and `v ∣ N`, not necessarily
primitive, such that `ψ φ = ε` as characters mod `N`; a factor `t ∣ N`; and a flag `e2` choosing the
second of the two sequences of `EisData.coeff`. The flag is chosen freely, the product `u v t`
need not divide `N`, and the weight is not part of the data.

These data are wider than the indices of Stein's basis (§5.3, Theorems 5.8 and 5.9, p. 88), which
are described here in weight `k ≥ 2` only (in weight `1`, the pairs `(ψ, φ)` and `(φ, ψ)` give the
same positive coefficients). There `t` is a positive integer, `ψ` and `φ` are primitive of
conductors `u` and `v`, `ψ φ = ε`, `ψ(-1) φ(-1) = (-1)^k`, and `u v t ∣ N`; the basis vector is the
dilation `E_{k,ψ,φ}(q^t)` (the sequence with `e2 = false`), except in weight `2` with `ψ = φ = 1`,
where it is `E_2(q) - t E_2(q^t)` with `t > 1` (the sequence with `e2 = true`). Here the data need
not come from a modular form of level `N`: at level `5`, weight `3` and trivial characters, `t = 1`
and `e2 = false` give a sequence with first coefficient `1`, although a form of odd weight and
trivial character on `Γ₀(5)` vanishes; and `e2 = true` with `t = 1` gives the zero sequence, which
is not a basis vector.
