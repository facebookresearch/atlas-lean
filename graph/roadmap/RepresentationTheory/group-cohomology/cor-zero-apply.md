# Corestriction in degree zero is the norm

Let `k` be a commutative ring, `G` a group,
`H ≤ G` a subgroup of finite index and `A` a `k`-linear `G`-representation. Under the
identifications `groupCohomology.H0Iso` of `H⁰(H, Res_H A)` with the `H`-invariants `A^H` and of
`H⁰(G, A)` with the `G`-invariants `A^G`, the corestriction `groupCohomology.cor H A 0` is the norm
`N_{G/H} : A^H → A^G`, `a ↦ ∑_{σ ∈ G/H} σ a`, where `σ` runs over a system of representatives
(`Quotient.out`) of the left cosets `σ H`.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Example 1.29, p. 70, where `Nm_{G/H} m = ∑_{s ∈ S} s m` for a set `S` of left coset representatives is extended to `Cor` through Shapiro's lemma and the map `φ ↦ ∑_{s ∈ S} s φ(s⁻¹)`.
