# Structure of the quotients of the ramification filtration

**Structure of the quotients of the ramification filtration** (Fontaine–Ouyang, §1.3.1,
p. 23, Proposition 1.64 (1) and (2)). In the setting of
`Ideal.mem_ramificationGroup_iff_uniformizerRatio_mem_principalUnits_of_isAdicComplete`, let the
residue field `k_L` of `B` have prime characteristic `p` and let `ϖ` be a uniformizer. Then:

1. `G_0 / G_1` is cyclic of order prime to `p`, and the embedding
   `θ_0 : G_0 / G_1 ↪ k_L^×`, `σ ↦ σ(ϖ)/ϖ mod 𝔪_B` (`Ideal.ramificationQuotientZeroHom`, which is
   `θ_0 : G_0 / G_1 → U_L^0 / U_L^1` followed by `U_L^0 / U_L^1 ≅ k_L^×`) maps it isomorphically
   onto the group `μ_N(k_L)` of `N`-th roots of unity, `N` the order of `G_0 / G_1`, a subgroup of
   the roots of unity of `k_L`;
2. for `i ≥ 1`, `G_i / G_{i+1}` is an abelian group of `p`-power order, isomorphic to a direct
   product of cyclic groups of order `p`.
