# Coind Iso hom eq

Shapiro's isomorphism `Hⁿ(G, Coind_H^G B) ≅ Hⁿ(H, B)` of Mathlib is the map
`groupCohomology.map H.subtype ε n` induced by the inclusion `H → G` and the counit
`ε : Res_H(Coind_H^G B) ⟶ B`, `x ↦ x(1)`, of the adjunction `Res_H ⊣ Coind_H^G`; on cochains it
sends `x` to `(h₁, ..., hₙ) ↦ x(h₁, ..., hₙ)(1)`.
