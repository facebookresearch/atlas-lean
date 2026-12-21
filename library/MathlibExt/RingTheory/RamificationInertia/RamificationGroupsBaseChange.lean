/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.HerbrandFunction

/-!
# Ramification groups through a common generator

Let `B → B'` be a map of discrete valuation rings whose valuations agree on `B`,
`v_{B'}(b) = v_B(b)`, let groups `G` and `G'` act on `B` and `B'` by ring automorphisms, and let
`ρ : G' →* G` be compatible with the map, `σ • b = ρ σ • b` for `b : B`. If `x : B` generates `B`
over a ring `A` that `G` fixes and its image generates `B'` over a ring `A'` that `G'` fixes, then
`i_{G'}(σ) = i_G(ρ σ)` for `σ : G'`, and the ramification groups of `B'` at its maximal ideal are
the preimages of those of `B` under `ρ` (their images, if `ρ` is surjective).

This is the step of Fontaine–Ouyang's proof of Lemma 1.84 that a common generator identifies the
ramification groups of `L / K` and of `L' / K'`, `K'` the completion of the maximal unramified
extension of `K` and `L' = L K'`. There the valuations agree because `e(L' / L) = 1`: for an
extension of discrete valuation rings with ramification index `1`, the hypothesis is the case
`e = 1` of `IsDiscreteValuationRing.addVal_algebraMap_eq_ramificationIdx_mul`.

## Main results

* `IsDiscreteValuationRing.iG_algebraMap`: `i_{G'}(σ) = i_G(ρ σ)` for the image of `x`.
* `IsDiscreteValuationRing.ramificationGroup_eq_comap_of_algebraMap`: `G'_i = ρ⁻¹(G_i)`.
* `IsDiscreteValuationRing.map_ramificationGroup_eq_of_algebraMap`: `ρ(G'_i) = G_i` for surjective
  `ρ`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33; §1.3.1, the groups `G_i` through a generator.
-/

@[expose] public section

open IsLocalRing

namespace IsDiscreteValuationRing

variable {B B' : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing B']
  [IsDomain B'] [IsDiscreteValuationRing B'] [Algebra B B'] {G G' : Type*} [Group G] [Group G']
  [MulSemiringAction G B] [MulSemiringAction G' B']

/-- **`i_G` through a common generator.** Let `B → B'` be a map of discrete valuation rings with
`v_{B'}(b) = v_B(b)` for `b : B`, let groups `G` and `G'` act on `B` and `B'` by ring
automorphisms, and let `ρ : G' →* G` satisfy `σ • b = ρ σ • b` for `σ : G'` and `b : B`. Then for
`x : B` and `σ : G'`, `i_{G'}(σ) = i_G(ρ σ)` computed with `x` and its image:
`v_{B'}(σ • x - x) = v_B(ρ σ • x - x)`. -/
theorem iG_algebraMap (ρ : G' →* G)
    (hρ : ∀ (σ : G') (b : B), σ • algebraMap B B' b = algebraMap B B' (ρ σ • b))
    (hv : ∀ b : B, addVal B' (algebraMap B B' b) = addVal B b) (x : B) (σ : G') :
    iG (algebraMap B B' x) σ = iG x (ρ σ) := by
  rw [iG_def, iG_def, hρ, ← map_sub, hv]

/-- **Ramification groups through a common generator** (Fontaine–Ouyang, proof of Lemma 1.84).
Let `B → B'` be a map of discrete valuation rings with `v_{B'}(b) = v_B(b)` for `b : B`, let groups
`G` and `G'` act on `B` and `B'` by ring automorphisms, and let `ρ : G' →* G` satisfy
`σ • b = ρ σ • b` for `σ : G'` and `b : B`. Let `x : B` generate `B` as an algebra over a ring `A`
whose image `G` fixes, and generate `B'` as an algebra over a ring `A'` whose image `G'` fixes.
Then for every integer `i` the ramification group `G'_i` of `B'` at its maximal ideal is
`ρ⁻¹(G_i)`. -/
theorem ramificationGroup_eq_comap_of_algebraMap {A A' : Type*} [CommRing A] [CommRing A']
    [Algebra A B] [Algebra A' B'] [SMulCommClass G A B] [SMulCommClass G' A' B'] (ρ : G' →* G)
    (hρ : ∀ (σ : G') (b : B), σ • algebraMap B B' b = algebraMap B B' (ρ σ • b))
    (hv : ∀ b : B, addVal B' (algebraMap B B' b) = addVal B b) {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hx' : Algebra.adjoin A' {algebraMap B B' x} = ⊤) (i : ℤ) :
    Ideal.ramificationGroup G' (maximalIdeal B') i =
      (Ideal.ramificationGroup G (maximalIdeal B) i).comap ρ := by
  ext σ
  rw [Subgroup.mem_comap, ← le_iG_iff_mem_ramificationGroup hx' i σ,
    ← le_iG_iff_mem_ramificationGroup hx i (ρ σ), iG_algebraMap ρ hρ hv]

/-- **Ramification groups through a common generator, as images.** In the setting of
`ramificationGroup_eq_comap_of_algebraMap`, if `ρ` is surjective then `ρ(G'_i) = G_i` for every
integer `i`. -/
theorem map_ramificationGroup_eq_of_algebraMap {A A' : Type*} [CommRing A] [CommRing A']
    [Algebra A B] [Algebra A' B'] [SMulCommClass G A B] [SMulCommClass G' A' B'] (ρ : G' →* G)
    (hρs : Function.Surjective ρ)
    (hρ : ∀ (σ : G') (b : B), σ • algebraMap B B' b = algebraMap B B' (ρ σ • b))
    (hv : ∀ b : B, addVal B' (algebraMap B B' b) = addVal B b) {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hx' : Algebra.adjoin A' {algebraMap B B' x} = ⊤) (i : ℤ) :
    (Ideal.ramificationGroup G' (maximalIdeal B') i).map ρ =
      Ideal.ramificationGroup G (maximalIdeal B) i := by
  rw [ramificationGroup_eq_comap_of_algebraMap ρ hρ hv hx hx' i,
    Subgroup.map_comap_eq_self_of_surjective hρs]

end IsDiscreteValuationRing
