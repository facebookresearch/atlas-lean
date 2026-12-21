/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.UpperRamificationGroups
public import MathlibExt.RingTheory.RamificationInertia.RamificationGroupsBaseChange

/-!
# Upper ramification groups through a common generator

Let groups `G` and `G'` act by ring automorphisms on commutative rings `B` and `B'`, with ideals
`P` and `P'`, and let `ρ : G' →* G` be a surjective homomorphism with `G'_i = ρ⁻¹(G_i)` for every
integer `i`. Then the relative indices `(G'_0 : G'_t)` and `(G_0 : G_t)` agree, so the Herbrand
functions `φ` and their inverses `ψ` agree, and for finite groups the upper ramification groups
satisfy `G'^v = ρ⁻¹(G^v)` for every real `v`.

For a map `B → B'` of discrete valuation rings and a common generator, as in
`IsDiscreteValuationRing.ramificationGroup_eq_comap_of_algebraMap`, with `G` and `G'` finite and
`ρ` an isomorphism, this gives `φ_{G'} = φ_G` and `ρ(G'^v) = G^v`
(`IsDiscreteValuationRing.upperRamificationGroup_properties_of_algebraMap`): the step of
Fontaine–Ouyang's proof of Lemma 1.84 that a common generator identifies the upper ramification
groups of `L / K` and of `L' / K'`.

## Main results

* `Ideal.herbrandDensity_eq_of_ramificationGroup_eq_comap`,
  `Ideal.herbrandFunction_eq_of_ramificationGroup_eq_comap` and
  `Ideal.herbrandPsi_eq_of_ramificationGroup_eq_comap`: `1 / (G_0 : G_t)`, `φ` and `ψ` agree.
* `Ideal.upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap`: `G'^v = ρ⁻¹(G^v)`.
* `IsDiscreteValuationRing.upperRamificationGroup_properties_of_algebraMap`: `φ_{G'} = φ_G` and
  `ρ(G'^v) = G^v` through a common generator.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.1,
  proof of Lemma 1.84, p. 33; §1.3.3, the function `φ` (1.39) and the upper numbering
  `G^v = G_{ψ(v)}` (1.43).
-/

@[expose] public section

open IsLocalRing

namespace Ideal

variable {B B' : Type*} [CommRing B] [CommRing B'] {G G' : Type*} [Group G] [Group G']
  [MulSemiringAction G B] [MulSemiringAction G' B'] (P : Ideal B) (P' : Ideal B')

/-- **The integrand `1 / (G_0 : G_t)` along a homomorphism.** Let groups `G` and `G'` act by ring
automorphisms on commutative rings `B` and `B'`, with ideals `P` and `P'`, and let `ρ : G' →* G`
be surjective with `G'_i = ρ⁻¹(G_i)` for every integer `i`. Then
`herbrandDensity G' P' = herbrandDensity G P`. -/
theorem herbrandDensity_eq_of_ramificationGroup_eq_comap (ρ : G' →* G)
    (hρs : Function.Surjective ρ)
    (h : ∀ i : ℤ, ramificationGroup G' P' i = (ramificationGroup G P i).comap ρ) :
    herbrandDensity G' P' = herbrandDensity G P := by
  funext t
  rw [herbrandDensity, herbrandDensity, h, h, Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective hρs]

/-- **The Herbrand function along a homomorphism.** Let groups `G` and `G'` act by ring
automorphisms on commutative rings `B` and `B'`, with ideals `P` and `P'`, and let `ρ : G' →* G`
be surjective with `G'_i = ρ⁻¹(G_i)` for every integer `i`. Then
`herbrandFunction G' P' = herbrandFunction G P`. -/
theorem herbrandFunction_eq_of_ramificationGroup_eq_comap (ρ : G' →* G)
    (hρs : Function.Surjective ρ)
    (h : ∀ i : ℤ, ramificationGroup G' P' i = (ramificationGroup G P i).comap ρ) :
    herbrandFunction G' P' = herbrandFunction G P := by
  funext u
  simp only [herbrandFunction, herbrandDensity_eq_of_ramificationGroup_eq_comap P P' ρ hρs h]

/-- **The inverse Herbrand function along a homomorphism.** Let finite groups `G` and `G'` act by
ring automorphisms on commutative rings `B` and `B'`, with ideals `P` and `P'`, and let
`ρ : G' →* G` be surjective with `G'_i = ρ⁻¹(G_i)` for every integer `i`. Then
`herbrandPsi G' P' = herbrandPsi G P`. -/
theorem herbrandPsi_eq_of_ramificationGroup_eq_comap [Finite G] [Finite G'] (ρ : G' →* G)
    (hρs : Function.Surjective ρ)
    (h : ∀ i : ℤ, ramificationGroup G' P' i = (ramificationGroup G P i).comap ρ) :
    herbrandPsi G' P' = herbrandPsi G P := by
  funext v
  apply (strictMono_herbrandFunction G P).injective
  rw [herbrandFunction_herbrandPsi G P v,
    ← herbrandFunction_eq_of_ramificationGroup_eq_comap P P' ρ hρs h,
    herbrandFunction_herbrandPsi G' P' v]

/-- **Upper ramification groups along a homomorphism.** Let finite groups `G` and `G'` act by ring
automorphisms on commutative rings `B` and `B'`, with ideals `P` and `P'`, and let `ρ : G' →* G`
be surjective with `G'_i = ρ⁻¹(G_i)` for every integer `i`. Then `G'^v = ρ⁻¹(G^v)` for every real
`v`. -/
theorem upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap [Finite G] [Finite G']
    (ρ : G' →* G) (hρs : Function.Surjective ρ)
    (h : ∀ i : ℤ, ramificationGroup G' P' i = (ramificationGroup G P i).comap ρ) (v : ℝ) :
    upperRamificationGroup G' P' v = (upperRamificationGroup G P v).comap ρ := by
  rw [upperRamificationGroup_eq, upperRamificationGroup_eq,
    herbrandPsi_eq_of_ramificationGroup_eq_comap P P' ρ hρs h, h]

end Ideal

namespace IsDiscreteValuationRing

variable {B B' : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing B']
  [IsDomain B'] [IsDiscreteValuationRing B'] [Algebra B B'] {G G' : Type*} [Group G] [Group G']
  [MulSemiringAction G B] [MulSemiringAction G' B']

/-- **Upper ramification groups through a common generator** (Fontaine–Ouyang, proof of
Lemma 1.84). Let `B → B'` be a map of discrete valuation rings with `v_{B'}(b) = v_B(b)` for
`b : B`, let finite groups `G` and `G'` act on `B` and `B'` by ring automorphisms, and let
`ρ : G' ≃* G` be an isomorphism with `σ • b = ρ σ • b` for `σ : G'` and `b : B`. Let `x : B`
generate `B` as an algebra over a ring `A` whose image `G` fixes, and generate `B'` as an algebra
over a ring `A'` whose image `G'` fixes. Then the Herbrand functions at the maximal ideals agree,
`φ_{G'} = φ_G`, and `ρ(G'^v) = G^v` for every real `v`. -/
theorem upperRamificationGroup_properties_of_algebraMap [Finite G] [Finite G'] {A A' : Type*}
    [CommRing A] [CommRing A'] [Algebra A B] [Algebra A' B'] [SMulCommClass G A B]
    [SMulCommClass G' A' B'] (ρ : G' ≃* G)
    (hρ : ∀ (σ : G') (b : B), σ • algebraMap B B' b = algebraMap B B' (ρ σ • b))
    (hv : ∀ b : B, addVal B' (algebraMap B B' b) = addVal B b) {x : B}
    (hx : Algebra.adjoin A {x} = ⊤) (hx' : Algebra.adjoin A' {algebraMap B B' x} = ⊤) :
    Ideal.herbrandFunction G' (maximalIdeal B') = Ideal.herbrandFunction G (maximalIdeal B) ∧
      ∀ v : ℝ, (Ideal.upperRamificationGroup G' (maximalIdeal B') v).map ρ.toMonoidHom =
        Ideal.upperRamificationGroup G (maximalIdeal B) v := by
  have h := ramificationGroup_eq_comap_of_algebraMap ρ.toMonoidHom hρ hv hx hx'
  refine ⟨Ideal.herbrandFunction_eq_of_ramificationGroup_eq_comap _ _ ρ.toMonoidHom
    ρ.surjective h, fun v => ?_⟩
  rw [Ideal.upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap _ _ ρ.toMonoidHom
    ρ.surjective h v, Subgroup.map_comap_eq_self_of_surjective ρ.surjective]

end IsDiscreteValuationRing
