/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
import MathlibExt.RingTheory.SmoothLocalProjectiveBound
import MathlibExt.RingTheory.FiniteLengthTor
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Generic Tor of a scheme-theoretic intersection

A prime of the ambient stalk in the support of both quotient modules gives a
generalization in the intersection. At a component generic point the only such prime
is the closed point. Smoothness supplies a projective dimension bound separately.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

variable {A Z W : Scheme.{0}} {k : Type} [Field k] (s : A ⟶ Spec (.of k)) [Smooth s]
  (i : Z ⟶ A) (j : W ⟶ A) [IsClosedImmersion i] [IsClosedImmersion j]

include s in
private theorem stalk_projective_bound (x : A) :
    ∃ d : ℕ, ∀ M : ModuleCat.{0} (A.presheaf.stalk x), HasProjectiveDimensionLE M d := by
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : A.Opens) from trivial)
  let e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let := ((s.appLE ⊤ V le_top).hom.comp e.toRingHom).toAlgebra
  have : Algebra.Smooth k Γ(A, V) := (RingHom.Smooth.of_bijective e.bijective).comp
    (s.smooth_appLE (isAffineOpen_top _) hV le_top)
  let y : V := ⟨x, hx⟩
  let := TopCat.Presheaf.algebra_section_stalk A.presheaf y
  have := hV.isLocalization_stalk y
  exact Algebra.Smooth.exists_hasProjectiveDimensionLE_atPrime k Γ(A, V)
    (hV.primeIdealOf y).asIdeal (A.presheaf.stalk x)

private theorem mem_range_of_stalk_annihilator (x : A) (y : Z) (h : x = i y)
    (p : PrimeSpectrum (A.presheaf.stalk x))
    (hp : Module.annihilator (A.presheaf.stalk x) (ringModule
      (eqToHom (congrArg A.presheaf.stalk h) ≫ i.stalkMap y).hom) ≤ p.asIdeal) :
    A.fromSpecStalk x p ∈ Set.range i := by
  subst x
  rw [show eqToHom (congrArg A.presheaf.stalk (rfl : i y = i y)) ≫ i.stalkMap y =
    i.stalkMap y from Category.id_comp _] at hp
  have hr : p ∈ Set.range (PrimeSpectrum.comap (i.stalkMap y).hom) := by
    rw [range_comap_of_surjective _ _ (i.stalkMap_surjective y), PrimeSpectrum.mem_zeroLocus]
    intro a ha
    apply hp
    refine Module.mem_annihilator.mpr ?_
    intro b
    let c : Z.presheaf.stalk y := b
    change (i.stalkMap y).hom a * c = 0
    rw [RingHom.mem_ker.mp ha, zero_mul]
  obtain ⟨q, hq⟩ := hr
  refine ⟨Z.fromSpecStalk y q, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    Scheme.Hom.comp_apply, Spec.map_apply, hq]

private theorem isMaximal_of_generic_intersection
    (z : irreducibleComponents (intersectionScheme i j))
    (p : PrimeSpectrum (intersectionRing i j z.2.1.genericPoint))
    (hp : Module.annihilator _ (intersectionLeft i j z.2.1.genericPoint) ≤ p.asIdeal)
    (hq : Module.annihilator _ (intersectionRight i j z.2.1.genericPoint) ≤ p.asIdeal) :
    p.asIdeal.IsMaximal := by
  let t := z.2.1.genericPoint
  let x := intersectionPoint i j t
  have hl : A.fromSpecStalk x p ∈ Set.range i := by
    apply mem_range_of_stalk_annihilator i x (pullback.fst i j t) rfl p
    rw [show eqToHom (congrArg A.presheaf.stalk (rfl : x = i (pullback.fst i j t))) ≫
      i.stalkMap (pullback.fst i j t) = i.stalkMap (pullback.fst i j t) from Category.id_comp _]
    exact hp
  have hr := mem_range_of_stalk_annihilator j x (pullback.snd i j t)
    (intersectionPointEq i j t) p hq
  obtain ⟨l, el⟩ := hl
  obtain ⟨r, er⟩ := hr
  obtain ⟨u, hu, -⟩ := Scheme.Pullback.exists_preimage_pullback l r (el.trans er.symm)
  let m := pullback.fst i j ≫ i
  have em : m u = A.fromSpecStalk x p := by
    simp only [m, Scheme.Hom.comp_apply, hu, el]
  have hux : m u ⤳ x := by
    rw [em]
    have hsp := (IsLocalRing.specializes_closedPoint (R := A.presheaf.stalk x) p).map
      (A.fromSpecStalk x).continuous
    rw [Scheme.fromSpecStalk_closedPoint] at hsp
    exact hsp
  have hut : u = t := by
    have h : u ⤳ t := m.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp hux
    exact isGenericPoint_closure.eq (Maximal.eq_of_subset (genericPoints.ofComponent z).2
      isIrreducible_singleton.closure h.closure_subset)
  have e : p = IsLocalRing.closedPoint (A.presheaf.stalk x) := by
    apply (A.fromSpecStalk x).isEmbedding.injective
    rw [Scheme.fromSpecStalk_closedPoint, ← em, hut]
    rfl
  rw [e]
  exact IsLocalRing.maximalIdeal.isMaximal _

include s in
/-- For two closed immersions in `Scheme.{0}` into a scheme smooth over a field, the
stalk modules have finite-length Tor in every degree at each component generic point of
their pullback, and Tor vanishes in all sufficiently high degrees. The length and
vanishing criteria are `ModuleCat.length_Tor_ne_top` and
`ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE`. -/
public theorem nonempty_localTorBounds (z : irreducibleComponents (intersectionScheme i j)) :
    Nonempty (LocalTorBounds i j z.2.1.genericPoint) := by
  let t := z.2.1.genericPoint
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have hl : Module.Finite (intersectionRing i j t) (intersectionLeft i j t) :=
    RingHom.Finite.of_surjective _ (i.stalkMap_surjective (pullback.fst i j t))
  have hr : Module.Finite (intersectionRing i j t) (intersectionRight i j t) := by
    let e := eqToIso (congrArg A.presheaf.stalk (intersectionPointEq i j t))
    have he := (j.stalkMap_surjective (pullback.snd i j t)).comp
      e.commRingCatIsoToRingEquiv.surjective
    exact RingHom.Finite.of_surjective (e.hom ≫ j.stalkMap (pullback.snd i j t)).hom he
  obtain ⟨d, hd⟩ := stalk_projective_bound s (intersectionPoint i j t)
  have := hd (intersectionRight i j t)
  exact ⟨⟨d + 1, ModuleCat.length_Tor_ne_top (intersectionLeft i j t) (intersectionRight i j t)
    (isMaximal_of_generic_intersection i j z), fun n hn ↦
      ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE _ _ d n hn⟩⟩

end MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
