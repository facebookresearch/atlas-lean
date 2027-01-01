/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointIdealSections
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.SmoothCurveSubsheaf
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSectionFacts
public import MathlibExt.RingTheory.Internal.UniversalBundleObstruction.PrimeAvoidanceElement
public import MathlibExt.Topology.KrullDimensionOne
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

@[expose] public noncomputable section

/-!
# Two affine charts with a uniformizer

On a smooth proper integral curve over an algebraically closed field, every closed point `x` lies
in an affine open `U` carrying a function `t` that generates the maximal ideal at `x` and has no
other zero on `U`, and the complement of `x` contains an affine open `V` with `U ∪ V` the whole
curve.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.WantedExt.AlgebraicGeometry.HermitianModels

universe u

-- In a local ring whose maximal ideal is principal, an element of the maximal ideal outside its
-- square generates it.
private theorem span_eq_maximalIdeal_of_not_mem_sq {A : Type*} [CommRing A]
    [IsLocalRing A]
    (hm : (IsLocalRing.maximalIdeal A).IsPrincipal) {t : A} (ht : t ∈ IsLocalRing.maximalIdeal A)
    (ht2 : t ∉ IsLocalRing.maximalIdeal A ^ 2) :
    Ideal.span {t} = IsLocalRing.maximalIdeal A := by
  obtain ⟨π, hπ⟩ := hm
  have hπ' : IsLocalRing.maximalIdeal A = Ideal.span {π} := hπ
  have hπm : π ∈ IsLocalRing.maximalIdeal A := by
    rw [hπ']; exact Ideal.subset_span rfl
  have ht' : t ∈ Ideal.span {π} := hπ' ▸ ht
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ht'
  have hc : IsUnit c := by
    by_contra hc
    have hcm : c ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal c).mpr hc
    apply ht2
    rw [pow_two]
    exact Ideal.mul_mem_mul hcm hπm
  rw [Ideal.span_singleton_mul_left_unit hc]
  exact hπ'.symm

-- A closed point of an irreducible space of dimension one is not its generic point.
theorem ne_genericPoint_of_isClosed {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X = 1) {x : X} (hx : IsClosed ({x} : Set X)) :
    x ≠ genericPoint X := by
  rintro rfl
  have hsub : ∀ y : X, y = genericPoint X := fun y ↦ by
    have : y ∈ closure ({genericPoint X} : Set X) := by rw [genericPoint_closure]; trivial
    rwa [hx.closure_eq] at this
  have : Subsingleton (IrreducibleCloseds X) := ⟨fun s t ↦ IrreducibleCloseds.ext (by
    ext y
    obtain ⟨z, hz⟩ := t.isIrreducible.nonempty
    obtain ⟨z', hz'⟩ := s.isIrreducible.nonempty
    constructor <;> intro _
    · rwa [hsub y, ← hsub z]
    · rwa [hsub y, ← hsub z'])⟩
  have h0 := Order.krullDim_nonpos_of_subsingleton (α := IrreducibleCloseds X)
  have h1 : topologicalKrullDim X ≤ 0 := h0
  rw [hX] at h1
  exact absurd h1 (by decide)

-- At a point other than the generic point, the local ring is not a field.
theorem maximalIdeal_stalk_ne_bot {X : Scheme.{u}} [IsIntegral X] {x : X}
    (hx : x ≠ genericPoint X) : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥ := by
  intro h
  have hη : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec X).specializes (Set.mem_univ x)
  have hxx : x ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_rfl
  obtain ⟨p, hp⟩ := hη
  obtain ⟨q, hq⟩ := hxx
  have hpq : p = q := by
    have hp' : p.asIdeal = ⊥ := le_bot_iff.mp (h ▸ IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
    have hq' : q.asIdeal = ⊥ := le_bot_iff.mp (h ▸ IsLocalRing.le_maximalIdeal q.isPrime.ne_top)
    exact PrimeSpectrum.ext (hp'.trans hq'.symm)
  exact hx (hq.symm.trans (hpq ▸ hp))

-- In a local domain with a nonzero principal maximal ideal, some element of the maximal ideal is
-- not in its square.
private theorem exists_mem_maximalIdeal_not_mem_sq {A : Type*} [CommRing A]
    [IsDomain A] [IsLocalRing A]
    (hm : (IsLocalRing.maximalIdeal A).IsPrincipal) (hne : IsLocalRing.maximalIdeal A ≠ ⊥) :
    ∃ π ∈ IsLocalRing.maximalIdeal A, π ∉ IsLocalRing.maximalIdeal A ^ 2 := by
  obtain ⟨π, hπ⟩ := hm
  have hπ' : IsLocalRing.maximalIdeal A = Ideal.span {π} := hπ
  have hπm : π ∈ IsLocalRing.maximalIdeal A := by rw [hπ']; exact Ideal.subset_span rfl
  refine ⟨π, hπm, fun h ↦ ?_⟩
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hne (by rw [hπ', Ideal.span_singleton_eq_bot])
  rw [hπ', Ideal.span_singleton_pow] at h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hu : IsUnit π := by
    refine IsUnit.of_mul_eq_one c ?_
    have : π * (c * π - 1) = 0 := by rw [mul_sub, mul_one]; linear_combination hc
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hπ0
    · linear_combination h0
  exact (IsLocalRing.mem_maximalIdeal π).mp hπm hu

section Charts

variable {X : Scheme.{u}}

private theorem mem_primeIdealOf_iff {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (a : Γ(X, U)) : a ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      X.presheaf.germ U x hx a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← not_iff_not, not_not,
    ← X.mem_basicOpen _ x hx]
  exact (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ a).symm

private theorem primeIdealOf_injective {U : X.Opens} (hU : IsAffineOpen U) {x y : X} (hx : x ∈ U)
    (hy : y ∈ U) (h : hU.primeIdealOf ⟨x, hx⟩ = hU.primeIdealOf ⟨y, hy⟩) : x = y := by
  have h1 := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 := hU.fromSpec_primeIdealOf ⟨y, hy⟩
  rw [h] at h1
  exact h1.symm.trans h2

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

-- Let `X` be a smooth integral scheme over a field. If `X` has dimension at most one, the local
-- ring at a closed point is a principal ideal ring.
private theorem isPrincipalIdealRing_stalk [IsIntegral X] [Smooth f]
    (hX : topologicalKrullDim X ≤ 1)
    {x : X} (hx : IsClosed ({x} : Set X)) : IsPrincipalIdealRing (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let I := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have : I.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hxU⟩ hx
  have hP := isPrincipalIdealRing_localization_sections f hX hU I
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) I := hU.isLocalization_stalk ⟨x, hxU⟩
  let e : X.presheaf.stalk x ≃+* Localization.AtPrime I :=
    (IsLocalization.algEquiv I.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime I)).toRingEquiv
  exact IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective

-- A section over an affine open whose germ at a closed point is a uniformizer.
private theorem exists_section_not_mem_sq [IsIntegral X] [Smooth f] (hX : topologicalKrullDim X = 1)
    {x : X} (hx : IsClosed ({x} : Set X)) {U : X.Opens} (hU : IsAffineOpen U) (hxU : x ∈ U) :
    ∃ a : Γ(X, U), X.presheaf.germ U x hxU a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      X.presheaf.germ U x hxU a ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  have hPID := isPrincipalIdealRing_stalk f hX.le hx
  obtain ⟨π, hπ, hπ2⟩ := exists_mem_maximalIdeal_not_mem_sq
    (IsPrincipalIdealRing.principal _) (maximalIdeal_stalk_ne_bot
      (ne_genericPoint_of_isClosed hX hx))
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  have hloc := hU.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl π
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk x) a s
  have hs' : IsLocalization.mk' (X.presheaf.stalk x) a s = π := hs
  rw [hs'] at hspec
  have hsu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x) s) :=
    IsLocalization.map_units _ s
  have hga : X.presheaf.germ U x hxU a = π * algebraMap Γ(X, U) (X.presheaf.stalk x) s := by
    rw [hspec]; rfl
  refine ⟨a, ?_, ?_⟩
  · rw [hga]; exact Ideal.mul_mem_right _ _ hπ
  · intro h
    apply hπ2
    have : π = X.presheaf.germ U x hxU a * ↑hsu.unit⁻¹ := by
      rw [hga, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ h

omit [Field k] in
private theorem exists_mem_basicOpen_avoid {W : X.Opens} (hW : IsAffineOpen W) (S : Finset X)
    (hS : ∀ y ∈ S, y ∈ W) (I J : Ideal Γ(X, W)) (hIJ : ¬ I ≤ J)
    (hIS : ∀ y (hy : y ∈ S), ¬ I ≤ (hW.primeIdealOf ⟨y, hS y hy⟩).asIdeal) :
    ∃ a ∈ I, a ∉ J ∧ ∀ y ∈ S, y ∈ X.basicOpen a := by
  classical
  let P : X → Ideal Γ(X, W) := fun y ↦
    if hy : y ∈ W then (hW.primeIdealOf ⟨y, hy⟩).asIdeal else ⊤
  have hP : ∀ y (hy : y ∈ S), P y = (hW.primeIdealOf ⟨y, hS y hy⟩).asIdeal := fun y hy ↦ by
    simp only [P, dite_eq_left (hS y hy)]
  obtain ⟨a, haI, haJ, haP⟩ :=
    MathlibExt.RingTheory.PrimeAvoidanceElement.Internal.exists_mem_not_mem S P
    (fun y hy ↦ by rw [hP y hy]; exact (hW.primeIdealOf _).isPrime) I J hIJ
    (fun y hy ↦ by rw [hP y hy]; exact hIS y hy)
  refine ⟨a, haI, haJ, fun y hy ↦ ?_⟩
  have := haP y hy
  rw [hP y hy] at this
  exact (hW.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hS y hy⟩ a).mpr this

omit [Field k] in
private theorem not_le_primeIdealOf {W : X.Opens} (hW : IsAffineOpen W) {x y : X} (hx : x ∈ W)
    (hy : y ∈ W) (hxc : IsClosed ({x} : Set X)) (hxy : x ≠ y) :
    ¬ (hW.primeIdealOf ⟨x, hx⟩).asIdeal ≤ (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  intro h
  have hmax := hW.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hxc
  have := hmax.eq_of_le (hW.primeIdealOf ⟨y, hy⟩).isPrime.ne_top h
  exact hxy (primeIdealOf_injective hW hx hy (PrimeSpectrum.ext this))

-- A proper integral curve over a field is not affine.
theorem not_isAffineOpen_top [IsIntegral X] [IsProper f] (hX : topologicalKrullDim X = 1) :
    ¬ IsAffineOpen (⊤ : X.Opens) := by
  intro h
  have : IsAffine (⊤ : X.Opens) := h
  have : IsAffine X := IsAffine.of_isIso X.topIso.inv
  have : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hd := f.isDiscrete_preimage_singleton (Classical.arbitrary (Spec (.of k)))
  have huniv : f ⁻¹' {Classical.arbitrary (Spec (.of k))} = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [huniv, isDiscrete_univ_iff] at hd
  exact ne_genericPoint_of_isClosed hX (isClosed_discrete {genericPoint X}) rfl

-- **Two affine charts with a uniformizer.** On a smooth proper integral curve over a field, every
-- closed point `x` has an affine open neighbourhood `U` with a function `t` that generates the
-- maximal ideal at `x` and vanishes nowhere else on `U`, and an affine open `V` not containing `x`
-- with `U ∪ V` the whole curve.
theorem exists_uniformizer_charts [IsIntegral X] [IsProperCurve f]
    [SmoothOfRelativeDimension 1 f] {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃ (U V : X.Opens) (hxU : x ∈ U) (t : Γ(X, U)), IsAffineOpen U ∧ IsAffineOpen V ∧
      U ⊔ V = ⊤ ∧ x ∉ V ∧ (∀ y ∈ U, y ≠ x → y ∈ X.basicOpen t) ∧
      Ideal.span {X.presheaf.germ U x hxU t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  classical
  have hdim := IsProperCurve.topologicalKrullDim_eq_one f
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hfin : ∀ {Z : Set X}, IsClosed Z → Z ≠ Set.univ → Z.Finite := fun hZ hne ↦
    finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hdim.le hZ hne
  have hcl : ∀ {Z : Set X}, IsClosed Z → Z ≠ Set.univ → ∀ y ∈ Z, IsClosed ({y} : Set X) := by
    intro Z hZ hne y hy
    rcases isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one hdim.le y with
      h | h
    · exact h
    · exfalso
      apply hne
      have : closure ({genericPoint X} : Set X) ⊆ Z :=
        hZ.closure_subset_iff.mpr (by rw [Set.singleton_subset_iff, ← h]; exact hy)
      rw [genericPoint_closure] at this
      exact Set.univ_subset_iff.mp this
  obtain ⟨U1, V1, -, -, hU1, hV1, hUV1, -⟩ := exists_affineCharts f hdim
  obtain ⟨U0, V0, hU0, hV0, hUV0, hxU0⟩ : ∃ U0 V0 : X.Opens, IsAffineOpen U0 ∧
      IsAffineOpen V0 ∧ U0 ⊔ V0 = ⊤ ∧ x ∈ U0 := by
    by_cases h : x ∈ U1
    · exact ⟨U1, V1, hU1, hV1, hUV1, h⟩
    · have hx' : x ∈ U1 ⊔ V1 := by rw [hUV1]; trivial
      exact ⟨V1, U1, hV1, hU1, by rw [sup_comm]; exact hUV1, hx'.resolve_left h⟩
  have hU0top : (U0 : Set X) ≠ Set.univ := fun h ↦ not_isAffineOpen_top f hdim (by
    have : U0 = ⊤ := Opens.ext (by rw [h]; rfl)
    rw [← this]; exact hU0)
  have hUcV : ∀ y, y ∉ U0 → y ∈ V0 := fun y hy ↦ by
    have : y ∈ U0 ⊔ V0 := by rw [hUV0]; trivial
    exact this.resolve_left hy
  have hUc : ((U0 : Set X)ᶜ).Finite := hfin U0.isOpen.isClosed_compl
    (fun h ↦ by have := h ▸ Set.mem_univ x; exact this hxU0)
  -- the chart `V`
  obtain ⟨f0, hf0x, hf0ne, hf0y⟩ : ∃ f0 : Γ(X, V0), x ∉ X.basicOpen f0 ∧ f0 ≠ 0 ∧
      ∀ y, y ∉ U0 → y ∈ X.basicOpen f0 := by
    by_cases hxV0 : x ∈ V0
    · obtain ⟨a, ha, ha2⟩ := exists_section_not_mem_sq f hdim hx hV0 hxV0
      have haP : a ∈ (hV0.primeIdealOf ⟨x, hxV0⟩).asIdeal :=
        (mem_primeIdealOf_iff hV0 hxV0 a).mpr ha
      obtain ⟨b, hbI, hbJ, hbS⟩ := exists_mem_basicOpen_avoid hV0 hUc.toFinset
        (fun y hy ↦ hUcV y (by simpa using hy)) (hV0.primeIdealOf ⟨x, hxV0⟩).asIdeal ⊥
        (fun hle ↦ by
          have h0 : a = 0 := by simpa using hle haP
          apply ha2
          rw [h0, map_zero]
          exact zero_mem _)
        (fun y hy ↦ not_le_primeIdealOf hV0 hxV0 _ hx (by
          intro hxy
          simp only [Set.Finite.mem_toFinset, Set.mem_compl_iff] at hy
          exact hy (hxy ▸ hxU0)))
      refine ⟨b, ?_, by simpa using hbJ, fun y hy ↦ hbS y (by simpa using hy)⟩
      intro hb
      exact (hV0.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxV0⟩ b).mp hb hbI
    · have hne : Nonempty V0 := by
        obtain ⟨y, hy⟩ : ∃ y, y ∉ U0 := by
          by_contra h
          push Not at h
          exact hU0top (Set.eq_univ_of_forall h)
        exact ⟨⟨y, hUcV y hy⟩⟩
      refine ⟨1, fun h ↦ hxV0 (X.basicOpen_le 1 h), one_ne_zero, fun y hy ↦ ?_⟩
      rw [Scheme.basicOpen_one]
      exact hUcV y hy
  set V := X.basicOpen f0 with hVdef
  have hVne : (V : Set X) ≠ ∅ := by
    intro h
    apply hf0ne
    rw [← basicOpen_eq_bot_iff]
    exact Opens.ext h
  have hFc : IsClosed ((V : Set X)ᶜ) := V.isOpen.isClosed_compl
  have hFne : (V : Set X)ᶜ ≠ Set.univ := by
    intro h
    apply hVne
    rw [← compl_compl (V : Set X), h, Set.compl_univ]
  have hF := hfin hFc hFne
  have hFU0 : ∀ y ∈ (V : Set X)ᶜ, y ∈ U0 := fun y hy ↦ by
    by_contra h
    exact hy (hf0y y h)
  have hxF : x ∈ (V : Set X)ᶜ := hf0x
  -- the uniformizer `t0`
  obtain ⟨a, ha, ha2⟩ := exists_section_not_mem_sq f hdim hx hU0 hxU0
  let J : Ideal Γ(X, U0) := Ideal.comap (X.presheaf.germ U0 x hxU0).hom
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2)
  obtain ⟨t0, ht0I, ht0J, ht0S⟩ := exists_mem_basicOpen_avoid hU0 (hF.toFinset.erase x)
    (fun y hy ↦ hFU0 y (by simpa using (Finset.mem_of_mem_erase hy)))
    (hU0.primeIdealOf ⟨x, hxU0⟩).asIdeal J
    (fun hle ↦ ha2 (hle ((mem_primeIdealOf_iff hU0 hxU0 a).mpr ha)))
    (fun y hy ↦ not_le_primeIdealOf hU0 hxU0 _ hx (Ne.symm (Finset.ne_of_mem_erase hy)))
  have ht0 : t0 ≠ 0 := by
    rintro rfl
    exact ht0J (zero_mem J)
  -- the other zeros of `t0`
  have hZc : IsClosed ((X.basicOpen t0 : Set X)ᶜ) := (X.basicOpen t0).isOpen.isClosed_compl
  have hZne : (X.basicOpen t0 : Set X)ᶜ ≠ Set.univ := by
    intro h
    apply ht0
    rw [← basicOpen_eq_bot_iff]
    refine Opens.ext ?_
    rw [← compl_compl (X.basicOpen t0 : Set X), h, Set.compl_univ]
    rfl
  have hZ := hfin hZc hZne
  let Z1 : Finset X := (hZ.toFinset.filter (· ∈ U0)).erase x
  let P0 : X → Ideal Γ(X, U0) := fun y ↦
    if hy : y ∈ U0 then (hU0.primeIdealOf ⟨y, hy⟩).asIdeal else ⊤
  have hP0 : ∀ y (hy : y ∈ U0), P0 y = (hU0.primeIdealOf ⟨y, hy⟩).asIdeal := fun y hy ↦ by
    simp only [P0, dite_eq_left hy]
  have hZ1 : ∀ z ∈ Z1, z ∈ U0 ∧ z ∉ X.basicOpen t0 ∧ z ≠ x := by
    intro z hz
    simp only [Z1, Finset.mem_erase, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_compl_iff] at hz
    exact ⟨hz.2.2, hz.2.1, hz.1⟩
  have hkey : ∀ y (hy : y ∈ U0), IsClosed ({y} : Set X) →
      Z1.inf P0 ≤ (hU0.primeIdealOf ⟨y, hy⟩).asIdeal → y ∈ Z1 := by
    intro y hy hyc hle
    obtain ⟨z, hz, hzle⟩ := ((hU0.primeIdealOf ⟨y, hy⟩).isPrime.inf_le').mp hle
    obtain ⟨hzU, hzt, -⟩ := hZ1 z hz
    rw [hP0 z hzU] at hzle
    have hzc : IsClosed ({z} : Set X) := hcl hZc hZne z hzt
    by_contra hyz
    exact not_le_primeIdealOf hU0 hzU hy hzc (fun h ↦ hyz (h ▸ hz)) hzle
  obtain ⟨e, heI, hex, heS⟩ := exists_mem_basicOpen_avoid hU0 hF.toFinset
    (fun y hy ↦ hFU0 y (by simpa using hy)) (Z1.inf P0) (hU0.primeIdealOf ⟨x, hxU0⟩).asIdeal
    (fun hle ↦ by
      have := hkey x hxU0 hx hle
      exact (hZ1 x this).2.2 rfl)
    (fun y hy ↦ fun hle ↦ by
      have hyF : y ∈ (V : Set X)ᶜ := by simpa using hy
      have hyZ := hkey y (hFU0 y hyF) (hcl hFc hFne y hyF) hle
      obtain ⟨-, hyt, hyx⟩ := hZ1 y hyZ
      exact hyt (ht0S y (by simp [Finset.mem_erase, hyx, hyF])))
  -- the chart `U`
  have hxU : x ∈ X.basicOpen e := (hU0.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU0⟩ e).mpr hex
  let t : Γ(X, X.basicOpen e) := X.presheaf.map (homOfLE (X.basicOpen_le e)).op t0
  refine ⟨X.basicOpen e, V, hxU, t, hU0.basicOpen e, hV0.basicOpen f0, ?_, hf0x, ?_, ?_⟩
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    by_cases hyV : y ∈ V
    · exact Or.inr hyV
    · exact Or.inl (heS y (by simpa using hyV))
  · intro y hyU hyx
    rw [Scheme.basicOpen_res]
    refine ⟨hyU, ?_⟩
    by_contra hyt
    have hyU0 : y ∈ U0 := X.basicOpen_le e hyU
    have hyZ : y ∈ Z1 := by
      simp only [Z1, Finset.mem_erase, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_compl_iff]
      exact ⟨hyx, hyt, hyU0⟩
    have hle : Z1.inf P0 ≤ P0 y := Finset.inf_le hyZ
    rw [hP0 y hyU0] at hle
    exact (hU0.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hyU0⟩ e).mp hyU (hle heI)
  · have hg : X.presheaf.germ (X.basicOpen e) x hxU t = X.presheaf.germ U0 x hxU0 t0 :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hg]
    have hPID := isPrincipalIdealRing_stalk f hdim.le hx
    exact span_eq_maximalIdeal_of_not_mem_sq (IsPrincipalIdealRing.principal _)
      ((mem_primeIdealOf_iff hU0 hxU0 t0).mp ht0I) ht0J

end Charts

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
