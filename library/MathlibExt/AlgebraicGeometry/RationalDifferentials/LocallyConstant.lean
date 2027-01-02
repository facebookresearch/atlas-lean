/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveAdeles.Residue
public import MathlibExt.AlgebraicGeometry.CurveAdeles.LocalRings
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace

import MathlibExt.AlgebraicGeometry.RationalDifferentials.HomogeneousCharts
import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
import MathlibExt.AlgebraicGeometry.ProjSpace.Basic
import Mathlib.Tactic

/-!
# Locally constant families of rational differentials modulo regular ones

Let `X` be an integral scheme over a field `k` with function field `K`. A family `p` of Kähler
differentials of `K` over `k`, indexed by the points of `X`, is locally constant modulo regular
differentials if every point has a neighbourhood on which `p x'` differs from a fixed differential
by a combination, over the local ring at `x'`, of differentials of elements of that local ring. On a
projective scheme these families form a finite-dimensional space modulo those that are constant
modulo regular differentials. No smoothness is assumed.

## Main definitions

* `MathlibExt.AlgebraicGeometry.IsLocallyConstantModRegular`: the condition on a family of
  differentials.

## Main results

* `MathlibExt.AlgebraicGeometry.exists_nontrivial_combination_of_isProjectiveHom`: the finiteness
  statement for projective schemes.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace HomogeneousLocalization KaehlerDifferential
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open CurveAdeles
open scoped AlgebraicGeometry.ProjSpace

universe u

namespace MathlibExt.AlgebraicGeometry

section Algebra

variable {k K Z : Type*} [Field k] [Field K] [Algebra k K]

/-- A subalgebra `B` of a field `K` and a family `A` of subalgebras related like the ring of
functions on an integral affine scheme with function field `K` and its local rings:

* every `A z` is a local ring that contains `B`;
* every element of `A z` is a quotient of elements of `B`, with denominator a unit of `A z`;
* if no power of `g` lies in the ideal `I` of `B`, then for some `z` the element `g` is a unit of
  `A z` and no nonzero element of `I` is. -/
structure IsAffineFamily (B : Subalgebra k K) (A : Z → Subalgebra k K) : Prop where
  isLocalRing : ∀ z, IsLocalRing (A z)
  le : ∀ z, B ≤ A z
  exists_mul_mem : ∀ z, ∀ g ∈ A z, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ A z ∧ s * g ∈ B
  exists_point : ∀ (I : Ideal B) (g : B), g ∉ I.radical →
    ∃ z, (g : K)⁻¹ ∈ A z ∧ ∀ b ∈ I, (b : K) ≠ 0 → (b : K)⁻¹ ∉ A z

/-- A differential regular with respect to a subalgebra is regular with respect to a larger one. -/
theorem regularForms_mono {A A' : Subalgebra k K} (h : A ≤ A') {v : Ω[K⁄k]}
    (hv : v ∈ regularForms A) : v ∈ regularForms A' := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨a, rfl⟩ := hv; exact D_mem_regularForms (h a.2)
  | zero => exact zero_mem _
  | add v w _ _ hv hw => exact add_mem hv hw
  | smul a v _ hv => exact smul_mem_regularForms (h a.2) hv

namespace IsAffineFamily

variable {B : Subalgebra k K} {A : Z → Subalgebra k K} (hA : IsAffineFamily B A)
include hA

/-- A differential regular at one point is a quotient of a regular one. -/
theorem exists_smul_mem_regularForms {z : Z} {v : Ω[K⁄k]} (hv : v ∈ regularForms (A z)) :
    ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ A z ∧ s • v ∈ regularForms B := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, rfl⟩ := hv
    obtain ⟨s, hs, hs0, hs', hsg⟩ := hA.exists_mul_mem z g g.2
    refine ⟨s * s, mul_mem hs hs, mul_ne_zero hs0 hs0, by rw [mul_inv]; exact mul_mem hs' hs', ?_⟩
    have h : (s * s) • D k K (g : K) = s • D k K (s * g) - (s * g) • D k K s := by
      rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]; abel
    rw [h]
    exact sub_mem (smul_mem_regularForms hs (D_mem_regularForms hsg))
      (smul_mem_regularForms hsg (D_mem_regularForms hs))
  | zero => exact ⟨1, one_mem _, one_ne_zero, by simp, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨s, hs, hs0, hs', hsv⟩ := hv
    obtain ⟨t, ht, ht0, ht', htw⟩ := hw
    refine ⟨s * t, mul_mem hs ht, mul_ne_zero hs0 ht0, by rw [mul_inv]; exact mul_mem hs' ht', ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact smul_mem_regularForms ht hsv
    · rw [mul_smul]; exact smul_mem_regularForms hs htw
  | smul a v _ hv =>
    obtain ⟨s, hs, hs0, hs', hsv⟩ := hv
    obtain ⟨t, ht, ht0, ht', hta⟩ := hA.exists_mul_mem z a a.2
    refine ⟨t * s, mul_mem ht hs, mul_ne_zero ht0 hs0, by rw [mul_inv]; exact mul_mem ht' hs', ?_⟩
    have h : (t * s) • a • v = (t * (a : K)) • s • v := by
      change (t * s) • (a : K) • v = _
      rw [smul_smul, smul_smul]; congr 1; ring
    rw [h]
    exact smul_mem_regularForms hta hsv

/-- A differential regular at every point where `g` is a unit becomes regular after multiplication
by a power of `g`. -/
theorem exists_pow_smul_mem_regularForms {g : K} (hg : g ∈ B) {v : Ω[K⁄k]}
    (hv : ∀ z, g⁻¹ ∈ A z → v ∈ regularForms (A z)) :
    ∃ m, ∀ n ≥ m, g ^ n • v ∈ regularForms B := by
  let I : Ideal B :=
    { carrier := {b | (b : K) • v ∈ regularForms B}
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, AddMemClass.coe_add, add_smul] at *; exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb ↦ by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul, mul_smul] at *
        exact smul_mem_regularForms a.2 hb }
  have h : (⟨g, hg⟩ : B) ∈ I.radical := by
    by_contra h
    obtain ⟨z, hz, hI⟩ := hA.exists_point I ⟨g, hg⟩ h
    obtain ⟨s, hs, hs0, hs', hsv⟩ := hA.exists_smul_mem_regularForms (hv z hz)
    exact hI ⟨s, hs⟩ hsv hs0 hs'
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun n hn ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, mul_smul]
  exact smul_mem_regularForms (pow_mem hg r) hm

/-- A locally constant family of differentials, modulo regular ones, on an affine scheme is a
constant modulo regular differentials. -/
theorem exists_sub_mem_regularForms (f : Z → Ω[K⁄k])
    (hf : ∀ z, ∃ g ∈ B, g ≠ 0 ∧ g⁻¹ ∈ A z ∧
      ∀ z', g⁻¹ ∈ A z' → f z' - f z ∈ regularForms (A z')) :
    ∃ v, ∀ z, f z - v ∈ regularForms (A z) := by
  classical
  choose g hgB hg0 hg hfg using hf
  let γ : Z → B := fun z ↦ ⟨g z, hgB z⟩
  have hspan : Ideal.span (Set.range γ) = ⊤ := by
    by_contra h
    have h1 : (1 : B) ∉ (Ideal.span (Set.range γ)).radical := by
      rwa [← Ideal.eq_top_iff_one, Ideal.radical_eq_top]
    obtain ⟨z, -, hz⟩ := hA.exists_point _ _ h1
    exact hz (γ z) (Ideal.subset_span ⟨z, rfl⟩) (hg0 z) (hg z)
  obtain ⟨T, hT, hTspan⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  obtain ⟨S, rfl⟩ : ∃ S : Finset Z, S.image γ = T := by
    rw [← Set.image_univ] at hT
    obtain ⟨S, -, hS⟩ := Finset.subset_set_image_iff.mp hT
    exact ⟨S, hS⟩
  -- the values at the points of `S` differ by quotients of regular differentials
  have hmul : ∀ s t : Z, ∃ m, ∀ n ≥ m, (g s * g t) ^ n • (f s - f t) ∈ regularForms B := by
    intro s t
    refine hA.exists_pow_smul_mem_regularForms (mul_mem (hgB s) (hgB t)) fun z hz ↦ ?_
    have h1 : (g s)⁻¹ ∈ A z := by
      have : (g s)⁻¹ = g t * (g s * g t)⁻¹ := by have := hg0 s; have := hg0 t; field_simp
      rw [this]; exact mul_mem (hA.le z (hgB t)) hz
    have h2 : (g t)⁻¹ ∈ A z := by
      have : (g t)⁻¹ = g s * (g s * g t)⁻¹ := by have := hg0 s; have := hg0 t; field_simp
      rw [this]; exact mul_mem (hA.le z (hgB s)) hz
    have h3 := sub_mem (hfg t z h2) (hfg s z h1)
    rwa [sub_sub_sub_cancel_left] at h3
  choose m hm using hmul
  let N := (S.sup fun s ↦ S.sup fun t ↦ m s t) + 1
  have hN : ∀ s ∈ S, ∀ t ∈ S, (g s * g t) ^ N • (f s - f t) ∈ regularForms B := fun s hs t ht ↦
    hm s t N (((Finset.le_sup (f := fun t ↦ m s t) ht).trans
      (Finset.le_sup (f := fun s ↦ S.sup fun t ↦ m s t) hs)).trans (Nat.le_succ _))
  have h1 : (1 : B) ∈ Ideal.span ((fun s ↦ γ s ^ N) '' (S : Set Z)) := by
    have := Ideal.span_pow_eq_top _ hTspan N
    rw [Finset.coe_image, Set.image_image] at this
    rw [this]; trivial
  obtain ⟨a, ha⟩ : ∃ a : Z → B, ∑ s ∈ S, a s * γ s ^ N = 1 := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun B).mp h1
    refine ⟨fun s ↦ if h : s ∈ S then c ⟨s, h⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  have ha' : ∑ s ∈ S, (a s : K) * g s ^ N = 1 := by
    simpa [γ] using congrArg Subtype.val ha
  refine ⟨∑ s ∈ S, ((a s : K) * g s ^ N) • f s, fun z ↦ ?_⟩
  -- a point of `S` whose function is a unit at `z`
  obtain ⟨t, ht, htz⟩ : ∃ t ∈ S, (g t)⁻¹ ∈ A z := by
    by_contra h
    push Not at h
    have := hA.isLocalRing z
    have h2 : ∑ s ∈ S, (⟨a s, hA.le z (a s).2⟩ : A z) * ⟨g s, hA.le z (hgB s)⟩ ^ N ∈
        IsLocalRing.maximalIdeal (A z) := by
      refine sum_mem fun s hs ↦
        Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ?_ N (Nat.succ_pos _))
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      refine h s hs ?_
      have h4 : (g s)⁻¹ = ((u⁻¹ : (A z)ˣ) : A z) := by
        refine inv_eq_of_mul_eq_one_right ?_
        have := congrArg Subtype.val u.mul_inv
        rw [MulMemClass.coe_mul, hu] at this
        exact this
      rw [h4]; exact Subtype.property _
    have h5 : ∑ s ∈ S, (⟨a s, hA.le z (a s).2⟩ : A z) * ⟨g s, hA.le z (hgB s)⟩ ^ N = 1 :=
      Subtype.ext (by simpa using ha')
    rw [h5] at h2
    exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal (A z)).ne_top h2
  have h3 : f z - ∑ s ∈ S, ((a s : K) * g s ^ N) • f s =
      (f z - f t) + (g t ^ N)⁻¹ • ∑ s ∈ S, (a s : K) • (g s * g t) ^ N • (f t - f s) := by
    have h4 : ∀ s, (g t ^ N)⁻¹ • (a s : K) • (g s * g t) ^ N • (f t - f s) =
        ((a s : K) * g s ^ N) • f t - ((a s : K) * g s ^ N) • f s := by
      intro s
      rw [← smul_sub, smul_smul, smul_smul]
      congr 1
      have := pow_ne_zero N (hg0 t)
      rw [mul_pow]
      field_simp
    rw [Finset.smul_sum, Finset.sum_congr rfl fun s _ ↦ h4 s, Finset.sum_sub_distrib,
      ← Finset.sum_smul, ha', one_smul]
    abel
  rw [h3]
  refine add_mem (hfg t z htz) (smul_mem_regularForms (by rw [← inv_pow]; exact pow_mem htz N)
    (sum_mem fun s hs ↦ smul_mem_regularForms (hA.le z (a s).2) ?_))
  rw [mul_comm]
  exact regularForms_mono (hA.le z) (hN t ht s hs)

end IsAffineFamily

end Algebra

section Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

/-- A family of differentials of the function field of an integral scheme over a field, indexed by
the points of the scheme, that is locally constant modulo the differentials regular at each point:
every point `x` has a neighbourhood `W` such that, for all `x'` in `W`, the difference `p x' - p x`
is regular with respect to the local ring at `x'`. -/
@[expose] public def IsLocallyConstantModRegular (p : X → Ω[X.functionField⁄k]) : Prop :=
  ∀ x, ∃ W : X.Opens, x ∈ W ∧ ∀ x' ∈ W, p x' - p x ∈ regularForms (localRings hf x')

/-- The inverse of a nonzero element of a local ring lies in it exactly when the element is a
unit. -/
theorem inv_mem_localRings_iff {x : X} {s : X.presheaf.stalk x} (hs : s ≠ 0) :
    (algebraMap _ X.functionField s)⁻¹ ∈ localRings hf x ↔ IsUnit s := by
  have hs' : algebraMap _ X.functionField s ≠ 0 := by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine IsUnit.of_mul_eq_one t (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
    rw [map_mul, map_one]
    exact (congrArg _ ht).trans (mul_inv_cancel₀ hs')
  · rintro ⟨u, rfl⟩
    refine ⟨((u⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x), ?_⟩
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, u.mul_inv, map_one]

instance isLocalRing_localRings (x : X) : IsLocalRing (localRings hf x) :=
  IsLocalRing.of_surjective' ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict
    (localRings hf x).toSubring fun s ↦ ⟨s, rfl⟩) (by rintro ⟨_, s, rfl⟩; exact ⟨s, rfl⟩)

/-- The logarithmic differential of a unit of a local ring of an integral scheme over a field is
regular with respect to the local ring. -/
public theorem inv_smul_D_mem_regularForms {x : X} {r : X.presheaf.stalk x} (hr : IsUnit r) :
    (algebraMap _ X.functionField r)⁻¹ • D k X.functionField (algebraMap _ X.functionField r) ∈
      regularForms (localRings hf x) :=
  smul_mem_regularForms ((inv_mem_localRings_iff hf hr.ne_zero).mpr hr)
    (D_mem_regularForms ⟨r, rfl⟩)

/-- The functions on a nonempty open subset, as a subalgebra of the function field. -/
noncomputable def sections (U : X.Opens) [Nonempty U] : Subalgebra k X.functionField where
  __ := (X.germToFunctionField U).hom.range
  algebraMap_mem' c := ⟨X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (globalScalarMap f c), by
    rw [hf c]
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) _ _ _⟩

theorem mem_sections {U : X.Opens} [Nonempty U] {g : X.functionField} :
    g ∈ sections hf U ↔ ∃ s : Γ(X, U), X.germToFunctionField U s = g := Iff.rfl

variable {hf} in
/-- A point where a function on an open subset is a unit of the local ring lies in the basic open
subset of the function. -/
theorem mem_basicOpen_of_inv_mem {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) {s : Γ(X, U)}
    (hs : s ≠ 0) (h : (X.germToFunctionField U s)⁻¹ ∈ localRings hf x) : x ∈ X.basicOpen s := by
  rw [X.mem_basicOpen s x hx]
  refine (inv_mem_localRings_iff hf ?_).mp ?_
  · rwa [Ne, map_eq_zero_iff _ (germ_injective_of_isIntegral X x hx)]
  · rwa [X.algebraMap_germ_eq_germToFunctionField hx]

theorem inv_mem_of_mem_basicOpen {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) {s : Γ(X, U)}
    (h : x ∈ X.basicOpen s) : (X.germToFunctionField U s)⁻¹ ∈ localRings hf x := by
  rw [X.mem_basicOpen s x hx] at h
  rw [← X.algebraMap_germ_eq_germToFunctionField hx]
  exact (inv_mem_localRings_iff hf h.ne_zero).mpr h

/-- The functions on an affine open subset and the local rings at its points. -/
theorem isAffineFamily_sections {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    IsAffineFamily (sections hf U) fun x : U ↦ localRings hf (x : X) where
  isLocalRing x := isLocalRing_localRings hf x
  le x := by
    rintro _ ⟨s, rfl⟩
    exact ⟨X.presheaf.germ U x x.2 s, X.algebraMap_germ_eq_germToFunctionField x.2 s⟩
  exists_mul_mem x := by
    rintro _ ⟨g, rfl⟩
    have := hU.isLocalization_stalk x
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (hU.primeIdealOf x).asIdeal.primeCompl g
    have hb : (x : X) ∈ X.basicOpen (b : Γ(X, U)) :=
      (hU.mem_basicOpen_iff_notMem_primeIdealOf x b).mpr b.2
    refine ⟨X.germToFunctionField U b, ⟨b, rfl⟩, ?_, inv_mem_of_mem_basicOpen hf x.2 hb, a, ?_⟩
    · rw [← X.algebraMap_germ_eq_germToFunctionField x.2, Ne, IsFractionRing.to_map_eq_zero_iff]
      exact ((X.mem_basicOpen _ _ x.2).mp hb).ne_zero
    · rw [← X.algebraMap_germ_eq_germToFunctionField x.2,
        ← X.algebraMap_germ_eq_germToFunctionField x.2, ← map_mul]
      exact congrArg _ (IsLocalization.mk'_spec' _ a b).symm
  exists_point I g hg := by
    let φ : Γ(X, U) →+* sections hf U := (X.germToFunctionField U).hom.codRestrict
      (sections hf U).toSubring fun s ↦ ⟨s, rfl⟩
    obtain ⟨g', hg'⟩ : ∃ g', φ g' = g := by
      obtain ⟨g', h⟩ := g.2; exact ⟨g', Subtype.ext h⟩
    have h1 : g' ∉ (I.comap φ).radical := by
      rwa [← Ideal.comap_radical, Ideal.mem_comap, hg']
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at h1
    push Not at h1
    obtain ⟨q, ⟨hIq, hq⟩, hgq⟩ := h1
    let y : PrimeSpectrum Γ(X, U) := ⟨q, hq⟩
    have hyU : hU.fromSpec y ∈ U := by
      have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hy : hU.primeIdealOf ⟨hU.fromSpec y, hyU⟩ = y :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec y, hyU⟩)
    have hmem : ∀ b : Γ(X, U), hU.fromSpec y ∈ X.basicOpen b ↔ b ∉ q := fun b ↦ by
      rw [hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨hU.fromSpec y, hyU⟩ b, hy]
    refine ⟨⟨hU.fromSpec y, hyU⟩, ?_, ?_⟩
    · rw [← hg']
      exact inv_mem_of_mem_basicOpen hf hyU ((hmem g').mpr hgq)
    · intro b hb hb0 hinv
      obtain ⟨b', hb'⟩ : ∃ b', φ b' = b := by
        obtain ⟨b', h⟩ := b.2; exact ⟨b', Subtype.ext h⟩
      rw [← hb'] at hinv hb0
      refine (hmem b').mp (mem_basicOpen_of_inv_mem hyU ?_ hinv) (hIq ?_)
      · rintro rfl; exact hb0 (by simp)
      · rw [Ideal.mem_comap, hb']; exact hb

/-- Near a point of an affine open subset, any open neighbourhood contains the points where some
function is a unit. -/
theorem exists_section_of_mem {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) {W : X.Opens} (hxW : x ∈ W) :
    ∃ g ∈ sections hf U, g ≠ 0 ∧ g⁻¹ ∈ localRings hf x ∧
      ∀ x' ∈ U, g⁻¹ ∈ localRings hf x' → x' ∈ W := by
  obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
  have h0 : g ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hxg
    exact hxg
  refine ⟨X.germToFunctionField U g, ⟨g, rfl⟩, ?_, inv_mem_of_mem_basicOpen hf hx hxg,
    fun x' hx' h ↦ hgW (mem_basicOpen_of_inv_mem hx' h0 h)⟩
  rwa [Ne, map_eq_zero_iff _ (X.germToFunctionField_injective U)]

/-- Homogeneous coordinates `ξ i` of an integral scheme in its function field, with the affine open
subsets where they do not vanish. -/
structure ProjectiveCharts where
  /-- The indices of the coordinates. -/
  ι : Type
  [finite : Finite ι]
  /-- The coordinates. -/
  ξ : ι → X.functionField
  ξ_ne_zero : ∀ i, ξ i ≠ 0
  /-- The open subset where a coordinate does not vanish. -/
  U : ι → X.Opens
  [nonempty_U : ∀ i, Nonempty (U i)]
  isAffineOpen : ∀ i, IsAffineOpen (U i)
  exists_mem : ∀ x, ∃ i, x ∈ U i
  sections_eq : ∀ i, sections hf (U i) = Algebra.adjoin k (Set.range fun j ↦ ξ j / ξ i)
  mem_of_div_mem : ∀ i j x, x ∈ U i → ξ i / ξ j ∈ localRings hf x → x ∈ U j

attribute [local instance] ProjectiveCharts.finite ProjectiveCharts.nonempty_U

variable {hf}

/-- On an affine open subset, a family that is locally constant modulo regular differentials is
constant modulo regular differentials. -/
theorem IsLocallyConstantModRegular.exists_forall_sub_mem {p : X → Ω[X.functionField⁄k]}
    (hp : IsLocallyConstantModRegular hf p) {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ∃ v, ∀ x ∈ U, p x - v ∈ regularForms (localRings hf x) := by
  obtain ⟨v, hv⟩ := (isAffineFamily_sections hf hU).exists_sub_mem_regularForms (fun x ↦ p x)
    fun x ↦ by
      obtain ⟨W, hxW, hW⟩ := hp x
      obtain ⟨g, hg, hg0, hgx, hgW⟩ := exists_section_of_mem hf hU x.2 hxW
      exact ⟨g, hg, hg0, hgx, fun x' hx' ↦ hW x' (hgW x' x'.2 hx')⟩
  exact ⟨v, fun x hx ↦ hv ⟨x, hx⟩⟩

namespace ProjectiveCharts

variable (C : ProjectiveCharts hf)

theorem adjoin_le_localRings {i : C.ι} {x : X} (hx : x ∈ C.U i) :
    Algebra.adjoin k (Set.range fun l ↦ C.ξ l / C.ξ i) ≤ localRings hf x := by
  rw [← C.sections_eq]
  exact (isAffineFamily_sections hf (C.isAffineOpen i)).le ⟨x, hx⟩

/-- The constants that approximate a family on two charts differ, after multiplication by a power of
the ratio of the coordinates, by a differential regular on the first chart. -/
theorem exists_pow_smul_sub_mem {p : X → Ω[X.functionField⁄k]} {v : C.ι → Ω[X.functionField⁄k]}
    (hv : ∀ i, ∀ x ∈ C.U i, p x - v i ∈ regularForms (localRings hf x)) (i j : C.ι) :
    ∃ m : ℕ, (C.ξ j / C.ξ i) ^ m • (v i - v j) ∈
      regularForms (Algebra.adjoin k (Set.range fun l ↦ C.ξ l / C.ξ i)) := by
  have hg : C.ξ j / C.ξ i ∈ sections hf (C.U i) := by
    rw [C.sections_eq]; exact Algebra.subset_adjoin ⟨j, rfl⟩
  obtain ⟨m, hm⟩ := (isAffineFamily_sections hf
    (C.isAffineOpen i)).exists_pow_smul_mem_regularForms hg (v := v i - v j) fun x hx ↦ by
      rw [inv_div] at hx
      have h := sub_mem (hv j x (C.mem_of_div_mem i j x x.2 hx)) (hv i x x.2)
      rwa [sub_sub_sub_cancel_left] at h
  have h := hm m le_rfl
  rw [C.sections_eq] at h
  exact ⟨m, h⟩

end ProjectiveCharts

end Scheme

section Embedding

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ}

/-- The grading of the homogeneous coordinate ring of projective space. -/
local notation "𝒢" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- The image of the degree zero part of the localization at a coordinate under a homomorphism of
algebras to a field is generated by the images of the ratios of the coordinates. -/
theorem exists_apply_eq_iff {K : Type*} [Field K] [Algebra k K] (l : Fin (n + 1))
    (σ : Away 𝒢 (MvPolynomial.X l) →+* K)
    (hσ : ∀ c, σ (algebraMap k (Away 𝒢 (MvPolynomial.X l)) c) = algebraMap k K c)
    (g : K) : (∃ a, σ a = g) ↔
      g ∈ Algebra.adjoin k (Set.range fun j ↦ σ (ProjSpace.ratio k n l j)) := by
  let τ : Away 𝒢 (MvPolynomial.X l) →ₐ[k] K := { σ with commutes' := hσ }
  have h : Algebra.adjoin k (Set.range fun j ↦ σ (ProjSpace.ratio k n l j)) = τ.range := by
    rw [← Algebra.map_top, ← ProjSpace.adjoin_range_ratio k n l, AlgHom.map_adjoin,
      ← Set.range_comp]
    rfl
  rw [h]
  rfl

section LocalRatio

variable (y : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))

/-- The ratio of two homogeneous coordinates in the local ring of projective space at a point where
the denominator does not vanish. -/
noncomputable def localRatio {l : Fin (n + 1)}
    (hl : (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl) (j : Fin (n + 1)) :
    HomogeneousLocalization.AtPrime 𝒢 y.asHomogeneousIdeal.toIdeal :=
  mapId 𝒢 (P := Submonoid.powers (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k))
    (Q := y.asHomogeneousIdeal.toIdeal.primeCompl) (Submonoid.powers_le.mpr hl)
    (ProjSpace.ratio k n l j)

theorem localRatio_val {l : Fin (n + 1)}
    (hl : (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl) (j : Fin (n + 1)) :
    (localRatio y hl j).val = Localization.mk (MvPolynomial.X j)
      (⟨MvPolynomial.X l ^ 1, pow_mem (S := y.asHomogeneousIdeal.toIdeal.primeCompl) hl 1⟩ :
        y.asHomogeneousIdeal.toIdeal.primeCompl) :=
  rfl

theorem localRatio_mul {l m : Fin (n + 1)}
    (hl : (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl)
    (hm : (MvPolynomial.X m : MvPolynomial (Fin (n + 1)) k) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl) (j : Fin (n + 1)) :
    localRatio y hl j * localRatio y hm l = localRatio y hm j := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, localRatio_val, localRatio_val, localRatio_val,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, Submonoid.coe_mul, pow_one]
  ring

theorem isUnit_localRatio_iff {l : Fin (n + 1)}
    (hl : (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl) (j : Fin (n + 1)) :
    IsUnit (localRatio y hl j) ↔ (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) k) ∈
      y.asHomogeneousIdeal.toIdeal.primeCompl := by
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, localRatio_val, Localization.mk_eq_mk',
    IsLocalization.AtPrime.isUnit_mk'_iff _ y.asHomogeneousIdeal.toIdeal]

end LocalRatio

variable {X : Scheme.{u}}
  (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))

/-- The open subset where a homogeneous coordinate does not vanish. -/
noncomputable def chartOpen (l : Fin (n + 1)) : X.Opens :=
  i ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X l)

/-- The homogeneous prime ideal at the image of a point. -/
noncomputable def point (z : X) :
    ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := i z

theorem mem_chartOpen {l : Fin (n + 1)} {z : X} : z ∈ chartOpen i l ↔
    (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k) ∈
      (point i z).asHomogeneousIdeal.toIdeal.primeCompl := Iff.rfl

/-- The map from the degree zero part of the localization at a coordinate to the functions on the
open subset where the coordinate does not vanish. -/
noncomputable def chartMap (l : Fin (n + 1)) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k) →+* Γ(X, chartOpen i l) :=
  (Proj.awayToSection _ _ ≫ i.app _).hom

/-- The map from the local ring of projective space at the image of a point to the local ring at the
point. -/
noncomputable def stalkRatio (z : X) :
    HomogeneousLocalization.AtPrime (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (point i z).asHomogeneousIdeal.toIdeal →+* X.presheaf.stalk z :=
  ((Proj.stalkIso _ (i z)).inv ≫ i.stalkMap z).hom

instance isLocalHom_stalkRatio (z : X) : IsLocalHom (stalkRatio i z) := by
  have : IsLocalHom (Proj.stalkIso 𝒢 (i z)).inv.hom := isLocalHom_of_isIso _
  exact CommRingCat.isLocalHom_comp _ _

theorem germ_chartMap {l : Fin (n + 1)} {z : X} (hz : z ∈ chartOpen i l) (j : Fin (n + 1)) :
    X.presheaf.germ (chartOpen i l) z hz (chartMap i l (ProjSpace.ratio k n l j)) =
      stalkRatio i z (localRatio (point i z) ((mem_chartOpen i).mp hz) j) := by
  refine (i.germ_stalkMap_apply _ z hz _).symm.trans (congrArg (i.stalkMap z) ?_)
  exact ConcreteCategory.congr_hom
    (ProjectiveSpectrum.Proj.awayToSection_germ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (MvPolynomial.X l) (point i z) hz) (ProjSpace.ratio k n l j)

theorem chartMap_surjective [IsClosedImmersion i] (l : Fin (n + 1)) :
    Function.Surjective (chartMap i l) := by
  have h1 : IsIso (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (MvPolynomial.X l)) :=
    inferInstanceAs (IsIso (Proj.basicOpenIsoAway _ _ (ProjSpace.X_mem_one k n l) one_pos).hom)
  have h2 := i.app_surjective _
    (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one k n l) one_pos)
  exact h2.comp (ConcreteCategory.bijective_of_isIso (Proj.awayToSection _ _)).2

theorem isAffineOpen_chartOpen [IsClosedImmersion i] (l : Fin (n + 1)) :
    IsAffineOpen (chartOpen i l) :=
  (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one k n l) one_pos).preimage i

theorem exists_mem_chartOpen (z : X) : ∃ l, z ∈ chartOpen i l := by
  have h : i z ∈ ⨆ j, Proj.basicOpen 𝒢 (MvPolynomial.X j) := by
    rw [Proj.iSup_basicOpen_eq_top 𝒢 _ (ProjSpace.irrelevant_le_span_X k n)]; trivial
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp h
  exact ⟨l, hl⟩

/-- The structure morphism of projective space on the open subset where a coordinate does not
vanish. -/
theorem ι_comp_projToSpec (l : Fin (n + 1)) :
    (Proj.basicOpen 𝒢 (MvPolynomial.X l)).ι ≫ ProjectiveSpace.projToSpec 𝒢 =
      Proj.basicOpenToSpec _ (MvPolynomial.X l) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Away 𝒢 (MvPolynomial.X l)))) := by
  let e := Proj.basicOpenIsoSpec 𝒢 _ (ProjSpace.X_mem_one k n l) one_pos
  let j := Proj.awayι 𝒢 _ (ProjSpace.X_mem_one k n l) one_pos
  have h1 : (Proj.basicOpen 𝒢 (MvPolynomial.X l)).ι = e.hom ≫ j := (e.hom_inv_id_assoc _).symm
  have h2 : j ≫ ProjectiveSpace.projToSpec 𝒢 =
      Spec.map (CommRingCat.ofHom (algebraMap k (Away 𝒢 (MvPolynomial.X l)))) :=
    ProjSpace.awayι_comp_π k n l
  rw [h1, Category.assoc, h2]
  rfl

theorem chartMap_algebraMap (l : Fin (n + 1)) (c : k) :
    chartMap i l (algebraMap k (Away 𝒢 (MvPolynomial.X l)) c) =
      X.presheaf.map (homOfLE le_top : chartOpen i l ⟶ ⊤).op
        (globalScalarMap (i ≫ ProjectiveSpace.projToSpec _) c) := by
  let D := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X l)
  let π := ProjectiveSpace.projToSpec (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
  -- the statement on projective space
  have h : Proj.awayToSection _ (MvPolynomial.X l) (algebraMap k (Away 𝒢 (MvPolynomial.X l)) c) =
      (Proj 𝒢).presheaf.map (homOfLE le_top : D ⟶ ⊤).op (globalScalarMap π c) := by
    have h1 : (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ D.ι.appTop =
        CommRingCat.ofHom (algebraMap k (Away 𝒢 (MvPolynomial.X l))) ≫
          Proj.awayToSection _ (MvPolynomial.X l) ≫ D.topIso.inv := by
      rw [← Scheme.Hom.comp_appTop, ι_comp_projToSpec, Scheme.Hom.comp_appTop,
        ← Scheme.ΓSpecIso_inv_naturality_assoc]
      exact congrArg (CommRingCat.ofHom (algebraMap k (Away 𝒢 (MvPolynomial.X l))) ≫ ·)
        ((Iso.inv_comp_eq _).mpr (Proj.basicOpenToSpec_app_top _ (MvPolynomial.X l)))
    have h2 : D.ι.appTop ≫ D.topIso.hom =
        (Proj 𝒢).presheaf.map (homOfLE le_top : D ⟶ ⊤).op :=
      ((Proj 𝒢).presheaf.map_comp (homOfLE (x := D.ι ''ᵁ ⊤) le_top).op
        (eqToHom D.ι_image_top.symm).op).symm
    have h3 : (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫
        (Proj 𝒢).presheaf.map (homOfLE le_top : D ⟶ ⊤).op =
        CommRingCat.ofHom (algebraMap k (Away 𝒢 (MvPolynomial.X l))) ≫
          Proj.awayToSection _ (MvPolynomial.X l) := by
      rw [← h2, reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]
    exact (ConcreteCategory.congr_hom h3 c).symm
  rw [CurveCohomologyCalculus.globalScalarMap_comp]
  exact (congrArg (i.app D) h).trans (ConcreteCategory.congr_hom
    (i.naturality (homOfLE le_top : D ⟶ ⊤).op) (globalScalarMap π c))

section Integral

variable [IsIntegral X]

theorem genericPoint_mem_chartOpen {l : Fin (n + 1)} {x : X} (hx : x ∈ chartOpen i l) :
    genericPoint X ∈ chartOpen i l :=
  (genericPoint_specializes x).mem_open (chartOpen i l).isOpen hx

/-- The ratio of two homogeneous coordinates as a rational function. -/
noncomputable def ratio {l : Fin (n + 1)} (hl : genericPoint X ∈ chartOpen i l) (j : Fin (n + 1)) :
    X.functionField :=
  stalkRatio i (genericPoint X) (localRatio (point i (genericPoint X)) ((mem_chartOpen i).mp hl) j)

theorem ratio_mul {l m : Fin (n + 1)} (hl : genericPoint X ∈ chartOpen i l)
    (hm : genericPoint X ∈ chartOpen i m) (j : Fin (n + 1)) :
    ratio i hl j * ratio i hm l = ratio i hm j :=
  (map_mul (stalkRatio i (genericPoint X)) _ _).symm.trans (congrArg _ (localRatio_mul _ _ _ j))

theorem ratio_ne_zero_iff {l : Fin (n + 1)} (hl : genericPoint X ∈ chartOpen i l)
    (j : Fin (n + 1)) : ratio i hl j ≠ 0 ↔ genericPoint X ∈ chartOpen i j := by
  rw [mem_chartOpen, ← isUnit_localRatio_iff _ ((mem_chartOpen i).mp hl) j,
    ← isUnit_map_iff (stalkRatio i (genericPoint X))]
  exact (isUnit_iff_ne_zero (G₀ := X.functionField)).symm

/-- The value of a ratio of coordinates as a function on the chart of its denominator. -/
theorem germToFunctionField_chartMap {l : Fin (n + 1)} [Nonempty (chartOpen i l)]
    (hl : genericPoint X ∈ chartOpen i l) (j : Fin (n + 1)) :
    X.germToFunctionField (chartOpen i l) (chartMap i l (ProjSpace.ratio k n l j)) = ratio i hl j :=
  germ_chartMap i hl j

theorem algebraMap_stalkRatio {l : Fin (n + 1)} {x : X} (hx : x ∈ chartOpen i l) (j : Fin (n + 1)) :
    algebraMap _ X.functionField
      (stalkRatio i x (localRatio (point i x) ((mem_chartOpen i).mp hx) j)) =
        ratio i (genericPoint_mem_chartOpen i hx) j := by
  have : Nonempty (chartOpen i l) := ⟨⟨x, hx⟩⟩
  rw [← germ_chartMap i hx j]
  exact (X.algebraMap_germ_eq_germToFunctionField hx _).trans
    (germToFunctionField_chartMap i (genericPoint_mem_chartOpen i hx) j)

variable [Algebra k X.functionField]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap
    (i ≫ ProjectiveSpace.projToSpec (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) c))

/-- The functions on a chart are the polynomials in the ratios of the coordinates. -/
theorem sections_chartOpen [IsClosedImmersion i] {l : Fin (n + 1)} [Nonempty (chartOpen i l)]
    (hl : genericPoint X ∈ chartOpen i l) :
    sections hf (chartOpen i l) = Algebra.adjoin k (Set.range fun j ↦ ratio i hl j) := by
  let σ : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (MvPolynomial.X l : MvPolynomial (Fin (n + 1)) k) →+* X.functionField :=
    (X.germToFunctionField (chartOpen i l)).hom.comp (chartMap i l)
  have hσ : ∀ c, σ (algebraMap k (Away 𝒢 (MvPolynomial.X l)) c) =
      algebraMap k X.functionField c := fun c ↦ by
    rw [hf c]
    refine (congrArg (X.germToFunctionField (chartOpen i l)) (chartMap_algebraMap i l c)).trans ?_
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) _ _ _
  have h1 : (fun j ↦ σ (ProjSpace.ratio k n l j)) = fun j ↦ ratio i hl j :=
    funext fun j ↦ germToFunctionField_chartMap i hl j
  refine SetLike.ext fun g ↦ ?_
  rw [← h1, ← exists_apply_eq_iff l σ hσ g, mem_sections]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨a, rfl⟩ := chartMap_surjective i l s
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨chartMap i l a, rfl⟩

/-- A point of the chart of a coordinate where the ratio of another coordinate to it is a unit lies
in the chart of the other coordinate. -/
theorem mem_chartOpen_of_inv_mem {l j : Fin (n + 1)} {x : X} (hx : x ∈ chartOpen i l)
    (hj : genericPoint X ∈ chartOpen i j)
    (h : (ratio i (genericPoint_mem_chartOpen i hx) j)⁻¹ ∈ localRings hf x) :
    x ∈ chartOpen i j := by
  have h1 := algebraMap_stalkRatio i hx j
  refine (mem_chartOpen i).mpr ((isUnit_localRatio_iff _ ((mem_chartOpen i).mp hx) j).mp ?_)
  rw [← isUnit_map_iff (stalkRatio i x), ← inv_mem_localRings_iff hf, h1]
  · exact h
  · intro h0
    rw [h0, map_zero] at h1
    exact (ratio_ne_zero_iff i (genericPoint_mem_chartOpen i hx) j).mpr hj h1.symm

end Integral

/-- The projective spectrum of the polynomial ring in no variables is empty. -/
theorem isEmpty_proj_zero : IsEmpty (Proj (MvPolynomial.homogeneousSubmodule (Fin 0) k)) := by
  refine ⟨fun y ↦ y.not_irrelevant_le fun p hp ↦ ?_⟩
  have h := (HomogeneousIdeal.mem_irrelevant_iff _ p).mp hp
  have h0 : p ∈ MvPolynomial.homogeneousSubmodule (Fin 0) k 0 := by
    rw [MvPolynomial.eq_C_of_isEmpty p]
    exact MvPolynomial.isHomogeneous_C _ _
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ h0] at h
  rw [h]
  exact zero_mem _

/-- Projective schemes have homogeneous coordinates in their function fields. -/
theorem nonempty_projectiveCharts [IsIntegral X] [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
    (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))
    (projective : ProjectiveSpace.IsProjectiveHom f) : Nonempty (ProjectiveCharts hf) := by
  classical
  obtain ⟨_ | n, i, hi, rfl⟩ := projective
  · exact isEmpty_proj_zero.elim (i (genericPoint X))
  obtain ⟨l₀, hl₀⟩ := exists_mem_chartOpen i (genericPoint X)
  have hr : ∀ (l : {l : Fin (n + 1) // genericPoint X ∈ chartOpen i l}) (j : Fin (n + 1)),
      ratio i hl₀ j / ratio i hl₀ l = ratio i l.2 j := fun l j ↦ by
    rw [div_eq_iff ((ratio_ne_zero_iff i hl₀ l).mpr l.2)]
    exact (ratio_mul i l.2 hl₀ j).symm
  have hne : ∀ l : {l : Fin (n + 1) // genericPoint X ∈ chartOpen i l}, Nonempty (chartOpen i l) :=
    fun l ↦ ⟨⟨_, l.2⟩⟩
  refine ⟨{
    ι := {l : Fin (n + 1) // genericPoint X ∈ chartOpen i l}
    ξ := fun l ↦ ratio i hl₀ l
    ξ_ne_zero := fun l ↦ (ratio_ne_zero_iff i hl₀ l).mpr l.2
    U := fun l ↦ chartOpen i l
    nonempty_U := hne
    isAffineOpen := fun l ↦ isAffineOpen_chartOpen i l
    exists_mem := fun x ↦ ?_
    sections_eq := fun l ↦ ?_
    mem_of_div_mem := fun l j x hx h ↦ ?_ }⟩
  · obtain ⟨l, hl⟩ := exists_mem_chartOpen i x
    exact ⟨⟨l, genericPoint_mem_chartOpen i hl⟩, hl⟩
  · simp only [hr]
    rw [sections_chartOpen i hf l.2]
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨j, rfl⟩
      by_cases hj : genericPoint X ∈ chartOpen i j
      · exact Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩
      · have : ratio i l.2 j = 0 := by
          by_contra h; exact hj ((ratio_ne_zero_iff i l.2 j).mp h)
        dsimp only
        rw [this]; exact zero_mem _
    · rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩
  · refine mem_chartOpen_of_inv_mem i hf hx j.2 ?_
    rwa [← hr l j, inv_div]

end Embedding

section Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

/-- Let `X` be an integral projective scheme over a field `k`, with function field `K`. There is a
number `r` such that, for any `r + 1` families of differentials of `K` over `k`, indexed by the
points of `X`, that are locally constant modulo regular differentials, some combination of the
families with coefficients in `k`, not all zero, is constant modulo the differentials regular at
each point. -/
public theorem exists_nontrivial_combination_of_isProjectiveHom
    (projective : ProjectiveSpace.IsProjectiveHom f) :
    ∃ r : ℕ, ∀ p : Fin (r + 1) → X → Ω[X.functionField⁄k],
      (∀ a, IsLocallyConstantModRegular hf (p a)) →
        ∃ c : Fin (r + 1) → k, c ≠ 0 ∧ ∃ w, ∀ x, ∑ a, c a • p a x - w ∈
          regularForms (localRings hf x) := by
  obtain ⟨C⟩ := nonempty_projectiveCharts hf projective
  have := C.finite
  have := C.nonempty_U
  obtain ⟨r, hr⟩ := exists_nontrivial_combination_of_charts (k := k) C.ξ C.ξ_ne_zero
  refine ⟨r, fun p hp ↦ ?_⟩
  choose v hv using fun a i ↦ (hp a).exists_forall_sub_mem (C.isAffineOpen i)
  obtain ⟨c, hc, w, hw⟩ := hr v fun a ↦ C.exists_pow_smul_sub_mem (hv a)
  refine ⟨c, hc, w, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.exists_mem x
  have h1 := regularForms_mono (C.adjoin_le_localRings hi) (hw i)
  have h2 : ∑ a, c a • p a x - w = ∑ a, c a • (p a x - v a i) + (∑ a, c a • v a i - w) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [h2]
  exact add_mem (sum_mem fun a _ ↦
    (regularForms (localRings hf x)).smul_of_tower_mem (c a) (hv a i x hi)) h1

end Scheme

end MathlibExt.AlgebraicGeometry
