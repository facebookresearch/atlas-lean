/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Common extensions of valued fields

Two extensions of a valued field embed, compatibly with the valuations, in a common valued field.
-/

public section

open TensorProduct IsLocalRing

universe u v w

namespace ValuationSubring

private theorem flat_of_injective {A B : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [IsDomain B] [Algebra A B] (h : Function.Injective (algebraMap A B)) :
    Module.Flat A B := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 h
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

private theorem comap_eq_of_le {L E : Type*} [Field L] [Field E] {V : ValuationSubring L}
    {Ω : ValuationSubring E} (i : L →+* E) (h : ∀ x ∈ V, i x ∈ Ω)
    (h' : ∀ x ∈ V.nonunits, i x ∈ Ω.nonunits) : Ω.comap i = V := by
  ext x
  refine ⟨fun hx ↦ by_contra fun hxV ↦ ?_, h x⟩
  have hx0 : x ≠ 0 := fun h ↦ hxV (h ▸ V.zero_mem)
  have := h' _ (V.inv_mem_nonunits_iff.2 (.inr hxV))
  rw [map_inv₀, Ω.inv_mem_nonunits_iff, map_eq_zero] at this
  exact this.elim hx0 fun h ↦ h hx

/-- Every valuation subring of a field is the trace of one on any larger field. -/
theorem exists_comap_eq {L E : Type*} [Field L] [Field E] (V : ValuationSubring L) (i : L →+* E) :
    ∃ Ω : ValuationSubring E, Ω.comap i = V := by
  let f : V →+* E := i.comp V.subtype
  have hf : Function.Injective f := i.injective.comp Subtype.val_injective
  have hne : (maximalIdeal V).map f.rangeRestrict ≠ ⊤ := by
    intro htop
    have := Ideal.comap_map_of_surjective' f.rangeRestrict f.rangeRestrict_surjective
      (maximalIdeal V)
    rw [htop, Ideal.comap_top, RingHom.ker_rangeRestrict, (RingHom.injective_iff_ker_eq_bot f).1 hf,
      sup_bot_eq] at this
    exact Ideal.IsPrime.ne_top' this.symm
  obtain ⟨Ω, hΩ, hΩ'⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
  refine ⟨Ω, comap_eq_of_le i (fun x hx ↦ hΩ ⟨⟨x, hx⟩, rfl⟩) fun x hx ↦ ?_⟩
  obtain ⟨hxV, hx⟩ := V.mem_nonunits_iff_exists_mem_maximalIdeal.1 hx
  exact hΩ' ⟨f.rangeRestrict ⟨x, hxV⟩, Ideal.mem_map_of_mem _ hx, rfl⟩

private theorem isLocalHom_of_comap {K L : Type*} [Field K] [Field L] {A : ValuationSubring K}
    {V : ValuationSubring L} (φ : K →+* L) (h : ∀ x, φ x ∈ V → x ∈ A) (f : A →+* V)
    (hf : ∀ x, (f x : L) = φ x) : IsLocalHom f := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hy' : φ x * y = 1 := by simpa [hf] using congr(($hy : L))
  have hx0 : (x : K) ≠ 0 := fun h0 ↦ by simp [h0] at hy'
  have hx' : (x : K)⁻¹ ∈ A := h _ (by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hy']
    exact y.2)
  exact .of_mul_eq_one ⟨_, hx'⟩ (Subtype.ext (mul_inv_cancel₀ hx0))

private theorem exists_common_residueField {A : Type u} {V : Type v} {W : Type w} [CommRing A]
    [IsLocalRing A] [CommRing V] [IsLocalRing V] [CommRing W] [IsLocalRing W] (f : A →+* V)
    (g : A →+* W) [IsLocalHom f] [IsLocalHom g] :
    ∃ (F : Type max v w) (_ : Field F) (r : V →+* F) (s : W →+* F), r.comp f = s.comp g ∧
      RingHom.ker r = maximalIdeal V ∧ RingHom.ker s = maximalIdeal W := by
  let := (ResidueField.map f).toAlgebra
  let := (ResidueField.map g).toAlgebra
  have : Nontrivial (ResidueField V ⊗[ResidueField A] ResidueField W) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _
      (RingHom.injective _) (RingHom.injective _)
  obtain ⟨n, hn⟩ := Ideal.exists_maximal (ResidueField V ⊗[ResidueField A] ResidueField W)
  let := Ideal.Quotient.field n
  let r := (Ideal.Quotient.mk n).comp
    (Algebra.TensorProduct.includeLeftRingHom : ResidueField V →+* _)
  let s := (Ideal.Quotient.mk n).comp
    (Algebra.TensorProduct.includeRight : ResidueField W →ₐ[ResidueField A] _).toRingHom
  refine ⟨_, inferInstance, r.comp (residue V), s.comp (residue W), ?_, ?_, ?_⟩
  · ext x
    exact congrArg (Ideal.Quotient.mk n) (Algebra.TensorProduct.algebraMap_apply' (residue A x))
  · rw [RingHom.ker_comp_of_injective _ r.injective, ker_residue]
  · rw [RingHom.ker_comp_of_injective _ s.injective, ker_residue]

private theorem exists_pushout {A : Type u} {V : Type v} {W : Type w} [CommRing A] [IsDomain A]
    [ValuationRing A] [CommRing V] [IsDomain V] [IsLocalRing V] [CommRing W] [IsDomain W]
    [IsLocalRing W] (f : A →+* V) (g : A →+* W) [IsLocalHom f] [IsLocalHom g]
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (T : Type max v w) (_ : CommRing T) (a : V →+* T) (b : W →+* T) (n : Ideal T), n.IsPrime ∧
      a.comp f = b.comp g ∧ n.comap a = maximalIdeal V ∧ n.comap b = maximalIdeal W ∧
      (∀ x ≠ 0, a x ∈ nonZeroDivisors T) ∧ ∀ x ≠ 0, b x ∈ nonZeroDivisors T := by
  obtain ⟨F, _, r, s, hrs, hr, hs⟩ := exists_common_residueField f g
  let := f.toAlgebra
  let := g.toAlgebra
  let := (r.comp f).toAlgebra
  have : Module.Flat A V := flat_of_injective hf
  have : Module.Flat A W := flat_of_injective hg
  let ρ : V ⊗[A] W →ₐ[A] F := Algebra.TensorProduct.lift ⟨r, fun _ ↦ rfl⟩
    ⟨s, fun x ↦ (congr($hrs x)).symm⟩ fun _ _ ↦ .all _ _
  refine ⟨V ⊗[A] W, inferInstance, Algebra.TensorProduct.includeLeftRingHom,
    (Algebra.TensorProduct.includeRight : W →ₐ[A] V ⊗[A] W).toRingHom, RingHom.ker ρ,
    RingHom.ker_isPrime ρ, ?_, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · ext x
    exact Algebra.TensorProduct.algebraMap_apply' x
  · rw [← hr]
    ext x
    simp [ρ, RingHom.mem_ker]
  · rw [← hs]
    ext x
    simp [ρ, RingHom.mem_ker]
  · have h : LinearMap.mulLeft A (x ⊗ₜ[A] (1 : W)) = (LinearMap.mulLeft A x).rTensor W :=
      TensorProduct.ext' fun y z ↦ by simp
    refine mem_nonZeroDivisors_iff_left.2 fun z hz ↦
      Module.Flat.rTensor_preserves_injective_linearMap (M := W) (LinearMap.mulLeft A x)
        (mul_right_injective₀ hx) ?_
    rw [← h, map_zero]
    exact hz
  · have h : LinearMap.mulLeft A ((1 : V) ⊗ₜ[A] x) = (LinearMap.mulLeft A x).lTensor V :=
      TensorProduct.ext' fun y z ↦ by simp
    refine mem_nonZeroDivisors_iff_left.2 fun z hz ↦
      Module.Flat.lTensor_preserves_injective_linearMap (M := V) (LinearMap.mulLeft A x)
        (mul_right_injective₀ hx) ?_
    rw [← h, map_zero]
    exact hz

-- If valuation subrings `V` of `L` and `W` of `M` have the same trace on a common subfield `K`,
-- then `L` and `M` embed over `K` in a field with a valuation subring whose traces on `L` and `M`
-- are `V` and `W`.
/-- Valuation subrings of `L` and `M` with the same trace on `K` have a common extension. -/
theorem exists_common_extension {K : Type u} {L : Type v} {M : Type w} [Field K] [Field L]
    [Field M] [Algebra K L] [Algebra K M] (V : ValuationSubring L) (W : ValuationSubring M)
    (h : V.comap (algebraMap K L) = W.comap (algebraMap K M)) :
    ∃ (E : Type max v w) (_ : Field E) (i : L →+* E) (j : M →+* E) (Ω : ValuationSubring E),
      i.comp (algebraMap K L) = j.comp (algebraMap K M) ∧ Ω.comap i = V ∧ Ω.comap j = W := by
  let A := V.comap (algebraMap K L)
  let f : A →+* V := ((algebraMap K L).comp A.subtype).codRestrict V.toSubring fun x ↦ x.2
  let g : A →+* W := ((algebraMap K M).comp A.subtype).codRestrict W.toSubring
    fun x ↦ (h.le x.2 :)
  have : IsLocalHom f := isLocalHom_of_comap (algebraMap K L) (fun _ hx ↦ hx) f fun _ ↦ rfl
  have : IsLocalHom g := isLocalHom_of_comap (algebraMap K M) (fun _ hx ↦ h.ge hx) g fun _ ↦ rfl
  obtain ⟨T, _, a, b, n, hn, hab, ha, hb, ha', hb'⟩ := exists_pushout f g
    (fun x y hxy ↦ Subtype.ext ((algebraMap K L).injective congr(($hxy : L))))
    (fun x y hxy ↦ Subtype.ext ((algebraMap K M).injective congr(($hxy : M))))
  obtain ⟨q, hq, hqn⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ n)
  have : q.IsPrime := hq.1.1
  let φ : T →+* FractionRing (T ⧸ q) := (algebraMap _ _).comp (Ideal.Quotient.mk q)
  have hφ : RingHom.ker φ = q := by
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _), Ideal.mk_ker]
  have hq' (x : T) (hx : φ x = 0) : x ∉ nonZeroDivisors T :=
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (hφ.le hx) hq
  have ha'' : Function.Injective (φ.comp a) := (injective_iff_map_eq_zero _).2 fun x hx ↦
    by_contra fun hx0 ↦ hq' _ hx (ha' x hx0)
  have hb'' : Function.Injective (φ.comp b) := (injective_iff_map_eq_zero _).2 fun x hx ↦
    by_contra fun hx0 ↦ hq' _ hx (hb' x hx0)
  let i : L →+* FractionRing (T ⧸ q) := IsFractionRing.lift ha''
  let j : M →+* FractionRing (T ⧸ q) := IsFractionRing.lift hb''
  have hi (x : V) : i x = φ (a x) := IsFractionRing.lift_algebraMap ha'' x
  have hj (x : W) : j x = φ (b x) := IsFractionRing.lift_algebraMap hb'' x
  have hne : n.map φ.rangeRestrict ≠ ⊤ := by
    intro htop
    have := Ideal.comap_map_of_surjective' φ.rangeRestrict φ.rangeRestrict_surjective n
    rw [htop, Ideal.comap_top, RingHom.ker_rangeRestrict, hφ, sup_eq_left.2 hqn] at this
    exact hn.ne_top this.symm
  obtain ⟨Ω, hΩ, hΩ'⟩ := Ideal.image_subset_nonunits_valuationSubring _ hne
  have hΩa (x : T) : φ x ∈ Ω := hΩ ⟨x, rfl⟩
  have hΩn (x : T) (hx : x ∈ n) : φ x ∈ Ω.nonunits :=
    hΩ' ⟨φ.rangeRestrict x, Ideal.mem_map_of_mem _ hx, rfl⟩
  refine ⟨_, inferInstance, i, j, Ω, ?_, comap_eq_of_le i ?_ ?_, comap_eq_of_le j ?_ ?_⟩
  · refine IsFractionRing.ringHom_ext (A := A) fun x ↦ ?_
    exact (hi (f x)).trans (congr(φ ($hab x)).trans (hj (g x)).symm)
  · exact fun x hx ↦ hi ⟨x, hx⟩ ▸ hΩa _
  · intro x hx
    obtain ⟨hxV, hx⟩ := V.mem_nonunits_iff_exists_mem_maximalIdeal.1 hx
    exact hi ⟨x, hxV⟩ ▸ hΩn _ (ha.ge hx)
  · exact fun x hx ↦ hj ⟨x, hx⟩ ▸ hΩa _
  · intro x hx
    obtain ⟨hxV, hx⟩ := W.mem_nonunits_iff_exists_mem_maximalIdeal.1 hx
    exact hj ⟨x, hxV⟩ ▸ hΩn _ (hb.ge hx)

end ValuationSubring
