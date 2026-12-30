/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_MvPowerSeries_existsUnique_eq_sum_subst_mul_of_basis_residueField_tensor_
quotient.lean`,
`P2M/Sol/S_MvPowerSeries_existsUnique_eq_sum_subst_mul_of_basis_residueField_tensor_quotient.lean`,
`Theorems/Thm_MvPowerSeries_exists_basis_subst_of_finite_quotient_of_isLocalRing.lean`,
`P2M/Sol/S_MvPowerSeries_exists_basis_subst_of_finite_quotient_of_isLocalRing.lean`,
`Theorems/Thm_MvPowerSeries_eq_of_sum_subst_mul_eq_of_basis_quotient_map_residue.lean`,
`P2M/Sol/S_MvPowerSeries_eq_of_sum_subst_mul_eq_of_basis_quotient_map_residue.lean`,
`Theorems/Thm_MvPowerSeries_exists_eq_sum_subst_mul_of_span_quotient_eq_top.lean`,
`P2M/Sol/S_MvPowerSeries_exists_eq_sum_subst_mul_of_span_quotient_eq_top.lean`,
`Theorems/Thm_MvPowerSeries_finite_flat_exists_basis_substAlgHom_of_finite_quotient.lean`,
`P2M/Sol/S_MvPowerSeries_finite_flat_exists_basis_substAlgHom_of_finite_quotient.lean`,
`Theorems/Thm_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient.lean`,
`P2M/Sol/S_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style. The upstream flatness step,
which goes through miracle flatness for regular local rings, is replaced here
by a freeness argument: power series over a field are Cohen--Macaulay, so a
system of parameters is a regular sequence, and a finite
module on which a sequence generating the maximal ideal is weakly regular is free.
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.Module
import MathlibExt.RingTheory.AdicCompletion.ModuleFinite
import MathlibExt.RingTheory.Depth.CohenMacaulaySystemOfParameters
import MathlibExt.RingTheory.MvPowerSeries.RegularLocalRing
import MathlibExt.RingTheory.MvPowerSeries.Span
import MathlibExt.RingTheory.MvPowerSeries.TensorProductQuotientSpan
import MathlibExt.RingTheory.PowerSeries.RegularLocalRing
import MathlibExt.RingTheory.Regular.FreeOfRegularSequence
import MathlibExt.RingTheory.RegularLocalRing.CohenMacaulay

@[expose] public section

/-!
# Power series as a finite free module over a substituted copy

Let `B` be a Noetherian local ring and `ρ : Fin n → B⟦X₁, …, Xₙ⟧` have zero constant
terms, with some power of every variable in `(ρ)` and `B⟦X⟧ ⧸ (ρ)` finite over `B`.
Then every power series `f` is uniquely `∑ⱼ subst ρ (cⱼ) * bⱼ`, where the `bⱼ` lift a
basis of the fiber `k ⊗[B] (B⟦X⟧ ⧸ (ρ))` over the residue field `k` of `B`.
-/

universe u

namespace MvPowerSeries.SubstBasisAux

/- Proof outline. Existence (`exists_eq_sum_subst_mul_of_span_quotient_eq_top`) lifts surjectivity
modulo `(X)` by completeness in the `(X)`-adic topology (`surjective_of_mkQ_comp_surjective`).
Uniqueness (`eq_of_sum_subst_mul_eq_of_basis_quotient_map_residue`) reduces to the residue field
by a dévissage on the ideals of coefficients (`eq_zero_of_sum_subst_mul_eq_zero_of_residue`). Over a
field `k`, `k⟦X⟧` is Cohen–Macaulay, so the parameters form a regular sequence and `k⟦X⟧`, viewed
over itself through the substitution, is free, and lifts of a basis of `k⟦X⟧ ⧸ (g)` are linearly
independent (`eq_zero_of_sum_subst_mul_eq_zero_field`). -/

private theorem ofList_ofFn {A : Type*} [CommRing A] {d : ℕ} (g : Fin d → A) :
    Ideal.ofList (List.ofFn g) = Ideal.span (Set.range g) := by
  rw [Ideal.ofList]
  congr 1
  ext f
  simp [List.mem_ofFn, eq_comm]

-- `A` as an algebra over itself through a ring endomorphism `φ`: the module structures
-- over a substituted copy are all of this form.
private def Tgt {A : Type u} [CommRing A] (_φ : A →+* A) : Type u := A

private noncomputable local instance {A : Type u} [CommRing A] (φ : A →+* A) :
    CommRing (Tgt φ) :=
  inferInstanceAs (CommRing A)

private def toTgt {A : Type u} [CommRing A] (φ : A →+* A) : A →+* Tgt φ := φ

private noncomputable local instance {A : Type u} [CommRing A] (φ : A →+* A) :
    Algebra A (Tgt φ) :=
  (toTgt φ).toAlgebra

private noncomputable def ofT {A : Type u} [CommRing A] (φ : A →+* A) : Tgt φ ≃+* A :=
  RingEquiv.refl _

private theorem ofT_algebraMap {A : Type u} [CommRing A] (φ : A →+* A) (r : A) :
    ofT φ (algebraMap A (Tgt φ) r) = φ r := rfl

private theorem ofT_smul {A : Type u} [CommRing A] (φ : A →+* A) (r : A) (t : Tgt φ) :
    ofT φ (r • t) = φ r * ofT φ t := by
  rw [Algebra.smul_def, map_mul, ofT_algebraMap]

private theorem ringKrullDim_mvPowerSeries_fin (k : Type u) [Field k] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) k) = n := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) k).toRingEquiv,
      ringKrullDim_eq_zero_of_field]
    simp
  | succ n ih =>
    have := IsRegularLocalRing.mvPowerSeries_fin k n
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv k n).toRingEquiv,
      PowerSeries.ringKrullDim_powerSeries, ih]
    push_cast
    rfl

private theorem span_range_X_eq_maximalIdeal (k : Type u) [Field k] (d : ℕ) :
    Ideal.span (Set.range (X : Fin d → MvPowerSeries (Fin d) k)) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) k) := by
  ext f
  rw [span_range_X_eq_ker_constantCoeff, RingHom.mem_ker, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

private theorem isRegular_ofFn_of_finite_quotient {k : Type u} [Field k] {d : ℕ}
    (g : Fin d → MvPowerSeries (Fin d) k) (hg : ∀ i, constantCoeff (g i) = 0)
    (hfin : Module.Finite k (MvPowerSeries (Fin d) k ⧸ Ideal.span (Set.range g))) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin d) k) (List.ofFn g) := by
  have := IsRegularLocalRing.mvPowerSeries_fin k d
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (constantCoeff (σ := Fin d) (R := k)) :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hg)
  have : Nontrivial (MvPowerSeries (Fin d) k ⧸ Ideal.span (Set.range g)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top _) hle)
  have : IsArtinianRing (MvPowerSeries (Fin d) k ⧸ Ideal.span (Set.range g)) :=
    IsArtinianRing.of_finite k _
  refine IsLocalRing.isRegular_of_systemOfParameters (IsRegularLocalRing.depth_eq_ringKrullDim _)
    (ringKrullDim_mvPowerSeries_fin k d) (List.ofFn g) (by simp) ?_ ?_
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, hg i]
    exact not_isUnit_zero
  · rw [ofList_ofFn]
    exact (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance

-- Existence: if `B` is Noetherian, `ρ` has zero constant terms and the classes of the `b j` span
-- `B⟦X⟧ ⧸ (ρ)` over `B`, every power series is `∑ j, subst ρ (c j) * b j`.
private theorem exists_eq_sum_subst_mul_of_span_quotient_eq_top
    {B : Type u} [CommRing B] [IsNoetherianRing B] {n d : ℕ} (ρ : Fin n → MvPowerSeries (Fin n) B)
    (hρ0 : ∀ i, MvPowerSeries.constantCoeff (ρ i) = 0)
    (b : Fin d → MvPowerSeries (Fin n) B)
    (hgen : Submodule.span B (Set.range (fun j => Ideal.Quotient.mk (Ideal.span (Set.range ρ))
        (b j))) = ⊤)
    (f : MvPowerSeries (Fin n) B) :
    ∃ c : Fin d → MvPowerSeries (Fin n) B, f = ∑ j, MvPowerSeries.subst ρ (c j) * b j := by
  classical
  set I : Ideal (MvPowerSeries (Fin n) B) := Ideal.span
      (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) B)) with hI
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hρ0
  let φ : MvPowerSeries (Fin n) B →+* MvPowerSeries (Fin n) B :=
    (MvPowerSeries.substAlgHom hsub : MvPowerSeries (Fin n) B →ₐ[B] _).toRingHom
  have hφ : ∀ g, φ g = MvPowerSeries.subst ρ g := fun g => by
    change (MvPowerSeries.substAlgHom hsub) g = _
    rw [← MvPowerSeries.coe_substAlgHom hsub]
  let e : Tgt φ ≃+* MvPowerSeries (Fin n) B := ofT φ
  have he_smul : ∀ (r : MvPowerSeries (Fin n) B) (t : Tgt φ),
      e (r • t) = MvPowerSeries.subst ρ r * e t := fun r t => by
    rw [← hφ]
    exact ofT_smul φ r t
  have hmapI : ∀ k : ℕ, ∀ c ∈ I ^ k, MvPowerSeries.subst ρ c ∈ I ^ k := by
    intro k c hc
    have h1 : I.map φ ≤ I := by
      rw [hI, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hφ, MvPowerSeries.subst_X hsub]
      exact (span_range_X_eq_ker_constantCoeff n).ge (RingHom.mem_ker.mpr (hρ0 i))
    have h2 : (I ^ k).map φ ≤ I ^ k := by rw [Ideal.map_pow]; exact Ideal.pow_right_mono h1 k
    have h3 := h2 (Ideal.mem_map_of_mem φ hc)
    rwa [hφ] at h3
  have hsmul_le : ∀ (k : ℕ) (z : Tgt φ),
      z ∈ I ^ k • (⊤ : Submodule (MvPowerSeries (Fin n) B) (Tgt φ)) → e z ∈ I ^ k := by
    intro k z hz
    induction hz using Submodule.smul_induction_on' with
    | smul r hr y _ =>
      rw [he_smul]
      exact Ideal.mul_mem_right _ _ (hmapI k r hr)
    | add x hx y hy ihx ihy =>
      rw [map_add]
      exact Ideal.add_mem _ ihx ihy
  have : IsHausdorff I (Tgt φ) := ⟨fun z hz => by
    refine e.injective ((IsHausdorff.haus' (I := I) (e z) fun N => ?_).trans (map_zero e).symm)
    have h := hz N
    rw [SModEq.sub_mem, sub_zero] at h
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    exact hsmul_le N z h⟩
  have hρI : ∀ w ∈ Ideal.span (Set.range ρ),
      e.symm w ∈ I • (⊤ : Submodule (MvPowerSeries (Fin n) B) (Tgt φ)) := by
    intro w hw
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : e.symm (g i * ρ i) =
        (MvPowerSeries.X i : MvPowerSeries (Fin n) B) • e.symm (g i) := by
      apply e.injective
      rw [he_smul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        MvPowerSeries.subst_X hsub, mul_comm]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top
  have hsC : ∀ c : B, MvPowerSeries.subst ρ (MvPowerSeries.C c : MvPowerSeries (Fin n) B) =
      MvPowerSeries.C c := fun c => by
    rw [← MvPowerSeries.coe_substAlgHom hsub, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
  have hgen' : ∀ z : Tgt φ, ∃ a : Fin d → MvPowerSeries (Fin n) B,
      z - ∑ j, a j • e.symm (b j) ∈ I • (⊤ : Submodule (MvPowerSeries (Fin n) B) (Tgt φ)) := by
    intro z
    have hmem : Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (e z) ∈ Submodule.span B
        (Set.range fun j => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (b j)) := by
      rw [hgen]; exact Submodule.mem_top
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hmem
    refine ⟨fun j => (MvPowerSeries.C (β j) : MvPowerSeries (Fin n) B), ?_⟩
    have hdiff : e z - ∑ j, (MvPowerSeries.C (β j) : MvPowerSeries (Fin n) B) *
        b j ∈ Ideal.span (Set.range ρ) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hβ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : Ideal.Quotient.mkₐ B (Ideal.span (Set.range ρ))
          ((MvPowerSeries.C (β j) : MvPowerSeries (Fin n) B) * b j) =
          β j • Ideal.Quotient.mkₐ B (Ideal.span (Set.range ρ)) (b j) := by
        rw [← MvPowerSeries.smul_eq_C_mul, map_smul]
      simpa only [Ideal.Quotient.mkₐ_eq_mk] using hj.symm
    have : z - ∑ j, (MvPowerSeries.C (β j) : MvPowerSeries (Fin n) B) • e.symm (b j) =
        e.symm (e z - ∑ j, (MvPowerSeries.C (β j) : MvPowerSeries (Fin n) B) * b j) := by
      apply e.injective
      simp only [map_sub, map_sum, he_smul, RingEquiv.apply_symm_apply, hsC]
    rw [this]
    exact hρI _ hdiff
  have : IsAdicComplete I (Fin d → MvPowerSeries (Fin n) B) := IsAdicComplete.of_module_finite I
  obtain ⟨c, hc⟩ := surjective_of_mkQ_comp_surjective (I := I)
    (f := Fintype.linearCombination _ fun j => e.symm (b j))
    ((Submodule.mkQ_surjective _).forall.mpr fun z =>
      (hgen' z).imp fun _ hz => ((Submodule.Quotient.eq _).mpr hz).symm) (e.symm f)
  rw [Fintype.linearCombination_apply] at hc
  refine ⟨c, ?_⟩
  have := congrArg e hc.symm
  simpa only [map_sum, he_smul, RingEquiv.apply_symm_apply] using this

section Residue

open MvPowerSeries IsLocalRing
open scoped TensorProduct

/-- Let `R` be a commutative local ring with residue field `k` and maximal ideal `𝔪`, and `M` an
`R`-module. For a finite family `v` in `M` and coefficients `c` in `R`, the combination
`∑ᵢ c̄ᵢ • (1 ⊗ vᵢ)` vanishes in `k ⊗[R] M`, where `c̄ᵢ` is the residue of `cᵢ`, if and only if
`∑ᵢ cᵢ • vᵢ` lies in `𝔪 • M`. -/
private theorem sum_residue_smul_tmul_eq_zero_iff {R M ι : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] (c : ι → R) (v : ι → M) :
    ∑ i, residue R (c i) • ((1 : ResidueField R) ⊗ₜ[R] v i) = 0 ↔
      ∑ i, c i • v i ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker, map_sum]
  simp only [map_smul, TensorProduct.mk_apply]
  rfl

section Devissage

variable {B : Type*} [CommRing B]

section CoeffIn

variable {σ : Type*}

private def CoeffIn (I : Ideal B) (f : MvPowerSeries σ B) : Prop := ∀ d : σ →₀ ℕ, coeff d f ∈ I

private theorem CoeffIn.top (f : MvPowerSeries σ B) : CoeffIn ⊤ f := fun _ => Submodule.mem_top

private theorem CoeffIn.sum {I : Ideal B} {κ : Type*} (s : Finset κ) {f : κ → MvPowerSeries σ B}
    (hf : ∀ l ∈ s, CoeffIn I (f l)) : CoeffIn I (∑ l ∈ s, f l) := fun d => by
  rw [map_sum]; exact I.sum_mem fun l hl => hf l hl d

private theorem CoeffIn.smul_mem {I J : Ideal B} {r : B} (hr : r ∈ J) {f : MvPowerSeries σ B}
    (hf : CoeffIn I f) :
    CoeffIn (J * I) (r • f) :=
  fun d => by rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_mul hr (hf d)

private theorem coeffIn_maximalIdeal_iff [IsLocalRing B] (f : MvPowerSeries σ B) :
    CoeffIn (maximalIdeal B) f ↔ map (residue B) f = 0 := by
  rw [MvPowerSeries.ext_iff]
  refine forall_congr' fun d => ?_
  rw [coeff_map, coeff_zero, residue_eq_zero_iff]

private theorem eq_zero_of_forall_coeffIn_pow [IsNoetherianRing B] [IsLocalRing B]
    (f : MvPowerSeries σ B)
    (h : ∀ j : ℕ, CoeffIn (maximalIdeal B ^ j) f) : f = 0 := by
  ext d
  rw [coeff_zero]
  have hmem : coeff d f ∈ ⨅ j : ℕ, maximalIdeal B ^ j := Ideal.mem_iInf.mpr fun j => h j d
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top,
      Ideal.mem_bot] at hmem

end CoeffIn

private theorem exists_minimal_generators [IsNoetherianRing B] [IsLocalRing B] (I : Ideal B) :
    ∃ (s : ℕ) (b : Fin s → B), Ideal.span (Set.range b) = I ∧
      ∀ c : Fin s → B, ∑ l, c l * b l ∈ maximalIdeal B * I → ∀ l, c l ∈ maximalIdeal B := by
  let β := Module.finBasis (ResidueField B) (ResidueField B ⊗[B] I)
  choose b hb using fun j => TensorProduct.mk_surjective B I _ residue_surjective (β j)
  refine ⟨_, fun j => b j, ?_, fun c hc l => ?_⟩
  · have h := congrArg (Submodule.map I.subtype) (span_eq_top_of_tmul_eq_basis b β hb)
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
  · have h : ∑ l, c l • b l ∈ maximalIdeal B • (⊤ : Submodule B I) := by
      rw [Submodule.mem_smul_top_iff]
      simpa using hc
    rw [← sum_residue_smul_tmul_eq_zero_iff] at h
    simp only [← TensorProduct.mk_apply, hb] at h
    exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp β.linearIndependent _ h l)

section SumSubst

variable [IsNoetherianRing B] [IsLocalRing B] {σ τ ι : Type*} [Finite σ] [Fintype ι]

private theorem eq_zero_of_sum_subst_mul_eq_zero_of_residue
    {a : σ → MvPowerSeries τ B} (ha0 : ∀ s, constantCoeff (a s) = 0) (e : ι → MvPowerSeries τ B)
    (hres : ∀ w : ι → MvPowerSeries σ (ResidueField B),
      ∑ i, subst (fun s => map (residue B) (a s)) (w i) * map (residue B) (e i) = 0 → w = 0)
    (c : ι → MvPowerSeries σ B) (hc : ∑ i, subst a (c i) * e i = 0) : c = 0 := by
  classical
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  let Ψ : (ι → MvPowerSeries σ B) →ₗ[B] MvPowerSeries τ B :=
    ∑ i, (LinearMap.mulRight B (e i)).comp ((substAlgHom ha).toLinearMap.comp (LinearMap.proj i))
  have hΨ : ∀ w : ι → MvPowerSeries σ B, Ψ w = ∑ i, subst a (w i) * e i := by
    intro w
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      AlgHom.toLinearMap_apply, substAlgHom_apply, LinearMap.mulRight_apply]
  have hΨres : ∀ w : ι → MvPowerSeries σ B,
      CoeffIn (maximalIdeal B) (Ψ w) → ∀ i, CoeffIn (maximalIdeal B) (w i) := by
    intro w hw i
    rw [coeffIn_maximalIdeal_iff] at hw ⊢
    rw [hΨ, map_sum] at hw
    simp only [map_mul, map_subst ha] at hw
    exact congrFun (hres (fun i => map (residue B) (w i)) hw) i
  have main : ∀ t : ℕ, ∀ i, CoeffIn (maximalIdeal B ^ t) (c i) := by
    intro t
    induction t with
    | zero => intro i; rw [pow_zero, Ideal.one_eq_top]; exact CoeffIn.top _
    | succ t ih =>
      obtain ⟨s, g, hgI, hgind⟩ := exists_minimal_generators (maximalIdeal B ^ t)
      have hgl : ∀ l, g l ∈ maximalIdeal B ^ t := fun l => by
        rw [← hgI]; exact Ideal.subset_span ⟨l, rfl⟩
      have hdec : ∀ (i : ι) (d : σ →₀ ℕ), ∃ γ : Fin s → B, ∑ l, γ l • g l = coeff d (c i) := by
        intro i d
        have h := ih i d
        rw [← hgI] at h
        exact (Submodule.mem_span_range_iff_exists_fun B).mp h
      choose γ hγ using hdec
      let w : Fin s → ι → MvPowerSeries σ B := fun l i => fun d => γ i d l
      have hw : ∀ l i (d : σ →₀ ℕ), coeff d (w l i) = γ i d l := fun _ _ _ => rfl
      have hcw : c = ∑ l, g l • w l := by
        funext i; ext d
        rw [← hγ i d, Finset.sum_apply, map_sum]
        simp only [Pi.smul_apply, map_smul, hw, smul_eq_mul, mul_comm]
      have hsum : ∑ l, g l • Ψ (w l) = 0 := by
        have : Ψ c = 0 := by rw [hΨ]; exact hc
        rw [← this, hcw, map_sum]
        simp only [map_smul]
      have hwm : ∀ l, CoeffIn (maximalIdeal B) (Ψ (w l)) := by
        intro l d
        have h1 : ∑ l, coeff d (Ψ (w l)) * g l ∈ maximalIdeal B * maximalIdeal B ^ t := by
          have h2 : ∑ l, coeff d (Ψ (w l)) * g l = coeff d (∑ l, g l • Ψ (w l)) := by
            rw [map_sum]
            simp only [map_smul, smul_eq_mul, mul_comm]
          rw [h2, hsum, map_zero]
          exact Ideal.zero_mem _
        exact hgind _ h1 l
      intro i
      rw [congrFun hcw i, Finset.sum_apply, pow_succ]
      refine CoeffIn.sum _ fun l _ => ?_
      rw [Pi.smul_apply]
      exact CoeffIn.smul_mem (hgl l) (hΨres _ (hwm l) i)
  funext i
  exact eq_zero_of_forall_coeffIn_pow _ fun t => main t i

end SumSubst

end Devissage

section FieldCase

-- Over a field `k`, `k⟦X⟧` viewed over itself through the substitution is finite and free, so
-- lifts of a basis of `k⟦X⟧ ⧸ (g)` are linearly independent over the substituted copy.
private theorem eq_zero_of_sum_subst_mul_eq_zero_field {k : Type u} [Field k] {n d : ℕ}
    (g : Fin n → MvPowerSeries (Fin n) k) (hg : ∀ i, constantCoeff (g i) = 0)
    (e : Fin d → MvPowerSeries (Fin n) k)
    (β : Module.Basis (Fin d) k (MvPowerSeries (Fin n) k ⧸ Ideal.span (Set.range g)))
    (hβ : ∀ j, β j = Ideal.Quotient.mk (Ideal.span (Set.range g)) (e j))
    (w : Fin d → MvPowerSeries (Fin n) k) (hw : ∑ j, subst g (w j) * e j = 0) : w = 0 := by
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg
  let S := MvPowerSeries (Fin n) k
  let φ : S →+* S := (substAlgHom (R := k) hgs).toRingHom
  have hφ : ∀ x, φ x = subst g x := fun x => substAlgHom_apply hgs x
  have hφX : ⇑φ ∘ X = g := funext fun i => (hφ _).trans (subst_X hgs i)
  let T := Tgt φ
  let ε : T ≃+* S := ofT φ
  let v : Fin d → T := fun j => ε.symm (e j)
  have hv : ∀ c : Fin d → S, ε (∑ j, c j • v j) = ∑ j, φ (c j) * e j := fun c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => ofT_smul φ _ _
  have hfin : Module.Finite S T := by
    refine .of_surjective (Fintype.linearCombination S v) fun t => ?_
    obtain ⟨c, hc⟩ := exists_eq_sum_subst_mul_of_span_quotient_eq_top g hg e
      (by simpa only [← hβ] using β.span_eq) (ε t)
    exact ⟨c, ε.injective (by simp only [Fintype.linearCombination_apply, hv, hφ, hc])⟩
  have := IsRegularLocalRing.mvPowerSeries_fin k n
  have hfree : Module.Free S T := by
    refine Module.free_of_isWeaklyRegular_of_span_eq_maximalIdeal (List.ofFn X)
      ((ofList_ofFn _).trans (span_range_X_eq_maximalIdeal k n)) T ?_
    rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff T T, List.map_ofFn]
    exact hφX ▸ (isRegular_ofFn_of_finite_quotient g hg (.of_basis β)).toIsWeaklyRegular
  have hφm : ∀ r ∈ maximalIdeal S, φ r ∈ Ideal.span (Set.range g) := fun r hr => by
    rw [← span_range_X_eq_maximalIdeal] at hr
    simpa only [Ideal.map_span, ← Set.range_comp, hφX] using Ideal.mem_map_of_mem φ hr
  have hφmod : ∀ r y, Ideal.Quotient.mk (Ideal.span (Set.range g)) (φ r * y) =
      constantCoeff r • Ideal.Quotient.mk (Ideal.span (Set.range g)) y := fun r y => by
    have hr : r - C (constantCoeff r) ∈ maximalIdeal S := by
      rw [← span_range_X_eq_maximalIdeal, span_range_X_eq_ker_constantCoeff, RingHom.mem_ker,
        map_sub, constantCoeff_C, sub_self]
    have hC : φ (C (constantCoeff r)) = C (constantCoeff r) := (substAlgHom hgs).commutes _
    rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
      smul_eq_C_mul, ← sub_mul, ← hC, ← map_sub]
    exact Ideal.mul_mem_right _ _ (hφm _ hr)
  have hli : LinearIndependent S v := by
    refine Module.IsLocalRing.linearIndependent_of_flat v
      (Fintype.linearIndependent_iff.mpr fun l hl i => ?_)
    choose c hc using fun i => residue_surjective (l i)
    simp only [← hc, Function.comp_apply, TensorProduct.mk_apply] at hl
    have hmem : ε (∑ j, c j • v j) ∈ Ideal.span (Set.range g) := by
      refine Submodule.smul_induction_on (p := fun t => ε t ∈ Ideal.span (Set.range g))
        ((sum_residue_smul_tmul_eq_zero_iff c v).mp hl) (fun r hr t _ => ?_) fun x y hx hy => ?_
      · exact (ofT_smul φ r t).symm ▸ Ideal.mul_mem_right _ _ (hφm r hr)
      · exact (map_add ε x y).symm ▸ Ideal.add_mem _ hx hy
    rw [hv, ← Ideal.Quotient.eq_zero_iff_mem, map_sum] at hmem
    simp only [hφmod, ← hβ] at hmem
    rw [← hc i, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff,
      Fintype.linearIndependent_iff.mp β.linearIndependent _ hmem i]
    exact not_isUnit_zero
  exact funext (Fintype.linearIndependent_iff.mp hli w
    (ε.injective (by simp only [hv, hφ, hw, map_zero])))

end FieldCase

-- Uniqueness: if the residues of the `b j` form a basis of `k⟦X⟧ ⧸ (ρ)` over the residue field
-- `k`, the coefficients of `∑ j, subst ρ (c j) * b j` are unique.
private theorem eq_of_sum_subst_mul_eq_of_basis_quotient_map_residue
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {n d : ℕ}
    (ρ : Fin n → MvPowerSeries (Fin n) B) (hρ0 : ∀ i, MvPowerSeries.constantCoeff (ρ i) = 0)
    (b : Fin d → MvPowerSeries (Fin n) B)
    (β : Module.Basis (Fin d) (IsLocalRing.ResidueField B)
      (MvPowerSeries (Fin n) (IsLocalRing.ResidueField B) ⧸
        Ideal.span (Set.range fun i => MvPowerSeries.map (IsLocalRing.residue B) (ρ i))))
    (hβ : ∀ j, β j = Ideal.Quotient.mk
      (Ideal.span (Set.range fun i => MvPowerSeries.map (IsLocalRing.residue B) (ρ i)))
      (MvPowerSeries.map (IsLocalRing.residue B) (b j)))
    (c c' : Fin d → MvPowerSeries (Fin n) B)
    (h : ∑ j, MvPowerSeries.subst ρ (c j) * b j = ∑ j, MvPowerSeries.subst ρ (c' j) * b j) :
        c = c' := by
  have hρ : MvPowerSeries.HasSubst ρ := MvPowerSeries.hasSubst_of_constantCoeff_zero hρ0
  have h0 : ∑ j, MvPowerSeries.subst ρ ((c - c') j) * b j = 0 := by
    simp only [Pi.sub_apply, MvPowerSeries.subst_sub hρ, sub_mul, Finset.sum_sub_distrib, h,
        sub_self]
  have hres : ∀ w : Fin d → MvPowerSeries (Fin n) (ResidueField B),
      ∑ i, subst (fun s => map (residue B) (ρ s)) (w i) * map (residue B) (b i) = 0 → w = 0 :=
    fun w hw => eq_zero_of_sum_subst_mul_eq_zero_field (fun i => map (residue B) (ρ i))
      (fun i => by rw [constantCoeff_map, hρ0, map_zero]) (fun j => map (residue B) (b j)) β hβ w hw
  exact sub_eq_zero.mp (eq_zero_of_sum_subst_mul_eq_zero_of_residue hρ0 b hres (c - c') h0)

end Residue

end MvPowerSeries.SubstBasisAux

open scoped TensorProduct

namespace MvPowerSeries

/-- Let `B` be a Noetherian local ring with residue field `k`, and let
`ρ : Fin n → B⟦X⟧` have zero constant coefficients, with some power of every variable
in the ideal `(ρ)` and `B⟦X⟧ ⧸ (ρ)` finite over `B`. If the images of `b₁, …, b_d`
form a `k`-basis of `k ⊗[B] (B⟦X⟧ ⧸ (ρ))`, then every power series `f` is uniquely
`∑ⱼ subst ρ (cⱼ) * bⱼ`. -/
public theorem existsUnique_eq_sum_subst_mul_of_basis_residueField_tensor_quotient
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {n d : ℕ}
    (ρ : Fin n → MvPowerSeries (Fin n) B)
    (hρ0 : ∀ i, MvPowerSeries.constantCoeff (ρ i) = 0)
    (hN : ∃ N : ℕ, ∀ i : Fin n,
      (MvPowerSeries.X i : MvPowerSeries (Fin n) B) ^ N ∈ Ideal.span (Set.range ρ))
    (hfin : Module.Finite B (MvPowerSeries (Fin n) B ⧸ Ideal.span (Set.range ρ)))
    (b : Fin d → MvPowerSeries (Fin n) B)
    (β : Module.Basis (Fin d) (IsLocalRing.ResidueField B)
      (TensorProduct B (IsLocalRing.ResidueField B)
        (MvPowerSeries (Fin n) B ⧸ Ideal.span (Set.range ρ))))
    (hb : ∀ j, β j = TensorProduct.tmul B (1 : IsLocalRing.ResidueField B)
      (Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (b j)))
    (f : MvPowerSeries (Fin n) B) :
    ∃! c : Fin d → MvPowerSeries (Fin n) B, f = ∑ j, MvPowerSeries.subst ρ (c j) * b j := by
  classical
  have := hfin
  have hgen : Submodule.span B
      (Set.range (fun j => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (b j))) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis (R := B)
      (f := fun j => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (b j)) β (fun j => (hb j).symm)
  obtain ⟨e, he⟩ := MvPowerSeries.exists_algEquiv_tensorProduct_quotient_span_map_of_X_pow_mem
    (S := IsLocalRing.ResidueField B) ρ hN
  let β' : Module.Basis (Fin d) (IsLocalRing.ResidueField B)
      (MvPowerSeries (Fin n) (IsLocalRing.ResidueField B) ⧸
        Ideal.span (Set.range fun i => MvPowerSeries.map (IsLocalRing.residue B) (ρ i))) :=
    β.map e.toLinearEquiv
  have hβ' : ∀ j, β' j = Ideal.Quotient.mk
      (Ideal.span (Set.range fun i => MvPowerSeries.map (IsLocalRing.residue B) (ρ i)))
      (MvPowerSeries.map (IsLocalRing.residue B) (b j)) := by
    intro j
    change e.toLinearEquiv (β j) = _
    rw [hb j, AlgEquiv.toLinearEquiv_apply, he, one_smul]
    rfl
  obtain ⟨c, hc⟩ := SubstBasisAux.exists_eq_sum_subst_mul_of_span_quotient_eq_top ρ hρ0 b hgen f
  refine ⟨c, hc, fun c' hc' => ?_⟩
  exact SubstBasisAux.eq_of_sum_subst_mul_eq_of_basis_quotient_map_residue ρ hρ0 b β' hβ' c' c
    (hc' ▸ hc ▸ rfl)

/-- Let `B` be a Noetherian local ring and let `ρ : Fin n → B⟦X⟧` have zero constant
coefficients, with some power of every variable in the ideal `(ρ)` and `B⟦X⟧ ⧸ (ρ)`
finite over `B`. Then there are finitely many power series `b₁, …, b_d` such that
every power series `f` is uniquely `∑ⱼ subst ρ (cⱼ) * bⱼ`. -/
public theorem exists_basis_subst_of_finite_quotient_of_isLocalRing
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {n : ℕ}
    (ρ : Fin n → MvPowerSeries (Fin n) B)
    (hρ0 : ∀ i, MvPowerSeries.constantCoeff (ρ i) = 0)
    (hN : ∃ N : ℕ, ∀ i : Fin n,
      (MvPowerSeries.X i : MvPowerSeries (Fin n) B) ^ N ∈ Ideal.span (Set.range ρ))
    (hfin : Module.Finite B (MvPowerSeries (Fin n) B ⧸ Ideal.span (Set.range ρ))) :
    ∃ (d : ℕ) (b : Fin d → MvPowerSeries (Fin n) B),
      ∀ f : MvPowerSeries (Fin n) B,
        ∃! c : Fin d → MvPowerSeries (Fin n) B, f = ∑ j, MvPowerSeries.subst ρ (c j) * b j := by
  classical
  let C := MvPowerSeries (Fin n) B ⧸ Ideal.span (Set.range ρ)
  let k := IsLocalRing.ResidueField B
  have : Module.Finite B C := hfin
  have : Module.Free k (k ⊗[B] C) := Module.Free.of_divisionRing k (k ⊗[B] C)
  have : Module.Finite k (k ⊗[B] C) := Module.Finite.base_change B k C
  let β := Module.finBasis k (k ⊗[B] C)
  have hs : Function.Surjective (TensorProduct.mk B k C 1) := by
    rw [← LinearMap.range_eq_top, ← Submodule.map_top]
    exact IsLocalRing.map_tensorProduct_mk_eq_top.2 rfl
  choose x hx using fun j => hs (β j)
  choose b hb using fun j => Ideal.Quotient.mk_surjective (x j)
  refine ⟨Module.finrank k (k ⊗[B] C), b, fun f => ?_⟩
  exact existsUnique_eq_sum_subst_mul_of_basis_residueField_tensor_quotient ρ hρ0 hN hfin b β
    (fun j => by rw [hb j]; exact (hx j).symm) f

end MvPowerSeries
