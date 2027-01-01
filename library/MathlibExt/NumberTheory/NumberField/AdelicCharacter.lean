/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`P2M/Sol/S_NumberField_AdelicFourier_norm_apply_eq_one_of_isGlobalAddChar.lean`,
`P2M/Sol/S_NumberField_AdelicFourier_mem_range_algebraMap_of_forall_apply_mul_eq_one.lean`,
`P2M/Sol/S_NumberField_AdeleRing_finite_setOf_algebraMap_mem_of_isCompact.lean` and
`P2M/Sol/S_NumberField_AdeleRing_compactSpace_quotient_principalSubgroup.lean`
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
removed and the names restated in Mathlib style.
-/

module

public import MathlibExt.NumberTheory.NumberField.GlobalAddChar
public import MathlibExt.NumberTheory.NumberField.AdelicBox
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.RingTheory.ClassGroup.Basic
public import MathlibExt.NumberTheory.NumberField.FiniteAdeleDensity

open IsDedekindDomain NumberField MeasureTheory AutomorphicForm Filter Topology
open NumberField.mixedEmbedding
open NumberField.InfinitePlace NumberField.InfiniteAdeleRing
open scoped Pointwise

noncomputable section

namespace NumberField
namespace AdelicFourier

variable (F : Type*) [Field F] [NumberField F]

local notation "𝔸" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F (AdeleRing (𝓞 F) F)

theorem exists_norm_apply_le_of_isGlobalAddChar {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) :
    ∃ M : ℝ, ∀ x : 𝔸, ‖ψ x‖ ≤ M := by
  obtain ⟨C, hC, hsub⟩ := AdelicBox.exists_isCompact_adelicBox_subset F
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hψ.continuous.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨k, hk⟩ := (AdelicBox.existsUnique_algebraMap_add_mem_adelicBox F x).exists
  have hkx : ψ (ι k + x) = ψ x := by
    rw [AddChar.map_add_eq_mul, hψ.principalInvariant k, one_mul]
  rw [← hkx]
  exact hM _ (hsub hk)

theorem norm_apply_le_one_of_bounded {ψ : AddChar 𝔸 ℂ} {M : ℝ} (hM : ∀ x : 𝔸, ‖ψ x‖ ≤ M)
    (x : 𝔸) : ‖ψ x‖ ≤ 1 := by
  by_contra h
  have h1 : 1 < ‖ψ x‖ := lt_of_not_ge h
  have hpow : ∀ n : ℕ, ‖ψ x‖ ^ n ≤ M := fun n => by
    rw [← norm_pow, ← AddChar.map_nsmul_eq_pow]
    exact hM _
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually (eventually_gt_atTop M)).exists
  exact absurd (hpow n) (not_le.mpr hn)

theorem norm_apply_eq_one_of_isGlobalAddChar_impl {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) (x : 𝔸) :
    ‖ψ x‖ = 1 := by
  obtain ⟨M, hM⟩ := exists_norm_apply_le_of_isGlobalAddChar F hψ
  refine le_antisymm (norm_apply_le_one_of_bounded F hM x) ?_
  have hneg : ‖ψ (-x)‖ ≤ 1 := norm_apply_le_one_of_bounded F hM (-x)
  have hprod : ‖ψ (-x)‖ * ‖ψ x‖ = 1 := by
    rw [← norm_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, norm_one]
  calc (1 : ℝ) = ‖ψ (-x)‖ * ‖ψ x‖ := hprod.symm
    _ ≤ 1 * ‖ψ x‖ := mul_le_mul_of_nonneg_right hneg (norm_nonneg _)
    _ = ‖ψ x‖ := one_mul _

def toCircleAddChar {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) : AddChar 𝔸 Circle where
  toFun x := ⟨ψ x, mem_sphere_zero_iff_norm.2 (norm_apply_eq_one_of_isGlobalAddChar_impl F hψ x)⟩
  map_zero_eq_one' := by
    ext
    simp only [AddChar.map_zero_eq_one]
    rfl
  map_add_eq_mul' a b := by
    ext
    simp only [AddChar.map_add_eq_mul]
    rfl

theorem coe_toCircleAddChar_apply {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) (x : 𝔸) :
    ((toCircleAddChar F hψ x : Circle) : ℂ) = ψ x := rfl

theorem exists_compAddChar_eq_of_isGlobalAddChar_impl {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) :
    ∃ e : AddChar 𝔸 Circle, Circle.coeHom.compAddChar e = ψ :=
  ⟨toCircleAddChar F hψ, by ext x; rfl⟩


example : ∀ {ψ : AddChar 𝔸 ℂ} (_ : IsGlobalAddChar F ψ) (x : 𝔸), ‖ψ x‖ = 1 :=
  fun hψ x => norm_apply_eq_one_of_isGlobalAddChar_impl F hψ x
example : ∀ {ψ : AddChar 𝔸 ℂ} (_ : IsGlobalAddChar F ψ),
    ∃ e : AddChar 𝔸 Circle, Circle.coeHom.compAddChar e = ψ :=
  fun hψ => exists_compAddChar_eq_of_isGlobalAddChar_impl F hψ

end NumberField.AdelicFourier

end

public theorem NumberField.AdelicFourier.norm_apply_eq_one_of_isGlobalAddChar
    (F : Type*) [Field F] [NumberField F]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : AutomorphicForm.IsGlobalAddChar F ψ)
    (x : AdeleRing (𝓞 F) F) :
    ‖ψ x‖ = 1 :=
  NumberField.AdelicFourier.norm_apply_eq_one_of_isGlobalAddChar_impl F hψ x

noncomputable section


namespace NumberField
namespace AdelicR2

lemma eq_one_of_forall_pow_norm_sub_one_le {u : ℂ} (h : ∀ n : ℕ, ‖u ^ n - 1‖ ≤ 2⁻¹) :
    u = 1 := by
  have key : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖u - 1‖ ≤ ‖u ^ (2 ^ j) - 1‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 : u ^ (2 ^ (j + 1)) - 1 = (u ^ (2 ^ j) - 1) * (u ^ (2 ^ j) + 1) := by
        rw [pow_succ, pow_mul]
        ring
      have hplus : (3 / 2 : ℝ) ≤ ‖u ^ (2 ^ j) + 1‖ := by
        have : (2 : ℝ) - ‖u ^ (2 ^ j) - 1‖ ≤ ‖u ^ (2 ^ j) + 1‖ := by
          have := norm_sub_norm_le (2 : ℂ) (1 - u ^ (2 ^ j))
          have h2' : (2 : ℂ) - (1 - u ^ (2 ^ j)) = u ^ (2 ^ j) + 1 := by ring
          simpa [h2', norm_sub_rev] using this
        linarith [h (2 ^ j)]
      calc (3 / 2 : ℝ) ^ (j + 1) * ‖u - 1‖
          = (3 / 2) * ((3 / 2 : ℝ) ^ j * ‖u - 1‖) := by ring
        _ ≤ (3 / 2) * ‖u ^ (2 ^ j) - 1‖ := by
            have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
            exact mul_le_mul_of_nonneg_left ih h32
        _ ≤ ‖u ^ (2 ^ j) + 1‖ * ‖u ^ (2 ^ j) - 1‖ :=
            mul_le_mul_of_nonneg_right hplus (norm_nonneg _)
        _ = ‖u ^ (2 ^ j) - 1‖ * ‖u ^ (2 ^ j) + 1‖ := mul_comm _ _
        _ = ‖u ^ (2 ^ (j + 1)) - 1‖ := by rw [← norm_mul, ← h2]
  by_contra hne
  have hd : 0 < ‖u - 1‖ := by
    simpa [norm_pos_iff, sub_eq_zero] using hne
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((2 : ℝ)⁻¹ / ‖u - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 : (3 / 2 : ℝ) ^ j * ‖u - 1‖ ≤ 2⁻¹ := (key j).trans (h _)
  have h2 : (2 : ℝ)⁻¹ < (3 / 2 : ℝ) ^ j * ‖u - 1‖ := by
    rw [div_lt_iff₀ hd] at hj
    linarith
  linarith

end NumberField.AdelicR2


noncomputable section

namespace NumberField
namespace AdelicR2Slices

variable {F : Type*} [Field F] [NumberField F]

local notation "𝔸" => AdeleRing (RingOfIntegers F) F
local notation "𝔸f" => FiniteAdeleRing (RingOfIntegers F) F
local notation "𝔸i" => InfiniteAdeleRing F

open Classical in
def archSingle (w : InfinitePlace F) (s : w.Completion) : 𝔸i := Pi.single w s

open Classical in
def finSingle (v : HeightOneSpectrum (RingOfIntegers F)) (t : v.adicCompletion F) : 𝔸f :=
  RestrictedProduct.single
    (fun u : HeightOneSpectrum (RingOfIntegers F) => u.adicCompletionIntegers F) v t

def archSlice (w : InfinitePlace F) (s : w.Completion) : 𝔸 := (archSingle w s, 0)

def finSlice (v : HeightOneSpectrum (RingOfIntegers F)) (t : v.adicCompletion F) : 𝔸 :=
  (0, finSingle v t)

omit [NumberField F] in
open Classical in
theorem mul_archSingle (y1 : 𝔸i) (w : InfinitePlace F) (s : w.Completion) :
    y1 * archSingle w s = archSingle w (y1 w * s) :=
  (Pi.single_mul_right s).symm

open Classical in
theorem mul_finSingle (y2 : 𝔸f) (v : HeightOneSpectrum (RingOfIntegers F))
    (t : v.adicCompletion F) :
    y2 * finSingle v t = finSingle v (y2 v * t) := by
  unfold finSingle
  have h := RestrictedProduct.single_mul
    (A := fun u : HeightOneSpectrum (RingOfIntegers F) => u.adicCompletionIntegers F) v t y2
  exact (mul_comm _ _).trans (h.symm.trans (congrArg
    (RestrictedProduct.single
      (fun u : HeightOneSpectrum (RingOfIntegers F) => u.adicCompletionIntegers F) v)
    (mul_comm t (y2 v))))

theorem mul_archSlice (y : 𝔸) (w : InfinitePlace F) (s : w.Completion) :
    y * archSlice w s = archSlice w (y.1 w * s) := by
  unfold archSlice
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_mul]
    exact mul_archSingle y.1 w s
  · rw [Prod.snd_mul]
    exact mul_zero _

theorem mul_finSlice (y : 𝔸) (v : HeightOneSpectrum (RingOfIntegers F))
    (t : v.adicCompletion F) :
    y * finSlice v t = finSlice v (y.2 v * t) := by
  unfold finSlice
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_mul]
    exact mul_zero _
  · rw [Prod.snd_mul]
    exact mul_finSingle y.2 v t

theorem forall_archSlice_eq_one {ψ : AddChar 𝔸 ℂ} {y : 𝔸}
    (hy : ∀ x : 𝔸, ψ (y * x) = 1) {w : InfinitePlace F} (hw : y.1 w ≠ 0)
    (s : w.Completion) : ψ (archSlice w s) = 1 := by
  have h := hy (archSlice w ((y.1 w)⁻¹ * s))
  rwa [mul_archSlice, ← mul_assoc, mul_inv_cancel₀ hw, one_mul] at h

theorem forall_finSlice_eq_one {ψ : AddChar 𝔸 ℂ} {y : 𝔸}
    (hy : ∀ x : 𝔸, ψ (y * x) = 1) {v : HeightOneSpectrum (RingOfIntegers F)}
    (hv : y.2 v ≠ 0) (t : v.adicCompletion F) : ψ (finSlice v t) = 1 := by
  have h := hy (finSlice v ((y.2 v)⁻¹ * t))
  rwa [mul_finSlice, ← mul_assoc, mul_inv_cancel₀ hv, one_mul] at h

theorem nonzero_arch_or_fin {y : 𝔸} (hy : y ≠ 0) :
    (∃ w : InfinitePlace F, y.1 w ≠ 0) ∨
      (∃ v : HeightOneSpectrum (RingOfIntegers F), y.2 v ≠ 0) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  apply hy
  refine Prod.ext ?_ ?_
  · funext w; exact h1 w
  · ext v : 1; exact h2 v

end NumberField.AdelicR2Slices

open scoped nonZeroDivisors Classical ENNReal NNReal

noncomputable section

namespace NumberField
namespace AdelicR2Mesh

variable (F : Type*) [Field F] [NumberField F]

local notation "E" => mixedSpace F

def latticeB := fractionalIdealLatticeBasis F (1 : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ)

def latticeC : ℝ := ∑ i, ‖latticeB F i‖

theorem latticeC_nonneg : 0 ≤ latticeC F :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

variable {F}

omit [NumberField F] in
theorem normAtPlace_mixedEmbedding_mul (w : InfinitePlace F) (η : F) (x : E) :
    normAtPlace w (mixedEmbedding F η * x) = w η * normAtPlace w x := by
  rw [map_mul, normAtPlace_apply]

theorem normAtPlace_le_norm (w : InfinitePlace F) (x : E) : normAtPlace w x ≤ ‖x‖ := by
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw]
    exact (norm_le_pi_norm x.1 ⟨w, hw⟩).trans (norm_fst_le x)
  · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp hw)]
    exact (norm_le_pi_norm x.2 _).trans (norm_snd_le x)

theorem exists_mem_sub_normAtPlace_lt (J : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ)
    {η : F} (hηJ : η ∈ (J : FractionalIdeal (RingOfIntegers F)⁰ F)) (hη0 : η ≠ 0)
    {δ : ℝ} (T : Set (InfinitePlace F))
    (hsmall : ∀ w : InfinitePlace F, w ∉ T → w η < δ) (z : E) :
    ∃ a ∈ (J : FractionalIdeal (RingOfIntegers F)⁰ F),
      ∀ w : InfinitePlace F, w ∉ T →
        normAtPlace w (z - mixedEmbedding F a) < δ * (latticeC F + 1) := by
  set z' : E := mixedEmbedding F η⁻¹ * z with hz'
  set q := ZSpan.floor (latticeB F) z' with hq

  have hqmem : (q : E) ∈ mixedEmbedding F ''
      ((1 : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
        FractionalIdeal (RingOfIntegers F)⁰ F) := by
    rw [← mem_span_fractionalIdealLatticeBasis]
    exact SetLike.coe_mem q
  obtain ⟨b, hb1, hqb⟩ := hqmem
  rw [Units.val_one] at hb1
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).mp (SetLike.mem_coe.mp hb1)

  refine ⟨η * b, ?_, ?_⟩
  · have hmem : η * b = c • η := by rw [Algebra.smul_def, ← hc, mul_comm]
    rw [hmem, ← FractionalIdeal.mem_coe]
    rw [← FractionalIdeal.mem_coe] at hηJ
    exact Submodule.smul_mem _ c hηJ
  · intro w hw

    have hid : z - mixedEmbedding F (η * b)
        = mixedEmbedding F η * ZSpan.fract (latticeB F) z' := by
      calc z - mixedEmbedding F (η * b)
          = mixedEmbedding F η * z' - mixedEmbedding F η * (q : E) := by
            rw [hz', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hη0, map_one, one_mul,
              map_mul, hqb]
        _ = mixedEmbedding F η * (z' - (q : E)) := by ring
        _ = mixedEmbedding F η * ZSpan.fract (latticeB F) z' := by
            rw [ZSpan.fract_apply, hq]
    rw [hid, normAtPlace_mixedEmbedding_mul]
    have h1 : normAtPlace w (ZSpan.fract (latticeB F) z') ≤ latticeC F :=
      (normAtPlace_le_norm w _).trans (ZSpan.norm_fract_le (latticeB F) z')
    calc w η * normAtPlace w (ZSpan.fract (latticeB F) z')
        ≤ w η * (latticeC F + 1) := by
          refine mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (apply_nonneg w η)
      _ < δ * (latticeC F + 1) := by
          refine mul_lt_mul_of_pos_right (hsmall w hw) ?_
          linarith [latticeC_nonneg F]

theorem exists_ne_zero_small_off (J : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ)
    (w₀ : InfinitePlace F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ (J : FractionalIdeal (RingOfIntegers F)⁰ F), η ≠ 0 ∧
      ∀ w : InfinitePlace F, w ≠ w₀ → w η < δ := by
  obtain ⟨g, hg, hgB⟩ := adjust_f F (f := fun _ => δ.toNNReal) (w₁ := w₀)
    ((minkowskiBound F J).toNNReal + 1) fun _ _ => (Real.toNNReal_pos.mpr hδ).ne'
  have hvol : minkowskiBound F J < volume (convexBodyLT F g) := by
    rw [convexBodyLT_volume, hgB]
    calc minkowskiBound F J < ((minkowskiBound F J).toNNReal + 1 : ℝ≥0) := by
          rw [ENNReal.coe_add, ENNReal.coe_toNNReal (minkowskiBound_lt_top F J).ne]
          exact ENNReal.lt_add_right (minkowskiBound_lt_top F J).ne one_ne_zero
      _ ≤ _ := le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor F)
  obtain ⟨a, haJ, ha0, hbound⟩ := exists_ne_zero_mem_ideal_lt F J hvol
  refine ⟨a, haJ, ha0, fun w hw => ?_⟩
  have hb := hbound w
  rwa [hg w hw, Real.coe_toNNReal _ hδ.le] at hb

theorem exists_mem_sub_normAtPlace_lt_off (J : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ)
    (w₀ : InfinitePlace F) (z : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ (J : FractionalIdeal (RingOfIntegers F)⁰ F),
      ∀ w : InfinitePlace F, w ≠ w₀ → normAtPlace w (z - mixedEmbedding F a) < ε := by
  have hC : 0 < latticeC F + 1 := by linarith [latticeC_nonneg F]
  obtain ⟨η, hηJ, hη0, hsmall⟩ := exists_ne_zero_small_off J w₀ (div_pos hε hC)
  obtain ⟨a, haJ, hclose⟩ := exists_mem_sub_normAtPlace_lt J hηJ hη0 {w₀}
    (fun w hw => hsmall w (by simpa using hw)) z
  refine ⟨a, haJ, fun w hw => ?_⟩
  have h := hclose w (by simpa using hw)
  rwa [div_mul_cancel₀ _ hC.ne'] at h

theorem exists_mem_sub_normAtPlace_lt_all (J : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ)
    {δ : ℝ} (hδ : 0 < δ)
    (hvol : minkowskiBound F J < volume (convexBodyLT F (fun _ => δ.toNNReal)))
    (z : E) :
    ∃ a ∈ (J : FractionalIdeal (RingOfIntegers F)⁰ F),
      ∀ w : InfinitePlace F, normAtPlace w (z - mixedEmbedding F a) < δ * (latticeC F + 1) := by
  obtain ⟨η, hηJ, hη0, hbound⟩ := exists_ne_zero_mem_ideal_lt F J hvol
  have hsmall : ∀ w : InfinitePlace F, w ∉ (∅ : Set (InfinitePlace F)) → w η < δ := by
    intro w _
    have hb := hbound w
    rwa [Real.coe_toNNReal _ hδ.le] at hb
  obtain ⟨a, haJ, hclose⟩ := exists_mem_sub_normAtPlace_lt J hηJ hη0 ∅ hsmall z
  exact ⟨a, haJ, fun w => hclose w (Set.notMem_empty w)⟩

end NumberField.AdelicR2Mesh

namespace NumberField
namespace AdelicR2General

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {F : Type*} [Field F] [NumberField F]

local notation "𝔸" => AdeleRing (NumberField.RingOfIntegers F) F
local notation "𝔸f" => FiniteAdeleRing (NumberField.RingOfIntegers F) F
local notation "𝔸i" => InfiniteAdeleRing F

private lemma exists_pow_subset_of_mem_nhds
    {v : HeightOneSpectrum (NumberField.RingOfIntegers F)}
    {t : Set (v.adicCompletionIntegers F)} (ht : t ∈ nhds 0) :
    ∃ k : ℕ, ∀ (y : v.adicCompletion F) (hy : y ∈ v.adicCompletionIntegers F),
      Valued.v y ≤ exp (-(k : ℤ)) → (⟨y, hy⟩ : v.adicCompletionIntegers F) ∈ t := by
  obtain ⟨u, hu, hut⟩ := (mem_nhds_subtype _ _ _).mp ht
  have h0 : ((0 : v.adicCompletionIntegers F) : v.adicCompletion F) = 0 := rfl
  rw [h0] at hu
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hu
  have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
    (γ.isUnit.map MonoidWithZeroHom.ValueGroup₀.embedding).ne_zero
  obtain ⟨k, hk⟩ := exists_exp_neg_natCast_lt hγ0
  refine ⟨k, fun y hy hle => hut (hγ ?_)⟩
  simp only [Set.mem_ofPred_eq]
  show Valued.v.restrict y < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt hle hk

theorem exists_level_smul_integral_subset {U : Set 𝔸f} (hU : U ∈ nhds (0 : 𝔸f)) :
    ∃ N : NumberField.RingOfIntegers F, N ≠ 0 ∧ ∀ r : 𝔸f,
      (∀ v, r v ∈ v.adicCompletionIntegers F) →
      algebraMap F 𝔸f (algebraMap (NumberField.RingOfIntegers F) F N) * r ∈ U := by
  classical
  have hAopen : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers F),
      IsOpen ((v.adicCompletionIntegers F : Set (v.adicCompletion F))) := fun v =>
    Valued.isOpen_valuationSubring _
  set sm := RestrictedProduct.structureMap
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers F) => w.adicCompletion F)
      (fun w : HeightOneSpectrum (NumberField.RingOfIntegers F) =>
        (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
      Filter.cofinite with hsmdef
  have hsm0 : sm 0 = (0 : 𝔸f) := by
    ext w
    rfl
  have hV : sm ⁻¹' U ∈ nhds 0 := by
    have hc : Continuous sm :=
      (RestrictedProduct.isOpenEmbedding_structureMap hAopen).continuous
    have := hc.continuousAt (x := 0)
    exact this.preimage_mem_nhds (by rwa [hsm0])
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hV
  choose k hk using fun v : HeightOneSpectrum (NumberField.RingOfIntegers F) =>
    exists_pow_subset_of_mem_nhds (ht v)
  choose π hπmem hπne using fun v : HeightOneSpectrum (NumberField.RingOfIntegers F) =>
    Submodule.ne_bot_iff _ |>.mp v.ne_bot
  set N := ∏ v ∈ hIfin.toFinset, π v ^ k v with hNdef
  have hN0 : N ≠ 0 := by
    rw [hNdef]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hπne v)
  refine ⟨N, hN0, fun r hr => ?_⟩
  have hNval : ∀ v ∈ hIfin.toFinset, v.intValuation N ≤ exp (-(k v : ℤ)) := by
    intro v hv
    rw [v.intValuation_le_pow_iff_mem]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hv) (Ideal.pow_mem_pow (hπmem v) _)
  set Nbar : F := algebraMap (NumberField.RingOfIntegers F) F N with hNbar
  have hmem : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers F),
      algebraMap F (v.adicCompletion F) Nbar * r v ∈ v.adicCompletionIntegers F := by
    intro v
    refine mul_mem ?_ (hr v)
    exact AdelicBox.algebraMap_mem_adicCompletionIntegers _ F v N
  set g : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers F),
      ((v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
    fun v => ⟨algebraMap F (v.adicCompletion F) Nbar * r v, hmem v⟩ with hgdef
  have hgpi : g ∈ Set.pi I t := by
    intro v hv
    have hvF : v ∈ hIfin.toFinset := hIfin.mem_toFinset.mpr hv
    refine hk v _ (hmem v) ?_
    rw [map_mul, AdelicBox.valued_algebraMap]
    calc v.intValuation N * Valued.v (r v)
        ≤ exp (-(k v : ℤ)) * 1 :=
          mul_le_mul' (hNval v hvF) ((mem_adicCompletionIntegers _ _ _).mp (hr v))
      _ = exp (-(k v : ℤ)) := mul_one _
  have hsmg : sm g = algebraMap F 𝔸f Nbar * r := by
    ext w : 1
    have h1 : (sm g) w = algebraMap F (w.adicCompletion F) Nbar * r w := by
      simp [hsmdef, hgdef]
    have h2 : (algebraMap F 𝔸f Nbar * r) w
        = algebraMap F (w.adicCompletion F) Nbar * r w := rfl
    exact h1.trans h2.symm
  have hthis : sm g ∈ U := hsub hgpi
  rwa [hsmg] at hthis

end NumberField.AdelicR2General

open scoped Classical nonZeroDivisors

noncomputable section

namespace NumberField
namespace AdelicR2Density

variable {F : Type*} [Field F] [NumberField F]

local notation "𝔸" => AdeleRing (RingOfIntegers F) F
local notation "𝔸f" => FiniteAdeleRing (RingOfIntegers F) F
local notation "𝔸i" => InfiniteAdeleRing F
local notation "E" => mixedSpace F

omit [NumberField F] in
theorem norm_apply_eq_normAtPlace (s : 𝔸i) (w : InfinitePlace F) :
    ‖s w‖ = normAtPlace w (ringEquiv_mixedSpace F s) := by
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw, ringEquiv_mixedSpace_apply]
    exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) (s w)).symm
  · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp hw),
      ringEquiv_mixedSpace_apply]
    exact ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) (s w)).symm

theorem hdens_of_board : ∀ a : 𝔸f, ∃ x : F, ∀ v,
    (a - algebraMap F 𝔸f x) v ∈ v.adicCompletionIntegers F := by
  intro a
  obtain ⟨k, hk⟩ := AdelicBox.exists_algebraMap_add_mem_integralFiniteAdeles (𝓞 F) F a
  refine ⟨-k, fun v => ?_⟩
  rw [map_neg, sub_neg_eq_add, add_comm]
  exact hk v

theorem exists_principal_add_level (N : RingOfIntegers F) (hN : N ≠ 0) (xf : 𝔸f) :
    ∃ ξ : F, ∃ r : 𝔸f, (∀ v, r v ∈ v.adicCompletionIntegers F) ∧
      xf = algebraMap F 𝔸f ξ
        + algebraMap F 𝔸f (algebraMap (RingOfIntegers F) F N) * r := by
  set Nb : F := algebraMap (RingOfIntegers F) F N with hNb
  have hNb0 : Nb ≠ 0 := fun h => hN (by
    have := IsFractionRing.to_map_eq_zero_iff.mp (hNb ▸ h)
    exact this)
  obtain ⟨k, hk⟩ := hdens_of_board (F := F) xf
  set u : 𝔸f := xf - algebraMap F 𝔸f k with hu
  obtain ⟨k₂, hk₂⟩ := hdens_of_board (F := F) (algebraMap F 𝔸f Nb⁻¹ * u)
  set r : 𝔸f := algebraMap F 𝔸f Nb⁻¹ * u - algebraMap F 𝔸f k₂ with hr
  refine ⟨k + Nb * k₂, r, fun v => hk₂ v, ?_⟩
  have hNbu : algebraMap F 𝔸f Nb * (algebraMap F 𝔸f Nb⁻¹ * u) = u := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hNb0, map_one, one_mul]
  have hsplit : algebraMap F 𝔸f k₂ + r = algebraMap F 𝔸f Nb⁻¹ * u := by
    rw [hr, add_sub_cancel]
  calc xf = algebraMap F 𝔸f k + u := by rw [hu, add_sub_cancel]
    _ = algebraMap F 𝔸f k + algebraMap F 𝔸f Nb * (algebraMap F 𝔸f k₂ + r) := by
        rw [hsplit, hNbu]
    _ = algebraMap F 𝔸f (k + Nb * k₂) + algebraMap F 𝔸f Nb * r := by
        rw [mul_add, map_add, map_mul, add_assoc]

/-- A global additive character `ψ` is trivial if it is trivial on the image of a map
`f : T → 𝔸` along which every adele can be approximated modulo `F`: for every `ε > 0`,
every `N : 𝓞 F` with nonzero image in `F` and every adele `x` whose finite part is
`ξ₁ + N * r` with `ξ₁ : F` and `r` integral at every finite place, there are `ξ : F` and
`t : T` such that every archimedean component of `x - ξ - f t` has norm `< ε` and the
finite part of `x - ξ - f t` is `N` times a finite adele integral at every place. -/
private lemma eq_one_of_forall_approx_mod_principal {ψ : AddChar 𝔸 ℂ}
    (hψ : IsGlobalAddChar F ψ) {T : Type*} (f : T → 𝔸) (hf : ∀ t, ψ (f t) = 1)
    (happrox : ∀ {ε : ℝ}, 0 < ε → ∀ {N : RingOfIntegers F},
      algebraMap (RingOfIntegers F) F N ≠ 0 → ∀ (x : 𝔸) (ξ₁ : F) (r : 𝔸f),
      (∀ v, r v ∈ v.adicCompletionIntegers F) →
      x.2 = algebraMap F 𝔸f ξ₁ + algebraMap F 𝔸f (algebraMap (RingOfIntegers F) F N) * r →
      ∃ ξ : F, ∃ t : T, (∀ w, ‖(x - algebraMap F 𝔸 ξ - f t).1 w‖ < ε) ∧
        ∃ r' : 𝔸f, (x - algebraMap F 𝔸 ξ - f t).2
            = algebraMap F 𝔸f (algebraMap (RingOfIntegers F) F N) * r' ∧
          ∀ v, r' v ∈ v.adicCompletionIntegers F) :
    ψ = 1 := by
  rw [AddChar.eq_one_iff]
  intro x
  have key : ∀ V ∈ 𝓝 (1 : ℂ), ψ x ∈ V := by
    intro V hV

    have hW : ψ ⁻¹' V ∈ 𝓝 (0 : 𝔸) := by
      refine hψ.continuous.continuousAt.preimage_mem_nhds ?_
      rwa [show ψ (0 : 𝔸) = 1 from AddChar.map_zero_eq_one ψ]
    obtain ⟨Ui, hUi, Uf, hUf, hprod⟩ := mem_nhds_prod_iff.mp hW

    have hUi' : Ui ∈ 𝓝 (0 : ∀ v : InfinitePlace F, v.Completion) := hUi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hUi'

    obtain ⟨N, hN0, hlevel⟩ :=
      AdelicR2General.exists_level_smul_integral_subset (F := F) hUf
    have hNb0 : algebraMap (RingOfIntegers F) F N ≠ 0 :=
      fun h => hN0 (IsFractionRing.to_map_eq_zero_iff.mp h)

    obtain ⟨ξ₁, r, hrint, hxf⟩ := exists_principal_add_level N hN0 x.2
    obtain ⟨ξ, t, hw, r', hfin, hr'int⟩ := happrox hε hNb0 x ξ₁ r hrint hxf

    set rest : 𝔸 := x - algebraMap F 𝔸 ξ - f t with hrest
    have hψx : ψ x = ψ rest := by
      have hx' : x = algebraMap F 𝔸 ξ + f t + rest := by
        rw [hrest]; ring
      rw [hx', AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        hψ.principalInvariant ξ, hf, one_mul, one_mul]

    have hrest_mem : rest ∈ Ui ×ˢ Uf := by
      constructor
      · exact hball (mem_ball_zero_iff.mpr ((pi_norm_lt_iff hε).mpr hw))
      · rw [hfin]
        exact hlevel r' hr'int
    rw [hψx]
    exact hprod hrest_mem
  have h1 : (1 : ℂ) ∈ closure {ψ x} :=
    mem_closure_iff_nhds.mpr fun V hV => ⟨ψ x, key V hV, rfl⟩
  rw [closure_singleton, Set.mem_singleton_iff] at h1
  exact h1.symm

omit [NumberField F] in
/-- Subtracting `ξ + a` from an infinite adele `x`, for `ξ a : F`, leaves at each infinite
place `w` a component whose norm is the norm at `w` of the image of `x - ξ` in the mixed
space minus the image of `a`. -/
private lemma norm_sub_algebraMap_add_apply (x : 𝔸i) (ξ a : F) (w : InfinitePlace F) :
    ‖(x - algebraMap F 𝔸i (ξ + a)) w‖
      = normAtPlace w (ringEquiv_mixedSpace F (x - algebraMap F 𝔸i ξ) - mixedEmbedding F a) := by
  rw [map_add, ← sub_sub, norm_apply_eq_normAtPlace, map_sub,
    ← mixedEmbedding_eq_algebraMap_comp]

/-- If a finite adele `x` equals `ξ + N * r` with `ξ N : F` and `r` a finite adele, then
subtracting `ξ + N * b` from it, for `b : F`, leaves `N * (r - b)`. -/
private lemma sub_algebraMap_add_mul_eq {x r : 𝔸f} {ξ N : F}
    (hx : x = algebraMap F 𝔸f ξ + algebraMap F 𝔸f N * r) (b : F) :
    x - algebraMap F 𝔸f (ξ + N * b) = algebraMap F 𝔸f N * (r - algebraMap F 𝔸f b) := by
  rw [hx, map_add, map_mul]
  ring

theorem eq_one_of_forall_archSlice_eq_one {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ)
    {w₀ : InfinitePlace F}
    (hslice : ∀ s : w₀.Completion, ψ (AdelicR2Slices.archSlice w₀ s) = 1) :
    ψ = 1 := by
  refine eq_one_of_forall_approx_mod_principal hψ (AdelicR2Slices.archSlice w₀) hslice ?_
  intro ε hε N hNb0 x ξ₁ r hrint hxf
  obtain ⟨a, haJ, hclose⟩ := AdelicR2Mesh.exists_mem_sub_normAtPlace_lt_off
    (Units.mk0 (FractionalIdeal.spanSingleton _ (algebraMap (RingOfIntegers F) F N))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hNb0)) w₀
    (ringEquiv_mixedSpace F (x.1 - algebraMap F 𝔸i ξ₁)) hε
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at haJ
  obtain ⟨c, hc⟩ := haJ
  rw [Algebra.smul_def, mul_comm] at hc
  subst hc
  set ξ : F := ξ₁ + algebraMap (RingOfIntegers F) F N * algebraMap (RingOfIntegers F) F c with hξ
  refine ⟨ξ, (x.1 - algebraMap F 𝔸i ξ) w₀, fun w => ?_,
    r - algebraMap F 𝔸f (algebraMap (RingOfIntegers F) F c), ?_, fun v => ?_⟩
  · show ‖(x.1 - algebraMap F 𝔸i ξ) w - Pi.single w₀ ((x.1 - algebraMap F 𝔸i ξ) w₀) w‖ < ε
    by_cases hww : w = w₀
    · subst hww
      simpa using hε
    · rw [Pi.single_eq_of_ne hww, sub_zero, hξ, norm_sub_algebraMap_add_apply]
      exact hclose w hww
  · show x.2 - algebraMap F 𝔸f ξ - 0 = _
    rw [sub_zero, hξ, sub_algebraMap_add_mul_eq hxf]
  · exact sub_mem (hrint v) (AdelicBox.algebraMap_mem_adicCompletionIntegers _ F v c)

end NumberField.AdelicR2Density

open AutomorphicForm Filter Topology FractionalIdeal MeasureTheory
open scoped Classical nonZeroDivisors ENNReal NNReal

noncomputable section

namespace NumberField
namespace AdelicR2Density

variable {F : Type*} [Field F] [NumberField F]

local notation "𝔸" => AdeleRing (RingOfIntegers F) F
local notation "𝔸f" => FiniteAdeleRing (RingOfIntegers F) F
local notation "𝔸i" => InfiniteAdeleRing F
local notation "E" => mixedSpace F

theorem exists_mem_pow_notMem {v₀ v : HeightOneSpectrum (RingOfIntegers F)} (hv : v ≠ v₀)
    (m : ℕ) : ∃ y ∈ v₀.asIdeal ^ m, y ∉ v.asIdeal := by
  rw [← SetLike.not_le_iff_exists]
  intro hle
  have := v.isPrime
  exact hv (HeightOneSpectrum.ext (v₀.isMaximal.eq_of_le v.isPrime.ne_top
    (Ideal.IsPrime.le_of_pow_le hle)).symm)

def primeNZD (v₀ : HeightOneSpectrum (RingOfIntegers F)) : (Ideal (RingOfIntegers F))⁰ :=
  ⟨v₀.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v₀.ne_bot⟩

theorem valuation_le_one_of_mem_inv_pow {v₀ v : HeightOneSpectrum (RingOfIntegers F)}
    (hv : v ≠ v₀) (m : ℕ) {b : F}
    (hb : b ∈ ((((FractionalIdeal.mk0 F (primeNZD v₀))⁻¹ :
      (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) ^ m :
      (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
      FractionalIdeal (RingOfIntegers F)⁰ F)) :
    v.valuation F b ≤ 1 := by
  obtain ⟨y, hy, hynot⟩ := exists_mem_pow_notMem hv m
  have hyc : algebraMap (RingOfIntegers F) F y
      ∈ (((FractionalIdeal.mk0 F (primeNZD v₀)) ^ m :
        (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
        FractionalIdeal (RingOfIntegers F)⁰ F) := by
    rw [← map_pow, FractionalIdeal.coe_mk0]
    refine (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, ?_, rfl⟩
    simpa [primeNZD, SubmonoidClass.coe_pow] using hy
  have hmem1 : b * algebraMap (RingOfIntegers F) F y
      ∈ (1 : FractionalIdeal (RingOfIntegers F)⁰ F) := by
    have h := FractionalIdeal.mul_mem_mul hb hyc
    rwa [← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one] at h
  obtain ⟨c₁, hc₁⟩ := (FractionalIdeal.mem_one_iff _).mp hmem1
  have hvy : v.valuation F (algebraMap (RingOfIntegers F) F y) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hynot
  have hchain : v.valuation F b
      * v.valuation F (algebraMap (RingOfIntegers F) F y) ≤ 1 := by
    rw [← map_mul, ← hc₁, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_le_one c₁
  rwa [hvy, mul_one] at hchain

theorem minkowskiBound_eq_absNorm_mul (J : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
    minkowskiBound F J
      = ENNReal.ofReal (absNorm (J : FractionalIdeal (RingOfIntegers F)⁰ F) : ℝ)
        * minkowskiBound F 1 := by
  rw [minkowskiBound, minkowskiBound,
    volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis (I := 1)]
  rw [show ((1 : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
      FractionalIdeal (RingOfIntegers F)⁰ F) = 1 from Units.val_one, absNorm_one]
  norm_num [mul_assoc]

theorem exists_minkowskiBound_mul_inv_pow_lt (v₀ : HeightOneSpectrum (RingOfIntegers F))
    {Nb : F} (hNb : Nb ≠ 0) {T : ℝ≥0∞} (hT0 : T ≠ 0) :
    ∃ m : ℕ, minkowskiBound F
      (Units.mk0 (FractionalIdeal.spanSingleton (RingOfIntegers F)⁰ Nb)
          (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hNb)
        * ((FractionalIdeal.mk0 F (primeNZD v₀))⁻¹) ^ m) < T := by
  set NbU : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (RingOfIntegers F)⁰ Nb)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hNb) with hNbU
  set P : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F (primeNZD v₀) with hP
  set B₁ : ℝ≥0∞ := minkowskiBound F 1 with hB₁
  have hB₁top : B₁ ≠ ⊤ := (minkowskiBound_lt_top F 1).ne
  set A₀ : ℝ := (absNorm (NbU : FractionalIdeal (RingOfIntegers F)⁰ F) : ℝ) with hA₀
  set q : ℝ := (absNorm ((P⁻¹ : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
    FractionalIdeal (RingOfIntegers F)⁰ F) : ℝ) with hq
  have hq0 : 0 ≤ q := by rw [hq]; exact_mod_cast absNorm_nonneg _
  have habs : ∀ m : ℕ, (absNorm ((NbU * P⁻¹ ^ m :
      (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
      FractionalIdeal (RingOfIntegers F)⁰ F) : ℝ) = A₀ * q ^ m := by
    intro m
    rw [Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, hA₀, hq]
    push_cast
    ring
  have hq1 : q < 1 := by
    rw [hq, hP, Units.val_inv_eq_inv_val, map_inv₀, FractionalIdeal.coe_mk0, coeIdeal_absNorm]
    exact_mod_cast inv_lt_one_of_one_lt₀ (Nat.one_lt_cast (α := ℚ).mpr
      (NumberField.HeightOneSpectrum.one_lt_absNorm v₀))
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (A₀ * q ^ m) * B₁) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A₀)) (Or.inr hB₁top)
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const (pos_iff_ne_zero.mpr hT0)).exists
  exact ⟨m, by rwa [minkowskiBound_eq_absNorm_mul, ← hB₁, habs m]⟩

theorem convexBodyLT_volume_ne_zero {δ : ℝ} (hδ : 0 < δ) :
    volume (convexBodyLT F (fun _ => δ.toNNReal)) ≠ 0 := by
  rw [convexBodyLT_volume]
  refine mul_ne_zero ?_ ?_
  · exact_mod_cast (lt_of_lt_of_le one_pos (one_le_convexBodyLTFactor F)).ne'
  · refine ENNReal.coe_ne_zero.mpr ?_
    refine Finset.prod_ne_zero_iff.mpr fun w _ => ?_
    exact pow_ne_zero _ (Real.toNNReal_pos.mpr hδ).ne'

private lemma finSingle_apply_same (v₀ : HeightOneSpectrum (RingOfIntegers F))
    (t : v₀.adicCompletion F) : (AdelicR2Slices.finSingle v₀ t) v₀ = t := by
  show Pi.single v₀ t v₀ = t
  simp

private lemma finSingle_apply_ne {v₀ v : HeightOneSpectrum (RingOfIntegers F)}
    (hv : v ≠ v₀) (t : v₀.adicCompletion F) : (AdelicR2Slices.finSingle v₀ t) v = 0 := by
  show Pi.single v₀ t v = 0
  exact Pi.single_eq_of_ne hv t

theorem eq_one_of_forall_finSlice_eq_one {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ)
    {v₀ : HeightOneSpectrum (RingOfIntegers F)}
    (hslice : ∀ t : v₀.adicCompletion F, ψ (AdelicR2Slices.finSlice v₀ t) = 1) :
    ψ = 1 := by
  refine eq_one_of_forall_approx_mod_principal hψ (AdelicR2Slices.finSlice v₀) hslice ?_
  intro ε hε N hNb0 x ξ₁ r hrint hxf
  have hC : 0 < AdelicR2Mesh.latticeC F + 1 := by
    linarith [AdelicR2Mesh.latticeC_nonneg F]
  have hδ : 0 < ε / (AdelicR2Mesh.latticeC F + 1) := div_pos hε hC
  obtain ⟨m, hm⟩ := exists_minkowskiBound_mul_inv_pow_lt v₀ hNb0
    (convexBodyLT_volume_ne_zero (F := F) hδ)
  obtain ⟨a, haJ, hclose⟩ := AdelicR2Mesh.exists_mem_sub_normAtPlace_lt_all _ hδ hm
    (ringEquiv_mixedSpace F (x.1 - algebraMap F 𝔸i ξ₁))
  rw [Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at haJ
  obtain ⟨b, hb, rfl⟩ := haJ
  set w' : 𝔸f := r - algebraMap F 𝔸f b with hw'
  set ξ : F := ξ₁ + algebraMap (RingOfIntegers F) F N * b with hξ
  refine ⟨ξ, (x.2 - algebraMap F 𝔸f ξ) v₀, fun w => ?_,
    w' - AdelicR2Slices.finSingle v₀ (w' v₀), ?_, fun v => ?_⟩
  · show ‖(x.1 - algebraMap F 𝔸i ξ - 0) w‖ < ε
    rw [sub_zero, hξ, norm_sub_algebraMap_add_apply]
    exact (hclose w).trans_eq (div_mul_cancel₀ ε hC.ne')
  · show x.2 - algebraMap F 𝔸f ξ - AdelicR2Slices.finSingle v₀ ((x.2 - algebraMap F 𝔸f ξ) v₀) = _
    rw [hξ, sub_algebraMap_add_mul_eq hxf, ← hw', mul_sub _ w', AdelicR2Slices.mul_finSingle]
    rfl
  · show w' v - AdelicR2Slices.finSingle v₀ (w' v₀) v ∈ _
    by_cases hvv : v = v₀
    · subst hvv
      rw [finSingle_apply_same, sub_self]
      exact zero_mem _
    · rw [finSingle_apply_ne hvv, sub_zero]
      refine sub_mem (hrint v) ?_
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v b).trans_le
        (valuation_le_one_of_mem_inv_pow hvv m hb)

end NumberField.AdelicR2Density


noncomputable section

namespace NumberField
namespace AdelicR2Global

variable (F : Type*) [Field F] [NumberField F]

local notation "𝔸" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F (AdeleRing (𝓞 F) F)

variable {F}

theorem perp_principal {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) (k : F) :
    ∀ ξ : F, ψ (ι k * ι ξ) = 1 := fun ξ => by
  rw [← map_mul]
  exact hψ.principalInvariant (k * ξ)

theorem perp_add {ψ : AddChar 𝔸 ℂ} {y z : 𝔸} (hy : ∀ ξ : F, ψ (y * ι ξ) = 1)
    (hz : ∀ ξ : F, ψ (z * ι ξ) = 1) : ∀ ξ : F, ψ ((y + z) * ι ξ) = 1 := fun ξ => by
  rw [add_mul, AddChar.map_add_eq_mul, hy ξ, hz ξ, one_mul]

theorem perp_neg {ψ : AddChar 𝔸 ℂ} {y : 𝔸} (hy : ∀ ξ : F, ψ (y * ι ξ) = 1) :
    ∀ ξ : F, ψ ((-y) * ι ξ) = 1 := fun ξ => by
  rw [neg_mul, AddChar.map_neg_eq_inv, hy ξ, inv_one]

theorem perp_sub {ψ : AddChar 𝔸 ℂ} {y z : 𝔸} (hy : ∀ ξ : F, ψ (y * ι ξ) = 1)
    (hz : ∀ ξ : F, ψ (z * ι ξ) = 1) : ∀ ξ : F, ψ ((y - z) * ι ξ) = 1 := by
  rw [sub_eq_add_neg]
  exact perp_add hy (perp_neg hz)

theorem perp_principal_mul {ψ : AddChar 𝔸 ℂ} {y : 𝔸} (hy : ∀ ξ : F, ψ (y * ι ξ) = 1)
    (c : F) : ∀ ξ : F, ψ (ι c * y * ι ξ) = 1 := fun ξ => by
  have h : ι c * y * ι ξ = y * ι (c * ξ) := by
    rw [map_mul]
    ring
  rw [h]
  exact hy (c * ξ)

theorem isClosed_perp {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) :
    IsClosed {y : 𝔸 | ∀ ξ : F, ψ (y * ι ξ) = 1} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter fun ξ =>
    isClosed_eq (hψ.continuous.comp (continuous_mul_const (ι ξ))) continuous_const


theorem exists_nhds_forall_perp_imp_global {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) :
    ∃ U ∈ 𝓝 (0 : 𝔸), ∀ y ∈ U, (∀ ξ : F, ψ (y * ι ξ) = 1) → ∀ x : 𝔸, ψ (y * x) = 1 := by
  obtain ⟨C, hCcomp, hboxC⟩ := AdelicBox.exists_isCompact_adelicBox_subset F

  have hopen : IsOpen {p : 𝔸 × 𝔸 | ‖ψ (p.1 * p.2) - 1‖ < 2⁻¹} := by
    have hc : Continuous fun p : 𝔸 × 𝔸 => ‖ψ (p.1 * p.2) - 1‖ :=
      ((hψ.continuous.comp continuous_mul).sub continuous_const).norm
    exact isOpen_lt hc continuous_const
  have hsub : Set.singleton (0 : 𝔸) ×ˢ C ⊆ {p : 𝔸 × 𝔸 | ‖ψ (p.1 * p.2) - 1‖ < 2⁻¹} := by
    rintro ⟨y, b⟩ ⟨hy, -⟩
    rcases hy with rfl
    simp [AddChar.map_zero_eq_one]
  obtain ⟨U, V, hUopen, -, hU0, hCV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hCcomp hopen hsub
  refine ⟨U, hUopen.mem_nhds (hU0 rfl), fun y hyU hyperp x => ?_⟩

  refine NumberField.AdelicR2.eq_one_of_forall_pow_norm_sub_one_le fun n => ?_

  obtain ⟨k, hk, -⟩ := AdelicBox.existsUnique_algebraMap_add_mem_adelicBox F (n • x)

  have hsm : y * (n • x) = n • (y * x) := mul_smul_comm n y x
  have h2 : ψ (y * (n • x)) = ψ (y * x) ^ n := by
    rw [hsm]
    exact AddChar.map_nsmul_eq_pow ψ n (y * x)
  have hpow : ψ (y * x) ^ n = ψ (y * (ι k + n • x)) := by
    rw [mul_add, AddChar.map_add_eq_mul, hyperp k, one_mul, h2]
  rw [hpow]
  have hlt := hUV (Set.mk_mem_prod hyU (hCV (hboxC hk)))
  simp only [Set.mem_ofPred_eq] at hlt
  exact le_of_lt hlt

theorem mem_range_algebraMap_of_forall_apply_mul_eq_one_of_faithful
    {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ)
    (hfaith : ∀ y : 𝔸, (∀ x : 𝔸, ψ (y * x) = 1) → y = 0)
    (y : 𝔸) (hy : ∀ ξ : F, ψ (y * ι ξ) = 1) : y ∈ Set.range ι := by
  classical
  obtain ⟨U, hU, hUkill⟩ := exists_nhds_forall_perp_imp_global hψ
  obtain ⟨C, hCcomp, hboxC⟩ := AdelicBox.exists_isCompact_adelicBox_subset F
  obtain ⟨k₀, hk₀, -⟩ := AdelicBox.existsUnique_algebraMap_add_mem_adelicBox F y
  set b : 𝔸 := ι k₀ + y with hbdef
  have hbperp : ∀ ξ : F, ψ (b * ι ξ) = 1 := perp_add (perp_principal hψ k₀) hy
  suffices hb : b ∈ Set.range ι by
    obtain ⟨s, hs⟩ := hb
    exact ⟨s - k₀, by rw [map_sub, hs, hbdef]; ring⟩
  set S : Set 𝔸 := C ∩ {z : 𝔸 | ∀ ξ : F, ψ (z * ι ξ) = 1} with hSdef
  have hScomp : IsCompact S := hCcomp.inter_right (isClosed_perp hψ)
  have hSsep : ∀ z ∈ S, ∀ w ∈ S, w - z ∈ U → w = z := by
    rintro z ⟨-, hzperp⟩ w ⟨-, hwperp⟩ hwz
    exact sub_eq_zero.mp (hfaith _ (hUkill _ hwz (perp_sub hwperp hzperp)))
  have hSfin : S.Finite := hScomp.finite <| IsDiscrete.of_nhdsWithin fun z hz => by
    have hmem : {w : 𝔸 | w - z ∈ U} ∈ 𝓝 z :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
    rw [Filter.le_pure_iff]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hmem] with w hwS hwU
    exact hSsep z hz w hwS hwU
  have hbox : ∀ c : F, ∃ k : F, ι k + ι c * b ∈ AdelicBox.adelicBox F := fun c =>
    (AdelicBox.existsUnique_algebraMap_add_mem_adelicBox F (ι c * b)).exists
  choose kc hkc using hbox
  have hmaps : Set.MapsTo (fun c : F => ι (kc c) + ι c * b) Set.univ S := by
    intro c _
    exact ⟨hboxC (hkc c), perp_add (perp_principal hψ (kc c)) (perp_principal_mul hbperp c)⟩
  obtain ⟨c, -, c', -, hcc, heq⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmaps hSfin
  have hkey : ι (c - c') * b = ι (kc c' - kc c) := by
    rw [map_sub, map_sub, sub_mul]
    linear_combination heq
  have hnz : c - c' ≠ 0 := sub_ne_zero.mpr hcc
  refine ⟨(c - c')⁻¹ * (kc c' - kc c), ?_⟩
  rw [map_mul]
  calc ι ((c - c')⁻¹) * ι (kc c' - kc c)
      = ι ((c - c')⁻¹) * (ι (c - c') * b) := by rw [hkey]
    _ = b := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hnz, map_one, one_mul]

end NumberField.AdelicR2Global


noncomputable section

namespace NumberField
namespace AdelicR2Density

variable {F : Type*} [Field F] [NumberField F]

local notation "𝔸" => AdeleRing (RingOfIntegers F) F

theorem hfaith_of_isGlobalAddChar {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) :
    ∀ y : 𝔸, (∀ x : 𝔸, ψ (y * x) = 1) → y = 0 := by
  intro y hy
  by_contra hy0
  rcases AdelicR2Slices.nonzero_arch_or_fin hy0 with ⟨w₀, hw₀⟩ | ⟨v₀, hv₀⟩
  · exact hψ.nontrivial (eq_one_of_forall_archSlice_eq_one hψ
      (fun s => AdelicR2Slices.forall_archSlice_eq_one hy hw₀ s))
  · exact hψ.nontrivial (eq_one_of_forall_finSlice_eq_one hψ
      (fun t => AdelicR2Slices.forall_finSlice_eq_one hy hv₀ t))

theorem mem_range_algebraMap_of_forall_apply_mul_eq_one_impl {ψ : AddChar 𝔸 ℂ}
    (hψ : IsGlobalAddChar F ψ) (y : 𝔸)
    (hy : ∀ ξ : F, ψ (y * algebraMap F 𝔸 ξ) = 1) :
    y ∈ Set.range (algebraMap F 𝔸) :=
  AdelicR2Global.mem_range_algebraMap_of_forall_apply_mul_eq_one_of_faithful hψ
    (hfaith_of_isGlobalAddChar hψ) y hy

example {ψ : AddChar 𝔸 ℂ} (hψ : IsGlobalAddChar F ψ) (y : 𝔸)
    (hy : ∀ ξ : F, ψ (y * algebraMap F 𝔸 ξ) = 1) :
    y ∈ Set.range (algebraMap F 𝔸) :=
  mem_range_algebraMap_of_forall_apply_mul_eq_one_impl hψ y hy

end NumberField.AdelicR2Density

public theorem NumberField.AdelicFourier.mem_range_algebraMap_of_forall_apply_mul_eq_one
    (F : Type*) [Field F] [NumberField F]
    {ψ : AddChar (AdeleRing (𝓞 F) F) ℂ} (hψ : AutomorphicForm.IsGlobalAddChar F ψ)
    (y : AdeleRing (𝓞 F) F)
    (hy : ∀ ξ : F, ψ (y * algebraMap F (AdeleRing (𝓞 F) F) ξ) = 1) :
    y ∈ Set.range (algebraMap F (AdeleRing (𝓞 F) F)) :=
  NumberField.AdelicR2Density.mem_range_algebraMap_of_forall_apply_mul_eq_one_impl hψ y hy

open NumberField IsDedekindDomain NumberField.AdelicBox
open scoped Pointwise

noncomputable section

namespace M4aP3B
namespace Rows
namespace DiscreteAdele

variable (F : Type*) [Field F] [NumberField F]

theorem fst_algebraMap (ξ : F) :
    (algebraMap F (AdeleRing (𝓞 F) F) ξ).1 = algebraMap F (InfiniteAdeleRing F) ξ := rfl

theorem zero_mem_integralFiniteAdeles' :
    (0 : FiniteAdeleRing (𝓞 F) F) ∈ integralFiniteAdeles (𝓞 F) F :=
  fun _ => zero_mem _

theorem finite_setOf_algebraMap_mem {C : Set (AdeleRing (𝓞 F) F)} (hC : IsCompact C) :
    {ξ : F | algebraMap F (AdeleRing (𝓞 F) F) ξ ∈ C}.Finite := by
  classical

  have hO : IsOpen (integralFiniteAdeles (𝓞 F) F) := isOpen_integralFiniteAdeles F
  have hCf : IsCompact (Prod.snd '' C) := hC.image continuous_snd
  obtain ⟨t, -, hcover⟩ := hCf.elim_nhds_subcover
    (fun y => (fun z => z - y) ⁻¹' integralFiniteAdeles (𝓞 F) F) fun y _ =>
      (hO.preimage (continuous_id.sub continuous_const)).mem_nhds
        (by simpa only [Set.mem_preimage, Pi.sub_apply, id_eq, sub_self] using zero_mem_integralFiniteAdeles' F)

  have hCinf : IsCompact (InfiniteAdeleRing.ringEquiv_mixedSpace F '' (Prod.fst '' C)) :=
    (hC.image continuous_fst).image (continuous_ringEquiv_mixedSpace F)
  have hD : IsCompact ((fun p : mixedEmbedding.mixedSpace F × mixedEmbedding.mixedSpace F =>
      p.1 - p.2) '' ((InfiniteAdeleRing.ringEquiv_mixedSpace F '' (Prod.fst '' C)) ×ˢ
        (InfiniteAdeleRing.ringEquiv_mixedSpace F '' (Prod.fst '' C)))) :=
    (hCinf.prod hCinf).image (continuous_fst.sub continuous_snd)

  haveI : DiscreteTopology (mixedEmbedding.integerLattice F).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (mixedEmbedding.integerLattice F))
  have hL : ((fun p : mixedEmbedding.mixedSpace F × mixedEmbedding.mixedSpace F => p.1 - p.2) ''
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F '' (Prod.fst '' C)) ×ˢ
        (InfiniteAdeleRing.ringEquiv_mixedSpace F '' (Prod.fst '' C))) ∩
      (mixedEmbedding.integerLattice F : Set (mixedEmbedding.mixedSpace F))).Finite := by
    refine Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hD.isBounded ?_
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discrete

  have hT : ∀ y : FiniteAdeleRing (𝓞 F) F,
      {ξ : F | algebraMap F (AdeleRing (𝓞 F) F) ξ ∈ C ∧
        (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 - y ∈ integralFiniteAdeles (𝓞 F) F}.Finite := by
    intro y
    rcases Set.eq_empty_or_nonempty {ξ : F | algebraMap F (AdeleRing (𝓞 F) F) ξ ∈ C ∧
        (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 - y ∈ integralFiniteAdeles (𝓞 F) F} with h0 | ⟨ξ₀, hξ₀C, hξ₀y⟩
    · rw [h0]; exact Set.finite_empty
    refine (hL.preimage (f := fun ξ : F => mixedEmbedding F (ξ - ξ₀)) fun a _ b _ h =>
      sub_left_inj.1 (mixedEmbedding_injective F h)).subset ?_
    rintro ξ ⟨hξC, hξy⟩
    refine ⟨?_, ?_⟩
    · refine ⟨(InfiniteAdeleRing.ringEquiv_mixedSpace F (algebraMap F (AdeleRing (𝓞 F) F) ξ).1,
          InfiniteAdeleRing.ringEquiv_mixedSpace F (algebraMap F (AdeleRing (𝓞 F) F) ξ₀).1),
        ⟨⟨(algebraMap F (AdeleRing (𝓞 F) F) ξ).1, ⟨_, hξC, rfl⟩, rfl⟩,
          ⟨(algebraMap F (AdeleRing (𝓞 F) F) ξ₀).1, ⟨_, hξ₀C, rfl⟩, rfl⟩⟩, ?_⟩
      show InfiniteAdeleRing.ringEquiv_mixedSpace F (algebraMap F (AdeleRing (𝓞 F) F) ξ).1
          - InfiniteAdeleRing.ringEquiv_mixedSpace F (algebraMap F (AdeleRing (𝓞 F) F) ξ₀).1
        = mixedEmbedding F (ξ - ξ₀)
      rw [map_sub, fst_algebraMap, fst_algebraMap, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
        ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    · have h2 : (algebraMap F (AdeleRing (𝓞 F) F) (ξ - ξ₀)).2
          = (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 - (algebraMap F (AdeleRing (𝓞 F) F) ξ₀).2 := by
        rw [map_sub]; rfl
      have hdiff : (algebraMap F (AdeleRing (𝓞 F) F) (ξ - ξ₀)).2 ∈ integralFiniteAdeles (𝓞 F) F := by
        rw [h2, ← sub_sub_sub_cancel_right _ _ y]
        exact fun v => sub_mem (hξy v) (hξ₀y v)
      have hval : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (ξ - ξ₀) ≤ 1 := fun v => by
        have h := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).1 (hdiff v)
        rwa [NumberField.AdeleRing.algebraMap_snd_apply,
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h
      obtain ⟨o, ho⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (ξ - ξ₀) hval
      show mixedEmbedding F (ξ - ξ₀) ∈ (mixedEmbedding.integerLattice F : Set (mixedEmbedding.mixedSpace F))
      rw [← ho]
      exact ⟨o, rfl⟩

  refine (t.finite_toSet.biUnion fun y _ => hT y).subset fun ξ hξ => ?_
  have h2 : (algebraMap F (AdeleRing (𝓞 F) F) ξ).2 ∈ Prod.snd '' C := ⟨_, hξ, rfl⟩
  obtain ⟨y, hy, hyO⟩ := Set.mem_iUnion₂.1 (hcover h2)
  exact Set.mem_iUnion₂.2 ⟨y, hy, hξ, hyO⟩

theorem finite_setOf_algebraMap_mem_of_isCompact_impl (F : Type*) [Field F] [NumberField F]
    {C : Set (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)} (hC : IsCompact C) :
    {ξ : F | algebraMap F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ξ ∈ C}.Finite :=
  finite_setOf_algebraMap_mem F hC

theorem gate_empty (F : Type*) [Field F] [NumberField F] :
    {ξ : F | algebraMap F (AdeleRing (𝓞 F) F) ξ ∈ (∅ : Set (AdeleRing (𝓞 F) F))} = ∅ := by
  ext ξ; simp

theorem gate_univ_infinite (F : Type*) [Field F] [NumberField F] :
    {ξ : F | algebraMap F (AdeleRing (𝓞 F) F) ξ ∈ (Set.univ : Set (AdeleRing (𝓞 F) F))}.Infinite := by
  simp only [Set.mem_univ, Set.setOf_true]
  exact Set.infinite_univ

end M4aP3B.Rows.DiscreteAdele

end

public theorem NumberField.AdeleRing.finite_setOf_algebraMap_mem_of_isCompact
    (F : Type*) [Field F] [NumberField F]
    {C : Set (NumberField.AdeleRing (NumberField.RingOfIntegers F) F)} (hC : IsCompact C) :
    {ξ : F | algebraMap F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F) ξ ∈ C}.Finite :=
  M4aP3B.Rows.DiscreteAdele.finite_setOf_algebraMap_mem_of_isCompact_impl F hC

public theorem NumberField.AdeleRing.compactSpace_quotient_principalSubgroup
    (F : Type*) [Field F] [NumberField F] :
    CompactSpace (AdeleRing (𝓞 F) F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := by
  obtain ⟨C, hC, hsub⟩ := NumberField.AdelicBox.exists_isCompact_adelicBox_subset F
  rw [← isCompact_univ_iff]
  have hcont : Continuous
      (QuotientAddGroup.mk (s := AdeleRing.principalSubgroup (𝓞 F) F)) :=
    continuous_quot_mk
  have hsurj : (QuotientAddGroup.mk (s := AdeleRing.principalSubgroup (𝓞 F) F)) '' C
      = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨x, rfl⟩ := Quot.exists_rep y
    obtain ⟨k, hk, -⟩ := NumberField.AdelicBox.existsUnique_algebraMap_add_mem_adelicBox F x
    refine ⟨algebraMap F (AdeleRing (𝓞 F) F) k + x, hsub hk, ?_⟩
    refine (QuotientAddGroup.eq (s := AdeleRing.principalSubgroup (𝓞 F) F)).mpr ?_
    refine ⟨-k, ?_⟩
    simp only [map_neg]
    abel
  rw [← hsurj]
  exact hC.image hcont
