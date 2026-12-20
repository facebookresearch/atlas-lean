/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ProjectedElementaryModes
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import Mathlib.Algebra.Notation.Support
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary flux patterns

Flux patterns, elementary flux patterns and projected cone elementary modes are defined here.
Every elementary flux pattern is the support of a projected cone elementary mode, so the
elementary flux patterns are recovered from the projected cone elementary modes by discarding
every support that is a union of other such supports. The proof writes each projected flux
as a convex combination of extreme points of the unit-sum slice of the projected cone.

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012), 17, Theorem 2 and Algorithm 1 (Table 2),
doi:10.1186/1748-7188-7-17.
-/

@[expose] public section

namespace WantedExt.Biology.ElementaryFluxPatternsWanted

open Matrix Domains.Biology.Dynamics.ProjectedElementaryModes

/-- A flux pattern is a nonempty support of a feasible projected flux. -/
def IsFluxPattern {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (F : Set (Fin p)) : Prop :=
  F.Nonempty ∧ ∃ x ∈ projectedFluxCone S, Function.support x = F

/-- An elementary flux pattern cannot be a union of flux patterns each different from itself. -/
def IsElementaryFluxPattern {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (F : Set (Fin p)) : Prop :=
  IsFluxPattern S F ∧
    ¬ ∃ A : Set (Set (Fin p)),
      (∀ G ∈ A, IsFluxPattern S G ∧ G ≠ F) ∧ ⋃₀ A = F

/-- A projected cone elementary mode is a nonzero representative of an extreme ray of the
projected flux cone. -/
def IsProjectedConeElementaryMode {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x : Fin p → ℝ) : Prop :=
  x ≠ 0 ∧ IsExtreme ℝ (projectedFluxCone S)
    ((fun a : ℝ => a • x) '' Set.Ici 0)

private theorem proj_nonneg {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (x : Fin p → ℝ) (hx : x ∈ projectedFluxCone S) (i : Fin p) : 0 ≤ x i := by
  obtain ⟨y, hy⟩ := hx
  exact hy.2 (Sum.inl i)

private theorem flux_smul_mem {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (v : (Fin p ⊕ Fin q) → ℝ) (hv : v ∈ fluxCone S) (a : ℝ) (ha : 0 ≤ a) :
    a • v ∈ fluxCone S := by
  refine ⟨?_, fun i => mul_nonneg ha (hv.2 i)⟩
  rw [Matrix.mulVec_smul, hv.1, smul_zero]

private theorem proj_smul {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (x : Fin p → ℝ) (hx : x ∈ projectedFluxCone S) (a : ℝ) (ha : 0 ≤ a) :
    a • x ∈ projectedFluxCone S := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨a • y, ?_⟩
  have h : Sum.elim (a • x) (a • y) = a • Sum.elim x y := by
    funext i
    cases i <;> rfl
  rw [h]
  exact flux_smul_mem S _ hy a ha

private theorem proj_convex {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Convex ℝ (projectedFluxCone S) := by
  intro x hx y hy a b ha hb _
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨a • u + b • v, ?_⟩
  have h : Sum.elim (a • x + b • y) (a • u + b • v)
      = a • Sum.elim x u + b • Sum.elim y v := by
    funext i
    cases i <;> rfl
  rw [h]
  refine ⟨?_, fun i => add_nonneg (mul_nonneg ha (hu.2 i)) (mul_nonneg hb (hv.2 i))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu.1, hv.1,
    smul_zero, smul_zero, add_zero]

private theorem procem_mem {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (u : Fin p → ℝ) (hu : IsProjectedConeElementaryMode S u) :
    u ∈ projectedFluxCone S := by
  apply hu.2.subset
  exact ⟨1, by norm_num, one_smul ℝ u⟩

private def blockX {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Matrix (Fin m) (Fin p) ℝ := fun k i => S k (Sum.inl i)

private def blockY {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Matrix (Fin m) (Fin q) ℝ := fun k j => S k (Sum.inr j)

private theorem mulVec_sum_elim {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (x : Fin p → ℝ) (y : Fin q → ℝ) :
    S *ᵥ Sum.elim x y = blockX S *ᵥ x + blockY S *ᵥ y := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply, blockX, blockY,
    Sum.elim_inl, Sum.elim_inr]

private theorem mem_projected_iff {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (x : Fin p → ℝ) :
    x ∈ projectedFluxCone S ↔
      (∀ i, 0 ≤ x i) ∧
        ∃ y : Fin q → ℝ, (∀ j, 0 ≤ y j) ∧ blockY S *ᵥ y = -(blockX S *ᵥ x) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i => hy.2 (Sum.inl i), y, fun j => hy.2 (Sum.inr j), ?_⟩
    have h0 : blockX S *ᵥ x + blockY S *ᵥ y = 0 := by
      rw [← mulVec_sum_elim S x y]
      exact hy.1
    rw [add_comm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · rintro ⟨hx, y, hy, heq⟩
    refine ⟨y, ?_, ?_⟩
    · rw [mulVec_sum_elim, heq]
      exact add_neg_cancel _
    · intro i
      cases i with
      | inl i => exact hx i
      | inr j => exact hy j

private theorem isClosed_projected {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    IsClosed (projectedFluxCone S) := by
  have hset : projectedFluxCone S = {x : Fin p → ℝ | ∀ i, 0 ≤ x i} ∩
      ⋂ z : Fin m → ℝ, ⋂ _ : (∀ i, 0 ≤ ((blockY S)ᵀ *ᵥ z) i),
        {x : Fin p → ℝ | 0 ≤ ((-(blockX S *ᵥ x)) ⬝ᵥ z)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_projected_iff]
    constructor
    · rintro ⟨hx, y, hy, heq⟩
      refine ⟨hx, fun z hz => ?_⟩
      have hmem : ∃ w : Fin q → ℝ,
          (∀ j, 0 ≤ w j) ∧ blockY S *ᵥ w = -(blockX S *ᵥ x) := ⟨y, hy, heq⟩
      exact (Matrix.exists_nonneg_mulVec_eq_iff _ _).mp hmem z hz
    · rintro ⟨hx, hdual⟩
      refine ⟨hx, ?_⟩
      exact (Matrix.exists_nonneg_mulVec_eq_iff _ _).mpr hdual
  rw [hset]
  refine IsClosed.inter ?_ (isClosed_iInter fun z => isClosed_iInter fun _ => ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · refine isClosed_le continuous_const ?_
    fun_prop

private def slice {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Set (Fin p → ℝ) :=
  {x | x ∈ projectedFluxCone S ∧ ∑ i, x i = 1}

private theorem isCompact_slice {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    IsCompact (slice S) := by
  have hsub : slice S ⊆ Set.univ.pi (fun _ : Fin p => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    simp only [slice, Set.mem_ofPred_eq] at hx
    refine ⟨proj_nonneg S x hx.1 i, ?_⟩
    have hle := Finset.single_le_sum (fun j _ => proj_nonneg S x hx.1 j)
      (Finset.mem_univ i)
    rw [hx.2] at hle
    exact hle
  have hcompact : IsCompact (Set.univ.pi (fun _ : Fin p => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hclosed : IsClosed (slice S) := by
    have hsplit : slice S =
        projectedFluxCone S ∩ {x : Fin p → ℝ | ∑ i, x i = 1} := by
      ext x
      simp only [slice, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [hsplit]
    refine IsClosed.inter (isClosed_projected S) ?_
    refine isClosed_eq ?_ continuous_const
    fun_prop
  exact hcompact.of_isClosed_subset hclosed hsub

private theorem convex_slice {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Convex ℝ (slice S) := by
  intro x hx y hy a b ha hb hab
  simp only [slice, Set.mem_ofPred_eq] at hx hy ⊢
  refine ⟨proj_convex S hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

private theorem extremePoint_isProCEM {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (z : Fin p → ℝ) (hz : z ∈ (slice S).extremePoints ℝ) :
    IsProjectedConeElementaryMode S z := by
  rw [mem_extremePoints] at hz
  obtain ⟨hzK, hext⟩ := hz
  simp only [slice, Set.mem_ofPred_eq] at hzK
  obtain ⟨hzC, hsum⟩ := hzK
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  refine ⟨hz0, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact proj_smul S z hzC a ha
  · intro a ha b hb w hw hseg
    obtain ⟨c, hc, rfl⟩ := hw
    obtain ⟨s, t, hs, ht, _, hseq⟩ := hseg
    have hs0 : s ≠ 0 := ne_of_gt hs
    by_cases hc0 : c = 0
    · subst hc0
      have ha0 : a = 0 := by
        funext i
        have hcoord := congrFun hseq i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
        have hs' : 0 ≤ s * a i := mul_nonneg hs.le (proj_nonneg S a ha i)
        have ht' : 0 ≤ t * b i := mul_nonneg ht.le (proj_nonneg S b hb i)
        have hzero : s * a i = 0 := by linarith
        exact (mul_eq_zero.mp hzero).resolve_left hs0
      exact ⟨0, Set.mem_Ici.mpr le_rfl, by simp only [zero_smul]; exact ha0.symm⟩
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      by_cases ha0 : a = 0
      · subst ha0
        exact ⟨0, Set.mem_Ici.mpr le_rfl, by simp only [zero_smul]⟩
      · have hsuma_nonneg : 0 ≤ ∑ i, a i :=
          Finset.sum_nonneg fun i _ => proj_nonneg S a ha i
        have hsuma : 0 < ∑ i, a i := by
          obtain ⟨i, hi⟩ := Function.support_nonempty_iff.mpr ha0
          rw [Function.mem_support] at hi
          exact lt_of_lt_of_le (lt_of_le_of_ne (proj_nonneg S a ha i) (Ne.symm hi))
            (Finset.single_le_sum (fun j _ => proj_nonneg S a ha j)
              (Finset.mem_univ i))
        have hsuma0 : (∑ i, a i) ≠ 0 := ne_of_gt hsuma
        by_cases hb0 : b = 0
        · subst hb0
          have hsa : s • a = c • z := by simpa using hseq
          have hseqsum : s * ∑ i, a i = c := by
            have hcongr := congrArg (fun v : Fin p → ℝ => ∑ i, v i) hsa
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hcongr
            rw [hsum, mul_one] at hcongr
            exact hcongr
          have ha_eq : a = (∑ i, a i) • z := by
            have h3 := congrArg (fun v : Fin p → ℝ => s⁻¹ • v) hsa
            simp only [smul_smul] at h3
            rw [inv_mul_cancel₀ hs0, one_smul] at h3
            have hfield : s⁻¹ * c = ∑ i, a i := by
              conv_lhs => rw [← hseqsum]
              rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
            rw [hfield] at h3
            exact h3
          exact ⟨∑ i, a i, Set.mem_Ici.mpr hsuma_nonneg, ha_eq.symm⟩
        · have hsumb_nonneg : 0 ≤ ∑ i, b i :=
              Finset.sum_nonneg fun i _ => proj_nonneg S b hb i
          have hsumb : 0 < ∑ i, b i := by
            obtain ⟨i, hi⟩ := Function.support_nonempty_iff.mpr hb0
            rw [Function.mem_support] at hi
            exact lt_of_lt_of_le (lt_of_le_of_ne (proj_nonneg S b hb i) (Ne.symm hi))
              (Finset.single_le_sum (fun j _ => proj_nonneg S b hb j)
                (Finset.mem_univ i))
          have hsumb0 : (∑ i, b i) ≠ 0 := ne_of_gt hsumb
          have hsumw : s * (∑ i, a i) + t * (∑ i, b i) = c := by
            have hcongr := congrArg (fun v : Fin p → ℝ => ∑ i, v i) hseq
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum] at hcongr
            rw [hsum, mul_one] at hcongr
            exact hcongr
          have ha'_mem : (∑ i, a i)⁻¹ • a ∈ slice S := by
            simp only [slice, Set.mem_ofPred_eq]
            refine ⟨proj_smul S a ha _ (inv_nonneg.mpr hsuma_nonneg), ?_⟩
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
              inv_mul_cancel₀ hsuma0]
          have hb'_mem : (∑ i, b i)⁻¹ • b ∈ slice S := by
            simp only [slice, Set.mem_ofPred_eq]
            refine ⟨proj_smul S b hb _ (inv_nonneg.mpr hsumb_nonneg), ?_⟩
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
              inv_mul_cancel₀ hsumb0]
          have hlam : 0 < s * (∑ i, a i) / c := div_pos (mul_pos hs hsuma) hcpos
          have hmu : 0 < t * (∑ i, b i) / c := div_pos (mul_pos ht hsumb) hcpos
          have hlammu : s * (∑ i, a i) / c + t * (∑ i, b i) / c = 1 := by
            rw [← add_div, hsumw, div_self hc0]
          have e1 : (s * (∑ i, a i) / c) • ((∑ i, a i)⁻¹ • a) = (s / c) • a := by
            have hfield : (s * (∑ i, a i) / c) * (∑ i, a i)⁻¹ = s / c := by
              rw [div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hsuma0, mul_one]
            rw [smul_smul, hfield]
          have e2 : (t * (∑ i, b i) / c) • ((∑ i, b i)⁻¹ • b) = (t / c) • b := by
            have hfield : (t * (∑ i, b i) / c) * (∑ i, b i)⁻¹ = t / c := by
              rw [div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hsumb0, mul_one]
            rw [smul_smul, hfield]
          have hmid : (s / c) • a + (t / c) • b = z := by
            have h3 := congrArg (fun v : Fin p → ℝ => c⁻¹ • v) hseq
            simp only [smul_add, smul_smul] at h3
            rw [inv_mul_cancel₀ hc0, one_smul] at h3
            have g1 : c⁻¹ * s = s / c := by ring
            have g2 : c⁻¹ * t = t / c := by ring
            rw [g1, g2] at h3
            exact h3
          have heq : (s * (∑ i, a i) / c) • ((∑ i, a i)⁻¹ • a) +
              (t * (∑ i, b i) / c) • ((∑ i, b i)⁻¹ • b) = z := by
            rw [e1, e2, hmid]
          have hseg' : z ∈ openSegment ℝ ((∑ i, a i)⁻¹ • a) ((∑ i, b i)⁻¹ • b) :=
            ⟨s * (∑ i, a i) / c, t * (∑ i, b i) / c, hlam, hmu, hlammu, heq⟩
          obtain ⟨ha'z, -⟩ := hext _ ha'_mem _ hb'_mem hseg'
          have ha_eq : a = (∑ i, a i) • z := by
            have h3 := congrArg (fun v : Fin p → ℝ => (∑ i, a i) • v) ha'z
            simp only [smul_smul] at h3
            rw [mul_inv_cancel₀ hsuma0, one_smul] at h3
            exact h3
          exact ⟨∑ i, a i, Set.mem_Ici.mpr hsuma_nonneg, ha_eq.symm⟩

private theorem proportional_of_same_support {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (e₁ e₂ : (Fin p ⊕ Fin q) → ℝ)
    (h₁ : IsElementaryMode S e₁) (h₂ : IsElementaryMode S e₂)
    (hsup : Function.support e₂ = Function.support e₁) :
    ∃ c : ℝ, e₂ = c • e₁ := by
  classical
  obtain ⟨i, hi_mem, hi_max⟩ := Set.exists_max_image (Function.support e₁)
    (fun j => e₂ j / e₁ j) (Set.toFinite _)
    (Function.support_nonempty_iff.mpr h₁.2.1)
  have he₁i : e₁ i ≠ 0 := Function.mem_support.mp hi_mem
  have hzero_of_zero : ∀ j, e₁ j = 0 → e₂ j = 0 := by
    intro j hj0
    by_contra hne
    have hmem2 : j ∈ Function.support e₂ := Function.mem_support.mpr hne
    rw [hsup] at hmem2
    exact Function.mem_support.mp hmem2 hj0
  have hdiff_mem : (e₂ i / e₁ i) • e₁ - e₂ ∈ fluxCone S := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h₁.1.1, h₂.1.1, smul_zero, sub_zero]
    · intro j
      by_cases hj : e₁ j = 0
      · have he₂j := hzero_of_zero j hj
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj, mul_zero, he₂j,
          sub_self, le_refl]
      · have hj_mem : j ∈ Function.support e₁ := Function.mem_support.mpr hj
        have hpos : 0 < e₁ j := lt_of_le_of_ne (h₁.1.2 j) (Ne.symm hj)
        have hle : e₂ j / e₁ j ≤ e₂ i / e₁ i := hi_max j hj_mem
        rw [div_le_iff₀ hpos] at hle
        have hform : ((e₂ i / e₁ i) • e₁ - e₂) j
            = (e₂ i / e₁ i) * e₁ j - e₂ j := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hform]
        linarith
  have hdiff : (e₂ i / e₁ i) • e₁ - e₂ = 0 := by
    by_contra hne
    apply h₁.2.2 _ hdiff_mem hne
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro j hjmem
      rw [Function.mem_support] at hjmem ⊢
      by_contra hj0
      have he₂j := hzero_of_zero j hj0
      have h0 : ((e₂ i / e₁ i) • e₁ - e₂) j = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj0, mul_zero, he₂j,
          sub_self]
      exact hjmem h0
    · intro heq
      have hmem : i ∈ Function.support ((e₂ i / e₁ i) • e₁ - e₂) := by
        rw [heq]
        exact hi_mem
      rw [Function.mem_support] at hmem
      have h0 : ((e₂ i / e₁ i) • e₁ - e₂) i = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ he₁i, sub_self]
      exact hmem h0
  exact ⟨e₂ i / e₁ i, (sub_eq_zero.mp hdiff).symm⟩

open scoped Classical in
private noncomputable def normProjOfSupport {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (T : Finset (Fin p ⊕ Fin q)) : Fin p → ℝ :=
  if h : ∃ e : (Fin p ⊕ Fin q) → ℝ, IsElementaryMode S e ∧
      Function.support e = ↑T ∧ (fun i => e (Sum.inl i)) ≠ 0 then
    (∑ i, h.choose (Sum.inl i))⁻¹ • (fun i => h.choose (Sum.inl i))
  else 0

private theorem finite_extremePoints {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    ((slice S).extremePoints ℝ).Finite := by
  refine Set.Finite.subset (Set.finite_range (normProjOfSupport S)) ?_
  intro z hz
  have hzK := extremePoints_subset hz
  simp only [slice, Set.mem_ofPred_eq] at hzK
  obtain ⟨hzC, hzsum⟩ := hzK
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hzsum
    simp at hzsum
  have hpro := extremePoint_isProCEM S z hz
  obtain ⟨e, a, hem, ha, heq⟩ :=
    exists_elementaryMode_of_projected_extremeRay S z hz0 hpro.2
  have hproj0 : (fun i => e (Sum.inl i)) ≠ 0 := by
    intro h
    apply hz0
    rw [heq, h, smul_zero]
  have hfin : (Function.support e).Finite := Set.toFinite _
  refine ⟨hfin.toFinset, ?_⟩
  have hcoe : ↑hfin.toFinset = Function.support e := Set.Finite.coe_toFinset hfin
  have hwit : ∃ e' : (Fin p ⊕ Fin q) → ℝ, IsElementaryMode S e' ∧
      Function.support e' = ↑hfin.toFinset ∧ (fun i => e' (Sum.inl i)) ≠ 0 :=
    ⟨e, hem, by rw [hcoe], hproj0⟩
  have hval : normProjOfSupport S hfin.toFinset =
      (∑ i, hwit.choose (Sum.inl i))⁻¹ • (fun i => hwit.choose (Sum.inl i)) := by
    unfold normProjOfSupport
    rw [dite_eq_left hwit]
  rw [hval]
  obtain ⟨hem', hsup', _⟩ := hwit.choose_spec
  have hsupEq : Function.support hwit.choose = Function.support e := by
    rw [hsup', hcoe]
  obtain ⟨c, hce⟩ := proportional_of_same_support S e hwit.choose hem hem' hsupEq
  have hc0 : c ≠ 0 := by
    intro h
    apply hem'.2.1
    rw [hce, h, zero_smul]
  have hproj_eq : (fun i => hwit.choose (Sum.inl i))
      = c • (fun i => e (Sum.inl i)) := by
    funext i
    have hcongr := congrFun hce (Sum.inl i)
    simpa [Pi.smul_apply] using hcongr
  have hsum_eq : (∑ i, hwit.choose (Sum.inl i)) = c * ∑ i, e (Sum.inl i) := by
    rw [hproj_eq]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hproje_mem : (fun i => e (Sum.inl i)) ∈ projectedFluxCone S := by
    have h3 := congrArg (fun v : Fin p → ℝ => a⁻¹ • v) heq
    simp only [smul_smul] at h3
    rw [inv_mul_cancel₀ ha.ne', one_smul] at h3
    rw [← h3]
    exact proj_smul S z hzC _ (inv_nonneg.mpr ha.le)
  have hsumE0 : (∑ i, e (Sum.inl i)) ≠ 0 := by
    have hpos : 0 < ∑ i, e (Sum.inl i) := by
      obtain ⟨i, hi⟩ := Function.support_nonempty_iff.mpr hproj0
      rw [Function.mem_support] at hi
      exact lt_of_lt_of_le (lt_of_le_of_ne (proj_nonneg S _ hproje_mem i) (Ne.symm hi))
        (Finset.single_le_sum (fun j _ => proj_nonneg S _ hproje_mem j)
          (Finset.mem_univ i))
    exact ne_of_gt hpos
  have hamul : a * (∑ i, e (Sum.inl i)) = 1 := by
    have hcongr := congrArg (fun v : Fin p → ℝ => ∑ i, v i) heq
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hcongr
    rw [hzsum] at hcongr
    exact hcongr.symm
  have ha_inv : a = (∑ i, e (Sum.inl i))⁻¹ := by
    apply mul_right_cancel₀ hsumE0
    rw [inv_mul_cancel₀ hsumE0]
    exact hamul
  rw [hsum_eq, hproj_eq, smul_smul]
  have hfield : (c * (∑ i, e (Sum.inl i)))⁻¹ * c = (∑ i, e (Sum.inl i))⁻¹ := by
    rw [mul_inv, mul_assoc, mul_comm (∑ i, e (Sum.inl i))⁻¹ c, ← mul_assoc,
      inv_mul_cancel₀ hc0, one_mul]
  rw [hfield, ← ha_inv]
  exact heq.symm

private theorem exists_cover {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (x : Fin p → ℝ) (hx : x ∈ projectedFluxCone S) :
    ∃ A : Set (Set (Fin p)),
      (∀ G ∈ A, G ∈ Function.support '' {u | IsProjectedConeElementaryMode S u} ∧
        G ⊆ Function.support x) ∧
      ⋃₀ A = Function.support x := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨∅, ?_, ?_⟩
    · intro G hG
      exact absurd hG (Set.notMem_empty G)
    · rw [Set.sUnion_empty, Function.support_zero]
  · have hpos : 0 < ∑ i, x i := by
      obtain ⟨i, hi⟩ := Function.support_nonempty_iff.mpr hx0
      rw [Function.mem_support] at hi
      exact lt_of_lt_of_le (lt_of_le_of_ne (proj_nonneg S x hx i) (Ne.symm hi))
        (Finset.single_le_sum (fun j _ => proj_nonneg S x hx j)
          (Finset.mem_univ i))
    have hzmem : (∑ i, x i)⁻¹ • x ∈ slice S := by
      simp only [slice, Set.mem_ofPred_eq]
      refine ⟨proj_smul S x hx _ (inv_nonneg.mpr hpos.le), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have hKM := closure_convexHull_extremePoints (isCompact_slice S) (convex_slice S)
    have hEfin := finite_extremePoints S
    have hclosed : IsClosed (convexHull ℝ ((slice S).extremePoints ℝ)) :=
      Set.Finite.isClosed_convexHull ℝ hEfin
    have hzmem2 : (∑ i, x i)⁻¹ • x ∈ convexHull ℝ ((slice S).extremePoints ℝ) := by
      have h := hzmem
      rw [← hKM, hclosed.closure_eq] at h
      exact h
    obtain ⟨ι, hι, zf, w, hrange, _, hwpos, _, hsumx⟩ :=
      eq_pos_convex_span_of_mem_convexHull hzmem2
    have hmem_all : ∀ k, zf k ∈ projectedFluxCone S := fun k =>
      procem_mem S _ (extremePoint_isProCEM S _ (hrange (Set.mem_range_self k)))
    have hcoord : ∀ j, ((∑ i, x i)⁻¹ • x) j = ∑ k, w k * zf k j := by
      intro j
      have hcongr := congrFun hsumx j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcongr
      exact hcongr.symm
    have hx_eq : x = (∑ i, x i) • ((∑ i, x i)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
    have hterm_nonneg : ∀ k j, 0 ≤ w k * zf k j := fun k j =>
      mul_nonneg (hwpos k).le (proj_nonneg S _ (hmem_all k) j)
    have hsub1 : ∀ j, (∃ i, j ∈ Function.support (zf i)) → j ∈ Function.support x := by
      intro j hi
      obtain ⟨i, hii⟩ := hi
      rw [Function.mem_support] at hii ⊢
      have hpos_ij : 0 < zf i j :=
        lt_of_le_of_ne (proj_nonneg S _ (hmem_all i) j) (Ne.symm hii)
      have hzpos : 0 < ((∑ k, x k)⁻¹ • x) j := by
        rw [hcoord j]
        exact lt_of_lt_of_le (mul_pos (hwpos i) hpos_ij)
          (Finset.single_le_sum (fun k _ => hterm_nonneg k j) (Finset.mem_univ i))
      have hxj : x j = (∑ k, x k) * (((∑ k, x k)⁻¹ • x) j) := by
        have hcongr := congrFun hx_eq j
        simpa [Pi.smul_apply, smul_eq_mul] using hcongr
      rw [hxj]
      exact ne_of_gt (mul_pos hpos hzpos)
    have hsub2 : ∀ j, j ∈ Function.support x → ∃ i, j ∈ Function.support (zf i) := by
      intro j hj
      rw [Function.mem_support] at hj
      have hz_ne : ((∑ k, x k)⁻¹ • x) j ≠ 0 := by
        intro h0
        apply hj
        have hcongr := congrFun hx_eq j
        simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero] at hcongr
        exact hcongr
      rw [hcoord j] at hz_ne
      have hex : ∃ k, w k * zf k j ≠ 0 := by
        by_contra h
        rw [not_exists] at h
        simp only [not_ne_iff] at h
        exact hz_ne (Finset.sum_eq_zero fun k _ => h k)
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, ?_⟩
      rw [Function.mem_support]
      intro h0
      apply hk
      rw [h0, mul_zero]
    refine ⟨Set.range (fun i => Function.support (zf i)), ?_, ?_⟩
    · rintro G ⟨i, rfl⟩
      refine ⟨⟨zf i, extremePoint_isProCEM S _ (hrange (Set.mem_range_self i)),
        rfl⟩, ?_⟩
      intro j hj
      exact hsub1 j ⟨i, hj⟩
    · ext j
      constructor
      · intro hj
        rw [Set.mem_sUnion] at hj
        obtain ⟨G, hG, hjG⟩ := hj
        obtain ⟨i, rfl⟩ := hG
        exact hsub1 j ⟨i, hjG⟩
      · intro hj
        rw [Set.mem_sUnion]
        obtain ⟨i, hi⟩ := hsub2 j hj
        exact ⟨_, ⟨i, rfl⟩, hi⟩

private theorem procem_support_fluxPattern {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (G : Set (Fin p))
    (hG : G ∈ Function.support '' {u | IsProjectedConeElementaryMode S u}) :
    IsFluxPattern S G := by
  obtain ⟨u, hu, rfl⟩ := hG
  exact ⟨Function.support_nonempty_iff.mpr hu.1, u, procem_mem S u hu, rfl⟩

/-- Consider a finite metabolic network with irreversible reactions only, its flux cone $C$, and the
projection $P_X(C)$ onto a subnetwork of interesting reactions. A *flux pattern* is a nonempty set
of subnetwork reactions that equals the support (restricted to the subnetwork) of some steady-state
flux vector of the whole network; an *elementary flux pattern* (EFP) is a flux pattern that is not a
union of flux patterns each different from it. If $\mathcal{E}$ is the set of EFPs and $\mathcal{J}$
the set of ProCEMs, the nonzero vectors $u$ whose ray $\{au : a \ge 0\}$ is an extreme ray of the
pointed cone $P_X(C)$, then $\mathcal{E} \subseteq \{\operatorname{supp}(u) : u \in \mathcal{J}\}$.
So every EFP is recovered from the ProCEMs. Given the ProCEMs, the EFPs are obtained by discarding
every ProCEM support that is a union of other ProCEM supports: a set $F$ of subnetwork reactions is
an EFP if and only if $F = \operatorname{supp}(u)$ for some $u \in \mathcal{J}$ and $F$ is not a
union of sets $\operatorname{supp}(v)$, $v \in \mathcal{J}$, each different from $F$.

The source compares ProCEMs with EFPs (Results and Discussion, "Mathematical Relationships among
PEMs, EFPs and ProCEMs"): "Firstly, ProCEMs can tell us about the flux ratio of different reactions
in an elementary mode, while EFPs can only tell us whether the reaction has a non-zero value in that
mode. Secondly, enumeration of ProCEMs may result in modes which cannot be obtained by EFP
analysis."

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012), 17, Theorem 2 and Algorithm 1 (Table 2),
doi:10.1186/1748-7188-7-17. -/
public theorem isElementaryFluxPattern_iff_extremeRay_support {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (F : Set (Fin p)) :
    IsElementaryFluxPattern S F ↔
      F ∈ Function.support '' {x | IsProjectedConeElementaryMode S x} ∧
      ¬ ∃ A : Set (Set (Fin p)),
        (∀ G ∈ A,
          G ∈ Function.support '' {x | IsProjectedConeElementaryMode S x} ∧ G ≠ F) ∧
        ⋃₀ A = F
    := by
  constructor
  · intro hEF
    obtain ⟨hFP, hne⟩ := hEF
    obtain ⟨_, x, hxC, hxsup⟩ := hFP
    obtain ⟨A, hAall, hAeq⟩ := exists_cover S x hxC
    have hAF : ∀ G ∈ A, IsFluxPattern S G :=
      fun G hG => procem_support_fluxPattern S G (hAall G hG).1
    have hFmem : F ∈ Function.support '' {x | IsProjectedConeElementaryMode S x} := by
      by_contra hcon
      apply hne
      refine ⟨A, ?_, ?_⟩
      · intro G hG
        refine ⟨hAF G hG, ?_⟩
        intro hGF
        apply hcon
        rw [← hGF]
        exact (hAall G hG).1
      · rw [hAeq]
        exact hxsup
    refine ⟨hFmem, ?_⟩
    rintro ⟨B, hBall, hBeq⟩
    apply hne
    refine ⟨B, ?_, hBeq⟩
    intro G hG
    exact ⟨procem_support_fluxPattern S G (hBall G hG).1, (hBall G hG).2⟩
  · rintro ⟨hFmem, hne⟩
    refine ⟨procem_support_fluxPattern S F hFmem, ?_⟩
    rintro ⟨B, hBall, hBeq⟩
    have hcover : ∀ G ∈ B, ∃ AG : Set (Set (Fin p)),
        (∀ H ∈ AG, H ∈ Function.support '' {u | IsProjectedConeElementaryMode S u} ∧
          H ⊆ G) ∧
        ⋃₀ AG = G := by
      intro G hG
      obtain ⟨hFpG, _⟩ := hBall G hG
      obtain ⟨_, xG, hxGC, hxGsup⟩ := hFpG
      obtain ⟨AG, hAGall, hAGeq⟩ := exists_cover S xG hxGC
      refine ⟨AG, ?_, ?_⟩
      · intro H hH
        obtain ⟨hHim, hHsub⟩ := hAGall H hH
        refine ⟨hHim, ?_⟩
        rw [hxGsup] at hHsub
        exact hHsub
      · rw [hAGeq]
        exact hxGsup
    have hcover' : ∀ G, ∃ AG : Set (Set (Fin p)), G ∈ B →
        ((∀ H ∈ AG, H ∈ Function.support '' {u | IsProjectedConeElementaryMode S u} ∧
          H ⊆ G) ∧
        ⋃₀ AG = G) := by
      intro G
      by_cases hG : G ∈ B
      · obtain ⟨AG, h1, h2⟩ := hcover G hG
        exact ⟨AG, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h => absurd h hG⟩
    choose AG hAG using hcover'
    apply hne
    refine ⟨⋃ G ∈ B, AG G, ?_, ?_⟩
    · intro H hH
      simp only [Set.mem_iUnion] at hH
      obtain ⟨G, hG, hHAG⟩ := hH
      obtain ⟨hHim, hHsub⟩ := (hAG G hG).1 H hHAG
      refine ⟨hHim, ?_⟩
      have hGsubF : G ⊆ F := by
        have hsub := Set.subset_sUnion_of_mem hG
        rw [hBeq] at hsub
        exact hsub
      intro hHF
      apply (hBall G hG).2
      apply Set.Subset.antisymm hGsubF
      rw [← hHF]
      exact hHsub
    · ext j
      constructor
      · intro hj
        rw [Set.mem_sUnion] at hj
        obtain ⟨H, hH, hjH⟩ := hj
        simp only [Set.mem_iUnion] at hH
        obtain ⟨G, hG, hHAG⟩ := hH
        have hAGeqG := (hAG G hG).2
        have hjG : j ∈ G := by
          rw [← hAGeqG]
          exact ⟨H, hHAG, hjH⟩
        rw [← hBeq]
        exact ⟨G, hG, hjG⟩
      · intro hjF
        rw [← hBeq] at hjF
        obtain ⟨G, hG, hjG⟩ := hjF
        rw [← (hAG G hG).2] at hjG
        obtain ⟨H, hHAG, hjH⟩ := hjG
        rw [Set.mem_sUnion]
        refine ⟨H, ?_, hjH⟩
        simp only [Set.mem_iUnion]
        exact ⟨G, hG, hHAG⟩

end WantedExt.Biology.ElementaryFluxPatternsWanted
