/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-! # Approximating symmetric pairs by bounded symmetric maps

Project `(x,0)` onto the closed span of `(f i, ε g i)`, obtaining `(L x, ε M x)`.
The graph symmetry makes `L† M` symmetric. On each `f i` the norm of this operator's
value is bounded by `‖g i‖`, independently of `ε`. No density of the domain or
single-valuedness of the pairs is required.
-/

namespace MathlibExt.Analysis.SymmetricEnergy

open Set Filter WithLp
open scoped RealInnerProductSpace Topology

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : ι → E}

local notation "P" => WithLp 2 (E × E)

private lemma extend_left (s : Set P) (y : P)
    (h : ∀ x ∈ s, ⟪x.snd, y.fst⟫ = ⟪y.snd, x.fst⟫) :
    ∀ x ∈ (Submodule.span ℝ s).topologicalClosure, ⟪x.snd, y.fst⟫ = ⟪y.snd, x.fst⟫ := by
  have hc : IsClosed {x : P | ⟪x.snd, y.fst⟫ = ⟪y.snd, x.fst⟫} :=
    isClosed_eq ((WithLp.continuous_snd 2 _ _).inner continuous_const)
      (continuous_const.inner (WithLp.continuous_fst 2 _ _))
  apply closure_minimal _ hc
  intro x hx
  change ⟪x.snd, y.fst⟫ = ⟪y.snd, x.fst⟫
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x z _ _ hx hz => simp only [add_snd, add_fst, inner_add_left, inner_add_right, hx, hz]
  | smul c x _ hx =>
    simp only [smul_snd, smul_fst, real_inner_smul_left, real_inner_smul_right, hx]

private lemma extend_symmetry (s : Set P)
    (h : ∀ x ∈ s, ∀ y ∈ s, ⟪x.snd, y.fst⟫ = ⟪y.snd, x.fst⟫) :
    ∀ x ∈ (Submodule.span ℝ s).topologicalClosure,
      ∀ y ∈ (Submodule.span ℝ s).topologicalClosure, ⟪x.snd, y.fst⟫ = ⟪y.snd, x.fst⟫ := by
  intro x hx y hy
  exact (extend_left s x (fun z hz => (extend_left s z (fun w hw => h w hw z hz) x hx).symm)
    y hy).symm

private lemma extend_limit {x : ℕ → E} {a : E} (hb : ∀ j, ‖x j‖ ≤ ‖a‖)
    (ht : ∀ i, Tendsto (fun j => ⟪x j, f i⟫) atTop (𝓝 ⟪a, f i⟫)) :
    ∀ y ∈ (Submodule.span ℝ (range f)).topologicalClosure,
      Tendsto (fun j => ⟪x j, y⟫) atTop (𝓝 ⟪a, y⟫) := by
  have hs (z : E) (hz : z ∈ Submodule.span ℝ (range f)) :
      Tendsto (fun j => ⟪x j, z⟫) atTop (𝓝 ⟪a, z⟫) := by
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact ht i
    | zero => simp
    | add y z _ _ hy hz => simp only [inner_add_right]; exact hy.add hz
    | smul c z _ hz => simp only [real_inner_smul_right]; exact hz.const_mul c
  intro y hy
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < 2 * (2 * ‖a‖ + 1) := by positivity
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp
    (show y ∈ closure (Submodule.span ℝ (range f) : Set E) from hy) _ (div_pos hε hc)
  rw [dist_eq_norm, lt_div_iff₀ hc] at hd
  filter_upwards [Metric.tendsto_nhds.mp (hs z hz) (ε / 2) (by positivity)] with j hj
  rw [Real.dist_eq] at hj ⊢
  have h₁ := (abs_real_inner_le_norm (x j) (y - z)).trans
    (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _))
  have h₂ := abs_real_inner_le_norm a (y - z)
  rw [inner_sub_right, abs_le] at h₁ h₂
  rw [abs_lt] at hj ⊢
  constructor <;> linarith only [hj.1, hj.2, h₁.1, h₁.2, h₂.1, h₂.2, hd, norm_nonneg (y - z)]

variable [CompleteSpace E]

private lemma scaled_projection (h : ∀ i k, ⟪g i, f k⟫ = ⟪g k, f i⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ L M : E →L[ℝ] E, (∀ x, ‖L x‖ ≤ ‖x‖) ∧ (∀ x y, ⟪M x, L y⟫ = ⟪M y, L x⟫) ∧
      (∀ i, ‖f i - L (f i)‖ ≤ ε * ‖g i‖) ∧ (∀ i, ‖M (f i)‖ ≤ ‖g i‖) ∧
      ∀ x i, ⟪M x, f i⟫ = ⟪g i, L x⟫ := by
  let v (i : ι) : P := toLp 2 (f i, ε • g i)
  let K := (Submodule.span ℝ (range v)).topologicalClosure
  let : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr
    (Submodule.isClosed_topologicalClosure _).isComplete
  have hv (i : ι) : v i ∈ K := Submodule.le_topologicalClosure _ (Submodule.subset_span
    (mem_range_self i))
  have hs : ∀ x ∈ K, ∀ y ∈ K, ⟪x.snd, y.fst⟫ = ⟪y.snd, x.fst⟫ := by
    apply extend_symmetry
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
    change ⟪ε • g i, f k⟫ = ⟪ε • g k, f i⟫
    rw [real_inner_smul_left, real_inner_smul_left, h]
  let ι₁ : E →L[ℝ] P := (prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)
  let p := K.starProjection.comp ι₁
  let L := (fstL 2 ℝ E E).comp p
  let M := ε⁻¹ • (sndL 2 ℝ E E).comp p
  have hM (x : E) : ε • M x = (p x).snd := smul_inv_smul₀ hε.ne' _
  have hm x : p x ∈ K := K.starProjection_apply_mem _
  have hd (i : ι) : ‖ι₁ (f i) - p (f i)‖ ≤ ε * ‖g i‖ := by
    change ‖ι₁ (f i) - K.starProjection (ι₁ (f i))‖ ≤ _
    rw [Submodule.starProjection_minimal]
    refine (ciInf_le ⟨0, forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨v i, hv i⟩).trans ?_
    change ‖toLp 2 (f i, (0 : E)) - toLp 2 (f i, ε • g i)‖ ≤ _
    rw [← toLp_sub, Prod.mk_sub_mk, sub_self, zero_sub, norm_toLp_snd, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  refine ⟨L, M, fun x => ?_, fun x y => ?_, fun i => ?_, fun i => ?_, fun x i => ?_⟩
  · exact (WithLp.norm_fst_le E (p x)).trans
      ((K.norm_starProjection_apply_le (ι₁ x)).trans_eq (norm_toLp_fst _ _ _ x))
  · have e := hs _ (hm x) _ (hm y)
    rw [← hM, ← hM, real_inner_smul_left, real_inner_smul_left] at e
    exact mul_left_cancel₀ hε.ne' e
  · exact (WithLp.norm_fst_le E _).trans (hd i)
  · have e := (WithLp.norm_snd_le E _).trans (hd i)
    change ‖(0 : E) - (p (f i)).snd‖ ≤ _ at e
    rw [zero_sub, norm_neg, ← hM, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at e
    exact le_of_mul_le_mul_left e hε
  · have e := hs _ (hm x) _ (hv i)
    change ⟪(p x).snd, f i⟫ = ⟪ε • g i, L x⟫ at e
    rw [← hM, real_inner_smul_left, real_inner_smul_left] at e
    exact mul_left_cancel₀ hε.ne' e

private lemma approx_map (h : ∀ i k, ⟪g i, f k⟫ = ⟪g k, f i⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : E →L[ℝ] E, (∀ x y, ⟪B x, y⟫ = ⟪B y, x⟫) ∧ (∀ i, ‖B (f i)‖ ≤ ‖g i‖) ∧
      ∀ i k, |⟪B (f i), f k⟫ - ⟪g i, f k⟫| ≤ ε * (2 * ‖g i‖ * ‖g k‖) := by
  obtain ⟨L, M, hl, hs, hd, hm, hc⟩ := scaled_projection h hε
  let B := (ContinuousLinearMap.adjoint L).comp M
  have he (x y : E) : ⟪B x, y⟫ = ⟪M x, L y⟫ := L.adjoint_inner_left y (M x)
  refine ⟨B, fun x y => by rw [he, he, hs], fun i => ?_, fun i k => ?_⟩
  · by_cases h0 : B (f i) = 0
    · rw [h0, norm_zero]; exact norm_nonneg _
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h0)
    rw [← sq, ← real_inner_self_eq_norm_sq, he]
    exact (real_inner_le_norm _ _).trans (mul_le_mul (hm i) (hl _) (norm_nonneg _) (norm_nonneg _))
  · have h₁ := (abs_real_inner_le_norm (M (f i)) (f k - L (f k))).trans
      (mul_le_mul (hm i) (hd k) (norm_nonneg _) (norm_nonneg _))
    have h₂ := (abs_real_inner_le_norm (g k) (f i - L (f i))).trans
      (mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _))
    rw [inner_sub_right, hc, abs_le] at h₁
    rw [inner_sub_right, abs_le] at h₂
    rw [he, h i k, abs_le]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- In a real Hilbert space, let `(f i,g i)` be any family of pairs satisfying
`⟪g i,f k⟫ = ⟪g k,f i⟫` for every `i,k`. There are bounded symmetric maps `B j` such
that `‖B j (f i)‖ ≤ ‖g i‖` for all `i,j` and `B j (f i)` converges to `g i` against
all vectors in the closed span of the `f k`. -/
public theorem symmetric_approximation (h : ∀ i k, ⟪g i, f k⟫ = ⟪g k, f i⟫) :
    ∃ B : ℕ → E →L[ℝ] E, (∀ j x y, ⟪B j x, y⟫ = ⟪B j y, x⟫) ∧
      (∀ j i, ‖B j (f i)‖ ≤ ‖g i‖) ∧
      ∀ i, ∀ y ∈ (Submodule.span ℝ (range f)).topologicalClosure,
        Tendsto (fun j => ⟪B j (f i), y⟫) atTop (𝓝 ⟪g i, y⟫) := by
  obtain ⟨ε, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose B hs hb he using fun j => approx_map h (hp j)
  refine ⟨B, hs, hb, fun i => extend_limit (fun j => hb j i) (fun k => ?_)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => he j i k)
    (by simpa using ht.mul_const (2 * ‖g i‖ * ‖g k‖))

end MathlibExt.Analysis.SymmetricEnergy
