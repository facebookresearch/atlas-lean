/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.LocalCompactness

import Mathlib.Tactic.Linarith

/-!
# Convergence in `L¹` on discs

Convergence in `L¹` on every disc of the plane is compatible with linear operations, minima and
translations, and preserves inequalities up to errors tending to zero in `L¹` on discs.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology

namespace ValueDistribution

/-- The locally integrable functions `W k` converge to the locally integrable function `w` along the
filter `l`, in `L¹` on every disc. -/
structure TendstoLocL1 {ι : Type*} (l : Filter ι) (W : ι → ℂ → ℝ) (w : ℂ → ℝ) : Prop where
  integrable : ∀ k, LocallyIntegrable (W k)
  integrable_limit : LocallyIntegrable w
  tendsto : ∀ R : ℝ, Tendsto (fun k ↦ ∫ z in closedBall (0 : ℂ) R, |W k z - w z|) l (𝓝 0)

theorem integrableOn_closedBall {φ : ℂ → ℝ} (h : LocallyIntegrable φ) (c : ℂ) (R : ℝ) :
    IntegrableOn φ (closedBall c R) := h.integrableOn_isCompact (isCompact_closedBall _ _)

namespace TendstoLocL1

variable {ι : Type*} {l : Filter ι} {W W' : ι → ℂ → ℝ} {w w' : ℂ → ℝ}

theorem integrableOn_abs_sub (h : TendstoLocL1 l W w) (k : ι) (R : ℝ) :
    IntegrableOn (fun z ↦ |W k z - w z|) (closedBall 0 R) :=
  ((integrableOn_closedBall (h.integrable k) 0 R).sub
    (integrableOn_closedBall h.integrable_limit 0 R)).abs

-- A pointwise bound for the differences implies convergence.
theorem of_le {V : ι → ℂ → ℝ} {v : ℂ → ℝ} (h : TendstoLocL1 l W w) (h' : TendstoLocL1 l W' w')
    (hV : ∀ k, LocallyIntegrable (V k)) (hv : LocallyIntegrable v) {C : ℝ}
    (hle : ∀ k z, |V k z - v z| ≤ C * |W k z - w z| + |W' k z - w' z|) : TendstoLocL1 l V v := by
  refine ⟨hV, hv, fun R ↦ ?_⟩
  have h1 := ((h.tendsto R).const_mul C).add (h'.tendsto R)
  rw [mul_zero, add_zero] at h1
  refine squeeze_zero (fun k ↦ integral_nonneg fun z ↦ abs_nonneg _) (fun k ↦ ?_) h1
  have i1 := (h.integrableOn_abs_sub k R).const_mul C
  have i2 := h'.integrableOn_abs_sub k R
  rw [← integral_const_mul, ← integral_add i1 i2]
  exact integral_mono (((integrableOn_closedBall (hV k) 0 R).sub
    (integrableOn_closedBall hv 0 R)).abs) (i1.add i2) fun z ↦ hle k z

theorem const (l : Filter ι) {w : ℂ → ℝ} (hw : LocallyIntegrable w) :
    TendstoLocL1 l (fun _ ↦ w) w :=
  ⟨fun _ ↦ hw, hw, fun R ↦ by simpa using tendsto_const_nhds⟩

theorem add (h : TendstoLocL1 l W w) (h' : TendstoLocL1 l W' w') :
    TendstoLocL1 l (fun k z ↦ W k z + W' k z) fun z ↦ w z + w' z := by
  refine h.of_le h' (C := 1) (fun k ↦ (h.integrable k).add (h'.integrable k))
    (h.integrable_limit.add h'.integrable_limit) fun k z ↦ ?_
  rw [one_mul, add_sub_add_comm]
  exact abs_add_le _ _

theorem sub_const_mul (h : TendstoLocL1 l W w) (h' : TendstoLocL1 l W' w') (C : ℝ) :
    TendstoLocL1 l (fun k z ↦ W k z - C * W' k z) fun z ↦ w z - C * w' z := by
  refine h'.of_le h (C := |C|) (fun k ↦ (h.integrable k).sub ((h'.integrable k).smul C))
    (h.integrable_limit.sub (h'.integrable_limit.smul C)) fun k z ↦ ?_
  have h1 : W k z - C * W' k z - (w z - C * w' z) = -(C * (W' k z - w' z)) + (W k z - w z) := by
    ring
  rw [h1]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_neg, abs_mul]

theorem neg_min (h : TendstoLocL1 l W w) (h' : TendstoLocL1 l W' w') :
    TendstoLocL1 l (fun k z ↦ -min (W k z) (W' k z)) fun z ↦ -min (w z) (w' z) := by
  have hinf {φ ψ : ℂ → ℝ} (hφ : LocallyIntegrable φ) (hψ : LocallyIntegrable ψ) :
      LocallyIntegrable fun z ↦ -min (φ z) (ψ z) := by
    intro z
    obtain ⟨s, hs, hsi⟩ := hφ z
    obtain ⟨t, ht, hti⟩ := hψ z
    exact ⟨s ∩ t, inter_mem hs ht,
      (Integrable.inf (hsi.mono_set inter_subset_left) (hti.mono_set inter_subset_right)).neg⟩
  refine h.of_le h' (C := 1) (fun k ↦ hinf (h.integrable k) (h'.integrable k))
    (hinf h.integrable_limit h'.integrable_limit) fun k z ↦ ?_
  rw [one_mul, ← neg_sub', abs_neg]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · linarith [abs_nonneg (W' k z - w' z)]
  · linarith [abs_nonneg (W k z - w z)]

theorem finset_sum {β : Type*} (s : Finset β) {W : β → ι → ℂ → ℝ} {w : β → ℂ → ℝ}
    (h : ∀ b ∈ s, TendstoLocL1 l (W b) (w b)) :
    TendstoLocL1 l (fun k z ↦ ∑ b ∈ s, W b k z) fun z ↦ ∑ b ∈ s, w b z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const l (continuous_const.locallyIntegrable)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

-- The integrals over a measurable subset of a disc converge.
theorem tendsto_setIntegral (h : TendstoLocL1 l W w) {K : Set ℂ} {R : ℝ}
    (hKR : K ⊆ closedBall 0 R) :
    Tendsto (fun k ↦ ∫ z in K, W k z) l (𝓝 (∫ z in K, w z)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) (h.tendsto R)
  have i1 : IntegrableOn (W k) K := (integrableOn_closedBall (h.integrable k) 0 R).mono_set hKR
  have i2 : IntegrableOn w K := (integrableOn_closedBall h.integrable_limit 0 R).mono_set hKR
  rw [Real.dist_eq, ← integral_sub i1 i2]
  exact abs_integral_le_integral_abs.trans (setIntegral_mono_set (h.integrableOn_abs_sub k R)
    (Eventually.of_forall fun z ↦ abs_nonneg _) (Eventually.of_forall hKR))

-- Limits of functions that are non-negative up to errors tending to zero are non-negative.
theorem ae_nonneg [l.NeBot] (h : TendstoLocL1 l W w)
    (he : ∀ R : ℝ, ∃ e : ι → ℂ → ℝ, (∀ᶠ k in l, IntegrableOn (e k) (closedBall 0 R)) ∧
      Tendsto (fun k ↦ ∫ z in closedBall (0 : ℂ) R, e k z) l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ᵐ z ∂volume.restrict (closedBall (0 : ℂ) R), 0 ≤ e k z ∧ -e k z ≤ W k z) :
    ∀ᵐ z, 0 ≤ w z := by
  have hball : ∀ n : ℕ, ∀ᵐ z ∂volume.restrict (closedBall (0 : ℂ) n), 0 ≤ w z := by
    intro n
    obtain ⟨e, hei, het, hle⟩ := he n
    have hwi := integrableOn_closedBall h.integrable_limit 0 n
    have hwi' : IntegrableOn (fun z ↦ max (-w z) 0) (closedBall 0 n) := hwi.neg.pos_part
    have h1 : ∫ z in closedBall (0 : ℂ) n, max (-w z) 0 ≤ 0 := by
      have h2 := (h.tendsto n).add het
      rw [add_zero] at h2
      refine ge_of_tendsto h2 ?_
      filter_upwards [hei, hle] with k hk1 hk2
      have i1 := h.integrableOn_abs_sub k n
      rw [← integral_add i1 hk1]
      refine integral_mono_ae hwi' (i1.add hk1) (hk2.mono fun z hz ↦ ?_)
      refine max_le ?_ (add_nonneg (abs_nonneg _) hz.1)
      have := le_abs_self (W k z - w z)
      simp only
      linarith [hz.2]
    have h2 := (integral_eq_zero_iff_of_nonneg (fun z ↦ le_max_right _ _) hwi').1
      (le_antisymm h1 (integral_nonneg fun z ↦ le_max_right _ _))
    filter_upwards [h2] with z hz
    have h3 : max (-w z) 0 = 0 := hz
    linarith [le_max_left (-w z) 0]
  have h1 : ∀ᵐ z : ℂ, ∀ n : ℕ, z ∈ closedBall (0 : ℂ) n → 0 ≤ w z :=
    ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_closedBall).1 (hball n)
  filter_upwards [h1] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  exact hz n (by simpa using hn)

-- Limits are unique almost everywhere.
theorem ae_eq [l.NeBot] (h : TendstoLocL1 l W w) (h' : TendstoLocL1 l W w') : ∀ᵐ z, w z = w' z := by
  have h0 {w w' : ℂ → ℝ} (h : TendstoLocL1 l W w) (h' : TendstoLocL1 l W w') :
      ∀ᵐ z, 0 ≤ w z - 1 * w' z := by
    refine (h.sub_const_mul h' 1).ae_nonneg fun R ↦ ⟨fun _ _ ↦ 0, ?_, ?_, ?_⟩
    · exact Eventually.of_forall fun k ↦ integrableOn_zero
    · simp
    · exact Eventually.of_forall fun k ↦ Eventually.of_forall fun z ↦ by simp
  filter_upwards [h0 h h', h0 h' h] with z h1 h2
  linarith

-- Translates converge to the translate of the limit.
theorem comp_add_right (h : TendstoLocL1 l W w) (c : ℂ) :
    TendstoLocL1 l (fun k z ↦ W k (z + c)) fun z ↦ w (z + c) := by
  have hT : MeasurePreserving (fun z : ℂ ↦ z + c) := measurePreserving_add_right volume c
  have hTe : MeasurableEmbedding (fun z : ℂ ↦ z + c) := measurableEmbedding_addRight c
  have hloc {φ : ℂ → ℝ} (hφ : LocallyIntegrable φ) : LocallyIntegrable fun z ↦ φ (z + c) := by
    rw [locallyIntegrable_iff]
    intro K hK
    have h1 : IsCompact ((fun z ↦ z + c) '' K) := hK.image (by fun_prop)
    have h2 := (hT.integrableOn_comp_preimage hTe).2 (hφ.integrableOn_isCompact h1)
    exact h2.mono_set (subset_preimage_image _ _)
  refine ⟨fun k ↦ hloc (h.integrable k), hloc h.integrable_limit, fun R ↦ ?_⟩
  refine squeeze_zero (fun k ↦ integral_nonneg fun z ↦ abs_nonneg _) (fun k ↦ ?_)
    (h.tendsto (R + ‖c‖))
  have h1 := hT.setIntegral_preimage_emb hTe (fun z ↦ |W k z - w z|) (closedBall 0 (R + ‖c‖))
  rw [← h1]
  refine setIntegral_mono_set ((hT.integrableOn_comp_preimage hTe).2
    (h.integrableOn_abs_sub k (R + ‖c‖))) (Eventually.of_forall fun z ↦ abs_nonneg _)
    (Eventually.of_forall fun z hz ↦ ?_)
  change z + c ∈ closedBall (0 : ℂ) (R + ‖c‖)
  have hz' : z ∈ closedBall (0 : ℂ) R := hz
  rw [mem_closedBall_zero_iff] at hz' ⊢
  exact (norm_add_le _ _).trans (by linarith)

end TendstoLocL1

end ValueDistribution
