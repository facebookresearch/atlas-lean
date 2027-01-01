/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Scaling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform drift over long intervals

The control function penalizes positive log levels of all species, but negative
levels only on the surviving prefix. After one unit all positive levels are
controlled by the input oscillation. If the control function is still large,
a survivor starts the remaining interval far below zero, forcing a positive
weighted log increment by the fluid limit.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open Set Real Filter Topology

variable {p : FoodChainParams} {j : ℕ} {w : State p} {C A B T : ℝ} {u q : ℝ → State p}

/-- The largest positive part among the log levels. -/
def height {p : FoodChainParams} (y : State p) : ℝ := ‖fun i => max (y i) 0‖

/-- The penalty for positive levels minus the weighted sum of the log levels. -/
def penalty {p : FoodChainParams} (w : State p) (A : ℝ) (y : State p) : ℝ :=
  A * height y - ∑ i, w i * y i

/-- Oscillation at most `B` for each coordinate on the interval `[0,T]`. -/
def Oscillation {p : FoodChainParams} (u : ℝ → State p) (T B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ i, u t i - u s i ≤ B

/-- A continuous function `V ≥ 0` with constants `K ≥ 1` and `η > 0`. It dominates
the largest positive log level, and `K * V` bounds the absolute log levels below `j`.
On any solution segment of length `T ≥ 1` with input oscillations at most `B ≥ 0`,
its increase is at most `K * (1 + T + B)`. For length `1+T` with `T ≥ 1`, it decreases
by at least `T/2` if it starts above `K*T` and `1+B ≤ η*T`. -/
structure BlockControl (p : FoodChainParams) (j : ℕ) (V : State p → ℝ) (K η : ℝ) : Prop where
  continuous : Continuous V
  nonneg : ∀ y, 0 ≤ V y
  upper : ∀ y, height y ≤ V y
  lower : ∀ y, ∀ i : Fin p.n, i.val < j → |y i| ≤ K * V y
  large : 1 ≤ K
  small : 0 < η
  increase : ∀ {u q T B}, p.Segment u q T → 1 ≤ T → 0 ≤ B → Oscillation u T B →
    V (p.levels u q T) - V (u 0) ≤ K * (1 + T + B)
  decrease : ∀ {u q T B}, p.Segment u q (1 + T) → 1 ≤ T → 0 ≤ B → Oscillation u (1 + T) B →
    1 + B ≤ η * T → K * T < V (u 0) → V (p.levels u q (1 + T)) - V (u 0) ≤ -(T / 2)

/-- Every coordinate is at most the largest positive log level. -/
theorem le_height (y : State p) (i : Fin p.n) : y i ≤ height y := by
  have hi := norm_le_pi_norm (fun i => max (y i) 0) i
  rw [Real.norm_eq_abs] at hi
  exact (le_max_left _ _).trans ((le_abs_self _).trans hi)

private lemma height_le {y : State p} (hB : 0 ≤ B) (h : ∀ i, y i ≤ B) : height y ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (h i) hB

private lemma weight_nonneg (hw : p.DriftWeights j w) (i) : 0 ≤ w i := by
  rcases lt_or_ge i.val j with hi | hi
  · exact (hw.pos i hi).le
  exact (hw.vanish i hi).ge

private lemma penalty_control (hw : p.DriftWeights j w) (ha : 1 + ∑ i, w i ≤ A) :
    (∀ y, height y ≤ penalty w A y) ∧
      ∃ L : ℝ, 1 ≤ L ∧ ∀ y, ∀ i : Fin p.n, i.val < j → |y i| ≤ L * penalty w A y := by
  have h (y : State p) : height y + ∑ i, w i * (height y - y i) ≤ penalty w A y := by
    simp only [penalty, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ height y from norm_nonneg _)]
  have hn (y : State p) (i) (_ : i ∈ Finset.univ) : 0 ≤ w i * (height y - y i) :=
    mul_nonneg (weight_nonneg hw i) (sub_nonneg.mpr (le_height y i))
  have hup (y : State p) := (le_add_of_nonneg_right (Finset.sum_nonneg (hn y))).trans (h y)
  let z : State p := fun i => (w i)⁻¹
  refine ⟨hup, 1 + ‖z‖, le_add_of_nonneg_right (norm_nonneg _), ?_⟩
  intro y i hi
  have hr : 0 ≤ height y := norm_nonneg _
  have hv := hr.trans (hup y)
  have hw' := hw.pos i hi
  have hz : (w i)⁻¹ ≤ ‖z‖ := (le_abs_self _).trans (norm_le_pi_norm z i)
  have hm : -y i ≤ (w i)⁻¹ * penalty w A y := by
    rw [le_inv_mul_iff₀ hw']
    linarith [h y, Finset.single_le_sum (hn y) (Finset.mem_univ i), mul_nonneg hw'.le hr]
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hz hv]
  · linarith [le_height y i, hup y, mul_nonneg (norm_nonneg z) hv]

private lemma gain (hc : 1 ≤ C) (hj : p.InvasionCut j) (hw : p.DriftWeights j w) :
    ∃ η : ℝ, 0 < η ∧ ∀ {u q T δ}, p.ScaledBounds u q T C δ → δ ≤ η → 1 ≤ η * T →
      (∃ i : Fin p.n, i.val < j ∧ u 0 i ≤ -(C + 2) * T) →
      3 / 4 * T ≤ ∑ i, w i * p.logStep T (q T) i := by
  by_contra! h
  choose u q T δ hb hδ hT hlow hbad using fun n : ℕ =>
    h (1 / ((n : ℝ) + 1)) (by positivity)
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hF
  have ht : Tendsto T (F : Filter ℕ) atTop := by
    apply tendsto_atTop_mono _ hn
    intro n
    have ht' := hT n
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at ht'
    linarith
  have he : Tendsto δ (F : Filter ℕ) (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (F : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right
        (show (0 : ℝ) ≤ 1 by norm_num)) hn)
    exact squeeze_zero (fun n => (hb n).error) hδ hu
  obtain ⟨a, Q, hq, ha, hlim⟩ := fluid_limit hc ht he (Eventually.of_forall hb)
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ n in (F : Filter ℕ), ∃ i : Fin p.n, i.val < j ∧ u n 0 i ≤ -(C + 2) * T n from
      Eventually.of_forall hlow)
  have hai : a i ≤ -(C + 2) := by
    apply le_of_tendsto (ha i)
    filter_upwards [hi] with n hh
    exact max_le le_rfl ((div_le_iff₀ (hb n).time).mpr hh.2)
  have hneg (t : ℝ) (hmem : t ∈ Ioo 0 1) : a i + p.logStep t (Q t) i < 0 := by
    have hmem' := Ioo_subset_Icc_self hmem
    have hstep : p.logStep t (Q t) i ≤ C := by
      have hu := (tendsto_const_nhds (x := C)).add he
      rw [add_zero] at hu
      apply le_of_tendsto_of_tendsto (hlim t hmem' i).2 hu
      filter_upwards with n
      have hinc := ((hb n).inc t hmem' 0 ⟨le_rfl, zero_le_one⟩ i).2
      have hs : p.logStep 0 0 = 0 := by funext k; simp [logStep]
      simp only [mul_zero, (hb n).seg.start, hs, Pi.zero_apply, zero_div, sub_zero,
        abs_of_nonneg hmem'.1] at hinc
      exact (abs_le.mp hinc).2.trans (add_le_add_left
        (mul_le_of_le_one_right (by linarith : 0 ≤ C) hmem'.2) _)
    linarith
  have hunit := hq.unit_gain p.prefixAlgebra hj hw i hi.exists.choose_spec.1 hneg
  have hsum := tendsto_finsetSum Finset.univ fun l _ =>
    ((hlim 1 ⟨zero_le_one, le_rfl⟩ l).2).const_mul (w l)
  simp only [mul_one, hunit] at hsum
  have hle : (1 : ℝ) ≤ 3 / 4 := by
    apply le_of_tendsto hsum
    filter_upwards with n
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact (div_le_iff₀ (hb n).time).mpr (hbad n).le
  norm_num at hle

private lemma coarse_drift (hw : p.DriftWeights j w) :
    ∃ A D : ℝ, 1 + ∑ i, w i ≤ A ∧ 1 ≤ D ∧
      ∀ {u q T B}, p.Segment u q T → 1 ≤ T → 0 ≤ B → Oscillation u T B →
      height (p.levels u q T) ≤ D * (1 + B) ∧
      penalty w A (p.levels u q T) - penalty w A (u 0) ≤ D * (1 + T + B) ∧
      penalty w A (p.levels u q T) - penalty w A (u 0) ≤
        D * (1 + B) - ∑ i, w i * p.logStep T (q T) i := by
  obtain ⟨L, hl, hshort⟩ := p.segment_bound
  obtain ⟨H, hh, hlong⟩ := p.delayed_bound
  let W := ∑ i, w i
  have hw0 : 0 ≤ W := Finset.sum_nonneg fun i _ => weight_nonneg hw i
  let A := 1 + W + W * L
  let D := H + 1 + A * H + W + W * L
  have ha : 1 + W ≤ A := le_add_of_nonneg_right (mul_nonneg hw0 hl.le)
  have ha' : 0 ≤ A := by linarith
  have hd : A * H + W + W * L + 1 + H = D := by unfold D; ring
  have hwL := mul_nonneg hw0 hl.le
  have haH := mul_nonneg ha' hh.le
  refine ⟨A, D, ha, by linarith, ?_⟩
  intro u q T B hs ht hb ho
  have ht0 := zero_le_one.trans ht
  let R := height (u 0)
  have hr : 0 ≤ R := norm_nonneg _
  have htop := height_le (mul_nonneg hh.le (by linarith : 0 ≤ 1 + B)) (hlong hs ht hb ho)
  have htop' := mul_le_mul_of_nonneg_left htop ha'
  have hinput (t) (ht' : t ∈ Icc 0 T) (i) : u t i ≤ R + B := by
    have hi : u 0 i ≤ R := le_height _ _
    linarith [ho t ht' 0 (left_mem_Icc.mpr ht0) i]
  have hstep := hshort hs ht0 (add_nonneg hr hb) hinput
  have hgain : -(W * (L * (T + (R + B)))) ≤ ∑ i, w i * p.logStep T (q T) i := by
    change -((∑ i, w i) * _) ≤ _
    rw [← mul_neg, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg hw i)
    have hi := norm_le_pi_norm (p.logStep T (q T)) i
    rw [Real.norm_eq_abs] at hi
    linarith [norm_nonneg (q T), neg_le_abs (p.logStep T (q T) i)]
  have hn : ∑ i, w i * u 0 i ≤ (∑ i, w i * u T i) + W * B := by
    unfold W
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    have hi := ho 0 (left_mem_Icc.mpr ht0) T (right_mem_Icc.mpr ht0) i
    exact mul_le_mul_of_nonneg_left (by linarith) (weight_nonneg hw i)
  have hd1 : A * H + W ≤ D := by linarith
  have hd2 : W * L ≤ D := by linarith
  refine ⟨htop.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)), ?_⟩
  change A * height (p.levels u q T) - _ - (A * R - _) ≤ _ ∧ _
  have he : (∑ i, w i * p.levels u q T i) =
      (∑ i, w i * u T i) + ∑ i, w i * p.logStep T (q T) i := by
    simp only [levels, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hdr : W * L ≤ A := by unfold A; linarith
  have hbd := mul_le_mul_of_nonneg_right (show A * H + W + W * L ≤ D by linarith)
    (show 0 ≤ 1 + T + B by linarith)
  constructor
  · rw [he]
    linarith [mul_le_mul_of_nonneg_right hdr hr, mul_nonneg (add_nonneg haH hw0) ht0]
  · unfold penalty
    rw [he]
    change A * _ - _ - (A * R - _) ≤ _
    linarith [mul_le_mul_of_nonneg_right hd1 (show 0 ≤ 1 + B by linarith), mul_nonneg ha' hr]

private lemma high_start (hw : p.DriftWeights j w) (ha : 1 + ∑ i, w i ≤ A)
    {D : ℝ} {y : State p}
    (hy : height y ≤ D * T) (hv : (A * D + (∑ i, w i) * (C + 2)) * T < penalty w A y) :
    ∃ i : Fin p.n, i.val < j ∧ y i ≤ -(C + 2) * T := by
  by_contra! h
  have hw0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => weight_nonneg hw i
  have hb : (∑ i, w i) * (-(C + 2) * T) ≤ ∑ i, w i * y i := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rcases lt_or_ge i.val j with hi | hi
    · exact mul_le_mul_of_nonneg_left (h i hi).le (weight_nonneg hw i)
    · simp [hw.vanish _ hi]
  unfold penalty at hv
  linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ A by linarith)]

private lemma block_decrease (hw : p.DriftWeights j w) (hj : p.InvasionCut j)
    (ha : 1 + ∑ i, w i ≤ A) {D : ℝ} (hd : 1 ≤ D)
    (hg : ∀ {u q T B}, p.Segment u q T → 1 ≤ T → 0 ≤ B → Oscillation u T B →
      height (p.levels u q T) ≤ D * (1 + B) ∧
      penalty w A (p.levels u q T) - penalty w A (u 0) ≤ D * (1 + T + B) ∧
      penalty w A (p.levels u q T) - penalty w A (u 0) ≤
        D * (1 + B) - ∑ i, w i * p.logStep T (q T) i) :
    ∃ K η : ℝ, 0 < η ∧ ∀ {u q T B}, p.Segment u q (1 + T) → 1 ≤ T → 0 ≤ B →
      Oscillation u (1 + T) B → 1 + B ≤ η * T → K * T < penalty w A (u 0) →
      penalty w A (p.levels u q (1 + T)) - penalty w A (u 0) ≤ -(T / 2) := by
  obtain ⟨C, hc, hscale⟩ := p.scaled_bounds
  obtain ⟨e, he, hgain⟩ := gain hc hj hw
  have hd0 : 0 < D := by linarith
  have hc0 : 0 < C := by linarith
  let η := min (min 1 e) (min (1 / (12 * D)) (e / (C * (D + 2))))
  let K := A * D + (∑ i, w i) * (C + 2)
  refine ⟨K + 2 * D + 1, η, by unfold η; positivity, ?_⟩
  intro u q T B h ht hb ho hη hv
  have ht0 := zero_le_one.trans ht
  have ht' := zero_lt_one.trans_le ht
  have hη' : 1 + B ≤ 1 * T ∧ 1 + B ≤ e * T := by
    have haux := hη.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0)
    rwa [min_mul_of_nonneg _ _ ht0, le_min_iff] at haux
  have hη'' : 1 + B ≤ 1 / (12 * D) * T ∧ 1 + B ≤ e / (C * (D + 2)) * T := by
    have haux := hη.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht0)
    rwa [min_mul_of_nonneg _ _ ht0, le_min_iff] at haux
  have hsmall : D * (1 + B) ≤ T / 12 := by
    have hi := hη''.1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hi
    linarith
  have hBT : 1 + B ≤ T := by linarith [hη'.1]
  obtain ⟨hheight, hdiff, _⟩ := hg (h.restrict (by linarith : 1 ≤ 1 + T)) le_rfl hb
    (fun t h1 s h2 => ho t ⟨h1.1, by linarith [h1.2]⟩ s ⟨h2.1, by linarith [h2.2]⟩)
  let v (t : ℝ) := u (1 + t) + p.logStep 1 (q 1)
  let r (t : ℝ) := q (1 + t) - q 1
  have hs : p.Segment v r T := by simpa only [add_sub_cancel_left] using h.restart zero_le_one
  have hv0 : v 0 = p.levels u q 1 := by simp [v, levels]
  have hvT : p.levels v r T = p.levels u q (1 + T) := by
    funext i
    simp only [levels, v, r, logStep, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
    ring
  have hvB : Oscillation v T B := by
    intro t ht' s hs' i
    simp only [v, Pi.add_apply, add_sub_add_right_eq_sub]
    exact ho _ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ _
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ i
  obtain ⟨_, hinc, hdec⟩ := hg hs ht hb hvB
  rw [hvT, hv0] at hinc hdec
  by_cases hhigh : K * T < penalty w A (p.levels u q 1)
  · have hlow := high_start (C := C) hw ha (hheight.trans (mul_le_mul_of_nonneg_left hBT hd0.le))
      hhigh
    let U := D * (1 + B) + B
    have hinput (t) (ht' : t ∈ Icc 0 T) (i : Fin p.n) : v t i ≤ U := by
      have h0 := hvB t ht' 0 (left_mem_Icc.mpr ht0) i
      rw [hv0] at h0
      unfold U
      linarith [le_height (p.levels u q 1) i]
    have herr : C * ((1 + U + B) / T) ≤ e := by
      have hi := hη''.2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hi
      rw [← mul_div_assoc, div_le_iff₀ ht']
      unfold U
      linarith
    rw [← hv0] at hlow
    have hg' := hgain (hscale hs ht' (show 0 ≤ U by unfold U; positivity) hb hinput hvB)
      herr (by linarith [hη'.2]) hlow
    linarith [mul_nonneg hd0.le hb]
  · push Not at hhigh
    linarith [mul_le_mul_of_nonneg_left hBT hd0.le]

/-- Every invasion cut of length at most `n` admits a control function with uniform
long-interval drift, without any rank hypothesis on the noise. -/
theorem InvasionCut.block_control (hj : p.InvasionCut j) (hj' : j ≤ p.n) :
    ∃ V K η, p.BlockControl j V K η := by
  obtain ⟨w, hw⟩ := hj.exists_weights hj'
  obtain ⟨A, D, ha, hd, hg⟩ := coarse_drift hw
  obtain ⟨hup, L, hl, hlow⟩ := penalty_control hw ha
  obtain ⟨K, η, hη, hdec⟩ := block_decrease hw hj ha hd hg
  let M := max (max D L) K
  have hD : D ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL : L ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK : K ≤ M := le_max_right _ _
  have hn (y : State p) : 0 ≤ penalty w A y := (norm_nonneg _).trans (hup y)
  refine ⟨penalty w A, M, η, ?_, hn, hup, ?_, hd.trans hD, hη, ?_, ?_⟩
  · unfold penalty height
    fun_prop
  · exact fun y i hi => (hlow y i hi).trans (mul_le_mul_of_nonneg_right hL (hn y))
  · intro u q T B h ht hb ho
    exact (hg h ht hb ho).2.1.trans (mul_le_mul_of_nonneg_right hD (by linarith))
  · intro u q T B h ht hb ho he hv
    exact hdec h ht hb ho he ((mul_le_mul_of_nonneg_right hK (by linarith)).trans_lt hv)

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
