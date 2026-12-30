/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.LogFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Long-time scaling of the cumulative densities

An additive error in the increment bounds vanishes after scaling. Take pointwise
limits along an ultrafilter, so all coordinates and times use the same limit.
The bounds give a Lipschitz limit and the local constancy required at negative
log levels. Truncating the initial levels from below also allows initial densities
that vanish faster than exponentially along the family of segments.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open Real Filter Set Topology

variable {p : FoodChainParams} {T U B C δ : ℝ} {u q : ℝ → State p}

/-- For a solution segment of length `T > 0`, divide cumulative densities and log
increments by `T` and rescale time to `[0,1]`. Each coordinate then changes by at
most `C * |s - t| + δ` between `s` and `t`, with `δ ≥ 0`. Each log level divided by
`T` is at most `δ`, and each input coordinate divided by `T` differs from its value
at time zero by at most `δ`. -/
structure ScaledBounds (p : FoodChainParams) (u q : ℝ → State p) (T C δ : ℝ) : Prop where
  seg : p.Segment u q T
  time : 0 < T
  error : 0 ≤ δ
  upper : ∀ s ∈ Icc 0 1, ∀ i, p.levels u q (T * s) i / T ≤ δ
  noise : ∀ s ∈ Icc 0 1, ∀ i, |u (T * s) i / T - u 0 i / T| ≤ δ
  inc : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, ∀ i,
    |q (T * s) i / T - q (T * t) i / T| ≤ C * |s - t| + δ ∧
    |p.logStep (T * s) (q (T * s)) i / T - p.logStep (T * t) (q (T * t)) i / T| ≤
      C * |s - t| + δ

private lemma mul_mem (ht : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc 0 1) : T * s ∈ Icc 0 T :=
  ⟨mul_nonneg ht hs.1, mul_le_of_le_one_right ht hs.2⟩

private lemma upper_levels (p : FoodChainParams) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {u q T U B}, p.Segment u q T → 0 ≤ U → 0 ≤ B →
      (∀ t ∈ Icc 0 T, ∀ i, u t i ≤ U) →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ l, u t l - u s l ≤ B) →
      ∀ t ∈ Icc 0 T, ∀ i, p.levels u q t i ≤ D * (1 + U + B) := by
  obtain ⟨A, ha, hshort⟩ := p.segment_bound
  obtain ⟨D, hd, hlong⟩ := p.delayed_bound
  refine ⟨1 + A + D, by linarith, ?_⟩
  intro u q T U B h hu hb hU hB t ht i
  have hs := h.restrict ht.2
  rcases le_total 1 t with ht1 | ht1
  · apply (hlong hs ht1 hb (fun s h1 r h2 =>
      hB s ⟨h1.1, h1.2.trans ht.2⟩ r ⟨h2.1, h2.2.trans ht.2⟩) i).trans
    nlinarith [mul_nonneg hd.le hu, mul_nonneg ha.le (add_nonneg hu hb)]
  have hh := hshort hs ht.1 hu (fun s h1 => hU s ⟨h1.1, h1.2.trans ht.2⟩)
  have hi := norm_le_pi_norm (p.logStep t (q t)) i
  rw [Real.norm_eq_abs] at hi
  change u t i + p.logStep t (q t) i ≤ _
  linarith [le_abs_self (p.logStep t (q t) i), hU t ht i, norm_nonneg (q t),
    mul_le_mul_of_nonneg_left ht1 ha.le, mul_nonneg ha.le hb,
    mul_nonneg hd.le (add_nonneg hu hb)]

private lemma increment_bound (h : p.Segment u q T) (ht : 0 < T)
    (hU : 0 ≤ U) (hu : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 s, ∀ i,
      u s i + p.logStep t (q t) i ≤ U)
    (hC : ∀ {u q T U}, p.Segment u q T → 0 ≤ T → 0 ≤ U →
      (∀ t ∈ Icc 0 T, ∀ l, u t l ≤ U) → ‖q T‖ + ‖p.logStep T (q T)‖ ≤ C * (T + U))
    (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht' : t ∈ Icc 0 1) (i : Fin p.n) :
    |q (T * s) i / T - q (T * t) i / T| ≤ C * |s - t| + C * U / T ∧
    |p.logStep (T * s) (q (T * s)) i / T - p.logStep (T * t) (q (T * t)) i / T| ≤
      C * |s - t| + C * U / T := by
  wlog hst : t ≤ s generalizing t s
  · rw [abs_sub_comm s, abs_sub_comm, abs_sub_comm (p.logStep _ _ _ / T)]
    exact this t ht' s hs (le_of_not_ge hst)
  have hs' := mul_mem ht.le hs
  have ht0 := mul_mem ht.le ht'
  have hl := mul_le_mul_of_nonneg_left hst ht.le
  have hseg := (h.restrict hs'.2).restart ht0.1
  have hh := hC hseg (sub_nonneg.mpr hl) hU (fun r hr j =>
    hu _ ⟨add_nonneg ht0.1 hr.1, by linarith [hr.2, hs'.2]⟩ _
      ⟨ht0.1, le_add_of_nonneg_right hr.1⟩ j)
  rw [add_sub_cancel] at hh
  have he : p.logStep (T * s - T * t) (q (T * s) - q (T * t)) =
      p.logStep (T * s) (q (T * s)) - p.logStep (T * t) (q (T * t)) := by
    funext j
    simp only [logStep, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  rw [he] at hh
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos ht, abs_of_nonneg (sub_nonneg.mpr hst),
    div_le_iff₀ ht, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  have hn (v : State p) : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
  have h1 := hn (q (T * s) - q (T * t))
  have h2 := hn (p.logStep (T * s) (q (T * s)) - p.logStep (T * t) (q (T * t)))
  simp only [Pi.sub_apply] at h1 h2
  constructor <;> linarith [abs_nonneg (q (T * s) i - q (T * t) i),
    abs_nonneg (p.logStep (T * s) (q (T * s)) i - p.logStep (T * t) (q (T * t)) i)]

/-- A constant `C ≥ 1` depending only on the chain gives `ScaledBounds` with error
`C * ((1 + U + B) / T)` on any segment of length `T > 0` when `U,B ≥ 0` bound the
inputs from above and their coordinate oscillations, respectively. -/
theorem scaled_bounds (p : FoodChainParams) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {u q T U B}, p.Segment u q T → 0 < T → 0 ≤ U → 0 ≤ B →
      (∀ t ∈ Icc 0 T, ∀ i, u t i ≤ U) →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ l, u t l - u s l ≤ B) →
      p.ScaledBounds u q T C (C * ((1 + U + B) / T)) := by
  obtain ⟨D, hD, hd⟩ := upper_levels p
  obtain ⟨A, hA, ha⟩ := p.segment_bound
  let C := D + A * (D + 1)
  have hdc : D ≤ C := by unfold C; nlinarith
  have hac : A ≤ C := by unfold C; nlinarith
  have hc : 1 ≤ C := hD.trans hdc
  refine ⟨C, hc, ?_⟩
  intro u q T U B h ht hu hb hU hB
  let E := 1 + U + B
  have he : B ≤ E := by unfold E; linarith
  have he' : 0 ≤ E := hb.trans he
  have herr : D * E / T ≤ C * (E / T) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdc he') ht.le
  have hup := hd h hu hb hU hB
  refine ⟨h, ht, by exact (div_nonneg (mul_nonneg (by linarith) he') ht.le).trans herr, ?_, ?_, ?_⟩
  · intro s hs i
    exact (div_le_div_of_nonneg_right (hup _ (mul_mem ht.le hs) i) ht.le).trans herr
  · intro s hs i
    rw [← sub_div, abs_div, abs_of_pos ht]
    apply le_trans _ herr
    apply div_le_div_of_nonneg_right _ ht.le
    apply le_trans _ (show B ≤ D * E from he.trans (le_mul_of_one_le_left he' hD))
    exact abs_sub_le_iff.mpr ⟨hB _ (mul_mem ht.le hs) _ (left_mem_Icc.mpr ht.le) i,
      hB _ (left_mem_Icc.mpr ht.le) _ (mul_mem ht.le hs) i⟩
  intro s hs t ht' i
  have hinput (r : ℝ) (hr : r ∈ Icc 0 T) (l : ℝ) (hl : l ∈ Icc 0 r) (j : Fin p.n) :
      u r j + p.logStep l (q l) j ≤ (D + 1) * E := by
    have hl' : l ∈ Icc 0 T := ⟨hl.1, hl.2.trans hr.2⟩
    have hy : u l j + p.logStep l (q l) j ≤ D * E := hup l hl' j
    linarith [hB r hr l hl' j]
  have hi := increment_bound h ht (mul_nonneg (by linarith) he') hinput ha s hs t ht' i
  have hle : A * |s - t| + A * ((D + 1) * E) / T ≤ C * |s - t| + C * (E / T) := by
    apply add_le_add (mul_le_mul_of_nonneg_right hac (abs_nonneg _))
    rw [← mul_div_assoc, ← mul_assoc]
    apply div_le_div_of_nonneg_right _ ht.le
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) he'
  exact ⟨hi.1.trans hle, hi.2.trans hle⟩

variable {α : Type*} {F : Ultrafilter α} {τ ε : α → ℝ} {b x : α → ℝ → State p}

private lemma bounded_limit {f : α → ℝ} {A : ℝ} (h : ∀ᶠ n in (F : Filter α), |f n| ≤ A) :
    ∃ a : ℝ, Tendsto f (F : Filter α) (𝓝 a) := by
  have hm : Icc (-A) A ∈ F.map f := show ∀ᶠ n in (F : Filter α), f n ∈ Icc (-A) A from
    h.mono fun _ ha => abs_le.mp ha
  obtain ⟨a, _, ha⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc (F.map f) hm
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a, ha⟩

private lemma scaled_step_limit {y : State p} {t : ℝ}
    (hT : Tendsto τ (F : Filter α) atTop)
    (hq : ∀ i, Tendsto (fun n => x n (τ n * t) i / τ n) (F : Filter α) (𝓝 (y i)))
    (i : Fin p.n) : Tendsto (fun n => p.logStep (τ n * t) (x n (τ n * t)) i / τ n)
      (F : Filter α) (𝓝 (p.logStep t y i)) := by
  simp only [logStep, Matrix.mulVec, dotProduct, sub_div, Finset.sum_div]
  apply Tendsto.sub
  · apply tendsto_finsetSum
    intro j _
    simpa only [mul_div_assoc] using (hq j).const_mul (p.chainMatrix p.n i j)
  apply tendsto_const_nhds.congr'
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  field_simp

private lemma small_increment (h : p.Segment u q T) (hT : 0 < T) (i : Fin p.n)
    {t s d : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hneg : ∀ r ∈ uIcc t s, p.levels u q (T * r) i / T ≤ -d) :
    |q (T * s) i / T - q (T * t) i / T| ≤ exp (-(d * T)) * |s - t| := by
  have hd (r) (hr : r ∈ uIcc t s) : HasDerivWithinAt (fun r => q (T * r) i / T)
      (exp (p.levels u q (T * r) i)) (uIcc t s) r := by
    have he := ((h.deriv _ (mul_mem hT.le (uIcc_subset_Icc ht hs hr)) i).comp r
      ((hasDerivAt_id' r).const_mul T)).div_const T
    simpa [Function.comp_def, hT.ne'] using he.hasDerivWithinAt (s := uIcc t s)
  have he (r) (hr : r ∈ uIcc t s) : ‖exp (p.levels u q (T * r) i)‖ ≤ exp (-(d * T)) := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, ← neg_mul]
    exact (div_le_iff₀ hT).mp (hneg r hr)
  simpa [Real.norm_eq_abs] using (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he (left_mem_uIcc) (right_mem_uIcc)

private lemma limit_flat {Q : ℝ → State p} {a : State p} (hc : 1 ≤ C)
    (hT : Tendsto τ (F : Filter α) atTop) (hε : Tendsto ε (F : Filter α) (𝓝 0))
    (hb : ∀ᶠ n in (F : Filter α), p.ScaledBounds (b n) (x n) (τ n) C (ε n))
    (ha : ∀ i, Tendsto (fun n => max (-(C + 2)) (b n 0 i / τ n)) (F : Filter α) (𝓝 (a i)))
    (hq : ∀ t ∈ Icc 0 1, ∀ i, Tendsto (fun n => x n (τ n * t) i / τ n)
      (F : Filter α) (𝓝 (Q t i))) (t : ℝ) (ht : t ∈ Ioo 0 1) (i : Fin p.n)
    (hneg : a i + p.logStep t (Q t) i < 0) : ∀ᶠ s in 𝓝 t, Q s i = Q t i := by
  let d := -(a i + p.logStep t (Q t) i) / 4
  have hd : 0 < d := by unfold d; linarith
  have ht' := Ioo_subset_Icc_self ht
  have hh := (ha i).add (scaled_step_limit hT (hq t ht') i)
  have hc' : 0 < C := by linarith
  filter_upwards [Icc_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t (div_pos hd hc')]
    with s hs hst
  have hlim := ((hq s hs i).sub (hq t ht' i)).abs
  have htop : Tendsto (fun n => -(d * τ n)) (F : Filter α) atBot :=
    tendsto_neg_atTop_atBot.comp (hT.const_mul_atTop hd)
  have hzero := (tendsto_exp_atBot.comp htop).mul_const |s - t|
  rw [zero_mul] at hzero
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hlim hzero
  filter_upwards [hb, hh.eventually_lt_const (show a i + p.logStep t (Q t) i < -(3 * d) by
    unfold d; linarith), hε.eventually_lt_const (half_pos hd)] with n hn hsmall herr
  apply small_increment hn.seg hn.time i ht' hs
  intro r hr
  have hr' := uIcc_subset_Icc ht' hs hr
  have hnoise := (abs_le.mp (hn.noise r hr' i)).2
  have hinc := (abs_le.mp (hn.inc r hr' t ht' i).2).2
  have hdist : C * |r - t| < d := by
    rw [mul_comm, ← lt_div_iff₀ hc', ← Real.dist_eq, dist_comm]
    exact (Real.dist_left_le_of_mem_uIcc hr).trans_lt (by rwa [dist_comm])
  change (b n (τ n * r) i + p.logStep _ _ i) / τ n ≤ _
  rw [add_div]
  linarith [le_max_right (-(C + 2)) (b n 0 i / τ n)]

/-- Suppose `ScaledBounds` holds eventually along an ultrafilter with `C ≥ 1` fixed,
horizons tending to infinity, and errors tending to zero. The rescaled cumulative
paths and log increments converge at each time in `[0,1]`. The initial levels divided
by the horizon and clipped below at `-(C+2)` converge to the initial levels of the
resulting fluid path. -/
theorem fluid_limit (hc : 1 ≤ C) (hT : Tendsto τ (F : Filter α) atTop)
    (hε : Tendsto ε (F : Filter α) (𝓝 0))
    (hb : ∀ᶠ n in (F : Filter α), p.ScaledBounds (b n) (x n) (τ n) C (ε n)) :
    ∃ a Q, p.FluidPath a Q ∧
      (∀ i, Tendsto (fun n => max (-(C + 2)) (b n 0 i / τ n)) (F : Filter α) (𝓝 (a i))) ∧
      ∀ t ∈ Icc 0 1, ∀ i,
        Tendsto (fun n => x n (τ n * t) i / τ n) (F : Filter α) (𝓝 (Q t i)) ∧
        Tendsto (fun n => p.logStep (τ n * t) (x n (τ n * t)) i / τ n) (F : Filter α)
          (𝓝 (p.logStep t (Q t) i)) := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hc0 : 0 ≤ C := by linarith
  have hq0 (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin p.n) :
      ∃ z, Tendsto (fun n => x n (τ n * t) i / τ n) (F : Filter α) (𝓝 z) := by
    apply bounded_limit (A := C + 1)
    filter_upwards [hb, hε.eventually_lt_const zero_lt_one] with n hn herr
    have hi := (hn.inc t ht 0 hz i).1
    simp only [mul_zero, hn.seg.start, Pi.zero_apply, zero_div, sub_zero, abs_of_nonneg ht.1] at hi
    exact hi.trans (add_le_add (mul_le_of_le_one_right hc0 ht.2) herr.le)
  have ha0 (i : Fin p.n) : ∃ z,
      Tendsto (fun n => max (-(C + 2)) (b n 0 i / τ n)) (F : Filter α) (𝓝 z) := by
    apply bounded_limit (A := C + 2)
    filter_upwards [hb, hε.eventually_lt_const zero_lt_one] with n hn herr
    have hi := hn.upper 0 hz i
    simp [levels, logStep, hn.seg.start] at hi
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
  choose a ha using ha0
  choose Q' hq' using hq0
  let Q (t : ℝ) : State p := if h : t ∈ Icc (0 : ℝ) 1 then Q' t h else 0
  have hq (t) (ht : t ∈ Icc 0 1) (i) :
      Tendsto (fun n => x n (τ n * t) i / τ n) (F : Filter α) (𝓝 (Q t i)) := by
    simpa only [Q, dite_eq_left ht] using hq' t ht i
  refine ⟨a, Q, ?_, ha, fun t ht i => ⟨hq t ht i, scaled_step_limit hT (hq t ht) i⟩⟩
  constructor
  · funext i
    apply tendsto_nhds_unique (hq _ hz i)
    apply tendsto_const_nhds.congr'
    filter_upwards [hb] with n hn
    simp [hn.seg.start]
  · intro i
    refine ⟨⟨C, hc0⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro s hs t ht
    simp only [Real.dist_eq]
    have hi := (tendsto_const_nhds (x := C * |s - t|)).add hε
    rw [add_zero] at hi
    exact le_of_tendsto_of_tendsto ((hq s hs i).sub (hq t ht i)).abs hi
      (hb.mono fun n hn => (hn.inc s hs t ht i).1)
  · intro i s hs t ht hst
    apply le_of_tendsto_of_tendsto (hq s hs i) (hq t ht i)
    filter_upwards [hb] with n hn
    apply div_le_div_of_nonneg_right _ hn.time.le
    exact hn.seg.mono i (mul_mem hn.time.le hs) (mul_mem hn.time.le ht)
      (mul_le_mul_of_nonneg_left hst hn.time.le)
  · intro t ht i
    have hi := (ha i).add (scaled_step_limit hT (hq t ht) i)
    have herr := hε.add hε
    rw [add_zero] at herr
    apply le_of_tendsto_of_tendsto hi herr
    filter_upwards [hb] with n hn
    have hinc := (hn.inc t ht 0 hz i).2
    have hstep : p.logStep 0 0 = 0 := by funext j; simp [logStep]
    simp only [mul_zero, hn.seg.start, hstep, Pi.zero_apply, zero_div, sub_zero,
      abs_of_nonneg ht.1] at hinc
    have hup := hn.upper t ht i
    simp only [levels, Pi.add_apply, add_div] at hup
    rw [← max_add_add_right]
    apply max_le
    · linarith [(abs_le.mp hinc).2, mul_le_of_le_one_right hc0 ht.2, hn.error]
    · linarith [(abs_le.mp (hn.noise t ht i)).1]
  · exact limit_flat hc hT hε hb ha hq

/-- Suppose `ScaledBounds` holds eventually with fixed `C ≥ 1`, horizons tending to
infinity, and errors tending to zero. If each initial log level divided by the horizon
tends to zero, the time averages and log slopes converge to those of the invasion
cut `j ≤ n`. -/
theorem scaling_rates {l : Filter α} {j : ℕ} (hj : j ≤ p.n) (hcut : p.InvasionCut j)
    (hc : 1 ≤ C) (hT : Tendsto τ l atTop) (hε : Tendsto ε l (𝓝 0))
    (hb : ∀ᶠ n in l, p.ScaledBounds (b n) (x n) (τ n) C (ε n))
    (ha : ∀ i, Tendsto (fun n => b n 0 i / τ n) l (𝓝 0)) (i : Fin p.n) :
    Tendsto (fun n => (x n (τ n) i / τ n, p.levels (b n) (x n) (τ n) i / τ n)) l
      (𝓝 (p.equilibrium j hj i, p.logSlope j i)) := by
  rw [tendsto_iff_ultrafilter]
  intro G hG
  obtain ⟨a, Q, h, hinit, hlim⟩ := fluid_limit hc (hT.mono_left hG) (hε.mono_left hG)
    (hb.filter_mono hG)
  have hz : a = 0 := by
    funext m
    have ht := (tendsto_const_nhds (x := -(C + 2))).max ((ha m).mono_left hG)
    rw [max_eq_right (by linarith : -(C + 2) ≤ 0)] at ht
    exact tendsto_nhds_unique (hinit m) ht
  subst a
  obtain ⟨heq, hs⟩ := h.from_zero p.prefixAlgebra hcut hj
  obtain ⟨hq, hr⟩ := hlim 1 ⟨zero_le_one, le_rfl⟩ i
  simp only [mul_one, hs] at hr
  simp only [mul_one, heq] at hq
  have hn : Tendsto (fun n => b n (τ n) i / τ n - b n 0 i / τ n) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hε
    filter_upwards [hb] with n hn
    simpa using hn.noise 1 ⟨zero_le_one, le_rfl⟩ i
  have hv := ((hn.add (ha i)).mono_left hG).add hr
  simp only [sub_add_cancel, zero_add] at hv
  simpa only [levels, Pi.add_apply, add_div] using hq.prodMk_nhds hv

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
