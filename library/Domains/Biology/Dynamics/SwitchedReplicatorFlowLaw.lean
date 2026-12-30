/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SwitchedReplicatorMutator
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the switched flow from observations of the regime

At each step take the infimum of the rational observation times at which the other
regime occurs, capped at the horizon. On a good path this finds exactly the next
switch, or the horizon if it comes first. Starting a scan inside a holding interval
uses the semigroup law for the flow. No exceptional set depends on the observation time.
-/

open Set Filter Topology ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

namespace Domains.Biology.Dynamics.SwitchedReplicatorMutator

noncomputable section

variable {b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}

private theorem drift_lip (b₁ b₂ μ : ℝ) : LocallyLipschitz (field b₁ b₂ μ) := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  unfold field
  fun_prop

private theorem derivative {μ : ℝ} (hm : μ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (flow b₁ b₂ μ x) (field b₁ b₂ μ (flow b₁ b₂ μ x t)) t := by
  have he : flow b₁ b₂ μ x = (exists_flow (b₁ := b₁) (b₂ := b₂) hm hx).choose := by
    funext u
    unfold flow
    exact dite_eq_left ⟨hm, hx⟩
  rw [he]
  exact (exists_flow hm hx).choose_spec.2.2 t ht

private theorem compose {μ : ℝ} (hm : μ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow b₁ b₂ μ (flow b₁ b₂ μ x s) t = flow b₁ b₂ μ x (s + t) := by
  have hy := flow_mem (b₁ := b₁) (b₂ := b₂) hm hx hs
  apply MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn (drift_lip b₁ b₂ μ)
    (x := flow b₁ b₂ μ (flow b₁ b₂ μ x s)) (y := fun u => flow b₁ b₂ μ x (s + u))
    (a := 0) _ _ _ (show t ∈ Ici (0 : ℝ) from ht)
  · exact fun u hu => (derivative hm hy hu).hasDerivWithinAt
  · exact fun u hu => (HasDerivAt.comp_const_add s u
      (derivative hm hx (add_nonneg hs hu))).hasDerivWithinAt
  · simp [flow_zero hm hy]

private theorem continuous_flow {μ : ℝ} (hm : μ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => flow b₁ b₂ μ p.1 p.2) (Icc 0 1 ×ˢ Ici 0) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (drift_lip b₁ b₂ μ).locallyLipschitzOn
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ici 0
  let l := 𝓝[S] (x, t)
  have ha : Tendsto (fun p : ℝ × ℝ => p.1) l (𝓝 x) :=
    (continuous_fst.tendsto (x, t)).mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun p : ℝ × ℝ => p.2) l (𝓝 t) :=
    (continuous_snd.tendsto (x, t)).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun p : ℝ × ℝ => flow b₁ b₂ μ x p.2) l (𝓝 (flow b₁ b₂ μ x t)) :=
    (derivative hm hx ht).continuousAt.tendsto.comp hb
  have hd : Tendsto (fun p : ℝ × ℝ => dist p.1 x * Real.exp (K * (p.2 - 0))) l (𝓝 0) := by
    simpa using (ha.dist (tendsto_const_nhds (x := x))).mul
      ((tendsto_const_nhds (x := (K : ℝ))).mul (hb.sub (tendsto_const_nhds (x := (0 : ℝ))))).rexp
  have he : Tendsto (fun p : ℝ × ℝ => dist (flow b₁ b₂ μ p.1 p.2) (flow b₁ b₂ μ x p.2)) l
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hd
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨hy, hu⟩ := hp
    refine dist_le_of_trajectories_ODE_of_mem (v := fun _ => field b₁ b₂ μ)
      (s := fun _ => Icc (0 : ℝ) 1) (a := 0) (b := p.2) (fun _ _ => hK)
      ((continuousOn_flow hm hy).mono (fun _ h => h.1))
      (fun _ h => (derivative hm hy h.1).hasDerivWithinAt) (fun _ h => flow_mem hm hy h.1)
      ((continuousOn_flow hm hx).mono (fun _ h => h.1))
      (fun _ h => (derivative hm hx h.1).hasDerivWithinAt) (fun _ h => flow_mem hm hx h.1)
      ?_ _ ⟨hu, le_rfl⟩
    simp [flow_zero hm hy, flow_zero hm hx]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz := he.add (tendsto_iff_dist_tendsto_zero.mp hc)
  rw [zero_add] at hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun _ => dist_triangle _ _ _)

private theorem mutation (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1) (k : Fin 2) :
    ![μ₁, μ₂] k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k
  · exact hm
  · exact hn

private def elapsed (q₁₂ q₂₁ : ℝ) (i : Fin 2) (ω : ℕ → (Fin 2 → Fin 2) × ℝ) (n : ℕ) :=
  (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal

private theorem origin (q₁₂ q₂₁ : ℝ) (i : Fin 2) (ω : ℕ → (Fin 2 → Fin 2) × ℝ) :
    elapsed q₁₂ q₂₁ i ω 0 = 0 := by
  simp [elapsed, ctmcJumpTime]

section Path

variable (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (h : IsGoodPath q₁₂ q₂₁ i ω)
include h₁ h₂ h

private theorem times (n : ℕ) : ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n ≠ ∞ ∧
    elapsed q₁₂ q₂₁ i ω (n + 1) = elapsed q₁₂ q₂₁ i ω n +
      (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal ∧
    elapsed q₁₂ q₂₁ i ω n < elapsed q₁₂ q₂₁ i ω (n + 1) := by
  have hfin (m : ℕ) : ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω m ≠ ∞ := by
    intro htop
    have := h.holdingTime_pos h₁ h₂ m
    simp [htop] at this
  have ht : ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun m _ => hfin m
  have he : elapsed q₁₂ q₂₁ i ω (n + 1) = elapsed q₁₂ q₂₁ i ω n +
      (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
    unfold elapsed ctmcJumpTime
    rw [Finset.sum_range_succ]
    exact ENNReal.toReal_add ht (hfin n)
  exact ⟨ht, he, he ▸ lt_add_of_pos_right _ (h.holdingTime_pos h₁ h₂ n)⟩

omit h₁ h₂ in
/-- Locate `t` by `Filter.Tendsto.exists_le_lt_succ` for the elapsed jump times. -/
private theorem segment {t : ℝ} (ht : 0 ≤ t) : ∃ n, elapsed q₁₂ q₂₁ i ω n ≤ t ∧
    t < elapsed q₁₂ q₂₁ i ω (n + 1) := by
  obtain ⟨n, _, hn⟩ := h.tendsto.exists_le_lt_succ
    (show elapsed q₁₂ q₂₁ i ω 0 ≤ t by rw [origin]; exact ht)
  exact ⟨n, hn⟩

private theorem values (b₁ b₂ μ₁ μ₂ x : ℝ) {t : ℝ} {n : ℕ}
    (ha : elapsed q₁₂ q₂₁ i ω n ≤ t) (hb : t < elapsed q₁₂ q₂₁ i ω (n + 1)) :
    regime q₁₂ q₂₁ i ω t = ctmcJumpChain i ω n ∧
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t =
      flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω n))
        (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω n) (t - elapsed q₁₂ q₂₁ i ω n) := by
  have ht : 0 ≤ t := ENNReal.toReal_nonneg.trans ha
  have h₀ := (ENNReal.le_ofReal_iff_toReal_le (times h₁ h₂ h n).1 ht).mpr ha
  have h₃ := (ENNReal.ofReal_lt_iff_lt_toReal ht (times h₁ h₂ h (n + 1)).1).mpr hb
  refine ⟨ctmcPath_eq_of_mem i ω h₀ h₃, ?_⟩
  classical
  unfold switchedPath
  rw [dite_eq_left (show ∃ m, ENNReal.ofReal t < ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (m + 1)
    from ⟨n, h₃⟩)]
  have he : ∀ H : ∃ m, ENNReal.ofReal t < ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (m + 1),
      Nat.find H = n := fun H => (Nat.find_eq_iff H).mpr ⟨h₃, fun m hm =>
    not_lt_of_ge (le_trans (ctmcJumpTime_mono i ω hm) h₀)⟩
  simp only [he, elapsed]

variable (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
include hm hn hx

omit h h₁ h₂ in
private theorem at_jump_mem (n : ℕ) :
    stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact flow_mem (mutation hm hn _) ih ENNReal.toReal_nonneg

private theorem closed_segment {n : ℕ} {t : ℝ} (ha : elapsed q₁₂ q₂₁ i ω n ≤ t)
    (hb : t ≤ elapsed q₁₂ q₂₁ i ω (n + 1)) :
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t =
      flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω n))
        (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω n) (t - elapsed q₁₂ q₂₁ i ω n) := by
  rcases hb.eq_or_lt with rfl | hlt
  · rw [(values h₁ h₂ h b₁ b₂ μ₁ μ₂ x le_rfl (times h₁ h₂ h (n + 1)).2.2).2, sub_self,
      flow_zero (mutation hm hn _) (at_jump_mem hm hn hx _), stateAtJump,
      (times h₁ h₂ h n).2.1, add_sub_cancel_left]
  · exact (values h₁ h₂ h b₁ b₂ μ₁ μ₂ x ha hlt).2

private theorem advance {n : ℕ} {s t : ℝ} (ha : elapsed q₁₂ q₂₁ i ω n ≤ s)
    (hs : s ≤ t) (hb : t ≤ elapsed q₁₂ q₂₁ i ω (n + 1)) :
    flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω n))
      (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω s) (t - s) =
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t := by
  rw [closed_segment h₁ h₂ h hm hn hx ha (hs.trans hb),
    closed_segment h₁ h₂ h hm hn hx (ha.trans hs) hb,
    compose (mutation hm hn _) (at_jump_mem hm hn hx n) (sub_nonneg.mpr ha) (sub_nonneg.mpr hs)]
  congr 1
  ring

end Path

private abbrev Signal := ℝ≥0 → Fin 2

private def scan (t a : ℝ) (k : Fin 2) (r : Signal) : ℝ :=
  ⨅ q : ℚ, if a < (q : ℝ) ∧ (q : ℝ) < t ∧ r (q : ℝ).toNNReal = k then (q : ℝ) else t

private theorem scan_eq {t a b c : ℝ} {k : Fin 2} {r : Signal}
    (ha : a ≤ b) (hb : b ≤ t) (hc : b < c)
    (before : ∀ z : ℝ, a < z → z < b → r z.toNNReal ≠ k)
    (after : ∀ z : ℝ, b < z → z < c → z < t → r z.toNNReal = k) : scan t a k r = b := by
  let g : ℚ → ℝ := fun q =>
    if a < (q : ℝ) ∧ (q : ℝ) < t ∧ r (q : ℝ).toNNReal = k then (q : ℝ) else t
  have hlo (q : ℚ) : b ≤ g q := by
    unfold g
    split_ifs with h
    · exact le_of_not_gt fun he => before q h.1 he h.2.2
    · exact hb
  have hm (q : ℚ) : scan t a k r ≤ g q := ciInf_le ⟨b, by rintro _ ⟨x, rfl⟩; exact hlo x⟩ q
  refine le_antisymm ?_ (le_ciInf hlo)
  by_contra! he
  have hcap : scan t a k r ≤ t := by
    refine (hm 0).trans ?_
    unfold g
    split_ifs with h
    · exact h.2.1.le
    · exact le_rfl
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hc he)
  obtain ⟨hq₁, hq₂⟩ := lt_min_iff.mp hq'
  have hqt := hq₂.trans_le hcap
  have hg : g q = (q : ℝ) := ite_eq_left ⟨ha.trans_lt hq, hqt, after q hq hq₁ hqt⟩
  exact (not_lt_of_ge ((hm q).trans_eq hg)) hq₂

private def runFlow (b₁ b₂ μ₁ μ₂ : ℝ) (k : Fin 2) (y u : ℝ) :=
  if (y, u) ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) then flow b₁ b₂ (![μ₁, μ₂] k) y u else y

private def iteratePath (b₁ b₂ μ₁ μ₂ x : ℝ) (r : Signal) (t : ℝ) : ℕ → ℝ × ℝ × Fin 2
  | 0 => (0, x, r 0)
  | n + 1 =>
    let p := iteratePath b₁ b₂ μ₁ μ₂ x r t n
    let b := scan t p.1 (swapRegime p.2.2) r
    (b, runFlow b₁ b₂ μ₁ μ₂ p.2.2 p.2.1 (b - p.1), swapRegime p.2.2)

private theorem iterate_measurable (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (t : ℝ) (n : ℕ) : Measurable fun p : ℝ × Signal =>
    iteratePath b₁ b₂ μ₁ μ₂ p.1 p.2 t n := by
  induction n with
  | zero =>
    exact measurable_const.prodMk
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  | succ n ih =>
    let a := fun p : ℝ × Signal => iteratePath b₁ b₂ μ₁ μ₂ p.1 p.2 t n
    have hk : Measurable (fun p => swapRegime (a p).2.2) :=
      (measurable_of_finite swapRegime).comp ih.snd.snd
    have hs : Measurable (fun p : ℝ × Signal => scan t (a p).1 (swapRegime (a p).2.2) p.2) := by
      unfold scan
      refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
      change MeasurableSet ({p | (a p).1 < (q : ℝ)} ∩
        ({_p | (q : ℝ) < t} ∩ {p | p.2 (q : ℝ).toNNReal = swapRegime (a p).2.2}))
      exact (measurableSet_lt ih.fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_const).inter
          (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) hk))
    have hf : Measurable fun p : Fin 2 × ℝ × ℝ => runFlow b₁ b₂ μ₁ μ₂ p.1 p.2.1 p.2.2 := by
      apply measurable_from_prod_countable_right
      intro j
      exact (continuous_flow (b₁ := b₁) (b₂ := b₂) (mutation hm hn j)).measurable_piecewise
        continuous_fst.continuousOn (measurableSet_Icc.prod measurableSet_Ici)
    exact hs.prodMk ((hf.comp (ih.snd.snd.prodMk (ih.snd.fst.prodMk (hs.sub ih.fst)))).prodMk hk)

/-- Reconstruction from an initial real value and a two-state signal up to `t ≥ 0`.
Start with the regime at zero. At each step, advance the flow to the infimum of rational
observation times after the current time and before `t` showing the opposite regime,
using `t` if there are none. Flip the regime and repeat. Return the lower limit of the
successive values. -/
public def recover (b₁ b₂ μ₁ μ₂ x : ℝ) (r : ℝ≥0 → Fin 2) (t : ℝ≥0) :=
  liminf (fun n => (iteratePath b₁ b₂ μ₁ μ₂ x r t n).2.1) atTop

/-- With both mutation rates in the unit interval and fixed `t ≥ 0`, reconstruction
is measurable jointly in the starting value and the signal with its product σ-algebra. -/
public theorem measurable_recover (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1)
    (t : ℝ≥0) : Measurable fun p : ℝ × (ℝ≥0 → Fin 2) =>
    recover b₁ b₂ μ₁ μ₂ p.1 p.2 t := by
  exact Measurable.liminf fun n => (iterate_measurable (b₁ := b₁) (b₂ := b₂) hm hn t n).snd.fst

/-- On a good path with positive switching rates, mutation rates and initial frequency in
`[0,1]`, the frequency stays in `[0,1]` at every nonnegative time. At all sufficiently
small nonnegative times the pair follows the initial flow in its initial regime. The
derivative of that flow at zero equals the initial regime's field at the starting point. -/
public theorem IsGoodPath.start (h : IsGoodPath q₁₂ q₂₁ i ω) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
    (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∀ t, 0 ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t ∈ Icc (0 : ℝ) 1) ∧
    (∀ᶠ t in 𝓝[≥] (0 : ℝ), regime q₁₂ q₂₁ i ω t = i ∧
      switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t = flow b₁ b₂ (![μ₁, μ₂] i) x t) ∧
    HasDerivAt (flow b₁ b₂ (![μ₁, μ₂] i) x) (field b₁ b₂ (![μ₁, μ₂] i) x) 0 := by
  have hμ := mutation hm hn i
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, ha, hb⟩ := segment h ht
    rw [(values h₁ h₂ h b₁ b₂ μ₁ μ₂ x ha hb).2]
    exact flow_mem (mutation hm hn _) (at_jump_mem hm hn hx n) (sub_nonneg.mpr ha)
  · have hpos := (times h₁ h₂ h 0).2.2
    rw [origin] at hpos
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)]
      with t ht ht'
    have ht0 : elapsed q₁₂ q₂₁ i ω 0 ≤ t := by rw [origin]; exact ht
    simpa only [origin, sub_zero, ctmcJumpChain, stateAtJump] using
      values h₁ h₂ h b₁ b₂ μ₁ μ₂ x ht0 ht'
  · simpa only [flow_zero hμ hx] using derivative (b₁ := b₁) (b₂ := b₂) hμ hx (le_refl 0)

/-- For positive switching rates, mutation rates and starting frequency in `[0,1]` and a
good path, take `s,t ≥ 0`. Restarting at `s` with a signal matching the regime on `[s,s+t]`
recovers the frequency at `s+t`, including when either endpoint is a jump time. -/
public theorem IsGoodPath.restart (h : IsGoodPath q₁₂ q₂₁ i ω) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
    (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (s t : ℝ≥0) (r : ℝ≥0 → Fin 2) (hr : ∀ u ≤ t, r u = regime q₁₂ q₂₁ i ω (s + u : ℝ≥0)) :
    recover b₁ b₂ μ₁ μ₂ (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω s) r t =
      switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω (s + t : ℝ≥0) := by
  let X := switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω
  let T := elapsed q₁₂ q₂₁ i ω
  let k := ctmcJumpChain i ω
  let a := iteratePath b₁ b₂ μ₁ μ₂ (X s) r t
  have hmX := (h.start (b₁ := b₁) (b₂ := b₂) h₁ h₂ hm hn hx).1
  have obs (z : ℝ) (hz : 0 ≤ z) (hzt : z ≤ t) :
      r z.toNNReal = regime q₁₂ q₂₁ i ω (s + z) := by
    have hu : z.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hz]
      exact hzt
    rw [hr _ hu, NNReal.coe_add, Real.coe_toNNReal _ hz]
  obtain ⟨m, hma, hmb⟩ := segment h s.coe_nonneg
  have hinit : r 0 = k m := by
    rw [hr 0 (show (0 : ℝ≥0) ≤ t from bot_le), add_zero]
    exact (values h₁ h₂ h b₁ b₂ μ₁ μ₂ x hma hmb).1
  have flip (n : ℕ) : k (n + 1) = swapRegime (k n) := by simp [k, ctmcJumpChain, h.swap]
  -- Before reaching the horizon, step `n` lies in sojourn `m + n`. At and after the
  -- horizon only the time and frequency matter, since the scan still flips its regime.
  have hiter (n : ℕ) :
      0 ≤ (a n).1 ∧ (a n).1 ≤ t ∧ (a n).2.1 = X (s + (a n).1) ∧
      ((a n).1 < t → T (m + n) ≤ s + (a n).1 ∧ s + (a n).1 < T (m + n + 1) ∧
        (a n).2.2 = k (m + n)) := by
    induction n with
    | zero =>
      change 0 ≤ (0 : ℝ) ∧ 0 ≤ (t : ℝ) ∧ X s = X (s + (0 : ℝ)) ∧ _
      refine ⟨le_rfl, t.coe_nonneg, by rw [add_zero], fun _ => ?_⟩
      simpa only [a, iteratePath, add_zero] using And.intro hma (And.intro hmb hinit)
    | succ n ih =>
      let u := (a n).1
      let j := m + n
      let b := min (T (j + 1) - s) (t : ℝ)
      let v := scan t u (swapRegime (a n).2.2) r
      obtain ⟨hu, hut, hx', hloc⟩ := ih
      have hstep : a (n + 1) = (v, runFlow b₁ b₂ μ₁ μ₂ (a n).2.2 (a n).2.1 (v - u),
          swapRegime (a n).2.2) := rfl
      rw [hstep]
      dsimp only
      have hmem := hmX _ (add_nonneg s.coe_nonneg hu)
      rw [hx']
      rcases hut.eq_or_lt with htu | htu
      · have hv : v = t := by
          apply scan_eq (c := (t : ℝ) + 1) hut le_rfl (by linarith)
          · intro z hz hz'
            exact (hz'.not_ge (htu ▸ hz.le)).elim
          · intro z hz _ hz'
            exact (hz.not_ge hz'.le).elim
        change u = (t : ℝ) at htu
        rw [hv]
        have hmem' : X (s + (t : ℝ)) ∈ Icc (0 : ℝ) 1 := hmX _ (add_nonneg s.coe_nonneg t.coe_nonneg)
        refine ⟨t.coe_nonneg, le_rfl, ?_, fun hlt => (lt_irrefl _ hlt).elim⟩
        change runFlow _ _ _ _ _ (X (s + u)) ((t : ℝ) - u) = _
        rw [htu, sub_self, runFlow, ite_eq_left (show (X (s + (t : ℝ)), (0 : ℝ)) ∈
          Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) from ⟨hmem', le_rfl⟩), flow_zero (mutation hm hn _) hmem']
      obtain ⟨h₀, h₃, hj⟩ := hloc htu
      change T j ≤ s + u at h₀
      change s + u < T (j + 1) at h₃
      change (a n).2.2 = k j at hj
      have hle : u ≤ b := le_min (by linarith) hut
      have hbt : b ≤ t := min_le_right ..
      have hbj : b ≤ T (j + 1) - s := min_le_left ..
      have hnext : T (j + 1) < T (j + 1 + 1) := (times h₁ h₂ h _).2.2
      have hv : v = b := by
        unfold v
        rw [hj, ← flip]
        apply scan_eq hle hbt (show b < T (j + 1 + 1) - s by linarith)
        · intro z hz hz'
          rw [obs z (hu.trans hz.le) (hz'.le.trans hbt),
            (values h₁ h₂ h b₁ b₂ μ₁ μ₂ x (n := j) (h₀.trans (by gcongr))
              (show s + z < T (j + 1) by linarith)).1, flip]
          change k j ≠ swapRegime (k j)
          generalize k j = v'
          fin_cases v' <;> decide
        · intro z hz hz' hzt
          have he : b = T (j + 1) - s := min_eq_left (by
            by_contra! hh
            have h' : b = t := min_eq_right hh.le
            linarith)
          rw [obs z ((hu.trans hle).trans hz.le) hzt.le]
          exact (values h₁ h₂ h b₁ b₂ μ₁ μ₂ x (n := j + 1) (show T (j + 1) ≤ s + z by linarith)
            (show s + z < T (j + 1 + 1) by linarith)).1
      rw [hv, hj]
      refine ⟨hu.trans hle, hbt, ?_, ?_⟩
      · rw [runFlow, ite_eq_left (show (X (s + u), b - u) ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) from
          ⟨hmem, sub_nonneg.mpr hle⟩)]
        have hflow := advance (b₁ := b₁) (b₂ := b₂) h₁ h₂ h hm hn hx (n := j) h₀
          (show s + u ≤ s + b by linarith) (show s + b ≤ T (j + 1) by linarith)
        rwa [add_sub_add_left_eq_sub] at hflow
      · intro hb
        have he : b = T (j + 1) - s := min_eq_left (by
          by_contra! hh
          exact hb.ne (min_eq_right hh.le))
        rw [← flip]
        change T (j + 1) ≤ s + b ∧ s + b < T (j + 1 + 1) ∧ k (j + 1) = k (j + 1)
        exact ⟨by linarith, by linarith, rfl⟩
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  have hd : Tendsto T atTop atTop := h.tendsto
  filter_upwards [hd.eventually (eventually_gt_atTop ((s : ℝ) + t))] with n hn'
  obtain ⟨_, hle, hy, hj⟩ := hiter n
  have he : (a n).1 = t := by
    apply le_antisymm hle
    by_contra! ht
    have hmono : StrictMono T := strictMono_nat_of_lt_succ fun n => (times h₁ h₂ h n).2.2
    have hlt := hmono.monotone (show n ≤ m + n by omega)
    exact (not_lt_of_ge (hlt.trans ((hj ht).1.trans (by gcongr)))) hn'
  change X (s + t : ℝ≥0) = (a n).2.1
  rw [hy, he, NNReal.coe_add]

/-- For arbitrary fixed payoffs and mutation rates in `[0,1]`, a uniform bound times `t`
controls the absolute change of frequency on every good path with positive switching rates,
for every starting frequency in `[0,1]`, initial regime and nonnegative time `t`. -/
public theorem displacement (b₁ b₂ : ℝ) (hm : μ₁ ∈ Icc (0 : ℝ) 1) (hn : μ₂ ∈ Icc (0 : ℝ) 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q₁₂ q₂₁ : ℝ, 0 < q₁₂ → 0 < q₂₁ → ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ i ω, IsGoodPath q₁₂ q₂₁ i ω → ∀ t, 0 ≤ t →
        ‖switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω t - x‖ ≤ B * t := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (continuous_field b₁ b₂ μ₁).continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (continuous_field b₁ b₂ μ₂).continuousOn
  let B := max C D
  have bound (j : Fin 2) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      ‖field b₁ b₂ (![μ₁, μ₂] j) y‖ ≤ B := by
    fin_cases j
    · exact le_max_of_le_left (hC y hy)
    · exact le_max_of_le_right (hD y hy)
  have hf (j : Fin 2) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : 0 ≤ u) :
      ‖flow b₁ b₂ (![μ₁, μ₂] j) y u - y‖ ≤ B * u := by
    have hμ := mutation hm hn j
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (derivative (b₁ := b₁) (b₂ := b₂) hμ hy hz).hasDerivWithinAt)
      (fun _ hz => bound j _ (flow_mem hμ hy hz)) (convex_Ici (0 : ℝ))
      (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu
    simpa only [flow_zero hμ hy, sub_zero, Real.norm_eq_abs, abs_of_nonneg hu] using he
  refine ⟨B, (norm_nonneg _).trans (bound 0 0 ⟨le_rfl, zero_le_one⟩), ?_⟩
  intro q₁₂ q₂₁ h₁ h₂ x hx i ω h t ht
  let y := stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x i ω
  have hj (n : ℕ) : ‖y n - x‖ ≤ B * elapsed q₁₂ q₂₁ i ω n := by
    induction n with
    | zero => simp [y, stateAtJump, origin]
    | succ n ih =>
      have hb : ‖y (n + 1) - y n‖ ≤ B * (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal :=
        hf _ _ (at_jump_mem hm hn hx n) _ ENNReal.toReal_nonneg
      rw [(times h₁ h₂ h n).2.1, mul_add, add_comm (B * _)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (y n) _).trans (add_le_add hb ih)
  obtain ⟨n, ha, hb⟩ := segment h ht
  rw [(values h₁ h₂ h b₁ b₂ μ₁ μ₂ x ha hb).2]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y n) _).trans
  refine (add_le_add (hf _ _ (at_jump_mem hm hn hx n) _ (sub_nonneg.mpr ha)) (hj n)).trans ?_
  rw [← mul_add, sub_add_cancel]

end

end Domains.Biology.Dynamics.SwitchedReplicatorMutator
