/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GlioblastomaTrajectoryBounds.Bounds
public import Mathlib.Analysis.Complex.Exponential
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.LinearRelaxation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-time estimates for the glioblastoma–immune model

Upper bounds on all three populations give a lower limit for T cells. Under the strict
threshold this forces exponential decay of the tumor. To identify the T-cell limit, hold
only the T-cell count in the denominator fixed at the positive equilibrium root. The
resulting input has a known limit and bounds the true input on each side of the root.

## References

* [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
  targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§3, Theorem 5)
  (not read; unverified)][anderson2024glioblastoma].
-/

public section

namespace Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound

open MathlibExt.Analysis.ODE
open Filter Set Topology

variable {P : Parameters} {u : ℝ → State} {b : State} {s : ℝ}

private lemma source_antitone (P : Parameters) {C T C' T' n : ℝ} (hn : 0 ≤ n)
    (hc : 0 < C) (ht : 0 < T) (hc' : C ≤ C') (ht' : T ≤ T') :
    n / (1 + P.ρ * T' * (T' + P.εC * C')) ≤ n / (1 + P.ρ * T * (T + P.εC * C)) := by
  have hρ := P.ρ_pos
  have hε := P.εC_pos
  have hT := ht.trans_le ht'
  apply div_le_div_of_nonneg_left hn (by positivity)
  gcongr

private lemma drift_lower {x : State} (P : Parameters) (hx : Positive x) (hb : x ≤ b) :
    (P.r * b 2 + P.dT) * (P.beta b - x 1) ≤ P.rhs x 1 := by
  have hC := hx 0
  have hT := hx 1
  have hM := (hx 2).trans_le (hb 2)
  have hk := add_pos (mul_pos P.r_pos hM) P.dT_pos
  have hnum := mul_pos (mul_pos P.sT_pos hT) hC
  have hg := source_antitone P P.aT_pos.le hC hT (hb 0) (hb 1)
  have hd : 0 < 1 + P.ρ * x 1 * (x 1 + P.εC * x 0) := by
    have := P.ρ_pos
    have := P.εC_pos
    positivity
  have hsrc := hg.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hnum.le) hd.le)
  have hr := mul_le_mul_of_nonneg_left (hb 2) (mul_pos P.r_pos hT).le
  rw [mul_sub, Parameters.beta, ← div_div, mul_div_cancel₀ _ hk.ne']
  change _ ≤ (P.aT + P.sT * x 1 * x 0) / (1 + P.ρ * x 1 * (x 1 + P.εC * x 0)) -
    P.r * x 1 * x 2 - P.dT * x 1
  linarith only [hsrc, hr]

/-- Suppose all initial counts of a forward solution are strictly positive and `b` bounds
its coordinates from above for every `t ≥ 0`. Then the liminf of the T-cell count as
`t → ∞` is at least `β(b)`, with no restriction on the tumor growth rate. -/
theorem Solution.beta_le_liminf (hu : Solution P u) (h0 : Positive (u 0)) (hb : BoundedBy u b) :
    P.beta b ≤ liminf (fun t => u t 1) atTop := by
  have hp := hu.positive h0
  have hk := add_pos (mul_pos P.r_pos ((h0 2).trans_le (hb 0 le_rfl 2))) P.dT_pos
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun t => u t 1) :=
    isBoundedUnder_of_eventually_le ((eventually_ge_atTop 0).mono fun t ht => hb t ht 1)
  refine le_of_forall_pos_le_add fun ε hε => sub_le_iff_le_add.mp ?_
  apply le_liminf_of_le hbd.isCoboundedUnder_ge
  refine BarrierDissipation.eventually_ge_of_deriv_ge (t₀ := 0) (mul_pos hk hε)
    (f' := fun t => P.rhs (u t) 1)
    (fun t ht => (hu.component 1 t ht.le).hasDerivAt (Ici_mem_nhds ht)) ?_
  intro t ht h
  exact (mul_le_mul_of_nonneg_left (le_sub_comm.mp h) hk.le).trans
    (drift_lower P (hp t ht.le) (hb t ht.le))

/-- Suppose a forward solution starts with all coordinates strictly positive, `b` bounds
its coordinates from above for every `t ≥ 0`, and `λ < η β(b)`. Then the tumor count
`C(t)` tends to zero, and there exist `A, c > 0` such that `C(t) ≤ A exp(-c t)` for
every `t ≥ 0`. -/
theorem Solution.tumor_decay (hu : Solution P u) (h0 : Positive (u 0)) (hb : BoundedBy u b)
    (h : P.lam < P.η * P.beta b) :
    Tendsto (fun t => u t 0) atTop (𝓝 0) ∧
      ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ t, 0 ≤ t → u t 0 ≤ A * Real.exp (-c * t) := by
  have hp := hu.positive h0
  obtain ⟨v, hv, hv'⟩ := exists_between ((div_lt_iff₀' P.η_pos).mpr h)
  let c := P.η * v - P.lam
  have hc : 0 < c := sub_pos.mpr ((div_lt_iff₀' P.η_pos).mp hv)
  have hbd : IsBoundedUnder (· ≥ ·) atTop (fun t => u t 1) :=
    isBoundedUnder_of_eventually_ge ((eventually_ge_atTop 0).mono fun t ht => (hp t ht 1).le)
  have he := eventually_lt_of_lt_liminf (hv'.trans_le (hu.beta_le_liminf h0 hb)) hbd
  obtain ⟨τ, hτ⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and he)
  let a (t : ℝ) := P.η * u t 1 - P.lam * (1 - u t 0 / P.cMax)
  have ha (t : ℝ) (ht : τ ≤ t) : c ≤ a t := by
    have hC := hp t (hτ t ht).1.le 0
    exact sub_le_sub (mul_le_mul_of_nonneg_left (hτ t ht).2.le P.η_pos.le)
      (mul_le_of_le_one_right P.lam_pos.le (sub_le_self _ (div_pos hC P.cMax_pos).le))
  have hd (t : ℝ) (ht : τ ≤ t) : HasDerivAt (fun z => u z 0) (-a t * u t 0) t := by
    have ht' := (hτ t ht).1
    apply ((hu.component 0 t ht'.le).hasDerivAt (Ici_mem_nhds ht')).congr_deriv
    change P.lam * u t 0 * (1 - u t 0 / P.cMax) - P.η * u t 1 * u t 0 = _
    dsimp only [a]
    ring
  have hbC := (h0 0).trans_le (hb 0 le_rfl 0)
  refine ⟨ComparisonBounds.tendsto_zero_of_decay hc hd ha,
    b 0 * Real.exp (c * τ), c, mul_pos hbC (Real.exp_pos _), hc, ?_⟩
  intro t ht
  rw [mul_assoc, ← Real.exp_add, show c * τ + -c * t = -c * (t - τ) by ring]
  rcases le_total τ t with hτt | htτ
  · have hle := ComparisonBounds.le_of_decay_from (g := fun _ => 0) hc (le_refl 0)
      (fun z hz => by rw [add_zero]; exact hd z hz) ha (fun _ _ => le_rfl) hτt
    have hpos := (hτ τ le_rfl).1.le
    rw [zero_div, add_zero, abs_of_pos (hp τ hpos 0)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (hb τ hpos 0) (Real.exp_pos _).le)
  · exact (hb t ht 0).trans (le_mul_of_one_le_right hbC.le (Real.one_le_exp_iff.mpr
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) (sub_nonpos.mpr htτ))))

private lemma suppressor_limit (hu : Solution P u) (hC : Tendsto (fun t => u t 0) atTop (𝓝 0)) :
    Tendsto (fun t => u t 2) atTop (𝓝 0) := by
  have hq : P.q + 0 ≠ 0 := by simpa using P.q_pos.ne'
  have hin := (hC.const_mul P.sM).add ((hC.const_mul P.α).div (hC.const_add P.q) hq)
  simp only [mul_zero, zero_div, add_zero] at hin
  apply LinearRelaxation.tendsto_zero_of_input_tendsto_zero P.dM_pos hin
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hu.component 2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma tCell_limit (hu : Solution P u) (h0 : Positive (u 0)) (hb : BoundedBy u b)
    (hs : Root P s) (hC : Tendsto (fun t => u t 0) atTop (𝓝 0))
    (hM : Tendsto (fun t => u t 2) atTop (𝓝 0)) : Tendsto (fun t => u t 1) atTop (𝓝 s) := by
  have hp := hu.positive h0
  have hbd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun t => u t 1) := by
    apply isBoundedUnder_of_eventually_le (a := b 1)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (hp t ht 1)]
    exact hb t ht 1
  let n (t : ℝ) := P.aT + P.sT * (u t 1 * u t 0)
  let g (t : ℝ) := n t / (1 + P.ρ * s * (s + P.εC * u t 0)) - P.r * (u t 1 * u t 2)
  have hn (t) (ht : 0 < t) : 0 ≤ n t := (add_pos P.aT_pos
    (mul_pos P.sT_pos (mul_pos (hp t ht.le 1) (hp t ht.le 0)))).le
  have hg : Tendsto g atTop (𝓝 (P.dT * s)) := by
    have hlim := ((isBoundedUnder_le_mul_tendsto_zero hbd hC).const_mul P.sT).const_add P.aT
    have hden := (((hC.const_mul P.εC).const_add s).const_mul (P.ρ * s)).const_add 1
    have hne : 1 + P.ρ * s * (s + P.εC * 0) ≠ 0 := by
      rw [mul_zero, add_zero]
      exact (add_pos one_pos (mul_pos (mul_pos P.ρ_pos hs.1) hs.1)).ne'
    have h := (hlim.div hden hne).sub ((isBoundedUnder_le_mul_tendsto_zero hbd hM).const_mul P.r)
    have he : P.aT / (1 + P.ρ * s * s) - P.dT * s = 0 := by
      have heq := congrFun ((root_and_stationary P).2 s hs) 1
      simpa [Parameters.rhs, field, equilibrium] using heq
    simp only [mul_zero, add_zero, sub_zero, sub_eq_zero.mp he] at h
    exact h
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun z => u z 1) (P.rhs (u t) 1) t :=
    (hu.component 1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have drift (t : ℝ) : P.rhs (u t) 1 =
      n t / (1 + P.ρ * u t 1 * (u t 1 + P.εC * u t 0)) - P.r * (u t 1 * u t 2) - P.dT * u t 1 := by
    simp [Parameters.rhs, field, n, mul_assoc]
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨L, haL, hLs⟩ := exists_between ha
    obtain ⟨v, hv, hv'⟩ := exists_between (mul_lt_mul_of_pos_left hLs P.dT_pos)
    obtain ⟨τ, hτ⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (hg.eventually_const_lt hv'))
    suffices ∀ᶠ t in atTop, L ≤ u t 1 from this.mono fun _ ht => haL.trans_le ht
    refine BarrierDissipation.eventually_ge_of_deriv_ge (t₀ := τ) (sub_pos.mpr hv)
      (f' := fun t => P.rhs (u t) 1) (fun t ht => hd t (hτ t ht.le).1) ?_
    intro t ht h
    obtain ⟨ht', hg'⟩ := hτ t ht.le
    have hm := source_antitone P (hn t ht') (hp t ht'.le 0) (hp t ht'.le 1) le_rfl
      (h.trans hLs.le)
    rw [drift]
    exact sub_le_sub (hg'.le.trans (sub_le_sub hm (le_refl (P.r * (u t 1 * u t 2)))))
      (mul_le_mul_of_nonneg_left h P.dT_pos.le)
  · intro a ha
    obtain ⟨L, hsL, hLa⟩ := exists_between ha
    obtain ⟨v, hv, hv'⟩ := exists_between (mul_lt_mul_of_pos_left hsL P.dT_pos)
    obtain ⟨τ, hτ⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (hg.eventually_lt_const hv))
    suffices ∀ᶠ t in atTop, u t 1 ≤ L from this.mono fun _ ht => ht.trans_lt hLa
    refine BarrierDissipation.eventually_le_of_deriv_le (t₀ := τ) (sub_pos.mpr hv')
      (f' := fun t => P.rhs (u t) 1) (fun t ht => hd t (hτ t ht.le).1) ?_
    intro t ht h
    obtain ⟨ht', hg'⟩ := hτ t ht.le
    have hm := source_antitone P (hn t ht') (hp t ht'.le 0) hs.1 le_rfl (hsL.le.trans h)
    rw [drift, neg_sub]
    exact sub_le_sub ((sub_le_sub hm (le_refl (P.r * (u t 1 * u t 2)))).trans hg'.le)
      (mul_le_mul_of_nonneg_left h P.dT_pos.le)

/-- Once the tumor tends to zero, any bounded solution with positive initial counts
converges to the tumor-free state at the positive root `s`. -/
theorem Solution.tendsto_of_tumor (hu : Solution P u) (h0 : Positive (u 0)) (hb : BoundedBy u b)
    (hs : Root P s) (hC : Tendsto (fun t => u t 0) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 (equilibrium s)) := by
  have hM := suppressor_limit hu hC
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hC
  · exact tCell_limit hu h0 hb hs hC hM
  · exact hM

end Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound
