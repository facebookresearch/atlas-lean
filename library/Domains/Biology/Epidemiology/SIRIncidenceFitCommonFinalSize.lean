/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRIncidenceFit
import Domains.Biology.Epidemiology.EarlyEpidemicFinalSize
import Domains.Biology.Epidemiology.SIRAsymptotics
import all Domains.Biology.Epidemiology.SIRIncidenceFit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Common final size of whole-line SIR epidemics

The final size of a nontrivial whole-line epidemic, in the sense of
`MathlibExt.Biology.Epidemiology.SIR.IncidenceFit.IsWholeLineEpidemic`, depends only on its
reproduction number `ρ`, not on its infectious period `τ`.

## Main results

* `MathlibExt.Biology.Epidemiology.SIR.IncidenceFit.commonFinalSize`: the susceptible fractions
  of two whole-line epidemics with the same `ρ` tend to the same limit as `t → ∞`.

## Proof

The definition does not assume that the infectious fraction `I` is nonnegative or that it
vanishes at `-∞`. The quantity `S e^{ρ (1 - S - I)}` is conserved. Since `S → 1` at `-∞`, the
limit is an equilibrium of the scalar equation for `S`, which gives `ρ I = log S + ρ (1 - S)`.
The fraction `I` never vanishes, so its sign is constant.

* If `ρ = 0`, then `S = 1` at all times.
* If `ρ I < 0`, then `S` increases from `1` and `ρ ≥ 1`. The reciprocal `1 / S` decreases to a
  limit in `[0, 1)`, which is an equilibrium of its scalar equation, but there is none in `[0, 1)`.
* If `ρ I > 0`, then `S` decreases from `1`, and `ρ`, `I` and `1 - S - I` are positive. The
  final-size relation for nonnegative solutions shows that `1 - q`, where `q` is the limit of `S`,
  is a positive root `x` of `1 - x = e^{-ρ x}`. This equation has at most one positive root.

## References

* [B. Shayak, S. Jahedi and J. A. Yorke, *Ambiguity in identifying parameters of an SIR
  model when fitting epidemic incidence data*
  (Theorem 1, Proposition 1 and Theorem 2) (not read; unverified)][shayak2024ambiguity]
-/

public section

open Filter Topology

namespace MathlibExt.Biology.Epidemiology.SIR.IncidenceFit

/-- The susceptible equation of a whole-line epidemic holds with a two-sided derivative at
every real time. -/
private theorem hasDerivAt_susceptible {ρ τ : ℝ} {S I : ℝ → ℝ}
    (h : IsWholeLineEpidemic ρ τ S I) (t : ℝ) : HasDerivAt S (-(ρ / τ * S t * I t)) t := by
  have h0 := (h.2.2.2 (t - 1)).hasDerivAt_susceptible 1 zero_le_one
  simpa [add_comm] using
    HasDerivAt.comp_sub_const (f := fun s => S (s + (t - 1))) t (t - 1) (by simpa using h0)

/-- The infectious fraction of a whole-line epidemic has the same strict sign at all times. -/
private theorem infected_pos_iff {ρ τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ τ S I)
    (s t : ℝ) : 0 < I s ↔ 0 < I t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this t s (le_of_not_ge hst)).symm
  simpa using ((h.2.2.2 s).infected_pos_iff (sub_nonneg.2 hst)).symm

/-- The infectious fraction of a whole-line epidemic never vanishes. -/
private theorem infected_ne_zero {ρ τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ τ S I)
    (t : ℝ) : I t ≠ 0 := by
  obtain ⟨u, hu⟩ := h.2.1
  rcases le_total t u with htu | hut
  · exact fun h0 => hu (by
      simpa using ((h.2.2.2 t).infected_eq_zero_iff (sub_nonneg.2 htu)).2 (by simpa using h0))
  · exact fun h0 => hu (by
      simpa using ((h.2.2.2 u).infected_eq_zero_iff (sub_nonneg.2 hut)).1 (by simpa using h0))

/-- The conserved quantity `S e^{ρ (1 - S - I)}` takes the same value at all real times. -/
private theorem conserved {ρ τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ τ S I)
    (s t : ℝ) : S s * Real.exp (ρ * (1 - S s - I s)) = S t * Real.exp (ρ * (1 - S t - I t)) := by
  wlog hst : s ≤ t generalizing s t
  · exact (this t s (le_of_not_ge hst)).symm
  have hτ := h.1.ne'
  simpa [div_mul_cancel₀ ρ hτ] using ((h.2.2.2 s).susceptible_mul_exp_eq (one_div_ne_zero hτ)
    (sub_nonneg.2 hst)).symm

/-- The susceptible fraction of a whole-line epidemic is positive at all times. -/
private theorem susceptible_pos {ρ τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ τ S I)
    (t : ℝ) : 0 < S t := by
  obtain ⟨u, hu⟩ := (h.2.2.1.eventually_const_lt zero_lt_one).exists
  have hpos := mul_pos hu (Real.exp_pos (ρ * (1 - S u - I u)))
  rw [← conserved h t u] at hpos
  exact pos_of_mul_pos_left hpos (Real.exp_pos _).le

/-- Along a whole-line epidemic `ρ I = log S + ρ (1 - S)`: the constant of the conservation law
vanishes because the limit `1` of `S` at `-∞` is an equilibrium of the scalar equation for `S`. -/
private theorem infected_eq {ρ τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ τ S I)
    (t : ℝ) : ρ * I t = Real.log (S t) + ρ * (1 - S t) := by
  have hτ := h.1.ne'
  set k := Real.log (S 0) + ρ * (1 - S 0 - I 0) with hk
  have hlog (s : ℝ) : ρ * I s = Real.log (S s) + ρ * (1 - S s) - k := by
    have := congrArg Real.log (conserved h s 0)
    rw [Real.log_mul (susceptible_pos h s).ne' (Real.exp_pos _).ne',
      Real.log_mul (susceptible_pos h 0).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_exp, ← hk] at this
    linarith
  -- the time-reversed susceptible fraction solves an autonomous equation and tends to `1`
  have hzero := MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto (x := fun s => S (-s))
    (F := fun y => y / τ * (Real.log y + ρ * (1 - y) - k)) (L := 1) (fun s _ => by
      have hd := (hasDerivAt_susceptible h (-s)).scomp s (hasDerivAt_neg s)
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      have := hlog (-s)
      simp only [smul_eq_mul]
      rw [← this]
      ring)
    (by
      have := Real.continuousAt_log one_ne_zero
      fun_prop)
    (h.2.2.1.comp tendsto_neg_atTop_atBot)
  have hk0 : k = 0 := by simpa [hτ] using hzero
  rw [hlog t, hk0, sub_zero]

/-- A whole-line epidemic with `ρ I < 0` does not exist: `S` would increase from `1`, which
forces `ρ ≥ 1`, and then `1 / S` would converge to a state in `[0, 1)` that is not an
equilibrium. -/
private theorem not_forall_mul_infected_neg {ρ τ : ℝ} {S I : ℝ → ℝ}
    (h : IsWholeLineEpidemic ρ τ S I) : ¬ ∀ t, ρ * I t < 0 := by
  intro hneg
  have hτ := h.1
  have hS := susceptible_pos h
  have hmono : StrictMono S := strictMono_of_hasDerivAt_pos (hasDerivAt_susceptible h)
    fun t => by
      have : -(ρ / τ * S t * I t) = S t / τ * -(ρ * I t) := by ring
      rw [this]
      exact mul_pos (div_pos (hS t) hτ) (neg_pos.2 (hneg t))
  have hS1 (t : ℝ) : 1 < S t :=
    (hmono.monotone.le_of_tendsto h.2.2.1 (t - 1)).trans_lt (hmono (by linarith))
  -- `(S - 1) / S ≤ log S < ρ (S - 1)` gives `1 / S < ρ`, and `S → 1` at `-∞`
  have hρ : 1 ≤ ρ := by
    have hlim : Tendsto (fun t => (S t)⁻¹) atBot (𝓝 1) := by
      simpa using h.2.2.1.inv₀ one_ne_zero
    refine le_of_tendsto hlim (Eventually.of_forall fun t => ?_)
    have h1 := Real.one_sub_inv_le_log_of_pos (hS t)
    have h2 := infected_eq h t
    have h3 := hneg t
    have h4 : (S t - 1) * (S t)⁻¹ = 1 - (S t)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ (hS t).ne', one_mul]
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 (hS1 t))
    linarith
  have hanti : Antitone fun t => (S t)⁻¹ := fun s t hst =>
    inv_anti₀ (hS s) (hmono.monotone hst)
  have hbdd : BddBelow (Set.range fun t => (S t)⁻¹) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (inv_pos.2 (hS t)).le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ t, (S t)⁻¹
  have hL0 : 0 ≤ L := ge_of_tendsto' hlim fun t => (inv_pos.2 (hS t)).le
  have hL1 : L < 1 := (ciInf_le hbdd 0).trans_lt (inv_lt_one_of_one_lt₀ (hS1 0))
  have hzero := MathlibExt.Analysis.ODE.apply_eq_zero_of_tendsto
    (F := fun y => (ρ * (y - 1) - y * Real.log y) / τ) (fun s _ => by
      refine (((hasDerivAt_susceptible h s).inv (hS s).ne').congr_deriv ?_).hasDerivWithinAt
      have hne := (hS s).ne'
      have hI : ρ / τ * S s * I s = S s / τ * (Real.log (S s) + ρ * (1 - S s)) := by
        rw [← infected_eq h s]
        ring
      change _ = (ρ * ((S s)⁻¹ - 1) - (S s)⁻¹ * Real.log (S s)⁻¹) / τ
      rw [hI, Real.log_inv]
      field_simp
      ring)
    (by
      have := Real.continuous_mul_log
      fun_prop) hlim
  have hzero' : ρ * (L - 1) - L * Real.log L = 0 := by
    simpa [hτ.ne'] using hzero
  rcases hL0.eq_or_lt with hL | hL
  · rw [← hL] at hzero'
    linarith
  · have h1 := Real.log_lt_sub_one_of_pos (inv_pos.2 hL) (inv_ne_one.2 hL1.ne)
    rw [Real.log_inv] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hL
    have h3 : L * (L⁻¹ - 1) = 1 - L := by rw [mul_sub, mul_inv_cancel₀ hL.ne', mul_one]
    have h4 : 0 ≤ (ρ - 1) * (1 - L) := mul_nonneg (sub_nonneg.2 hρ) (sub_pos.2 hL1).le
    linarith

/-- The susceptible fraction of a whole-line epidemic converges as `t → ∞`. For `ρ = 0` the limit
is `1`; for `ρ ≠ 0` one has `ρ > 0` and the final size `x = 1 - q` is a positive root of the
final-size equation `1 - x = e^{-ρ x}`. -/
private theorem exists_limit {ρ τ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ τ S I) :
    ∃ q, Tendsto S atTop (𝓝 q) ∧ (ρ = 0 ∧ q = 1 ∨
      0 < ρ ∧ 0 < 1 - q ∧ EarlyEpidemicFinalSize.finalSizeGap ρ (1 - q) = 0) := by
  have hτ := h.1
  have hS := susceptible_pos h
  rcases eq_or_ne ρ 0 with rfl | hρ
  · have h1 (t : ℝ) : S t = 1 := by
      have := infected_eq h t
      simp only [zero_mul, add_zero] at this
      exact Real.eq_one_of_pos_of_log_eq_zero (hS t) this.symm
    exact ⟨1, tendsto_const_nhds.congr fun t => (h1 t).symm, .inl ⟨rfl, rfl⟩⟩
  -- `ρ I` has a constant sign, and it is not negative
  have hpos (t : ℝ) : 0 < ρ * I t := by
    by_contra! hle
    have hlt : ρ * I t < 0 := lt_of_le_of_ne hle (mul_ne_zero hρ (infected_ne_zero h t))
    refine not_forall_mul_infected_neg h fun s => ?_
    have hiff := infected_pos_iff h s t
    rcases mul_neg_iff.1 hlt with ⟨hρ0, hI⟩ | ⟨hρ0, hI⟩
    · exact mul_neg_of_pos_of_neg hρ0 (lt_of_le_of_ne
        (not_lt.1 fun h0 => hI.not_gt (hiff.1 h0)) (infected_ne_zero h s))
    · exact mul_neg_of_neg_of_pos hρ0 (hiff.2 hI)
  have hanti : StrictAnti S := strictAnti_of_hasDerivAt_neg (hasDerivAt_susceptible h)
    fun t => by
      have : ρ / τ * S t * I t = S t / τ * (ρ * I t) := by ring
      rw [this]
      exact neg_neg_of_pos (mul_pos (div_pos (hS t) hτ) (hpos t))
  have hS1 (t : ℝ) : S t < 1 :=
    (hanti (by linarith : t - 1 < t)).trans_le (hanti.antitone.ge_of_tendsto h.2.2.1 (t - 1))
  have hlog : Real.log (S 0) < 0 := Real.log_neg (hS 0) (hS1 0)
  have hI0 := infected_eq h 0
  have hρ0 : 0 < ρ := by
    have := hpos 0
    exact pos_of_mul_pos_left (by linarith : 0 < ρ * (1 - S 0)) (sub_pos.2 (hS1 0)).le
  have hIpos : 0 < I 0 := pos_of_mul_pos_right (hpos 0) hρ0.le
  have hR : 0 < 1 - S 0 - I 0 := pos_of_mul_pos_right
    (by linarith [mul_sub ρ (1 - S 0) (I 0)] : 0 < ρ * (1 - S 0 - I 0)) hρ0.le
  obtain ⟨q, -, hq, -, -, -, hqS, -, hqe⟩ := (h.2.2.2 0).tendsto_final_size
    (div_nonneg hρ0.le hτ.le) (one_div_pos.2 hτ) zero_le_one (by simpa using (hS 0).le)
    (by simpa using hIpos.le) (by simpa using hR.le)
  simp only [add_zero, div_one] at hq hqS hqe
  refine ⟨q, hq, .inr ⟨hρ0, sub_pos.2 (hqS.trans_lt (hS1 0)), ?_⟩⟩
  have hρτ : ρ / τ / (1 / τ) = ρ := by field_simp
  have hexp : S 0 = Real.exp (-(ρ * (1 - S 0 - I 0))) := by
    rw [← Real.exp_log (hS 0)]
    congr 1
    rw [Real.exp_log (hS 0)]
    linarith [mul_sub ρ (1 - S 0) (I 0)]
  have hq' : q = Real.exp (-(ρ * (1 - q))) := by
    rw [hρτ] at hqe
    calc q = S 0 * Real.exp (-(ρ * (S 0 + I 0 - q))) := hqe
      _ = Real.exp (-(ρ * (1 - S 0 - I 0))) * Real.exp (-(ρ * (S 0 + I 0 - q))) := by
        rw [← hexp]
      _ = Real.exp (-(ρ * (1 - q))) := by
        rw [← Real.exp_add]
        ring_nf
  rw [EarlyEpidemicFinalSize.finalSizeGap, ← hq']
  ring

/-- **Common final size of nontrivial whole-line SIR epidemics.** Two whole-line SIR
epidemics with the same reproduction number $\rho$ have the same limiting susceptible
fraction $q$ and final size $1-q$, even if their infectious periods differ.
The disease-free solution is excluded.

Source: [B. Shayak, S. Jahedi and J. A. Yorke, *Ambiguity in identifying parameters of an SIR
model when fitting epidemic incidence data*
(Theorem 1, Proposition 1 and Theorem 2) (not read; unverified)][shayak2024ambiguity]. -/
theorem commonFinalSize {ρ τ₁ τ₂ : ℝ} {S₁ I₁ S₂ I₂ : ℝ → ℝ}
    (h₁ : IsWholeLineEpidemic ρ τ₁ S₁ I₁) (h₂ : IsWholeLineEpidemic ρ τ₂ S₂ I₂) :
    ∃ q : ℝ, Tendsto S₁ atTop (𝓝 q) ∧ Tendsto S₂ atTop (𝓝 q) := by
  obtain ⟨q₁, hq₁, h₁'⟩ := exists_limit h₁
  obtain ⟨q₂, hq₂, h₂'⟩ := exists_limit h₂
  suffices hq : q₁ = q₂ from ⟨q₁, hq₁, hq ▸ hq₂⟩
  rcases h₁' with ⟨h0, rfl⟩ | ⟨hρ, hpos₁, hgap₁⟩ <;>
    rcases h₂' with ⟨h0', rfl⟩ | ⟨hρ', hpos₂, hgap₂⟩
  · rfl
  · exact absurd h0 hρ'.ne'
  · exact absurd h0' hρ.ne'
  · exact sub_right_injective
      (EarlyEpidemicFinalSize.eq_of_finalSizeGap_eq_zero hρ hpos₁ hpos₂ hgap₁ hgap₂)

end MathlibExt.Biology.Epidemiology.SIR.IncidenceFit
