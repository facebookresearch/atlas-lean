/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seasonal sterile-mosquito releases

The scalar equation in the model section of the ATLAS page
*Periodic solutions of seasonal sterile-mosquito suppression models* has a periodic zero
solution. Every forward solution eventually stays below or at the maximum of the seasonal
birth rate divided by the density-dependent mortality coefficient.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace Domains.Biology.PopulationDynamics.SeasonalSterileMosquito

/-- Seasonal coefficients and release schedule for the scalar wild mosquito equation.
The birth rate `a`, death rate `μ` and density-dependent mortality coefficient `ξ` are
smooth, strictly positive and periodic with a common period `T > 0`. The sterile density
is `g₀ ≥ 0` during the first `τ` units of each period, where `0 ≤ τ ≤ T`. -/
structure Params where
  /-- Common period of the seasonal coefficients and release schedule. -/
  T : ℝ
  /-- Length of the release phase of each period. -/
  τ : ℝ
  /-- Sterile density during the release phase. -/
  g₀ : ℝ
  /-- Seasonal birth rate. -/
  a : ℝ → ℝ
  /-- Seasonal death rate independent of density. -/
  μ : ℝ → ℝ
  /-- Seasonal coefficient of density-dependent mortality. -/
  ξ : ℝ → ℝ
  T_pos : 0 < T
  τ_nonneg : 0 ≤ τ
  τ_le : τ ≤ T
  g₀_nonneg : 0 ≤ g₀
  a_pos : ∀ t, 0 < a t
  μ_pos : ∀ t, 0 < μ t
  ξ_pos : ∀ t, 0 < ξ t
  a_smooth : ContDiff ℝ ∞ a
  μ_smooth : ContDiff ℝ ∞ μ
  ξ_smooth : ContDiff ℝ ∞ ξ
  a_periodic : Function.Periodic a T
  μ_periodic : Function.Periodic μ T
  ξ_periodic : Function.Periodic ξ T

namespace Params

variable (p : Params)

/-- Sterile density at time `t`. For the phase `s ∈ [0,T)` of `t` modulo `T`, the value is
`g₀` if `s < τ` and zero otherwise. The new phase applies at each switch. -/
def release (t : ℝ) : ℝ := if toIcoMod p.T_pos 0 t < p.τ then p.g₀ else 0

lemma release_periodic : Function.Periodic p.release p.T := by
  intro t
  simp only [release, toIcoMod_add_right]

/-- At every integer translate of a phase `s ∈ [0,T)`, the sterile density is `g₀` on
`[0,τ)` and zero on `[τ,T)`, including when one of these intervals is empty. -/
theorem release_at_phase (i : ℤ) {s : ℝ} (hs : s ∈ Ico 0 p.T) :
    p.release (s + i * p.T) = if s < p.τ then p.g₀ else 0 := by
  rw [p.release_periodic.int_mul i s, release, (toIcoMod_eq_self p.T_pos).2 (by simpa using hs)]

lemma release_nonneg (t : ℝ) : 0 ≤ p.release t := by
  unfold release
  split
  · exact p.g₀_nonneg
  · exact le_rfl

/-- The rate of change of wild density `x` at time `t` with sterile density `g(t)` is
`x (a(t) x / (x + g(t)) - μ(t) - ξ(t) (x + g(t)))`. Division by zero returns zero,
in particular when both populations vanish. -/
def rhs (t x : ℝ) : ℝ :=
  x * (p.a t * x / (x + p.release t) - p.μ t - p.ξ t * (x + p.release t))

lemma rhs_periodic (x : ℝ) : Function.Periodic (fun t => p.rhs t x) p.T := by
  intro t
  simp only [rhs, p.a_periodic t, p.μ_periodic t, p.ξ_periodic t, p.release_periodic t]

/-- At any time with no sterile population the field is logistic, with linear coefficient
`a(t) - μ(t)` and quadratic coefficient `-ξ(t)`. This identity includes wild density zero. -/
theorem rhs_of_release_eq_zero {t : ℝ} (hg : p.release t = 0) (x : ℝ) :
    p.rhs t x = x * (p.a t - p.μ t - p.ξ t * x) := by
  by_cases hx : x = 0
  · simp [hx, rhs]
  simp [rhs, hg, mul_div_cancel_right₀ _ hx]

/-- A forward solution is continuous and nonnegative on `[0,∞)` and has right derivative
`rhs(t,w(t))` there. At a switch the right derivative uses the field of the phase that
starts at that time; the two one-sided derivatives need not agree. -/
structure IsSolution (w : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn w (Ici 0)
  nonneg : ∀ t, 0 ≤ t → 0 ≤ w t
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt w (p.rhs t (w t)) (Ici t) t

/-- A periodic solution is a `T`-periodic function on the real line whose restriction to
nonnegative times is a forward solution of the seasonal equation. -/
def IsPeriodicSolution (w : ℝ → ℝ) : Prop :=
  p.IsSolution w ∧ Function.Periodic w p.T

/-- The identically zero wild density is a periodic solution for every release schedule. -/
theorem zero_isPeriodicSolution : p.IsPeriodicSolution (fun _ => 0) := by
  refine ⟨⟨continuousOn_const, fun _ _ => le_rfl, fun t _ => ?_⟩, fun _ => rfl⟩
  simpa [rhs] using hasDerivWithinAt_const t (Ici t) (0 : ℝ)

/-- The seasonal index `I₁` is the integral of births over the release-free phase minus
mortality over the whole period and the integral of `ξ(t) g₀` over the release phase. -/
def index : ℝ :=
  -(∫ t in (0 : ℝ)..p.τ, p.ξ t * p.g₀) - (∫ t in (0 : ℝ)..p.T, p.μ t) +
    ∫ t in p.τ..p.T, p.a t

/-- The derivative of the field with respect to wild density at zero is `a(t) - μ(t)`
when the sterile density vanishes and `-μ(t) - ξ(t) g(t)` otherwise. -/
theorem hasDerivAt_rhs_zero (t : ℝ) :
    HasDerivAt (p.rhs t) (if p.release t = 0 then p.a t - p.μ t
      else -p.μ t - p.ξ t * p.release t) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  split
  · rename_i hg
    rw [funext (p.rhs_of_release_eq_zero hg)]
    simpa using h.fun_mul ((h.const_mul (p.ξ t)).const_sub (p.a t - p.μ t))
  · rename_i hg
    have hsum := h.add_const (p.release t)
    have hbirth := (h.const_mul (p.a t)).fun_div hsum (by simpa using hg)
    unfold rhs
    simpa using h.fun_mul
      ((hbirth.sub_const (p.μ t)).fun_sub (hsum.const_mul (p.ξ t)))

/-- For positive release density `g₀`, the integral over a period of the wild-density
partial derivative at zero equals the seasonal index `I₁`. This also covers `τ = 0` and
`τ = T`. -/
theorem integral_deriv_rhs_zero (hg : 0 < p.g₀) :
    (∫ t in (0 : ℝ)..p.T, deriv (p.rhs t) 0) = p.index := by
  have h₁ : EqOn (fun t => deriv (p.rhs t) 0) (fun t => -p.μ t - p.ξ t * p.g₀)
      (uIoo 0 p.τ) := by
    rw [uIoo_of_le p.τ_nonneg]
    intro t ht
    have hm := (toIcoMod_eq_self p.T_pos (a := 0) (b := t)).2
      (by rw [zero_add]; exact ⟨ht.1.le, ht.2.trans_le p.τ_le⟩)
    simp [(p.hasDerivAt_rhs_zero t).deriv, release, hm, ht.2, hg.ne']
  have h₂ : EqOn (fun t => deriv (p.rhs t) 0) (fun t => p.a t - p.μ t)
      (uIoo p.τ p.T) := by
    rw [uIoo_of_le p.τ_le]
    intro t ht
    have hm := (toIcoMod_eq_self p.T_pos (a := 0) (b := t)).2
      (by rw [zero_add]; exact ⟨p.τ_nonneg.trans ht.1.le, ht.2⟩)
    simp [(p.hasDerivAt_rhs_zero t).deriv, release, hm, ht.1.not_gt]
  have hm₁ := p.μ_smooth.continuous.intervalIntegrable (μ := volume) 0 p.τ
  have hm₂ := p.μ_smooth.continuous.intervalIntegrable (μ := volume) p.τ p.T
  have hx : IntervalIntegrable (fun t => p.ξ t * p.g₀) volume 0 p.τ :=
    (p.ξ_smooth.continuous.mul continuous_const).intervalIntegrable _ _
  have ha := p.a_smooth.continuous.intervalIntegrable (μ := volume) p.τ p.T
  have hn : IntervalIntegrable (fun t => -p.μ t) volume 0 p.τ := hm₁.neg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_congr_uIoo h₁).2 (hn.sub hx))
    ((intervalIntegrable_congr_uIoo h₂).2 (ha.sub hm₂)),
    intervalIntegral.integral_congr_uIoo h₁, intervalIntegral.integral_congr_uIoo h₂,
    intervalIntegral.integral_sub hn hx, intervalIntegral.integral_neg,
    intervalIntegral.integral_sub ha hm₂, index,
    ← intervalIntegral.integral_add_adjacent_intervals hm₁ hm₂]
  ring

/-- At or above `a(t) / ξ(t)` the wild density has growth rate at most `-μ(t) x`. -/
theorem rhs_le_neg_mortality {t x : ℝ} (hx : p.a t / p.ξ t ≤ x) :
    p.rhs t x ≤ -(p.μ t * x) := by
  have hpos := (div_pos (p.a_pos t) (p.ξ_pos t)).trans_le hx
  have ht := le_add_of_nonneg_right (a := x) (p.release_nonneg t)
  have hb : p.a t * x / (x + p.release t) ≤ p.a t :=
    (div_le_iff₀ (hpos.trans_le ht)).2 (mul_le_mul_of_nonneg_left ht (p.a_pos t).le)
  have hd : p.a t ≤ p.ξ t * (x + p.release t) :=
    (div_le_iff₀' (p.ξ_pos t)).1 (hx.trans ht)
  calc
    p.rhs t x ≤ x * (-p.μ t) := mul_le_mul_of_nonneg_left (by linarith) hpos.le
    _ = _ := by ring

/-- At or above the instantaneous ratio of birth to density-dependent mortality the
wild population's growth rate is strictly negative. -/
theorem rhs_neg {t x : ℝ} (hx : p.a t / p.ξ t ≤ x) : p.rhs t x < 0 :=
  (p.rhs_le_neg_mortality hx).trans_lt
    (neg_neg_of_pos (mul_pos (p.μ_pos t) ((div_pos (p.a_pos t) (p.ξ_pos t)).trans_le hx)))

/-- The maximum of the seasonal ratio `a(t) / ξ(t)` over all real times. -/
def capacity : ℝ := sSup (range (p.a / p.ξ))

lemma isGreatest_capacity : IsGreatest (range (p.a / p.ξ)) p.capacity :=
  ((p.a_periodic.div p.ξ_periodic).compact_of_continuous p.T_pos.ne'
    (p.a_smooth.continuous.div p.ξ_smooth.continuous fun t => (p.ξ_pos t).ne')).isGreatest_sSup
      (range_nonempty _)

lemma ratio_le_capacity (t : ℝ) : p.a t / p.ξ t ≤ p.capacity :=
  p.isGreatest_capacity.2 (mem_range_self t)

variable {p} {w : ℝ → ℝ}

/-- Once a forward solution is at most the maximum seasonal ratio `a/ξ` at a nonnegative
time, it stays at most that maximum at every later time. -/
theorem IsSolution.le_capacity_of_le (hw : p.IsSolution w) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : w s ≤ p.capacity) : w t ≤ p.capacity := by
  refine image_le_of_deriv_right_lt_deriv_boundary (a := s) (b := t)
    (f' := fun u => p.rhs u (w u)) (B := fun _ => p.capacity) (B' := fun _ => 0)
    (hw.continuousOn.mono fun _ hu => hs.trans hu.1) (fun u hu => hw.deriv u (hs.trans hu.1))
    h (fun u => hasDerivAt_const u _) (fun u _ hu => ?_) (right_mem_Icc.mpr hst)
  exact p.rhs_neg ((p.ratio_le_capacity u).trans_eq hu.symm)

/-- Every forward solution eventually stays at or below the maximum seasonal ratio `a/ξ`. -/
theorem IsSolution.eventually_le_capacity (hw : p.IsSolution w) :
    ∀ᶠ t in atTop, w t ≤ p.capacity := by
  suffices ∃ s, 0 ≤ s ∧ w s ≤ p.capacity by
    obtain ⟨s, hs, h⟩ := this
    exact (eventually_ge_atTop s).mono fun _ ht => hw.le_capacity_of_le hs ht h
  by_contra! h
  obtain ⟨⟨u, hu⟩, hmin⟩ := (p.μ_periodic.compact_of_continuous p.T_pos.ne'
    p.μ_smooth.continuous).isLeast_sInf (range_nonempty _)
  let c := p.μ u * p.capacity
  have hK := (div_pos (p.a_pos 0) (p.ξ_pos 0)).trans_le (p.ratio_le_capacity 0)
  have hc : 0 < c := mul_pos (p.μ_pos u) hK
  let b := w 0 / c
  have hb : 0 ≤ b := div_nonneg (hw.nonneg 0 le_rfl) hc.le
  -- A trajectory staying above capacity would fall at least as fast as this line.
  have bound : w b ≤ w 0 - c * b := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := b)
      (f' := fun t => p.rhs t (w t)) (B := fun t => w 0 - c * t) (B' := fun _ => -c)
      (hw.continuousOn.mono Icc_subset_Ici_self) (fun t ht => hw.deriv t ht.1)
      (by simp) (by fun_prop) (fun t _ => ?_) (fun t ht => ?_) (right_mem_Icc.mpr hb)
    · simpa using (((hasDerivAt_id' t).const_mul c).const_sub (w 0)).hasDerivWithinAt
        (s := Ici t)
    · have hm : p.μ u ≤ p.μ t := hu.trans_le (hmin (mem_range_self t))
      have ht' := (h t ht.1).le
      exact (p.rhs_le_neg_mortality ((p.ratio_le_capacity t).trans ht')).trans
        (neg_le_neg (mul_le_mul hm ht' hK.le (p.μ_pos t).le))
  rw [show c * b = w 0 from mul_div_cancel₀ _ hc.ne', sub_self] at bound
  exact (hK.trans (h b hb)).not_ge bound

/-- The limit superior at positive infinity of any forward solution is at most the maximum
of `a(t) / ξ(t)` over all times. -/
theorem IsSolution.limsup_le_capacity (hw : p.IsSolution w) : limsup w atTop ≤ p.capacity :=
  limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    ((eventually_ge_atTop 0).mono hw.nonneg)) hw.eventually_le_capacity

/-- A periodic solution never exceeds the maximum seasonal ratio `a/ξ`, at any real time. -/
theorem IsPeriodicSolution.le_capacity (hw : p.IsPeriodicSolution w) (t : ℝ) :
    w t ≤ p.capacity := by
  obtain ⟨s, hs⟩ := eventually_atTop.1 hw.1.eventually_le_capacity
  obtain ⟨n, hn⟩ := exists_nat_gt ((s - t) / p.T)
  rw [← hw.2.nat_mul n t]
  exact hs _ (by linarith [(div_lt_iff₀ p.T_pos).1 hn])

end Params

end Domains.Biology.PopulationDynamics.SeasonalSterileMosquito
