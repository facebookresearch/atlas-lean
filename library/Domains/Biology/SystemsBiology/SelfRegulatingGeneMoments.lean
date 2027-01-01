/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DiscreteWeightedMoments
public import MathlibExt.Probability.Distributions.PoissonMassRecurrence
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary protein counts of a self-regulating gene

The index in each row is the **total** number of proteins. In the bound row one of them
is protected from decay. The two master equations are imposed locally, not the moment
or cut balances that follow from them.

## References

Martin Jansen, *Stochastic equations for a self-regulating gene*, International Journal of
Biomathematics 10 (2017), 1750046, doi:10.1142/S1793524517500462. Equation numbers refer
to arXiv:1403.3265v1.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators NNReal

namespace SelfRegulatingGene

/-- A stationary distribution of the two-state gene: `u n` and `b n` are nonnegative joint
masses of total count `n` with unbound and bound promoter, of respective sums `p` and `1-p`.
The bound row has zero mass at zero. The unbound and bound production rates are `l > 0` and
`t ≥ 0`, binding and release rates are `ψ, θ > 0`, and free protein decays at rate `μ > 0`.
Each state's incoming rate equals its outgoing rate under the five mass-action reactions.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, master equation (2.1). -/
structure Stationary (l t ψ θ μ p : ℝ) (u b : ℕ → ℝ) : Prop where
  /-- The unbound production, binding, release and degradation rates are positive;
  bound production is nonnegative.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1. -/
  rates : 0 < l ∧ 0 ≤ t ∧ 0 < ψ ∧ 0 < θ ∧ 0 < μ
  /-- Both joint masses at every natural total count are nonnegative.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, definition of `X`. -/
  nonneg (n : ℕ) : 0 ≤ u n ∧ 0 ≤ b n
  /-- The unbound and bound rows have sums `p` and `1-p`, respectively.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, definition of `X`. -/
  mass : HasSum u p ∧ HasSum b (1 - p)
  /-- With a bound promoter there is at least one protein: `b 0 = 0`.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, immediately before (2.1). -/
  bound_zero : b 0 = 0
  /-- Stationarity at zero unbound: production out equals degradation in.

Sources: Martin Jansen, arXiv:1403.3265v1, master equation (2.1) at zero. -/
  unbound_zero : l * u 0 = μ * u 1
  /-- At positive total count `n+1` in the unbound row, production, binding and free decay
  out balance production from `n`, decay from `n+2`, and release from the bound row.

Sources: Martin Jansen, arXiv:1403.3265v1, master equation (2.1). -/
  unbound_succ (n : ℕ) : (l + (ψ + μ) * (n + 1 : ℝ)) * u (n + 1) =
    l * u n + μ * (n + 2 : ℝ) * u (n + 2) + θ * b (n + 1)
  /-- At positive total count `n+1` in the bound row, production, release and decay of
  `n` free proteins out balance production from `n`, decay from `n+2`, and binding.

Sources: Martin Jansen, arXiv:1403.3265v1, master equation (2.1). -/
  bound_succ (n : ℕ) : (t + θ + μ * n) * b (n + 1) =
    t * b n + μ * (n + 1 : ℝ) * b (n + 2) + ψ * (n + 1 : ℝ) * u (n + 1)

variable {l t ψ θ μ p : ℝ} {u b : ℕ → ℝ}

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the production flux
from total count `n` to `n+1` equals the decay flux back, for every `n ≥ 0`. Only `n` of the
`n+1` bound-row proteins are free to decay.

Sources: Martin Jansen, arXiv:1403.3265v1, Theorem 1, (2.2). -/
theorem level_balance (h : Stationary l t ψ θ μ p u b) (n : ℕ) :
    μ * (n + 1 : ℝ) * u (n + 1) + μ * n * b (n + 1) = l * u n + t * b n := by
  induction n with
  | zero => simpa [h.bound_zero] using h.unbound_zero.symm
  | succ n ih =>
    push_cast
    linarith only [h.unbound_succ n, h.bound_succ n, ih]

private noncomputable def current (l μ : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  l * u n - μ * (n + 1 : ℝ) * u (n + 1)

private theorem current_zero (h : Stationary l t ψ θ μ p u b) : current l μ u 0 = 0 := by
  simpa [current] using sub_eq_zero.mpr h.unbound_zero

private theorem current_bound (h : Stationary l t ψ θ μ p u b) (n : ℕ) :
    current l μ u n = μ * n * b (n + 1) - t * b n := by
  unfold current
  linarith only [level_balance h n]

private theorem current_step (h : Stationary l t ψ θ μ p u b) (n : ℕ) :
    current l μ u (n + 1) - current l μ u n = θ * b (n + 1) - ψ * (n + 1 : ℝ) * u (n + 1) := by
  unfold current
  push_cast
  linarith only [h.unbound_succ n]

private lemma shifted {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (hz : f 0 = 0) :
    HasSum (fun n => f (n + 1)) a := by
  simpa [hz] using (hasSum_nat_add_iff' (f := f) 1).2 hf

private lemma row_summable (h : Stationary l t ψ θ μ p u b) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * (u n + b n)) := by
  obtain ⟨hl, ht, _, _, hm⟩ := h.rates
  induction k with
  | zero => simpa using (h.mass.1.add h.mass.2).summable
  | succ k ih =>
    apply (summable_nat_add_iff 2).1
    have hprev := (summable_nat_add_iff 1).2 ih
    let C := max l t
    have hc : 0 ≤ C := le_trans hl.le (le_max_left _ _)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
      (add_nonneg (h.nonneg _).1 (h.nonneg _).2)) (fun n => ?_)
      (hprev.mul_left ((2 : ℝ) ^ (k + 1) * C / μ))
    have cut := level_balance h (n + 1)
    push_cast at cut ⊢
    have hb := h.nonneg (n + 2)
    have hx : μ * ((n : ℝ) + 1) * (u (n + 2) + b (n + 2)) ≤ C * (u (n + 1) + b (n + 1)) := by
      nlinarith only [cut, mul_nonneg hm.le hb.1,
        mul_nonneg (sub_nonneg.mpr (le_max_left l t)) (h.nonneg (n + 1)).1,
        mul_nonneg (sub_nonneg.mpr (le_max_right l t)) (h.nonneg (n + 1)).2,
        show C = max l t from rfl]
    have hp : ((n : ℝ) + 2) ^ (k + 1) ≤ (2 * ((n : ℝ) + 1)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
    rw [mul_pow, pow_succ ((n : ℝ) + 1)] at hp
    calc
      _ ≤ (2 ^ (k + 1) * (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1))) * (u (n + 2) + b (n + 2)) :=
        mul_le_mul_of_nonneg_right hp (add_nonneg hb.1 hb.2)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        convert mul_le_mul_of_nonneg_left hx (show 0 ≤ (2 : ℝ) ^ (k + 1) * ((n : ℝ) + 1) ^ k
          by positivity) using 1 <;> ring

private theorem moments_summable (h : Stationary l t ψ θ μ p u b) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * u n) ∧ Summable (fun n : ℕ => (n : ℝ) ^ k * b n) := by
  constructor <;> apply Summable.of_nonneg_of_le _ _ (row_summable h k)
  · exact fun n => mul_nonneg (by positivity) (h.nonneg n).1
  · exact fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h.nonneg n).2) (by positivity)
  · exact fun n => mul_nonneg (by positivity) (h.nonneg n).2
  · exact fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h.nonneg n).1) (by positivity)

private lemma first_u (h : Stationary l t ψ θ μ p u b) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * u (n + 1)) (∑' n : ℕ, (n : ℝ) * u n) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * u n) := by simpa using (moments_summable h 1).1
  simpa only [Nat.cast_add, Nat.cast_one] using shifted hs.hasSum (by simp)

private lemma first_b (h : Stationary l t ψ θ μ p u b) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * b (n + 1)) (∑' n : ℕ, (n : ℝ) * b n) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * b n) := by simpa using (moments_summable h 1).2
  simpa only [Nat.cast_add, Nat.cast_one] using shifted hs.hasSum (by simp)

private lemma sum_current (h : Stationary l t ψ θ μ p u b) :
    HasSum (current l μ u) (l * p - μ * ∑' n : ℕ, (n : ℝ) * u n) := by
  exact ((h.mass.1.mul_left l).sub ((first_u h).mul_left μ)).congr_fun
    (fun n => by simp only [current, mul_assoc])

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the release flux
`θ (1-p)` equals the binding flux `ψ E[N 1_U]`, with `N` the total count and `p = P(U)`.

Sources: Martin Jansen, arXiv:1403.3265v1, Theorem 1, equation (2.3). -/
theorem switching_balance (h : Stationary l t ψ θ μ p u b) :
    θ * (1 - p) = ψ * ∑' n : ℕ, (n : ℝ) * u n := by
  have hs := sum_current h
  have hz : HasSum (fun n => current l μ u (n + 1) - current l μ u n) 0 := by
    simpa using (shifted hs (current_zero h)).sub hs
  have hsw := ((shifted h.mass.2 h.bound_zero).mul_left θ).sub ((first_u h).mul_left ψ)
  have hz' : HasSum (fun n : ℕ => θ * b (n + 1) - ψ * ((n + 1 : ℝ) * u (n + 1))) 0 :=
    hz.congr_fun fun n => by rw [current_step h n, mul_assoc]
  linarith only [hz'.unique hsw]

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the mean total count
is `(1-p)(1+t/μ) + p l/μ`, and its unbound contribution is `(1-p)θ/ψ`, where `p = P(U)`.

Sources: Martin Jansen, arXiv:1403.3265v1, Corollary 2.1, equations (2.6) and (2.7). -/
theorem first_moments (h : Stationary l t ψ θ μ p u b) :
    (∑' n : ℕ, (n : ℝ) * (u n + b n)) = (1 - p) * (1 + t / μ) + p * (l / μ) ∧
    (∑' n : ℕ, (n : ℝ) * u n) = (1 - p) * θ / ψ := by
  obtain ⟨_, _, hψ, _, hm⟩ := h.rates
  have hu := first_u h
  have hb := first_b h
  have hx := (hu.add (hb.sub (shifted h.mass.2 h.bound_zero))).mul_left μ
  have heq := (hx.congr_fun (fun n => show l * u n + t * b n = _ by
    linarith only [level_balance h n])).unique ((h.mass.1.mul_left l).add (h.mass.2.mul_left t))
  have su := (moments_summable h 1).1
  have sb := (moments_summable h 1).2
  simp only [pow_one] at su sb
  constructor
  · simp_rw [mul_add]
    rw [su.tsum_add sb]
    field_simp [hm.ne']
    linarith only [heq]
  · exact (eq_div_iff hψ.ne').2 (by linarith only [switching_balance h])

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the mean total count
lies between `min(l,t+μ)/μ` and `max(l,t+μ)/μ`.

Sources: Martin Jansen, arXiv:1403.3265v1, Corollary 2.1, equation (2.10). -/
theorem mean_bounds (h : Stationary l t ψ θ μ p u b) :
    min l (t + μ) / μ ≤ (∑' n : ℕ, (n : ℝ) * (u n + b n)) ∧
      (∑' n : ℕ, (n : ℝ) * (u n + b n)) ≤ max l (t + μ) / μ := by
  have hp : 0 ≤ p := h.mass.1.tsum_eq ▸ tsum_nonneg (fun n => (h.nonneg n).1)
  have hb : 0 ≤ 1 - p := h.mass.2.tsum_eq ▸ tsum_nonneg (fun n => (h.nonneg n).2)
  have hm := h.rates.2.2.2.2
  rw [(first_moments h).1]
  constructor
  · field_simp [hm.ne']
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (min_le_left l (t + μ))),
      mul_nonneg hb (sub_nonneg.mpr (min_le_right l (t + μ)))]
  · field_simp [hm.ne']
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (le_max_left l (t + μ))),
      mul_nonneg hb (sub_nonneg.mpr (le_max_right l (t + μ)))]

-- The current around successive rectangles in the two-row state diagram satisfies a
-- tridiagonal equation. Its forcing has the sign of the production-rate difference.
private theorem current_rec (h : Stationary l t ψ θ μ p u b) (n : ℕ) :
    let J := current l μ u
    μ * (n + 1 : ℝ) * (J (n + 2) - J (n + 1)) =
      (θ + ψ * (n + 1 : ℝ)) * J (n + 1) + t * (J (n + 1) - J n) -
        ψ * (n + 1 : ℝ) * (l - t) * u (n + 1) := by
  dsimp only
  have ha := current_step h (n + 1)
  have hb := current_bound h (n + 1)
  have hc : current l μ u (n + 1) = l * u (n + 1) - μ * ((n + 1 : ℝ) + 1) * u (n + 2) := by
    simp only [current, Nat.cast_add, Nat.cast_one]
  push_cast at ha hb
  linear_combination μ * (n + 1 : ℝ) * ha - t * current_step h n - θ * hb - ψ * (n + 1 : ℝ) * hc

private theorem signed_current_nonneg (h : Stationary l t ψ θ μ p u b) (e : ℝ)
    (he : 0 ≤ e * (l - t)) (k : ℕ) : 0 ≤ e * current l μ u k := by
  let J := fun n => e * current l μ u n
  change 0 ≤ J k
  by_contra! hk
  have hz : Tendsto J atTop (𝓝 0) := by
    simpa [J] using ((sum_current h).summable.mul_left e).tendsto_atTop_zero
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hz).1 _ hk)
  let S := Finset.range (max K k + 1)
  have hks : k ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  obtain ⟨m, _, hmin⟩ := Finset.exists_max_image S (fun n => -J n) ⟨k, hks⟩
  have hmk : J m ≤ J k := neg_le_neg_iff.mp (hmin k hks)
  have hglobal (q : ℕ) : J m ≤ J q := by
    by_cases hq : q ∈ S
    · exact neg_le_neg_iff.mp (hmin q hq)
    · have hq' : ¬ q < max K k + 1 := fun hq' => hq (Finset.mem_range.2 hq')
      exact hmk.trans (hK q (by omega)).le
  have hneg := hmk.trans_lt hk
  cases m with
  | zero => simp [J, current_zero h] at hneg
  | succ n =>
    obtain ⟨_, ht, hψ, hθ, hm⟩ := h.rates
    have hrec : μ * (n + 1 : ℝ) * (J (n + 2) - J (n + 1)) =
        (θ + ψ * (n + 1 : ℝ)) * J (n + 1) + t * (J (n + 1) - J n) -
          ψ * (n + 1 : ℝ) * (e * (l - t)) * u (n + 1) := by
      dsimp only [J]
      linear_combination e * current_rec h n
    have h1 := mul_nonneg (show 0 ≤ μ * (n + 1 : ℝ) by positivity)
      (sub_nonneg.mpr (hglobal (n + 2)))
    have h2 := mul_neg_of_pos_of_neg (show 0 < θ + ψ * (n + 1 : ℝ) by positivity) hneg
    have h3 := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (hglobal n))
    have h4 := mul_nonneg (mul_nonneg (show 0 ≤ ψ * (n + 1 : ℝ) by positivity) he)
      (h.nonneg (n + 1)).1
    linarith only [h1, h2, h3, h4, hrec]

private theorem signed_current_sum (h : Stationary l t ψ θ μ p u b) (e : ℝ)
    (he : 0 ≤ e * (l - t)) :
    0 ≤ e * (l * p - μ * ∑' n : ℕ, (n : ℝ) * u n) ∧
      e * (l * p - μ * ∑' n : ℕ, (n : ℝ) * u n) ≤ e * (l - t) * p := by
  let J := fun n => e * current l μ u n
  let d := e * (l - t)
  let F := fun n : ℕ => μ * J (n + 1) - t / (n + 1 : ℝ) * J n
  have hJ := signed_current_nonneg h e he
  have hs : HasSum J _ := (sum_current h).mul_left e
  have hz : J 0 = 0 := by simp [J, current_zero h]
  obtain ⟨_, ht, hψ, hθ, hm⟩ := h.rates
  refine ⟨hs.tsum_eq ▸ tsum_nonneg hJ, ?_⟩
  have step (n : ℕ) : ψ * J (n + 1) ≤ ψ * d * u (n + 1) + F (n + 1) - F n := by
    have hk : 0 < (n + 1 : ℝ) := by positivity
    have hd : t / ((n + 1 : ℝ) + 1) ≤ t / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_left ht hk (by linarith)
    have eqn : ψ * J (n + 1) + θ / (n + 1 : ℝ) * J (n + 1) + t / (n + 1 : ℝ) * J (n + 1) =
        ψ * d * u (n + 1) + μ * (J (n + 2) - J (n + 1)) + t / (n + 1 : ℝ) * J n := by
      dsimp only [J, d]
      field_simp [hk.ne']
      linear_combination -e * current_rec h n
    dsimp only [F]
    push_cast
    linarith only [eqn, mul_nonneg (div_nonneg hθ.le hk.le) (hJ (n + 1)),
      mul_le_mul_of_nonneg_right hd (hJ (n + 1))]
  have hpartial (m : ℕ) : ψ * (∑ n ∈ Finset.range m, J (n + 1)) ≤
      ψ * d * (∑ n ∈ Finset.range m, u (n + 1)) + F m - F 0 := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Finset.sum_range_succ]; linarith only [ih, step m]
  have endBound (m : ℕ) : F m - F 0 ≤ μ * J (m + 1) := by
    dsimp only [F]
    rw [hz, mul_zero, sub_zero]
    linarith only [mul_nonneg (div_nonneg ht (by positivity : (0 : ℝ) ≤ m + 1)) (hJ m),
      mul_nonneg hm.le (hJ 1)]
  have hu := (hasSum_nat_add_iff' (f := u) 1).2 h.mass.1
  simp only [Finset.range_one, Finset.sum_singleton] at hu
  have hlim := (shifted hs hz).summable.tendsto_atTop_zero.const_mul μ
  have hineq := le_of_tendsto_of_tendsto'
    ((shifted hs hz).tendsto_sum_nat.const_mul ψ)
    ((hu.tendsto_sum_nat.const_mul (ψ * d)).add hlim)
    (fun m => (hpartial m).trans (by linarith only [endBound m]))
  simp only [mul_zero, add_zero] at hineq
  have hup : ψ * d * (p - u 0) ≤ ψ * (d * p) := by
    nlinarith only [mul_nonneg (mul_nonneg hψ.le he) (h.nonneg 0).1,
      show d = e * (l - t) from rfl]
  exact (le_of_mul_le_mul_left (hineq.trans hup) hψ)

/-- Under the normalized stationary master equations with `l, ψ, θ, μ > 0` and `t ≥ 0`,
  the unbound promoter probability `p` lies between `μθ/(μθ + max(l,t)ψ)` and
  `μθ/(μθ + min(l,t)ψ)`. The bound includes zero production in the bound state.

Sources: Martin Jansen, arXiv:1403.3265v1, Corollary 2.3, equation (2.17);
proof by summing signed stationary currents derived here. -/
theorem occupancy_bounds (h : Stationary l t ψ θ μ p u b) :
    μ * θ / (μ * θ + max l t * ψ) ≤ p ∧ p ≤ μ * θ / (μ * θ + min l t * ψ) := by
  obtain ⟨hl, ht, hψ, hθ, hm⟩ := h.rates
  have hi : 0 < μ * θ + max l t * ψ :=
    add_pos_of_pos_of_nonneg (mul_pos hm hθ) (mul_nonneg (le_max_of_le_right ht) hψ.le)
  have lo : 0 < μ * θ + min l t * ψ :=
    add_pos_of_pos_of_nonneg (mul_pos hm hθ) (mul_nonneg (le_min hl.le ht) hψ.le)
  rw [div_le_iff₀ hi, le_div_iff₀ lo]
  let x := ∑' n : ℕ, (n : ℝ) * u n
  have hflux : θ * (1 - p) = ψ * x := switching_balance h
  have hmean : min l t * p ≤ μ * x ∧ μ * x ≤ max l t * p := by
    rcases le_total l t with hlt | htl
    · rw [min_eq_left hlt, max_eq_right hlt]
      have ⟨h1, h2⟩ := signed_current_sum h (-1) (by linarith)
      change 0 ≤ -1 * (l * p - μ * x) at h1
      change -1 * (l * p - μ * x) ≤ -1 * (l - t) * p at h2
      constructor <;> linarith only [h1, h2]
    · rw [min_eq_right htl, max_eq_left htl]
      have ⟨h1, h2⟩ := signed_current_sum h 1 (by linarith)
      change 0 ≤ 1 * (l * p - μ * x) at h1
      change 1 * (l * p - μ * x) ≤ 1 * (l - t) * p at h2
      constructor <;> linarith only [h1, h2]
  constructor <;> nlinarith only [congrArg (μ * ·) hflux,
    mul_le_mul_of_nonneg_right hmean.1 hψ.le, mul_le_mul_of_nonneg_right hmean.2 hψ.le]

/-- In a normalized stationary law with equal positive production rates `l` and positive
binding, release and decay rates `ψ, θ, μ`, the unbound probability is `μθ/(μθ+lψ)`.
Conditionally on either promoter state the **free** count has Poisson law of mean `l/μ`:
its mass at `n` is `u n / p` when unbound and `b (n+1) / (1-p)` when bound.

Sources: Martin Jansen, arXiv:1403.3265v1, Corollary 2.3, (2.16), and §4.5, (4.1). -/
theorem equal_production_law (h : Stationary l l ψ θ μ p u b) :
    let r : NNReal := ⟨l / μ, div_nonneg h.rates.1.le h.rates.2.2.2.2.le⟩
    p = μ * θ / (μ * θ + l * ψ) ∧ ∀ n : ℕ,
      u n / p = (ProbabilityTheory.poissonMeasure r).real {n} ∧
      b (n + 1) / (1 - p) = (ProbabilityTheory.poissonMeasure r).real {n} := by
  intro r
  obtain ⟨hl, _, hψ, hθ, hm⟩ := h.rates
  obtain ⟨ha, hb⟩ := occupancy_bounds h
  simp only [min_self, max_self] at ha hb
  have hp := le_antisymm hb ha
  have hp0 : 0 < p := hp ▸ div_pos (mul_pos hm hθ) (by positivity)
  have hpb : 0 < 1 - p := sub_pos.mpr (hp ▸ (div_lt_one (by positivity)).2 (by nlinarith))
  have zeroJ (n : ℕ) : current l μ u n = 0 := by
    have h1 := signed_current_nonneg h 1 (by simp) n
    have h2 := signed_current_nonneg h (-1) (by simp) n
    linarith
  have hu (n : ℕ) : (n + 1 : ℝ) * u (n + 1) = (r : ℝ) * u n := by
    change _ = l / μ * u n
    rw [div_mul_eq_mul_div, eq_div_iff hm.ne']
    have hx := zeroJ n
    unfold current at hx
    linarith only [hx]
  have hbound (n : ℕ) : (n + 1 : ℝ) * b (n + 2) = (r : ℝ) * b (n + 1) := by
    change _ = l / μ * b (n + 1)
    rw [div_mul_eq_mul_div, eq_div_iff hm.ne']
    have hx := current_bound h (n + 1)
    rw [zeroJ] at hx
    push_cast at hx
    linarith only [hx]
  refine ⟨hp, fun n => ⟨(div_eq_iff hp0.ne').2 ?_, (div_eq_iff hpb.ne').2 ?_⟩⟩
  · simpa only [mul_comm p] using
      (ProbabilityTheory.eq_mul_poissonMeasure_real_singleton_iff r h.mass.1).2 hu n
  · simpa only [mul_comm (1 - p)] using
      (ProbabilityTheory.eq_mul_poissonMeasure_real_singleton_iff r
        (shifted h.mass.2 h.bound_zero)).2 hbound n

/-- At five unit rates there is a normalized stationary law with unbound probability `1/2`
for which the conditional mass of **total** count zero given a bound promoter is zero,
whereas the Poisson(1) mass at zero is `exp(-1)`, strictly positive. Thus the total bound-row
count does not have that Poisson law, even in this equal-production case.

Sources: derived here from Martin Jansen, arXiv:1403.3265v1, §2.1 (state space and (2.1))
and §4.5 (equal-rate stationary law). -/
theorem unit_rate_bound_total_counterexample :
    ∃ u b : ℕ → ℝ, Stationary 1 1 1 1 1 (1 / 2) u b ∧
      b 0 / (1 - 1 / 2) = 0 ∧ (ProbabilityTheory.poissonMeasure 1).real {(0 : ℕ)} = Real.exp (-1) ∧
      b 0 / (1 - 1 / 2) ≠ Real.exp (-1) := by
  let q := fun n : ℕ => (ProbabilityTheory.poissonMeasure 1).real {n}
  let u := fun n : ℕ => (1 / 2 : ℝ) * q n
  let b : ℕ → ℝ := fun n => Nat.casesOn n 0 u
  have hs : HasSum u (1 / 2) := by
    simpa only [u, q, ProbabilityTheory.poissonMeasure_real_singleton, mul_one] using
      (ProbabilityTheory.hasSum_one_poissonMeasure 1).mul_left (1 / 2 : ℝ)
  have hu (n : ℕ) : (n + 1 : ℝ) * u (n + 1) = u n := by
    simpa only [NNReal.coe_one, one_mul] using
      (ProbabilityTheory.eq_mul_poissonMeasure_real_singleton_iff 1 hs).1 (fun _ => rfl) n
  have hb (n : ℕ) : (n : ℝ) * u n = b n := by
    cases n with
    | zero => simp [b]
    | succ n => simpa only [Nat.cast_succ] using hu n
  have hu0 (n : ℕ) : 0 ≤ u n := by
    exact mul_nonneg (by norm_num) (measureReal_nonneg)
  refine ⟨u, b, ⟨by norm_num, fun n => ⟨hu0 n, ?_⟩, ⟨hs, ?_⟩, rfl, ?_, ?_, ?_⟩, ?_⟩
  · cases n with
    | zero => exact le_rfl
    | succ n => exact hu0 n
  · apply (hasSum_nat_add_iff' (f := b) 1).1
    convert hs using 1
    norm_num [b]
  · simpa using (hu 0).symm
  · intro n
    change (1 + (1 + 1) * (n + 1 : ℝ)) * u (n + 1) =
      1 * u n + 1 * (n + 2 : ℝ) * u (n + 2) + 1 * u n
    have hnext := hu (n + 1)
    push_cast at hnext
    linarith only [hu n, hnext]
  · intro n
    change (1 + 1 + 1 * (n : ℝ)) * u n =
      1 * b n + 1 * (n + 1 : ℝ) * u (n + 1) + 1 * (n + 1 : ℝ) * u (n + 1)
    linarith only [hu n, hb n]
  · simp [b, ProbabilityTheory.poissonMeasure_real_singleton, (Real.exp_pos (-1)).ne]

local notation "raw[" w "," k "]" => (∑' n : ℕ, (n : ℝ) ^ k * (w : ℕ → ℝ) n)
local notation "corr[" w "," c "," s "," k "]" =>
  (∑ j ∈ Finset.range s, (Nat.choose s (j + 1) : ℝ) * (c : ℝ) ^ (j + 1) *
    raw[w, (s - (j + 1) + k : ℕ)])

private lemma expand_moment {w : ℕ → ℝ} (hw : ∀ i : ℕ, Summable (fun n : ℕ => (n : ℝ) ^ i * w n))
    (c : ℝ) (s k : ℕ) : HasSum (fun n : ℕ => ((n : ℝ) + c) ^ s * (n : ℝ) ^ k * w n)
      (raw[w, s + k] + corr[w, c, s, k]) := by
  have hx := ProbabilityTheory.hasSum_shifted_discrete_moment w (fun i => raw[w, i]) c s k
    (fun i _ => (hw (i + k)).hasSum)
  rw [Finset.sum_range_succ'] at hx
  simpa only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    add_comm (∑ _ ∈ _, _) _] using hx

/-- For a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, put
`Uᵢ = E[Nⁱ 1_U]`, `Bᵢ = E[Nⁱ 1_B]`, `Tᵢ = E[Nⁱ]`, including the zeroth moments.
For `W = U, B, T` write `C(W,c,s,k) = ∑_{j=1}^s choose(s,j) c^j W_{s-j+k}`.
For every natural `s` the recursions are `ψ U_{s+1} = θ B_s + μ C(U,-1,s,1) + l C(U,1,s,0)`
and `μ T_{s+1} = l U_s + (μ+t) B_s - μ C(T,-1,s,1) + μ C(B,-1,s,0)`.
Each row moment series converges; no moment-finiteness assumption is required.

Sources: Martin Jansen, arXiv:1403.3265v1, Theorem 2, (2.13)–(2.14). -/
theorem moment_recursions (h : Stationary l t ψ θ μ p u b) (s : ℕ) :
    let w := fun n => u n + b n
    (Summable (fun n : ℕ => (n : ℝ) ^ s * u n) ∧ Summable (fun n : ℕ => (n : ℝ) ^ s * b n)) ∧
    ψ * raw[u, s + 1] = θ * raw[b, s] + μ * corr[u, -1, s, 1] + l * corr[u, 1, s, 0] ∧
    μ * raw[w, s + 1] = l * raw[u, s] + (μ + t) * raw[b, s] - μ * corr[w, -1, s, 1] +
      μ * corr[b, -1, s, 0] := by
  intro w
  have hu := fun k => (moments_summable h k).1
  have hb := fun k => (moments_summable h k).2
  have hprev := shifted (expand_moment hu (-1) s 1) (by simp)
  have hnext := shifted (hu (s + 1)).hasSum (by simp)
  have jraw : HasSum (fun n : ℕ => (n : ℝ) ^ s * current l μ u n)
      (l * raw[u, s] - μ * (raw[u, s + 1] + corr[u, -1, s, 1])) := by
    apply (((hu s).hasSum.mul_left l).sub (hprev.mul_left μ)).congr_fun
    intro n
    simp only [current, Nat.cast_add, Nat.cast_one, pow_one, add_neg_cancel_right]
    ring
  have jnext : HasSum (fun n : ℕ => (n + 1 : ℝ) ^ s * current l μ u n)
      (l * (raw[u, s] + corr[u, 1, s, 0]) - μ * raw[u, s + 1]) := by
    apply (((expand_moment hu 1 s 0).mul_left l).sub (hnext.mul_left μ)).congr_fun
    intro n
    simp only [current, Nat.cast_add, Nat.cast_one, pow_zero, mul_one, pow_succ]
    ring
  refine ⟨moments_summable h s, ?_, ?_⟩
  · have hj := (shifted jraw (by simp [current_zero h])).sub jnext
    have hsw := shifted (((hb s).hasSum.mul_left θ).sub ((hu (s + 1)).hasSum.mul_left ψ))
      (by simp [h.bound_zero])
    have heq := hsw.unique (hj.congr_fun fun n => by
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      linear_combination -((n : ℝ) + 1) ^ s * current_step h n)
    linarith only [heq]
  · have hd := shifted ((expand_moment (row_summable h) (-1) s 1).sub
      (expand_moment hb (-1) s 0)) (by simp [h.bound_zero])
    have hprod := ((hu s).hasSum.mul_left l).add ((hb s).hasSum.mul_left t)
    have heq := hprod.unique ((hd.mul_left μ).congr_fun fun n => by
      simp only [Nat.cast_add, Nat.cast_one, pow_zero, pow_one, mul_one, add_neg_cancel_right]
      linear_combination -(n : ℝ) ^ s * level_balance h n)
    dsimp only [w]
    simp only [Nat.add_zero] at heq ⊢
    linear_combination -heq

/-- Fix the five real rates and a natural order `s`. There are four coefficients, independent
of the stationary law and its unbound probability `p`, expressing `E[N^s 1_U]` and `E[N^s]`
as affine functions of `p` in every normalized stationary law (`l, ψ, θ, μ > 0`, `t ≥ 0`).
At order zero the two functions are `p` and `1`, respectively. The coefficients are obtained
by iterating the two moment recursions, without using uniqueness of the stationary law.

Sources: Martin Jansen, arXiv:1403.3265v1, Theorem 2 and the paragraph following (2.17). -/
theorem moments_affine (l t ψ θ μ : ℝ) (s : ℕ) :
    ∃ a c d e : ℝ, ∀ (p : ℝ) (u b : ℕ → ℝ), Stationary l t ψ θ μ p u b →
      raw[u, s] = a * p + c ∧ raw[(fun n => u n + b n), s] = d * p + e := by
  let X := {z : ℝ × (ℕ → ℝ) × (ℕ → ℝ) // Stationary l t ψ θ μ z.1 z.2.1 z.2.2}
  let P : X → ℝ := fun x => x.val.1
  let U (i : ℕ) : X → ℝ := fun x => raw[x.val.2.1, i]
  let B (i : ℕ) : X → ℝ := fun x => raw[x.val.2.2, i]
  let T (i : ℕ) : X → ℝ := fun x => raw[(fun n => x.val.2.1 n + x.val.2.2 n), i]
  let L := Submodule.span ℝ ({P, 1} : Set (X → ℝ))
  let C (V : ℕ → X → ℝ) (z : ℝ) (i k : ℕ) : X → ℝ :=
    ∑ j ∈ Finset.range i, ((i.choose (j + 1) : ℝ) * z ^ (j + 1)) • V (i - (j + 1) + k)
  have hC (V : ℕ → X → ℝ) (z : ℝ) (i k : ℕ) (hk : k ≤ 1) (hV : ∀ j ≤ i, V j ∈ L) :
      C V z i k ∈ L := by
    apply L.sum_mem
    intro j hj
    have hj' := Finset.mem_range.1 hj
    exact L.smul_mem _ (hV _ (by omega))
  have hB (i : ℕ) : B i = T i - U i := by
    funext x
    dsimp only [B, T, U, Pi.sub_apply]
    simp_rw [mul_add]
    obtain ⟨hu, hb⟩ := moments_summable x.property i
    rw [hu.tsum_add hb]
    ring
  have main (m : ℕ) : U m ∈ L ∧ T m ∈ L := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        have hu : U 0 = P := by
          funext x
          simpa [U, P] using x.property.mass.1.tsum_eq
        have ht : T 0 = 1 := by
          funext x
          simpa [T] using (x.property.mass.1.add x.property.mass.2).tsum_eq
        rw [hu, ht]
        exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
      | succ m =>
        have hu (j : ℕ) (hj : j ≤ m) := (ih j (by omega)).1
        have ht (j : ℕ) (hj : j ≤ m) := (ih j (by omega)).2
        have hb (j : ℕ) (hj : j ≤ m) : B j ∈ L := hB j ▸ L.sub_mem (ht j hj) (hu j hj)
        have hrU : U (m + 1) = ψ⁻¹ • (θ • B m + μ • C U (-1) m 1 + l • C U 1 m 0) := by
          funext x
          simp only [U, B, C, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
          rw [← div_eq_inv_mul, eq_div_iff x.property.rates.2.2.1.ne', mul_comm]
          exact (moment_recursions x.property m).2.1
        have hrT : T (m + 1) = μ⁻¹ • (l • U m + (μ + t) • B m - μ • C T (-1) m 1 +
            μ • C B (-1) m 0) := by
          funext x
          simp only [T, U, B, C, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
            Finset.sum_apply]
          rw [← div_eq_inv_mul, eq_div_iff x.property.rates.2.2.2.2.ne', mul_comm]
          exact (moment_recursions x.property m).2.2
        rw [hrU, hrT]
        constructor
        · exact L.smul_mem _ (L.add_mem (L.add_mem (L.smul_mem _ (hb m le_rfl))
            (L.smul_mem _ (hC U (-1) m 1 le_rfl hu))) (L.smul_mem _ (hC U 1 m 0 (by decide) hu)))
        · exact L.smul_mem _ (L.add_mem (L.sub_mem (L.add_mem (L.smul_mem _ (hu m le_rfl))
            (L.smul_mem _ (hb m le_rfl))) (L.smul_mem _ (hC T (-1) m 1 le_rfl ht)))
            (L.smul_mem _ (hC B (-1) m 0 (by decide) hb)))
  obtain ⟨a, c, hac⟩ := Submodule.mem_span_pair.mp (main s).1
  obtain ⟨d, e, hde⟩ := Submodule.mem_span_pair.mp (main s).2
  refine ⟨a, c, d, e, fun p u b h => ?_⟩
  let x : X := ⟨(p, u, b), h⟩
  exact ⟨by simpa [U, P, x] using (congrFun hac x).symm,
    by simpa [T, P, x] using (congrFun hde x).symm⟩

end SelfRegulatingGene
