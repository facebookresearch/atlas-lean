/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AIMD convergence to fairness (Chiu--Jain)
-/
module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# Chiu--Jain AIMD convergence (pinned statements)

Source: D.-M. Chiu and R. Jain, "Analysis of the Increase and Decrease
Algorithms for Congestion Avoidance in Computer Networks", Computer
Networks and ISDN Systems 17 (1989) 1--14.

Model (Section 1.3): `n` users with real loads `x i`, synchronous binary
feedback. The system is overloaded exactly when the total load exceeds a
fixed positive goal. Linear controls update each load by
`x i := a_I + b_I * x i` on increase and `x i := a_D + b_D * x i` on
decrease. AIMD is the instance `b_I = 1`, `a_I > 0`, `a_D = 0`,
`0 < b_D < 1` (paper example (3)). AIAD is the instance `b_I = b_D = 1`,
`a_I > 0`, `a_D < 0` (paper example (2)), with negative results truncated
at zero (page 4, footnote 1). Jain's fairness index (Section 1.4) is
`F(x) = (∑ i, x i)^2 / (n * ∑ i, (x i)^2)`.

Main claims (abstract; Section 2.3): under AIMD from nonnegative loads
with positive total, the fairness index never decreases, tends to `1`,
and the total load is eventually confined to `[b * goal, goal + n * a]`
(it keeps oscillating; the load vector itself need not converge).
Boundary: an explicit AIAD two-cycle whose fairness alternates between
`9/10` and `25/26`, so AIAD fairness does not tend to `1` there.
-/

@[expose] public section
namespace Cslib.Algorithms.Networking.Aimd

open Finset Filter Topology

/-- Total load `X(t) = ∑ i, x i` (Chiu--Jain Section 1.4). -/
noncomputable def total {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i

/-- Jain's fairness index `F(x) = (∑ i, x i)^2 / (n * ∑ i, (x i)^2)`, with `x / 0 = 0`
(Chiu--Jain Section 1.4, fairness display). -/
noncomputable def fairness {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) ^ 2 / ((n : ℝ) * ∑ i, (x i) ^ 2)

/-- The raw synchronous linear control of Chiu--Jain Section 1.3:
`x i := aI + bI * x i` on increase and `x i := aD + bD * x i` on decrease,
with overload exactly when the total exceeds `goal`. There is no clipping
in the raw law. Increasing at equality (`total x = goal` takes the
increase branch) is a declared convention: the paper distinguishes strict
overload and strict underload without assigning equality. -/
noncomputable def linearStep {n : ℕ} (aI bI aD bD goal : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  if goal < total x then fun i => aD + bD * x i else fun i => aI + bI * x i

/-- One synchronous AIMD step: if the total exceeds `goal`, every load is
multiplied by `b`; otherwise every load increases by `a`. This is the
linear control of Chiu--Jain Section 1.3 with `a_I = a`, `b_I = 1`,
`a_D = 0`, `b_D = b` (paper example (3)). -/
noncomputable def aimdStep {n : ℕ} (a b goal : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  if goal < total x then fun i => b * x i else fun i => x i + a

/-- One synchronous AIAD step: if the total exceeds `goal`, every load
changes by the (negative) constant `aD`, truncated at zero; otherwise
every load increases by `aI`. This is Chiu--Jain example (2) with the
truncation convention of page 4, footnote 1. -/
noncomputable def aiadStep {n : ℕ} (aI aD goal : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  if goal < total x then fun i => max (x i + aD) 0 else fun i => x i + aI

/-- AIMD is the raw linear control with parameters `a_I = a`, `b_I = 1`,
`a_D = 0`, `b_D = b` (Chiu--Jain example (3)). -/
theorem aimdStep_eq_linearStep {n : ℕ} (a b goal : ℝ) (x : Fin n → ℝ) :
    aimdStep a b goal x = linearStep a 1 0 b goal x := by
  unfold aimdStep linearStep
  split_ifs with h <;> funext i <;> ring

/-- On states where the additive decrease would not clip, AIAD agrees
with the raw linear control with parameters `b_I = b_D = 1`. Without
such a hypothesis the two differ exactly by the page-4 footnote-1
truncation, so no unconditional equality is claimed. -/
theorem aiadStep_eq_linearStep_of_nonneg {n : ℕ} (aI aD goal : ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i + aD) :
    aiadStep aI aD goal x = linearStep aI 1 aD 1 goal x := by
  unfold aiadStep linearStep
  split_ifs with h
  · funext i
    rw [max_eq_left (hx i)]
    ring
  · funext i
    ring

/-- Pure positive multiplicative scaling preserves the fairness index on
the nonzero domain (sufficient condition of Chiu--Jain equation (7) with
`c = 0`; scale independence, Section 1.4 property (b)). -/
theorem fairness_scale {n : ℕ} (x : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (hx : (∑ i, (x i) ^ 2) ≠ 0) :
    fairness (fun i => c * x i) = fairness x := by
  have h1 : (∑ i, c * x i) = c * ∑ i, x i := (Finset.mul_sum ..).symm
  have h2 : (∑ i, (c * x i) ^ 2) = c ^ 2 * ∑ i, (x i) ^ 2 := by simp [mul_pow, Finset.mul_sum]
  rw [fairness, fairness, h1, h2]
  field_simp

private theorem sq_sum_pos {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hxt : 0 < total x) : 0 < ∑ i, (x i) ^ 2 := by
  obtain ⟨j, hj, hj0⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ => hx i).mp hxt
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, hj, by positivity⟩

/-- Cauchy--Schwarz for `n` real loads: `(∑ i, x i)^2 ≤ n * ∑ i, (x i)^2`. -/
private theorem sq_sum_le_mul_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i) ^ 2 ≤ (n : ℝ) * ∑ i, (x i) ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)

/-- The fairness index of nonnegative loads with positive total lies in
`[0, 1]` (Chiu--Jain Section 1.4, property (a)). -/
theorem fairness_mem_Icc {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxt : 0 < total x) :
    fairness x ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < (n : ℝ) * ∑ i, (x i) ^ 2 := mul_pos (mod_cast hn) (sq_sum_pos x hx hxt)
  exact ⟨div_nonneg (sq_nonneg _) hden.le, (div_le_one hden).mpr (sq_sum_le_mul_sum_sq x)⟩

private theorem total_shift {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    total (fun i => x i + a) = total x + (n : ℝ) * a := by
  simp [total, Finset.sum_add_distrib]

private theorem total_aimdStep {n : ℕ} (a b goal : ℝ) (x : Fin n → ℝ) :
    total (aimdStep a b goal x)
      = if goal < total x then b * total x else total x + (n : ℝ) * a := by
  unfold aimdStep
  split_ifs
  · exact (Finset.mul_sum ..).symm
  · exact total_shift a x

private theorem sum_sq_shift {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, (x i + a) ^ 2)
      = (∑ i, (x i) ^ 2) + 2 * a * (∑ i, x i) + (n : ℝ) * a ^ 2 := by
  simp only [add_sq, Finset.sum_add_distrib, mul_right_comm _ _ a, Finset.mul_sum]
  simp

/-- For `n > 0` users, decrease factor `0 < b`, and a nonnegative load vector `x` with
positive total, one AIMD step never decreases the fairness index
(Chiu--Jain Section 2.3 assume `0 < b < 1`; the single-step result for all `0 < b` is derived
here: the increase has `c = a > 0` and the decrease is a pure scaling). -/
theorem aimd_fairness_mono_step {n : ℕ} (hn : 0 < n) {a b goal : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hxt : 0 < total x) :
    fairness x ≤ fairness (aimdStep a b goal x) := by
  unfold aimdStep
  split_ifs with h
  · rw [fairness_scale x hb0 (sq_sum_pos x hx hxt).ne']
  · have hnR : (0 : ℝ) < n := mod_cast hn
    have hQ := sq_sum_pos x hx hxt
    have hS : 0 < ∑ i, x i := hxt
    have hD := sq_sum_le_mul_sum_sq x
    have hS' : (∑ i, (x i + a)) = (∑ i, x i) + n * a := total_shift a x
    rw [fairness, fairness, sum_sq_shift, hS', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hnR.le (sub_nonneg.mpr hD))
      (by positivity : 0 ≤ 2 * a * (∑ i, x i) + n * a ^ 2)]

/-- For `a > 0` and `b > 0`, nonnegativity is preserved along the AIMD orbit: from nonnegative
loads, every iterate is nonnegative. -/
theorem aimd_orbit_nonneg {n : ℕ} {a b goal : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (x0 : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x0 i) :
    ∀ (t : ℕ) (i : Fin n), 0 ≤ ((aimdStep a b goal)^[t] x0) i := by
  intro t
  induction t with
  | zero => simpa using hx0
  | succ t ih =>
    rw [Function.iterate_succ_apply', aimdStep]
    split_ifs
    · exact fun i => mul_nonneg hb0.le (ih i)
    · exact fun i => add_nonneg (ih i) ha.le

/-- For `a > 0` and `b > 0`, a positive total stays positive along the AIMD orbit. -/
theorem aimd_orbit_total_pos {n : ℕ} {a b goal : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (x0 : Fin n → ℝ) (hxt : 0 < total x0) :
    ∀ t : ℕ, 0 < total ((aimdStep a b goal)^[t] x0) := by
  intro t
  induction t with
  | zero => exact hxt
  | succ t ih =>
    rw [Function.iterate_succ_apply', total_aimdStep]
    split_ifs <;> positivity

/-- For `n > 0` users, additive increase `a > 0`, multiplicative factor `b > 0`, arbitrary real
goal `goal`, and a nonnegative initial load vector `x0` with positive total, fairness is
nondecreasing along the whole AIMD orbit. The source regime `0 < b < 1`, `goal > 0` is the
orbit-level form of Chiu--Jain Section 2.3; the extension to every `b > 0` and real `goal` is
derived here by iterating the single-step bound. -/
theorem aimd_fairness_mono_orbit {n : ℕ} (hn : 0 < n) {a b goal : ℝ}
    (ha : 0 < a) (hb0 : 0 < b)
    (x0 : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x0 i) (hxt : 0 < total x0) :
    Monotone (fun t : ℕ => fairness ((aimdStep a b goal)^[t] x0)) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [Function.iterate_succ_apply']
  exact aimd_fairness_mono_step hn ha hb0 _ (aimd_orbit_nonneg ha hb0 x0 hx0 t)
    (aimd_orbit_total_pos ha hb0 x0 hxt t)

private theorem total_increase_run {n : ℕ} {a b goal : ℝ} (x0 : Fin n → ℝ) (N k : ℕ)
    (h : ∀ j, j < k → total ((aimdStep a b goal)^[N + j] x0) ≤ goal) :
    total ((aimdStep a b goal)^[N + k] x0)
      = total ((aimdStep a b goal)^[N] x0) + (k : ℝ) * ((n : ℝ) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', total_aimdStep,
      ite_eq_right (h k k.lt_succ_self).not_gt, ih fun j hj => h j (by omega)]
    push_cast
    ring

private theorem total_decrease_run {n : ℕ} {a b goal : ℝ} (x0 : Fin n → ℝ) (N k : ℕ)
    (h : ∀ j, j < k → goal < total ((aimdStep a b goal)^[N + j] x0)) :
    total ((aimdStep a b goal)^[N + k] x0)
      = b ^ k * total ((aimdStep a b goal)^[N] x0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', total_aimdStep,
      ite_eq_left (h k k.lt_succ_self), ih fun j hj => h j (by omega)]
    ring

/-- For `n > 0` users, additive increase `a > 0`, and any real `b`, `goal` and initial loads
`x0`, the total load along the AIMD orbit exceeds `goal` at some time `t ≥ N`. -/
private theorem exists_goal_lt_total {n : ℕ} (hn : 0 < n) {a b goal : ℝ} (ha : 0 < a)
    (x0 : Fin n → ℝ) (N : ℕ) : ∃ t ≥ N, goal < total ((aimdStep a b goal)^[t] x0) := by
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt ((goal - total ((aimdStep a b goal)^[N] x0)) / ((n : ℝ) * a))
  rw [div_lt_iff₀ (mul_pos (mod_cast hn) ha)] at hk
  have hrun := total_increase_run x0 N k fun j _ => h _ (Nat.le_add_right N j)
  linarith [h (N + k) (Nat.le_add_right N k)]

/-- For `a > 0`, `0 < b < 1`, `goal > 0` and initial loads `x0` with positive total, the total
load along the AIMD orbit is at most `goal` at some time `t ≥ N`. -/
private theorem exists_total_le_goal {n : ℕ} {a b goal : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) (hg : 0 < goal) (x0 : Fin n → ℝ) (hxt : 0 < total x0) (N : ℕ) :
    ∃ t ≥ N, total ((aimdStep a b goal)^[t] x0) ≤ goal := by
  by_contra! h
  have hN := aimd_orbit_total_pos (goal := goal) ha hb0 x0 hxt N
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hg hN) hb1
  rw [lt_div_iff₀ hN] at hk
  have hrun := total_decrease_run x0 N k fun j _ => h _ (Nat.le_add_right N j)
  linarith [h (N + k) (Nat.le_add_right N k)]

/-- Eventual confinement of the AIMD total load: a derived precise form
of the oscillation-around-the-goal claim (Chiu--Jain abstract and
Section 2), not a verbatim theorem of the paper. For `n > 0` users,
additive increase `a > 0`, decrease factor `0 < b < 1`, goal `goal > 0`
and an arbitrary initial load vector `x0` with positive total (no coordinatewise nonnegativity
of `x0` is needed), the total eventually stays in `[b * goal, goal + n * a]`. -/
theorem aimd_eventual_confined {n : ℕ} (hn : 0 < n) {a b goal : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 0 < goal)
    (x0 : Fin n → ℝ) (hxt : 0 < total x0) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      b * goal ≤ total ((aimdStep a b goal)^[t] x0) ∧
      total ((aimdStep a b goal)^[t] x0) ≤ goal + (n : ℝ) * a := by
  have hc : (0 : ℝ) < n * a := mul_pos (mod_cast hn) ha
  obtain ⟨T1, -, hT1⟩ := exists_goal_lt_total (b := b) (goal := goal) hn ha x0 0
  obtain ⟨T2, -, hT2⟩ := exists_total_le_goal ha hb0 hb1 hg x0 hxt 0
  have hlow : ∀ t ≥ T1, b * goal ≤ total ((aimdStep a b goal)^[t] x0) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => nlinarith
    | succ t _ ih =>
      rw [Function.iterate_succ_apply', total_aimdStep]
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left h.le hb0.le
      · linarith
  have hup : ∀ t ≥ T2, total ((aimdStep a b goal)^[t] x0) ≤ goal + n * a := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => linarith
    | succ t _ ih =>
      have hpos := aimd_orbit_total_pos (goal := goal) ha hb0 x0 hxt t
      rw [Function.iterate_succ_apply', total_aimdStep]
      split_ifs with h
      · nlinarith
      · linarith
  exact ⟨max T1 T2, fun t ht => ⟨hlow t (le_of_max_le_left ht), hup t (le_of_max_le_right ht)⟩⟩

/-- For `n > 0` users, additive increase `a > 0`, and any real `b`, `goal`, and initial load
vector `x0`, overload steps recur infinitely often along the AIMD orbit (derived precise
oscillation claim; see `aimd_eventual_confined`). -/
theorem aimd_overload_frequently {n : ℕ} (hn : 0 < n) {a b goal : ℝ}
    (ha : 0 < a) (x0 : Fin n → ℝ) :
    ∃ᶠ t in atTop, goal < total ((aimdStep a b goal)^[t] x0) :=
  frequently_atTop.mpr fun N => exists_goal_lt_total hn ha x0 N

/-- Non-overload steps also recur infinitely often along the AIMD orbit,
so the system keeps crossing the goal in both directions and the load
vector need not converge to a fixed point. -/
theorem aimd_nonoverload_frequently {n : ℕ} (hn : 0 < n) {a b goal : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 0 < goal)
    (x0 : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x0 i) (hxt : 0 < total x0) :
    ∃ᶠ t in atTop, total ((aimdStep a b goal)^[t] x0) ≤ goal := by
  have _hx0 := hx0
  have _hn := hn
  exact frequently_atTop.mpr fun N => exists_total_le_goal ha hb0 hb1 hg x0 hxt N

private theorem diff_step {n : ℕ} (a b goal : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    (aimdStep a b goal x) i - (aimdStep a b goal x) j
      = if goal < total x then b * (x i - x j) else (x i - x j) := by
  unfold aimdStep
  split_ifs <;> ring

private theorem diff_tendsto {n : ℕ} {a b goal : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (x0 : Fin n → ℝ)
    (i j : Fin n) :
    Tendsto (fun t : ℕ => ((aimdStep a b goal)^[t] x0) i - ((aimdStep a b goal)^[t] x0) j)
      atTop (𝓝 0) := by
  obtain ⟨φ, hmono, hφ⟩ := extraction_of_frequently_atTop
    (aimd_overload_frequently hn (b := b) (goal := goal) ha x0)
  set d : ℕ → ℝ := fun t => |((aimdStep a b goal)^[t] x0) i - ((aimdStep a b goal)^[t] x0) j|
    with hd
  have hstep (t : ℕ) :
      d (t + 1) = if goal < total ((aimdStep a b goal)^[t] x0) then b * d t else d t := by
    simp only [hd, Function.iterate_succ_apply', diff_step]
    split_ifs <;> simp [abs_mul, abs_of_pos hb0]
  have hanti : Antitone d := antitone_nat_of_succ_le fun t => by
    rw [hstep]
    split_ifs
    · exact mul_le_of_le_one_left (abs_nonneg _) hb1.le
    · exact le_rfl
  have hsub (k : ℕ) : d (φ k) ≤ b ^ k * d 0 := by
    induction k with
    | zero => simpa using hanti (Nat.zero_le _)
    | succ k ih =>
      calc d (φ (k + 1)) ≤ d (φ k + 1) := hanti (hmono k.lt_succ_self)
        _ = b * d (φ k) := by rw [hstep, ite_eq_left (hφ k)]
        _ ≤ b * (b ^ k * d 0) := by gcongr
        _ = b ^ (k + 1) * d 0 := by ring
  have hd0 : 0 ≤ d 0 := abs_nonneg _
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < d 0 + 1)) hb1
  rw [lt_div_iff₀ (by positivity)] at hK
  refine ⟨φ K, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero]
  linarith [hanti ht, hsub K, pow_pos hb0 K]

private theorem double_sum_identity {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2)
      = 2 * ((n : ℝ) * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, ← Finset.sum_mul]
  simp [← Finset.mul_sum]
  ring

/-- AIMD convergence to fairness: the fairness index tends to `1` from
any nonnegative start with positive total (Chiu--Jain abstract:
"convergence to an efficient and fair state regardless of the starting
state", restricted here to the positive-total scope; Section 2.3 defines
convergence to fairness as `F(x(t)) → 1`). -/
theorem aimd_fairness_tendsto_one {n : ℕ} (hn : 0 < n) {a b goal : ℝ}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 0 < goal)
    (x0 : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x0 i) (hxt : 0 < total x0) :
    Tendsto (fun t : ℕ => fairness ((aimdStep a b goal)^[t] x0)) atTop (𝓝 1) := by
  set y : ℕ → Fin n → ℝ := fun t => (aimdStep a b goal)^[t] x0
  have hD : Tendsto (fun t => n * ∑ i, y t i ^ 2 - (∑ i, y t i) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      (diff_tendsto (goal := goal) hn ha hb0 hb1 x0 i j).pow 2
    simpa [double_sum_identity] using h.div_const 2
  have hbg : 0 < (b * goal) ^ 2 := by positivity
  obtain ⟨T, hT⟩ := aimd_eventual_confined hn ha hb0 hb1 hg x0 hxt
  have hcs (t : ℕ) := sq_sum_le_mul_sum_sq (y t)
  have hQ (t : ℕ) : 0 < n * ∑ i, y t i ^ 2 := mul_pos (mod_cast hn) <|
    sq_sum_pos _ (aimd_orbit_nonneg ha hb0 x0 hx0 t) (aimd_orbit_total_pos ha hb0 x0 hxt t)
  have hR : Tendsto (fun t => (n * ∑ i, y t i ^ 2 - (∑ i, y t i) ^ 2) / (n * ∑ i, y t i ^ 2))
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun t => div_nonneg (sub_nonneg.mpr (hcs t)) (hQ t).le) ?_
      (by simpa using hD.div_const ((b * goal) ^ 2))
    filter_upwards [eventually_ge_atTop T] with t ht
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hcs t)) hbg
      ((pow_le_pow_left₀ (by positivity) (hT t ht).1 2).trans (hcs t))
  have h1 := hR.const_sub 1
  rw [sub_zero] at h1
  refine h1.congr fun t => ?_
  rw [fairness, sub_div, div_self (hQ t).ne', sub_sub_cancel]

/-- AIAD boundary witness, first step: with two users, goal `4`,
additive increase `1` and additive decrease `-1`, the load vector
`(1, 2)` (total `3 ≤ 4`) increases to `(2, 3)`. -/
theorem aiad_cycle_step_one :
    aiadStep (1 : ℝ) (-1) 4 ![1, 2] = ![2, 3] := by
  funext i
  fin_cases i <;> norm_num [aiadStep, total, Fin.sum_univ_two]

/-- AIAD boundary witness, second step: the load vector `(2, 3)`
(total `5 > 4`) decreases back to `(1, 2)`. -/
theorem aiad_cycle_step_two :
    aiadStep (1 : ℝ) (-1) 4 ![2, 3] = ![1, 2] := by
  funext i
  fin_cases i <;> norm_num [aiadStep, total, Fin.sum_univ_two]

/-- Fairness values on the AIAD two-cycle: `F(1, 2) = 9/10` and
`F(2, 3) = 25/26`. In particular AIAD does not preserve the fairness
index in general (contrast Chiu--Jain Figure 6: AIAD converges to
efficiency but not to fairness). -/
theorem aiad_cycle_fairness :
    fairness ![1, 2] = 9 / 10 ∧ fairness ![2, 3] = 25 / 26 := by
  norm_num [fairness, Fin.sum_univ_two]

private theorem aiad_even (k : ℕ) :
    ((aiadStep (1 : ℝ) (-1) 4)^[2 * k] ![1, 2]) = ![1, 2] := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed (by simp [aiad_cycle_step_one, aiad_cycle_step_two]) k

/-- The AIAD two-cycle is an unfair non-convergent orbit: its fairness
does not tend to `1`. -/
theorem aiad_cycle_not_tendsto_one :
    ¬ Tendsto (fun t : ℕ => fairness ((aiadStep (1 : ℝ) (-1) 4)^[t] ![1, 2]))
      atTop (𝓝 1) := by
  intro h
  have hcomp := h.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k two_pos) tendsto_id)
  simp only [Function.comp_def, aiad_even, aiad_cycle_fairness.1] at hcomp
  exact absurd (tendsto_nhds_unique tendsto_const_nhds hcomp) (by norm_num)

/-- A linear congestion-control model for `n` users and a real goal load, specified using the
existing total load and update law:

* the overload bit `feedback x` is `1` exactly when `goal < total x` and `0` otherwise;
* each user's update `linearStep aI bI aD bD goal x i` is `aI + bI * x i` when the bit is `0`
  (increase) and `aD + bD * x i` when it is `1` (decrease);
* `isTrajectory aI bI aD bD x` holds exactly when every load `x t i` is nonnegative and
  `x (t + 1) = linearStep aI bI aD bD goal (x t)` at every slot `t`, with no clipping;
* `efficientWithin ε x` holds exactly when `0 < ε` and `|total x - goal| < ε`;
* `convergesToFairness x` holds exactly when Jain's index `fairness (x t)` tends to `1`. -/
structure LinearControlModel (n : ℕ) (goal : ℝ) where
  feedback : (Fin n → ℝ) → Fin 2
  feedback_eq : ∀ x, feedback x = if goal < total x then 1 else 0
  linearStep_eq : ∀ (aI bI aD bD : ℝ) (x : Fin n → ℝ) (i : Fin n),
    linearStep aI bI aD bD goal x i =
      if feedback x = 0 then aI + bI * x i else aD + bD * x i
  isTrajectory : ℝ → ℝ → ℝ → ℝ → (ℕ → Fin n → ℝ) → Prop
  isTrajectory_iff : ∀ (aI bI aD bD : ℝ) (x : ℕ → Fin n → ℝ),
    isTrajectory aI bI aD bD x ↔
      (∀ (t : ℕ) (i : Fin n), 0 ≤ x t i) ∧
        ∀ t : ℕ, x (t + 1) = linearStep aI bI aD bD goal (x t)
  efficientWithin : ℝ → (Fin n → ℝ) → Prop
  efficientWithin_iff : ∀ (ε : ℝ) (x : Fin n → ℝ),
    efficientWithin ε x ↔ 0 < ε ∧ |total x - goal| < ε
  convergesToFairness : (ℕ → Fin n → ℝ) → Prop
  convergesToFairness_iff : ∀ x : ℕ → Fin n → ℝ,
    convergesToFairness x ↔ Tendsto (fun t => fairness (x t)) atTop (𝓝 1)

/-- **Linear increase/decrease controls.** Assemble the discrete-time model for `n > 0`
users sharing one bottleneck with positive target load `goal`. Each state is a real load
vector, total load is `total`, and admissible trajectories have nonnegative loads in every
slot. Every user receives the same binary feedback: `0` requests increase and `1` decrease.
The update is `aI + bI * x i` on increase and `aD + bD * x i` on decrease, using only the
user's previous load and that feedback, as specified by the existing `linearStep`.

The four examples are AIMD (`aI > 0`, `bI = 1`, `aD = 0`, `0 < bD < 1`), multiplicative
increase/decrease (`aI = aD = 0`, `bI > 1`, `0 < bD < 1`), additive increase/decrease
(`bI = bD = 1`, `aI > 0`, `aD < 0`), and multiplicative increase/additive decrease
(`aI = 0`, `bI > 1`, `aD < 0`, `bD = 1`). These are instances of the raw linear law;
additive-decrease trajectories must remain nonnegative. The source's clipped additive
decrease is separately represented by `aiadStep`.

Efficiency means total load is close to the goal; `efficientWithin` makes this qualitative
criterion precise at any supplied positive tolerance, without choosing a fixed tolerance.
Fairness convergence means the existing Jain index `fairness` tends to `1`.

Source: D.-M. Chiu and R. Jain, "Analysis of the increase and decrease algorithms for
congestion avoidance in computer networks", Computer Networks and ISDN Systems 17(1)
(1989), 1–14, Sections 1.3–1.4. Nonemptiness and a positive goal are explicit model
conditions. Increasing at equality with the goal follows `linearStep`'s declared convention;
the source specifies strict underload and overload without assigning equality. -/
@[nolint unusedArguments]
noncomputable def linearControlModel (n : ℕ) (hn : 0 < n) (goal : ℝ) (hgoal : 0 < goal) :
    LinearControlModel n goal where
  feedback x := if goal < total x then 1 else 0
  feedback_eq _ := rfl
  linearStep_eq aI bI aD bD x i := by
    by_cases h : goal < total x <;> simp [linearStep, h]
  isTrajectory aI bI aD bD x :=
    (∀ (t : ℕ) (i : Fin n), 0 ≤ x t i) ∧
      ∀ t : ℕ, x (t + 1) = linearStep aI bI aD bD goal (x t)
  isTrajectory_iff _ _ _ _ _ := Iff.rfl
  efficientWithin ε x := 0 < ε ∧ |total x - goal| < ε
  efficientWithin_iff _ _ := Iff.rfl
  convergesToFairness x := Tendsto (fun t => fairness (x t)) atTop (𝓝 1)
  convergesToFairness_iff _ := Iff.rfl

end Cslib.Algorithms.Networking.Aimd
