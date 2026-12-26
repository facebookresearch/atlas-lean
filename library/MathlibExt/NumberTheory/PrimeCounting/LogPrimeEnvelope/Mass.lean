/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Data
public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Digits
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal sums and the range of the digits

Apply the same rounding estimates twice: at a large scale to certify reciprocal
sums, and at an arbitrary argument to bound the signed sum of floors.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

/-- Sum of reciprocals, including repeated entries. -/
@[expose] public noncomputable def weight (l : List ℕ) : ℝ :=
  (l.map fun d : ℕ => 1 / (d : ℝ)).sum

private theorem floors_bounds (l : List ℕ) (hl : ∀ d ∈ l, 0 < d) (u : ℕ) :
    (floors l u : ℝ) ≤ u * weight l ∧ (u : ℝ) * weight l ≤ floors l u + l.length := by
  induction l with
  | nil => simp [floors, weight]
  | cons d l ih =>
    obtain ⟨h₁, h₂⟩ := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    have hd := hl d List.mem_cons_self
    have h₃ : ((u / d : ℕ) : ℝ) ≤ (u : ℝ) / d := Nat.cast_div_le
    have h₄ : (u : ℝ) / d ≤ ((u / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity), add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := u) hd).le
    simp only [floors, weight, List.map_cons, List.sum_cons, List.length_cons, Int.cast_add,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one, mul_add, mul_one_div] at *
    constructor <;> linarith

set_option maxRecDepth 30000 in
private theorem mass_check :
    floors pos 100000000000000 + 1429 ≤ floors neg 100000000000000 ∧
    floors neg 100000000000000 + 1430 ≤ floors pos 100000000000000 + 1000000 := by
  decide +kernel

/-- The reciprocal sum over the positive divisors differs from that over
the negative divisors by a number between −10⁻⁸ and zero, inclusive. -/
public theorem mass_bounds :
    -0.00000001 ≤ weight pos - weight neg ∧ weight pos - weight neg ≤ 0 := by
  have hp := floors_bounds pos (fun d hd => (pos_bounds d hd).1) 100000000000000
  have hm := floors_bounds neg (fun d hd => (neg_bounds d hd).1) 100000000000000
  rw [lengths.1] at hp
  rw [lengths.2.1] at hm
  have h₁ := Int.cast_le (R := ℝ) |>.mpr mass_check.1
  have h₂ := Int.cast_le (R := ℝ) |>.mpr mass_check.2
  push_cast at hp hm h₁ h₂
  constructor <;> linarith

private theorem step_bounds (l : List ℕ) (u : ℕ) :
    0 ≤ countSteps l u ∧ countSteps l u ≤ l.length := by
  induction l with
  | nil => simp [countSteps]
  | cons d l ih =>
    simp only [countSteps, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

private theorem signed_bounds (u : ℕ) :
    -(0.00000001 : ℝ) * u - 1429 ≤ (floors pos u : ℝ) - floors neg u ∧
    floors pos u - floors neg u ≤ 1430 := by
  have hp := floors_bounds pos (fun d hd => (pos_bounds d hd).1) u
  have hm := floors_bounds neg (fun d hd => (neg_bounds d hd).1) u
  rw [lengths.1] at hp
  rw [lengths.2.1] at hm
  push_cast at hp hm
  have h₁ := mul_le_mul_of_nonneg_left mass_bounds.1 (Nat.cast_nonneg (α := ℝ) u)
  have h₂ := mul_le_mul_of_nonneg_left mass_bounds.2 (Nat.cast_nonneg (α := ℝ) u)
  constructor
  · linarith
  · have : (floors pos u : ℝ) - floors neg u ≤ 1430 := by linarith
    exact_mod_cast this

/-- Each successful nonempty block ending at or before 1310720 gives the
pointwise comparison with the threshold count at all integers in the block. -/
public theorem comparison {a n : ℕ} (hn : 0 < n) (ha : a + n ≤ 1310720)
    (ok : good a n pos neg steps = true) {u : ℕ} (hu : a ≤ u) (hu' : u < a + n) :
    floors pos u - floors neg u ≤ 1 + countSteps steps u := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hu
  refine block (fun d hd => (pos_bounds d hd).1) (fun d hd => (neg_bounds d hd).1)
    hn (by omega) ?_ ok i (by omega)
  intro j hj
  have hs := step_bounds steps (j + a)
  rw [lengths.2.2] at hs
  have hu₁ : ((j + a : ℕ) : ℝ) ≤ 1310720 := by exact_mod_cast (show j + a ≤ 1310720 by omega)
  obtain ⟨h₁, h₂⟩ := signed_bounds (j + a)
  have h₃ : (-1431 : ℝ) ≤ (floors pos (j + a) : ℝ) - floors neg (j + a) := by linarith
  have h₄ : -1431 ≤ floors pos (j + a) - floors neg (j + a) := by exact_mod_cast h₃
  omega

/-- From 1310720 onwards all 45 steps have occurred. The nonpositive
signed mass then gives a majorant with one additional jump of size 1384. -/
public theorem tail_comparison {u : ℕ} (hu : 1310720 ≤ u) :
    floors pos u - floors neg u ≤ 1 + countSteps steps u + 1384 := by
  have aux (l : List ℕ) (hl : ∀ t ∈ l, t ≤ u) : countSteps l u = l.length := by
    induction l with
    | nil => simp [countSteps]
    | cons t l ih =>
      specialize ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      simp only [countSteps, List.map_cons, List.sum_cons, ite_eq_left (hl t List.mem_cons_self),
        List.length_cons] at *
      omega
  rw [aux steps (fun t ht => (steps_bounds t ht).2.trans hu), lengths.2.2]
  have := (signed_bounds u).2
  omega

set_option maxRecDepth 30000 in
private theorem cost_check :
    floors steps 100000000000000 + 45 + 1384 * (100000000000000 / 1310720 + 1) ≤
      631000000000 := by
  decide +kernel

/-- The sum of the reciprocal step thresholds, including the final jump
of size 1384 at 1310720, is at most 0.00631. -/
public theorem step_cost : weight steps + 1384 / 1310720 ≤ 0.00631 := by
  have h := (floors_bounds steps (fun d hd => (steps_bounds d hd).1) 100000000000000).2
  rw [lengths.2.2] at h
  have hc := Int.cast_le (R := ℝ) |>.mpr cost_check
  norm_num at h hc
  linarith

end MetaMathlibExt.LogPrimeEnvelope
