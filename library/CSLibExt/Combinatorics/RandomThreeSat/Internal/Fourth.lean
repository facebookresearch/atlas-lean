/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Load
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform fourth moment of the workload increments
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy Filter

variable {n : ℕ} {x y : Census n} {p : Phase} {A D : ℝ}

-- Every fixed degree moment admits an upper bound in terms of the exponential moment.
theorem exp_dominates (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n (x : Census n),
    x.score (fun i j => ((i:ℝ)+j)^k) ≤ C * x.score (expWeight 2) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.mp ht).2 1 zero_lt_one)
  refine ⟨1 + (K:ℝ)^k,by positivity,?_⟩
  intro n x
  unfold score
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  let d := x.d v true + x.d v false
  have he : (x.d v true:ℝ) + x.d v false = d := (Nat.cast_add _ _).symm
  dsimp only
  rw [he]
  change (d:ℝ)^k ≤ (1+(K:ℝ)^k) * (2:ℝ)^d
  rcases le_total K d with h|h
  · exact (div_le_iff₀ (by positivity)).mp
      ((hK d h).le.trans (le_add_of_nonneg_right (by positivity)))
  · have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_le.mpr h) k
    exact (h₁.trans (le_add_of_nonneg_left zero_le_one)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

/-- Fourth moment bound for all three query types. -/
def fourth (A D : ℝ) := A^4 + (4*A)^4*D

private theorem abs_fourth (a : ℝ) : a^4 = |a|^4 := by
  rw [pow_abs,abs_of_nonneg (by positivity)]

private theorem force_fourth (y : Census n) (S : ℝ) (hA : 20 ≤ A) (i j : ℕ) (b : Bool)
    (hd : 1 ≤ i + j) :
    (1-A + (y.load S A).unit i j b)^4 ≤ (4*A)^4*((i:ℝ)+j)^4 := by
  have h₀ : (1:ℝ) ≤ (i:ℝ)+j := by exact_mod_cast hd
  have hi := Nat.cast_nonneg (α := ℝ) i
  have hj := Nat.cast_nonneg (α := ℝ) j
  have h₁ := mul_nonneg (show 0 ≤ A by linarith) hi
  have h₂ := mul_nonneg (show 0 ≤ A by linarith) hj
  have h₃ := mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr h₀)
  have h₄ := mul_nonneg (sub_nonneg.mpr hA) (add_nonneg hi hj)
  rw [← mul_pow,abs_fourth]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_le]
  have hi' : ((i-1:ℕ):ℝ) ≤ i := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hj' : ((j-1:ℕ):ℝ) ≤ j := Nat.cast_le.mpr (Nat.sub_le _ _)
  cases b <;> simp only [Toll.unit,Toll.erase,Toll.assign,load,↓reduceIte,Bool.false_eq_true,
    Nat.cast_zero] <;> split <;> constructor <;>
    linarith [Nat.cast_nonneg (α := ℝ) (i-1),Nat.cast_nonneg (α := ℝ) (j-1)]

private theorem fourth_sum (x y : Census n) (S : ℝ) (hA : 20 ≤ A) :
    x.markedSum (fun i j b => (1-A + (y.load S A).unit i j b)^4) ≤
      (4*A)^4 * x.score (fun i j => ((i:ℝ)+j)^5) := by
  rw [markedSum_eq,score,score,mul_sum]
  refine sum_le_sum fun v _ => ?_
  let i := x.d v true
  let j := x.d v false
  rcases Nat.eq_zero_or_pos (i+j) with hd|hd
  · have hi : x.d v true = 0 := by change i = 0; omega
    have hj : x.d v false = 0 := by change j = 0; omega
    simp [hi,hj]
  · apply le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (force_fourth y S hA i j true hd) (Nat.cast_nonneg i))
      (mul_le_mul_of_nonneg_left (force_fourth y S hA i j false hd) (Nat.cast_nonneg j)))
    dsimp only [i,j]; exact le_of_eq (by ring)

private theorem neg_fourth (y : Census n) (S : ℝ) (hA : 20 ≤ A) (hD : 0 ≤ D)
    (hr : x.Regular) (hp : x.Enabled .neg)
    (hm : x.score (fun i j => ((i : ℝ) + j) ^ 5) ≤ D * x.trigger.supply) :
    x.mean .neg (fun i => ((y.load S A).change x .neg i)^4) ≤ fourth A D := by
  have hpos := denom_pos hr hp
  have hs := (fourth_sum x y S hA).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have h₁ : (1-A)^4 ≤ A^4 := by
    rw [abs_fourth]; apply pow_le_pow_left₀ (abs_nonneg _); rw [abs_le]; constructor <;> linarith
  have h₂ : (3:ℝ)*x.b ≤ x.mass := by
    simp only [mass,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) x.a,Nat.cast_nonneg (α := ℝ) x.trash]
  have h₃ : (2:ℝ)*x.a ≤ x.mass := by
    simp only [mass,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) x.b,Nat.cast_nonneg (α := ℝ) x.trash]
  rw [mean,sum_neg,div_le_iff₀ hpos]
  simp only [Toll.change,Option.elim,show (y.load S A).two = -1 by rfl,
    show (y.load S A).three = -2 by rfl,show (y.load S A).bad = A by rfl,
    show (-1:ℝ) - (-2) = 1 by norm_num,neg_neg,denom,fourth]
  unfold markedSum at hs
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(x.a:ℝ) by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*(x.b:ℝ)*x.trigger.supply by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ A^4*(x.trigger.supply:ℝ) by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (4*A)^4*D*(x.trigger.supply:ℝ) by positivity)]

private theorem other_bound (y : Census n) (S : ℝ) (hA : 20 ≤ A) (hp : p ≠ .neg)
    (i : Cases n p) (hi : 0 < x.coeff p i) : ((y.load S A).change x p i)^4 ≤ A^4 := by
  rw [abs_fourth]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_le]
  cases p with
  | neg => contradiction
  | pos =>
    change Option Bool at i
    rcases i with _|(_|_) <;> norm_num [Toll.change,load] <;> constructor <;> linarith
  | dust =>
    change Fin n × Bool at i
    have he : 0 < x.d i.1 i.2 := Nat.cast_pos.mp hi
    rcases i with ⟨v,b⟩
    cases b <;> simp only at he <;> simp only [Toll.change,load,Toll.erase,
      Bool.false_eq_true,↓reduceIte,Nat.cast_sub he,Nat.cast_one] <;> constructor <;> linarith

-- For `A ≥ 20` and `D ≥ 0`, bound the fourth moment of ordinary jumps in an enabled regular
-- phase using the fifth-moment estimate in the negative case.
theorem load_fourth (y : Census n) (S : ℝ) (hA : 20 ≤ A) (hD : 0 ≤ D)
    (hr : x.Regular) (hp : x.Enabled p)
    (hm : p = .neg → x.score (fun i j => ((i : ℝ) + j) ^ 5) ≤ D * x.trigger.supply) :
    x.mean p (fun i => ((y.load S A).eval (x.successor p i) - (y.load S A).eval x)^4) ≤
      fourth A D := by
  refine le_trans (b := x.mean p (fun i => ((y.load S A).change x p i)^4)) (mean_le ?_) ?_
  · intro i hi; rw [Toll.eval_successor _ hp i hi]
  by_cases h : p = .neg
  · subst p; exact neg_fourth y S hA hD hr hp (hm rfl)
  · have hh : x.mean p (fun _ => A^4 * 1) ≤ A^4 := by
      rw [mean_mul x p (A^4) (fun _ => 1)]
      exact mul_le_of_le_one_right (by positivity) (mean_one_le hr hp)
    have hu := hh.trans (le_add_of_nonneg_right (show 0 ≤ (4*A)^4*D by positivity))
    exact (mean_le fun i hi => by rw [mul_one]; exact other_bound y S hA h i hi).trans hu

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
