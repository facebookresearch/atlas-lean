/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Toll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choice of a workload with strictly negative drift
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Finset Occupancy

variable {n : ℕ} {x y : Census n} {p : Phase}

/-- Total free degree as a real test statistic. -/
def volume (x : Census n) := x.score (fun i j => (i:ℝ)+j)

/-- Total decrease of the two clause tails and all the free degrees. -/
def spent (y x : Census n) : ℝ := (y.a:ℝ) + 2*y.b - x.a - 2*x.b + y.volume - x.volume

-- Dominating the two clause tails controls each separate clause count.
theorem Below.spent_bounds (h : x.Below y) :
    |(x.a:ℝ)-y.a| ≤ y.spent x ∧ |(x.b:ℝ)-y.b| ≤ y.spent x ∧
    0 ≤ y.volume - x.volume ∧ y.volume - x.volume ≤ y.spent x := by
  have hv : x.volume ≤ y.volume := by
    unfold volume score
    refine sum_le_sum fun v _ => ?_
    have ha : (x.d v true:ℝ) ≤ y.d v true := by exact_mod_cast h.tokens v true
    have hb : (x.d v false:ℝ) ≤ y.d v false := by exact_mod_cast h.tokens v false
    linarith only [ha,hb]
  have h₂ : (x.a:ℝ) + x.b ≤ (y.a:ℝ) + y.b := by exact_mod_cast h.clauses
  have h₃ : (x.b:ℝ) ≤ y.b := by exact_mod_cast h.threes
  simp only [spent,abs_le]; constructor <;> repeat' first | constructor | linarith

-- The expenditure is nonnegative throughout the invariant domain.
theorem Below.spent_nonneg (h : x.Below y) : 0 ≤ y.spent x :=
  (abs_nonneg _).trans h.spent_bounds.1

/-- Shifted workload with variable negative-queue weight and fixed later-stage weights. -/
def load (y : Census n) (S A : ℝ) : Toll where
  base := S + y.a + 2*y.b + y.volume
  two := -1
  three := -2
  good := 12
  bad := A
  dust := 3
  test := fun i j => -((i : ℝ)+j)

-- Expand the workload into shift, expenditure and weighted queue and dust counts.
theorem load_eq (y x : Census n) (S A : ℝ) :
    (y.load S A).eval x = S + y.spent x + A*x.q false + 12*x.q true + 3*x.trash := by
  simp only [load,Toll.eval,spent,volume,score,sum_neg_distrib]
  ring

/-- Resource bounds used in analysing the negative queue. -/
structure Capacity (x : Census n) (A D : ℝ) : Prop where
  /-- The price of an unprocessed false token is at least 20. -/
  weight : 20 ≤ A
  /-- Bound the second moment by `D` times the size of the triggering pool. -/
  second : x.score (fun i j => ((i:ℝ)+j)^2) ≤ D * x.trigger.supply
  /-- The opposite-sign reproduction factor has slack to pay all other costs. -/
  gap : A * (2 * (x.a:ℝ) * (x.score (fun i j => 2*(i:ℝ)*j) + x.trigger.waiting)) +
    (2 + 13*D) * x.denom .neg ≤ A * x.denom .neg

private theorem bound_force (y : Census n) (S A : ℝ) (hA : 20 ≤ A) (i j : ℕ) (b : Bool) :
    (y.load S A).unit i j b ≤ 13*((i:ℝ)+j) + A * (if b then (j:ℝ) else i) := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  have hj := Nat.cast_nonneg (α := ℝ) j
  cases b <;> simp only [Toll.unit,Toll.erase,Toll.assign,load,↓reduceIte,
    Bool.false_eq_true,Nat.cast_zero] <;> split <;>
    nlinarith [Nat.cast_nonneg (α := ℝ) (i-1),Nat.cast_nonneg (α := ℝ) (j-1)]

/-- Sum a statistic of a label and its variable's two multiplicities. -/
def markedSum (x : Census n) (f : ℕ → ℕ → Bool → ℝ) : ℝ :=
  x.weighted (fun v b => f (x.d v true) (x.d v false) b)

-- Regrouping the marked sum by variable gives a single degree statistic.
theorem markedSum_eq (x : Census n) (f : ℕ → ℕ → Bool → ℝ) :
    x.markedSum f = x.score (fun i j => i * f i j true + j * f i j false) := by
  unfold markedSum weighted score
  exact sum_congr rfl fun _ _ => Fintype.sum_bool _

private theorem force_sum (y x : Census n) (S A : ℝ) (hA : 20 ≤ A) :
    x.markedSum (y.load S A).unit ≤ 13*x.score (fun i j => ((i:ℝ)+j)^2) +
      A*x.score (fun i j => 2*(i:ℝ)*j) := by
  rw [markedSum_eq,score,score,score,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h₁ := mul_le_mul_of_nonneg_left (bound_force y S A hA (x.d v true) (x.d v false) true)
    (Nat.cast_nonneg (α := ℝ) (x.d v true))
  have h₂ := mul_le_mul_of_nonneg_left (bound_force y S A hA (x.d v true) (x.d v false) false)
    (Nat.cast_nonneg (α := ℝ) (x.d v false))
  simp only [↓reduceIte, Bool.false_eq_true] at h₁ h₂
  linarith only [h₁,h₂]

-- Decompose the drift in an enabled negative phase by clause size and possible forcing.
theorem Toll.negative_eq (L : Toll) (h : x.Enabled .neg) :
    x.drift .neg L.eval =
      (3 * (x.b:ℝ) * x.trigger.supply * (L.two - L.three - L.bad) +
        2 * (x.a:ℝ) * (x.volume * (-L.two - L.bad) + x.markedSum L.unit)) / x.denom .neg := by
  rw [L.drift_eq h,mean,sum_neg]
  have hv : x.weighted (fun v b => -L.two - L.bad + L.unit (x.d v true) (x.d v false) b) =
      x.volume * (-L.two - L.bad) + x.markedSum L.unit := by
    unfold markedSum volume weighted score
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [Fintype.sum_bool,Fintype.sum_bool]; ring
  simp only [Toll.change,Option.elim,hv]

-- The supply is the sum of the waiting count and the free volume.
theorem supply_real (x : Census n) : (x.supply : ℝ) = x.waiting + x.volume := by
  unfold supply volume score
  simp only [Nat.cast_add,Nat.cast_sum,Fintype.sum_bool]

-- Bound the negative-phase drift using the capacity inequalities.
private theorem Capacity.drift_neg {A D : ℝ} (cap : Capacity x A D) (y : Census n) (S : ℝ)
    (hr : x.Regular) (hp : x.Enabled .neg) : x.drift .neg (y.load S A).eval ≤ -1 := by
  have he : x.volume + (x.trigger.waiting:ℝ) = x.trigger.supply := by
    rw [supply_real, add_comm]; rfl
  have ht := hr.2 hp
  have hc : 2*(x.a:ℝ) + 3*x.b = x.mass := by simp [mass,ht]
  have hD := denom_pos hr hp
  have hA := cap.weight
  have hb := force_sum y x S A hA
  have hd : 0 ≤ D * (x.trigger.supply:ℝ) :=
    le_trans (sum_nonneg fun _ _ => sq_nonneg _) cap.second
  have hh : 2*(x.a:ℝ) ≤ x.mass := by linarith [Nat.cast_nonneg (α := ℝ) x.b]
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(x.a:ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left cap.second (show 0 ≤ 2*(x.a:ℝ) by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hh hd
  have hg := cap.gap
  have hn : 0 ≤ (x.a:ℝ) * x.trigger.waiting := by positivity
  rw [Toll.negative_eq _ hp,div_le_iff₀ hD]
  change 3*(x.b:ℝ)*x.trigger.supply*((-1) - (-2) - A) +
    2*x.a*(x.volume*(-(-1)-A) + _) ≤ _
  simp only [denom] at hg ⊢
  linarith only [h₂,h₃,h₄,hg,hn,
    congrArg (fun z => z * (x.trigger.supply:ℝ) * (1-A)) hc,
    congrArg (fun z => 2 * (x.a:ℝ) * z * (1-A)) he]

private theorem drift_other {A S : ℝ} (y : Census n) (h : x.Enabled p) (hr : x.Regular)
    (hp : p ≠ .neg) : x.drift p (y.load S A).eval ≤ -1 := by
  have hh : x.mean p (fun _ => (-1:ℝ)) = -1 := by
    have he := mean_one hr h
    have hz : x.hazard p = 0 := by cases p <;> simp [hazard,clash] at *
    simpa [hz,he,show x.mean p (fun _ => 1) = 1 by linarith] using
      (mean_mul x p (-1) (fun _ => 1))
  rw [Toll.drift_eq _ h]
  refine (mean_le (g := fun _ => -1) ?_).trans_eq hh
  intro i hi
  cases p with
  | neg => contradiction
  | pos =>
    change Option Bool at i
    rcases i with _|(_|_) <;> norm_num [Toll.change,load]
  | dust =>
    change Fin n × Bool at i
    have he : 0 < x.d i.1 i.2 := Nat.cast_pos.mp hi
    rcases i with ⟨v,b⟩
    cases b <;> simp only at he <;>
      simp only [Toll.change,Toll.erase,load,Bool.false_eq_true,↓reduceIte,Nat.cast_sub he,
        Nat.cast_one] <;> linarith

-- At a regular census in an enabled phase, with capacity in the negative case, the workload
-- drift is at most `-1`.
theorem load_drift {A D : ℝ} (y : Census n) (S : ℝ) (hr : x.Regular) (hp : x.Enabled p)
    (cap : p = .neg → Capacity x A D) : x.drift p (y.load S A).eval ≤ -1 := by
  by_cases h : p = .neg
  · subst p; exact (cap rfl).drift_neg y S hr hp
  · exact drift_other _ hp hr h

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
