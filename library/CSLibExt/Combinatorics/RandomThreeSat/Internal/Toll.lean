/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Premium
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A forward-invariant domain and affine query costs
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census

noncomputable section

open Occupancy Finset

variable {n : ℕ} {x y z : Census n} {p : Phase}

/-- Nonincrease of both clause tails and every free degree relative to a reference census. -/
structure Below (x y : Census n) : Prop where
  /-- The number of live clauses does not increase. -/
  clauses : x.a + x.b ≤ y.a + y.b
  /-- No new ternary is created. -/
  threes : x.b ≤ y.b
  /-- No unmarked occurrence is added. -/
  tokens : ∀ v b, x.d v b ≤ y.d v b

-- The domain can be restricted to any later state.
theorem Below.trans (h : x.Below y) (h' : y.Below z) : x.Below z :=
  ⟨h.clauses.trans h'.clauses,h.threes.trans h'.threes,
    fun v b => (h.tokens v b).trans (h'.tokens v b)⟩

-- A free pick respects the domain order.
theorem below_pick (h : Pick x y) : y.Below x := by
  cases h with
  | whole v b =>
    refine ⟨le_rfl,le_rfl,fun w c => ?_⟩
    simp only [marked]; split <;> simp
  | pure v b c _ _ => exact ⟨le_rfl,le_rfl,fun _ _ => Nat.sub_le _ _⟩

-- Triggering and restarting respect the domain order, even with truncated subtraction.
theorem below_reset (x : Census n) : x.trigger.restart.Below x :=
  ⟨Nat.add_le_add_right (Nat.sub_le _ _) _,le_rfl,fun _ _ => le_rfl⟩

-- Positive-weight ordinary outcomes respect the domain order.
theorem below_successor (x : Census n) (p : Phase) (i : Cases n p) (hi : 0 < x.coeff p i) :
    (x.successor p i).Below x := by
  cases p with
  | pos =>
    change Option Bool at i
    exact ⟨Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _),Nat.sub_le _ _,fun _ _ => le_rfl⟩
  | dust => exact ⟨le_rfl,le_rfl,fun _ _ => Nat.sub_le _ _⟩
  | neg =>
    change Option (Fin n × Bool) at i
    cases i with
    | none =>
      have hb : 0 < x.b := by
        by_contra! he
        simp [coeff, Nat.eq_zero_of_le_zero he] at hi
      exact ⟨show x.a + 1 + (x.b-1) ≤ x.a + x.b by omega,Nat.sub_le _ _,fun _ _ => le_rfl⟩
    | some a =>
      simp only [successor,Option.elim,forced]
      split
      · exact ⟨Nat.add_le_add_right (Nat.sub_le _ _) _,le_rfl,fun _ _ => Nat.sub_le _ _⟩
      · refine ⟨Nat.add_le_add_right (Nat.sub_le _ _) _,le_rfl,fun v b => ?_⟩
        simp only [marked,trigger]; split <;> simp

-- The base-two exponential moment is monotone in the domain order.
theorem Below.exp_le (h : x.Below y) : x.score (expWeight 2) ≤ y.score (expWeight 2) := by
  apply sum_le_sum
  intro v _
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add (h.tokens v _) (h.tokens v _))

/-- An affine function on counts, including a test of the free degree distribution. -/
structure Toll where
  /-- Additive constant. -/
  base : ℝ
  /-- Coefficient of a binary clause. -/
  two : ℝ
  /-- Coefficient of a ternary clause. -/
  three : ℝ
  /-- Charge for each positive token. -/
  good : ℝ
  /-- Charge for each negative token. -/
  bad : ℝ
  /-- Charge for each position left in a discharged clause. -/
  dust : ℝ
  /-- Charge for a free degree pair. -/
  test : TestFn

namespace Toll

variable (L : Toll)

/-- Evaluate an affine charge. -/
def eval (x : Census n) : ℝ := L.base + L.two*x.a + L.three*x.b + L.good*x.q true +
  L.bad*x.q false + L.dust*x.trash + x.score L.test

/-- Contribution of removing a free positive or negative occurrence. -/
def erase (i j : ℕ) (b : Bool) : ℝ :=
  (if b then L.test (i-1) j else L.test i (j-1)) - L.test i j

/-- Charge from assigning a variable, before removing any forcing occurrence. -/
def assign (i j : ℕ) (b : Bool) : ℝ :=
  L.good * (if b then (i:ℝ) else j) + L.bad * (if b then (j:ℝ) else i) +
    L.test 0 0 - L.test i j

/-- Change on a free partner of a unit clause. -/
def unit (i j : ℕ) (b : Bool) : ℝ :=
  if (if b then j else i) = 0 then L.erase i j b else L.assign i j b - L.good

/-- Change of the charge at each ordinary outcome of a pending query. -/
def change (x : Census n) : (p : Phase) → Cases n p → ℝ
  | .neg => fun o : Option (Fin n × Bool) =>
    o.elim (L.two - L.three - L.bad) (fun a =>
      -L.two - L.bad + L.unit (x.d a.1 true) (x.d a.1 false) a.2)
  | .pos => fun o : Option Bool => o.elim (-L.good - L.dust) (fun b =>
    (if b then 2*L.dust - L.three else L.dust - L.two) - L.good)
  | .dust => fun a : Fin n × Bool => L.erase (x.d a.1 true) (x.d a.1 false) a.2 - L.dust

private theorem one_score (v : Fin n) (h : ∀ w, w ≠ v → ∀ b, y.d w b = x.d w b) :
    y.score L.test = x.score L.test + L.test (y.d v true) (y.d v false) -
      L.test (x.d v true) (x.d v false) := by
  rw [score,score,Fintype.sum_eq_add_sum_subtype_ne _ v,
    Fintype.sum_eq_add_sum_subtype_ne (fun w => L.test (x.d w true) (x.d w false)) v]
  conv_lhs =>
    rhs
    arg 2
    ext w
    rw [h _ w.property, h _ w.property]
  ring

private theorem dec_score (v : Fin n) (b : Bool) (h : y.d = x.dec v b) :
    y.score L.test = x.score L.test + L.erase (x.d v true) (x.d v false) b := by
  rw [one_score L (x := x) v (fun w hw c => by simp [h,dec,Ne.symm hw])]
  cases b <;> simp [h,dec,erase] <;> ring

-- Cost change of a free variable decision.
theorem eval_marked (x : Census n) (v : Fin n) (b : Bool) :
    L.eval (x.marked v b) - L.eval x = L.assign (x.d v true) (x.d v false) b := by
  rw [eval,eval,one_score L (x := x) v (fun w hw c => by simp [marked,hw])]
  cases b <;> simp [marked,assign] <;> ring

-- Cost change of a decision on a single occurrence.
theorem eval_solo (x : Census n) (v : Fin n) (b c : Bool) :
    L.eval (x.solo v b c) - L.eval x = (if c then L.good else L.bad) +
      L.erase (x.d v true) (x.d v false) b := by
  rw [eval,eval,dec_score L (x := x) v b rfl]
  cases c <;> simp [solo] <;> ring

private theorem eval_force (x : Census n) (v : Fin n) (b : Bool) (h : 0 < x.d v b) :
    L.eval (x.forced v b) - L.eval x = L.unit (x.d v true) (x.d v false) b := by
  by_cases hp : x.d v (!b) = 0
  · simp only [forced,hp,↓reduceIte]
    rw [eval,eval,dec_score L (x := x) v b rfl]
    cases b <;> simp [unit] at * <;> simp [hp]
  · have he : L.eval (x.forced v b) = L.eval (x.marked v b) - L.good := by
      have h₀ : 1 ≤ x.q true + x.d v b := by omega
      simp only [forced,hp,↓reduceIte,eval,marked,Bool.false_eq_true,Nat.sub_zero,
        Nat.cast_sub h₀,Nat.cast_one,score]
      ring
    rw [he, sub_right_comm,eval_marked]
    cases b <;> simp at hp <;> simp [unit,hp]

-- At an enabled phase each positive-weight outcome has the stated local charge increment.
theorem eval_successor (h : x.Enabled p) (i : Cases n p) (hi : 0 < x.coeff p i) :
    L.eval (x.successor p i) - L.eval x = L.change x p i := by
  cases p with
  | neg =>
    change 0 < x.q false at h
    change Option (Fin n × Bool) at i
    cases i with
    | none =>
      have hb : 0 < x.b := by
        by_contra! he; simp [coeff,Nat.eq_zero_of_le_zero he] at hi
      simp only [successor,Option.elim,change,eval,shorten,Nat.cast_add,Nat.cast_one,
        Nat.cast_sub h,Nat.cast_sub hb,↓reduceIte,Bool.false_eq_true,Nat.sub_zero,score]
      ring
    | some a =>
      have ha : 0 < x.a := by
        by_contra! he; simp [coeff,Nat.eq_zero_of_le_zero he] at hi
      have hv : 0 < x.d a.1 a.2 := by
        by_contra! he; simp [coeff,Nat.eq_zero_of_le_zero he] at hi
      have hu := eval_force L x.trigger a.1 a.2 hv
      have ht : L.eval x.trigger - L.eval x = -L.two - L.bad := by
        simp only [eval,trigger,Nat.cast_sub h,Nat.cast_sub ha,Nat.cast_one,
          ↓reduceIte,Bool.false_eq_true,Nat.sub_zero,score]
        ring
      simp only [successor,change,Option.elim]
      change L.eval _ - L.eval x = -L.two - L.bad +
        L.unit (x.trigger.d a.1 true) (x.trigger.d a.1 false) a.2
      linarith only [hu,ht]
  | pos =>
    change x.q false = 0 ∧ 0 < x.q true at h
    change Option Bool at i
    rcases i with _|(_|_)
    · have ht : 0 < x.trash := by simpa [coeff] using hi
      simp only [successor,change,Option.elim,eval,pay,score,↓reduceIte,Bool.false_eq_true,
        Nat.sub_zero,Nat.cast_sub ht,Nat.cast_sub h.2,Nat.cast_one]; norm_num; ring
    · have ha : 0 < x.a := by
        by_contra! he; simp [coeff,Nat.eq_zero_of_le_zero he] at hi
      norm_num [successor,change,eval,pay,score,Nat.cast_sub ha,Nat.cast_sub h.2]; ring
    · have hb : 0 < x.b := by
        by_contra! he; simp [coeff,Nat.eq_zero_of_le_zero he] at hi
      norm_num [successor,change,eval,pay,score,Nat.cast_sub hb,Nat.cast_sub h.2]; ring
  | dust =>
    change x.waiting = 0 ∧ 0 < x.trash at h
    change Fin n × Bool at i
    change L.eval (x.sweep i.1 i.2) - L.eval x = _
    rw [eval,eval,dec_score L (x := x) i.1 i.2 rfl]
    simp only [change,sweep,Nat.cast_sub h.2,Nat.cast_one]; ring

-- In an enabled phase, compute drift by averaging the local increments.
theorem drift_eq (h : x.Enabled p) : x.drift p L.eval = x.mean p (L.change x p) := by
  apply le_antisymm
  · exact mean_le fun i hi => (L.eval_successor h i hi).le
  · exact mean_le fun i hi => (L.eval_successor h i hi).ge

end Toll

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Census
