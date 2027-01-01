/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.BoardStats
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A count representation of a partially exposed formula
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy
open scoped BigOperators

/-- Binary, ternary, pending and retired-position counts together with free degrees. -/
structure Census (n : ℕ) where
  /-- Live binary clauses. -/
  a : ℕ
  /-- Live ternary clauses. -/
  b : ℕ
  /-- Pending token counts indexed by truth value. -/
  q : Bool → ℕ
  /-- Unmatched positions of retired clauses. -/
  trash : ℕ
  /-- Counts of unmarked tokens by variable and sign. -/
  d : Fin n → Bool → ℕ

variable {n : ℕ}

namespace Census

/-- Position count for a board whose live clauses are binary or ternary. -/
def mass (x : Census n) := 2 * x.a + 3 * x.b + x.trash

/-- Sum of a test function over the remaining free degrees. -/
def score (x : Census n) (f : TestFn) : ℝ := ∑ v, f (x.d v true) (x.d v false)

/-- Decrement one free degree, with subtraction truncated at zero. -/
def dec (x : Census n) (v : Fin n) (b : Bool) : Fin n → Bool → ℕ :=
  fun w c => x.d w c - if v = w ∧ b = c then 1 else 0

/-- Transfer all free occurrences of a variable to the two pending queues. -/
def marked (x : Census n) (v : Fin n) (b : Bool) : Census n :=
  { x with d := fun w c => if w = v then 0 else x.d w c
           q := fun c => x.q c + x.d v (if c then b else !b) }

/-- Consume a forcing token, queuing the remaining occurrences only in the mixed case. -/
def forced (x : Census n) (v : Fin n) (b : Bool) : Census n :=
  if x.d v (!b) = 0 then { x with d := x.dec v b } else
    { x.marked v b with q := fun c => (x.marked v b).q c - if c then 1 else 0 }

/-- Shortening a ternary consumes a pending false token. -/
def shorten (x : Census n) : Census n :=
  { x with a := x.a+1, b := x.b-1, q := fun c => x.q c - if c then 0 else 1 }

/-- Shortening a binary leaves a unit waiting for an immediate query. -/
def trigger (x : Census n) : Census n :=
  { x with a := x.a-1, q := fun c => x.q c - if c then 0 else 1 }

/-- Spending the reserve changes every surviving mark to false. -/
def restart (x : Census n) : Census n :=
  { x with q := fun c => if c then 0 else x.q false + x.q true - 1 }

/-- Process a true token at a retired position (`k = 0`) or in a clause of size two or three. -/
def pay (x : Census n) (k : ℕ) : Census n :=
  { x with a := x.a - if k = 2 then 1 else 0, b := x.b - if k = 3 then 1 else 0,
           q := fun c => x.q c - if c then 1 else 0,
           trash := if k = 0 then x.trash-1 else x.trash + (k-1) }

/-- Clear a retired position when there are no pending tokens. -/
def sweep (x : Census n) (v : Fin n) (b : Bool) : Census n :=
  { x with trash := x.trash - 1, d := x.dec v b }

end Census

namespace Board

variable {B : Board n}

/-- The observable counts of a board. -/
def snap (B : Board n) : Census n := ⟨B.clauses 2, B.clauses 3, B.pending, B.dust, B.deg⟩

-- The free degree of a label after removing one token.
theorem deg_cut (p : B.P) (t : B.T) (l : B.C → Prop) (v : Fin n) (b : Bool) :
    (B.cut p t B.mark l).deg v b = B.deg v b -
      if B.mark t = none ∧ B.label t = (v,b) then 1 else 0 := by
  classical
  have h : B.deg v b = (if B.mark t = none ∧ B.label t = (v,b) then 1 else 0) +
      (B.cut p t B.mark l).deg v b := Fintype.sum_eq_add_sum_subtype_ne _ t
  omega

-- The counts of pending tokens after removing a known token.
theorem pending_cut (p : B.P) (t : B.T) (l : B.C → Prop) (b : Bool) :
    (B.cut p t B.mark l).pending b = B.pending b - if B.mark t = some b then 1 else 0 := by
  classical
  have h : B.pending b = (if B.mark t = some b then 1 else 0) +
      (B.cut p t B.mark l).pending b := Fintype.sum_eq_add_sum_subtype_ne _ t
  omega

-- A clean board has zero dust.
theorem clean_dust (h : B.Clean) : B.dust = 0 := by
  classical
  exact sum_eq_zero fun p _ => by simp [h p]

-- Shortening without retirement preserves cleanliness.
theorem Clean.shrink (hc : B.Clean) (p : B.P) (t : B.T) : (B.shrink p t).Clean :=
  fun x => hc x.val

open Classical in
-- Retiring the clause of the exposed position determines the new dust count.
theorem dust_drop (p : B.P) (t : B.T) (m : B.T → Option Bool) :
    (B.cut p t m (B.dropAt p)).dust + 1 = B.dust +
      (if B.live (B.clause p) then B.arity (B.clause p) else 0) := by
  classical
  let f := fun x => if B.dropAt p (B.clause x) then 0 else (1 : ℕ)
  have h : (B.cut p t m (B.dropAt p)).dust + 1 = ∑ x, f x := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ p, Nat.add_comm]
    have hp : f p = 1 := by simp [f,dropAt]
    rw [hp]
    rfl
  rw [h, dust, Frame.arity]
  have hif : (if B.live (B.clause p) then ∑ x, if B.clause x = B.clause p then 1 else 0 else 0) =
      ∑ x, if B.live (B.clause p) then (if B.clause x = B.clause p then 1 else 0) else (0 : ℕ) := by
    rw [sum_ite_irrel]; simp
  rw [hif, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : B.clause x = B.clause p
  · simp [f,dropAt,he]; split <;> simp
  · simp [f,dropAt,he]

-- Free counts after the `child` update on the variable of the chosen token.
theorem child_deg (p : B.P) (t : B.T) (v : Fin n) (b : Bool) :
    (B.child p t).deg v b = if v = (B.label t).1 then 0 else B.deg v b := by
  classical
  let E := B.child p t
  have he : E.deg v b = ∑ x : Rest t,
      if B.force t x.val = none ∧ B.label x.val = (v,b) then 1 else 0 := rfl
  rw [he]
  by_cases hv : v = (B.label t).1
  · simp only [hv, ↓reduceIte]
    refine sum_eq_zero fun x _ => ?_
    by_cases h : B.label x.val = ((B.label t).1,b)
    · simp [force,h]; split <;> simp_all
    · simp [h]
  · rw [ite_eq_right hv, deg, Fintype.sum_eq_add_sum_subtype_ne _ t]
    have hn : B.label t ≠ (v,b) := fun h => hv (congrArg Prod.fst h).symm
    simp only [hn, and_false, ↓reduceIte, zero_add]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : B.label x.val = (v,b)
    · simp [force,h,hv]
    · simp [h]

private theorem mark_count (t : B.T) (c : Bool) :
    (∑ x, if B.force t x = some c then (1 : ℕ) else 0) = B.pending c +
      B.deg (B.label t).1 (if c then (B.label t).2 else !(B.label t).2) := by
  rw [pending,deg, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold force
  by_cases hv : (B.label x).1 = (B.label t).1
  · rcases hx : B.label x with ⟨v,b⟩
    rcases ht : B.label t with ⟨w,d⟩
    simp only [hx,ht] at hv
    change v = w at hv
    subst w
    cases hm : B.mark x <;> cases c <;> cases b <;> cases d <;> simp
  · have hn (b : Bool) : B.label x ≠ ((B.label t).1,b) := by
      intro he; have hh := congrArg Prod.fst he; exact hv hh
    simp [hv,hn]

-- With a free forcing token, count newly marked occurrences after consuming that token.
theorem child_pending (p : B.P) (t : B.T) (ht : B.mark t = none) (c : Bool) :
    (B.child p t).pending c = B.pending c +
      B.deg (B.label t).1 (if c then (B.label t).2 else !(B.label t).2) - if c then 1 else 0 := by
  classical
  have h := mark_count t c
  rw [Fintype.sum_eq_add_sum_subtype_ne _ t] at h
  have he : B.force t t = some true := by simp [force, ht]
  rw [he] at h
  have hp : (B.child p t).pending c =
      ∑ x : {x // x ≠ t}, if B.force t x.val = some c then 1 else 0 :=
    Fintype.sum_congr _ _ fun _ => rfl
  rw [hp]
  cases c <;> simp at h ⊢ <;> omega

-- A free occurrence of the given sign exists exactly when its free count is positive.
theorem deg_pos_iff (B : Board n) (v : Fin n) (b : Bool) :
    0 < B.deg v b ↔ ∃ x, B.mark x = none ∧ B.label x = (v,b) := by
  simp [deg, sum_boole, card_pos, Finset.Nonempty]

-- Purity of a token means that the opposite free count is zero.
theorem pure_iff (t : B.T) : B.Pure t ↔ B.deg (B.label t).1 (!(B.label t).2) = 0 := by
  rw [show ∀ r : ℕ, r = 0 ↔ ¬0 < r from fun _ => by omega, deg_pos_iff]
  constructor
  · rintro h ⟨x,hx,he⟩
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    have heq := h x hx h₁
    simp [heq] at h₂
  · intro h x hx hv
    by_contra hne
    apply h
    refine ⟨x,hx,Prod.ext hv ?_⟩
    change (B.label x).2 = !(B.label t).2
    cases h₁ : (B.label x).2 <;> cases h₂ : (B.label t).2 <;> simp_all

end Board

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
