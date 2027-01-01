/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Arithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Selecting polynomial-time tests

A fixed table may have entries of any type, even without a chosen bit encoding.
It suffices to select the appropriate Boolean test on the input. In particular,
a bounded polynomial-time coordinate can index any such fixed table.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari

open ComplexityTheory Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

variable {α β : Type}

/-- A choice of index for each bit string allows polynomial-time selection if
it preserves polynomial time for every indexed family of Boolean tests. -/
def Selects (f : List Bool → α) : Prop :=
  ∀ P : α → List Bool → Bool, (∀ a, IsPolyTime (P a)) → IsPolyTime fun x => P (f x) x

namespace Selects

variable {f g : List Bool → α} {a b : List Bool → ℕ}

/-- A constant index selects one fixed test. -/
theorem const (i : α) : Selects (fun _ => i) := fun _ h => h i

/-- Combine two successive selections, where the second may depend on the first. -/
theorem bind (hf : Selects f) (F : α → List Bool → β) (hF : ∀ i, Selects (F i)) :
    Selects fun w => F (f w) w := by
  intro P hP
  exact hf (fun i w => P (F i w) w) (fun i => hF i P hP)

/-- Choose between two selections using a polynomial-time Boolean test,
by `FrameLoop.polyIteB`. -/
theorem choose {p : List Bool → Bool} (hp : IsPolyTime p) (hf : Selects f) (hg : Selects g) :
    Selects fun w => if p w then f w else g w := by
  intro P hP
  simpa only [apply_ite (P ·), ite_apply] using polyIteB hp (hf P hP) (hg P hP)

/-- Select by equality of polynomial-time unary coordinates via `PolyCount.eq`. -/
theorem eq (ha : PolyCount a) (hb : PolyCount b) (hf : Selects f) (hg : Selects g) :
    Selects fun w => if a w = b w then f w else g w := by
  simpa only [decide_eq_true_eq] using choose (ha.eq hb) hf hg

/-- Select by strict comparison of polynomial-time unary coordinates via `PolyCount.le`. -/
theorem lt (ha : PolyCount a) (hb : PolyCount b) (hf : Selects f) (hg : Selects g) :
    Selects fun w => if a w < b w then f w else g w := by
  simpa only [decide_eq_true_eq, Nat.add_one_le_iff] using choose ((ha.add (.const 1)).le hb) hf hg

/-- A polynomial-time unary coordinate in the fixed range from 0 to n exclusive
selects a table entry by repeated `PolyCount.eq` and `FrameLoop.polyIteB`. -/
theorem bounded (ha : PolyCount a) (n : ℕ) (hn : ∀ w, a w < n) : Selects a := by
  intro P hP
  have aux (k : ℕ) : ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ w, a w < k → t w = P (a w) w := by
    induction k with
    | zero => exact ⟨P 0, hP 0, fun w h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨t, ht, he⟩ := ih
      refine ⟨_, polyIteB (ha.eq (.const k)) (hP k) ht, ?_⟩
      intro w hw
      by_cases e : a w = k
      · simp [e]
      · simp [e, he w (by omega)]
  obtain ⟨t, ht, he⟩ := aux n
  rw [show (fun w => P (a w) w) = t from funext fun w => (he w (hn w)).symm]
  exact ht

/-- A fixed table of two coordinates below m and n, respectively, may be
indexed by polynomial-time unary coordinates with those bounds. -/
theorem table (F : ℕ → ℕ → α) (ha : PolyCount a) (hb : PolyCount b)
    (m n : ℕ) (hm : ∀ w, a w < m) (hn : ∀ w, b w < n) :
    Selects fun w => F (a w) (b w) := by
  intro P hP
  exact bounded ha m hm (fun i w => P (F i (b w)) w)
    (fun i => bounded hb n hn (fun j => P (F i j)) (fun j => hP _))

/-- Selecting Boolean constants suffices to compute the Boolean choice itself. -/
theorem test {p : List Bool → Bool} (hp : Selects p) : IsPolyTime p :=
  hp (fun b _ => b) (fun b => polyHead (polyConst [b]))

end Selects

end MetaMathlibExt.Complexity.NPComplete.Tatamibari
