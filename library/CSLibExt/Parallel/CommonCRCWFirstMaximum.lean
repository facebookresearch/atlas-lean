/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.CommonCRCWTime
public import Mathlib.Data.List.MinMax
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

/-!
# First maximum on a common CRCW PRAM

The shared words are either array entries or bits. Array indices start at zero.
The flag for index `i` occupies address `n + i`.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM.FirstMaximum

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- One comparison of the entries in registers 1 and 2 replaces register 1 with a bit.
The second entry wins a tie precisely when its index is earlier. A missing entry gives
a false bit. -/
def comparePair (earlier : Bool) (r : ℕ → α ⊕ Bool) : ℕ → α ⊕ Bool :=
  Function.update r 1 (.inr (match r 1, r 2 with
    | .inl a, .inl b => if earlier then decide (a ≤ b) else decide (a < b)
    | _, _ => false))

/-- Processor `(i,j)` clears flag `i`, reads the two entries, compares them and marks flag
`i` if the second wins. Registers 3 and 0 supply the constants false and true respectively. -/
def schedule (n : ℕ) : List (Fin (n * n) → (ℕ → α ⊕ Bool) → Option (UnitOp Bool)) :=
  [fun p _ => some (.write 3 (n + (finProdFinEquiv.symm p).1.val)),
   fun p _ => some (.read (finProdFinEquiv.symm p).1.val 1),
   fun p _ => some (.read (finProdFinEquiv.symm p).2.val 2),
   fun p _ => some (.localOp (decide ((finProdFinEquiv.symm p).2 < (finProdFinEquiv.symm p).1))),
   fun p r => if let .inr true := r 1 then some (.write 0 (n + (finProdFinEquiv.symm p).1.val))
     else none]

-- The write projection of the last round, expressed in terms of the original array.
private def marks (x : Fin n → α) : PramProg (α ⊕ Bool) (n * n) where
  readAddr _ := 0
  compute _ _ := .inr true
  writeAddr p :=
    let (i, j) := finProdFinEquiv.symm p
    if x i < x j ∨ x i = x j ∧ j < i then some (n + i.val) else none

private theorem run (hn : 0 < n) (x : Fin n → α) (mem : ℕ → α ⊕ Bool)
    (hx : ∀ i, mem i.val = .inl (x i)) :
    ∃ cleared final work, (∀ i : Fin n, cleared (n + i.val) = Sum.inr false) ∧
      CommonCRCWRun comparePair (schedule n) mem (fun _ r => .inr (r == 0))
        (stepCRCW cleared (marks x)) final 5 work := by
  let init : PramProg (α ⊕ Bool) (n * n) :=
    ⟨fun _ => 0, fun _ _ => .inr false, fun p => some (n + (finProdFinEquiv.symm p).1.val)⟩
  have hi : CommonLegal mem init := fun _ _ _ _ _ => rfl
  let cleared := stepCRCW mem init
  have hz (i : Fin n) : cleared (n + i.val) = .inr false :=
    stepCRCW_of_common mem hi (i := finProdFinEquiv (i, i)) (by simp [init])
  have hc (i : Fin n) : stepCRCW mem init i.val = .inl (x i) := by
    rw [← hx]
    apply stepCRCW_of_no_writer
    intro p
    exact fun h => (Nat.not_le_of_gt i.isLt) ((Option.some.inj h) ▸ Nat.le_add_right n _)
  -- The two reads and the comparison change only registers.
  let noWrites : PramProg (α ⊕ Bool) (n * n) :=
    ⟨fun _ => 0, fun _ _ => .inr true, fun _ => none⟩
  have hl (m) : CommonLegal m noWrites := fun _ _ _ _ _ => rfl
  have he (m) : stepCRCW m noWrites = m :=
    funext fun _ => stepCRCW_of_no_writer _ (fun _ => by simp [noWrites])
  refine ⟨_, _, _, ?_, .cons (writes := init) rfl hi
    (.cons (writes := noWrites) rfl (hl _)
      (.cons (writes := noWrites) rfl (hl _)
        (.cons (writes := noWrites) rfl (hl _)
          (.cons (writes := marks x) ?_ (fun _ _ _ _ _ => rfl) (.nil (Nat.mul_pos hn hn) _ _)))))⟩
  · simpa only [he] using hz
  simp only [he]
  unfold marks
  congr 1 <;> funext p
  all_goals
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    by_cases h : j < i
    · by_cases hle : x i ≤ x j <;> simp [comparePair, hc, h, ← le_iff_lt_or_eq, hle]
    · by_cases hlt : x i < x j <;> simp [comparePair, hc, h, hlt]

private theorem work_le {p time work : ℕ} {A I : Type*} {eval : I → (ℕ → A) → ℕ → A}
    {ops mem regs out final} (h : CommonCRCWRun (p := p) eval ops mem regs out final time work) :
    work ≤ time * p := by
  induction h with
  | nil => simp
  | @cons round _ _ _ regs _ t _ _ _ _ _ ih =>
    rw [Nat.succ_mul, Nat.add_comm (t * p)]
    exact Nat.add_le_add (by simpa using card_filter_le univ fun i => (round i (regs i)).isSome) ih

private theorem flag (x : Fin n → α) (cleared : ℕ → α ⊕ Bool)
    (hz : ∀ i : Fin n, cleared (n + i.val) = .inr false) (i : Fin n) :
    stepCRCW cleared (marks x) (n + i.val) =
      .inr (decide ((List.finRange n).argmax x ≠ some i)) := by
  have legal : CommonLegal cleared (marks x) := fun _ _ _ _ _ => rfl
  have hfirst : (List.finRange n).argmax x = some i ↔
      ∀ j, ¬(x i < x j ∨ x i = x j ∧ j < i) := by
    simp only [List.argmax_eq_some_iff, List.mem_finRange, true_and, forall_const,
      List.idxOf_finRange, Fin.val_fin_le, not_or, not_lt, not_and]
    constructor
    · rintro ⟨hm, hl⟩ j
      exact ⟨hm j, fun e => hl j e.le⟩
    · intro h
      exact ⟨fun j => (h j).1, fun j e => (h j).2 (le_antisymm e (h j).1)⟩
  by_cases h : (List.finRange n).argmax x = some i
  · simp only [h, ne_eq, not_true_eq_false, decide_false]
    rw [← hz]
    apply stepCRCW_of_no_writer
    intro p
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp only [marks, Equiv.symm_apply_apply]
    split
    next hk =>
      intro he
      have : k = i := Fin.ext (Nat.add_left_cancel (Option.some.inj he))
      exact hfirst.mp h j (this ▸ hk)
    simp
  · obtain ⟨j, hj⟩ := not_forall.mp (mt hfirst.mpr h)
    have hw : (marks x).writeAddr (finProdFinEquiv (i, j)) = some (n + i.val) := by
      simp only [marks, Equiv.symm_apply_apply, ite_eq_left (not_not.mp hj)]
    rw [stepCRCW_of_common _ legal hw, decide_eq_true h]
    rfl

/-- For a nonempty array of single-word entries in a linear order, the common CRCW schedule
takes five rounds and at most `5 * (n * n)` operations on `n * n` processors. The initial
registers have a true bit at 0 and false elsewhere. Exactly one flag ends false, at the
least index attaining the maximum, as selected by `List.argmax` in index order.

Source: [U. Vishkin, *Thinking in Parallel: Some Basic Data-Parallel Algorithms and Techniques*
(§§2.1–2.2, pp. 8–9 and 12–13, §8, p. 52, §8.1, pp. 53–54, prose before the loops on
p. 54)][vishkin2010thinking] (not read; unverified) -/
theorem firstMaximum (hn : 0 < n) (x : Fin n → α) (mem : ℕ → α ⊕ Bool)
    (hx : ∀ i, mem i.val = .inl (x i)) :
    ∃ out final work, CommonCRCWRun comparePair (schedule n) mem (fun _ r => .inr (r == 0))
        out final 5 work ∧ work ≤ 5 * (n * n) ∧
      (∃! i : Fin n, out (n + i.val) = .inr false) ∧
      ∀ i : Fin n, out (n + i.val) = .inr (decide ((List.finRange n).argmax x ≠ some i)) := by
  obtain ⟨cleared, final, work, hz, hrun⟩ := run hn x mem hx
  refine ⟨_, final, work, hrun, work_le hrun, ?_, flag x cleared hz⟩
  simp only [flag x cleared hz, Sum.inr.injEq, decide_eq_false_iff_not, ne_eq, not_not]
  cases h : (List.finRange n).argmax x with
  | none =>
    have e := congrArg List.length (List.argmax_eq_none.mp h)
    simp [hn.ne'] at e
  | some i => exact ⟨i, rfl, fun j hj => (Option.some.inj hj).symm⟩

end Cslib.Parallel.PRAM.FirstMaximum
