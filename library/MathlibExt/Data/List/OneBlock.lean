/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Fin.Basic
import Mathlib.Order.Basic

/-!
# Reading one contiguous block in a list

An indicator has an interval of marked positions if there is no unmarked position
between two marked positions. Once a mark has already been seen, any remaining marks
must form an initial segment of the remaining list. This distinction gives a one-step
rule that needs only the information that some earlier mark occurred.
-/

@[expose] public section
namespace List.OneBlock
variable {α : Type*}

/-- **The marked entries form an initial segment.** `Initial P l` holds when, for every two entries
with the first earlier in `l`, if the later one satisfies `P` then so does the earlier one; this
allows no marks or all marks.

Source: defined here (pairwise order characterization of a prefix). -/
def Initial (P : α → Prop) (l : List α) := l.Pairwise (fun x y => P y → P x)

/-- **The marked entries form a single block.** `Block P []` holds, and `Block P (x :: xs)` holds
when `Block P xs` holds and, if `P x`, the marks of `xs` form an initial segment of `xs`.

Source: defined here (list interval characterization). -/
def Block (P : α → Prop) : List α → Prop
  | [] => True
  | x::xs => Block P xs ∧ (P x → Initial P xs)

/-- **Residual row condition after a prefix.** `Residual seen P l` holds when the marks of `l` form
one block and, if `seen`, an initial segment of `l`.

Source: defined here (residual form of the contiguous-block condition). -/
def Residual (seen : Prop) (P : α → Prop) (l : List α) := Block P l ∧ (seen → Initial P l)

/-- **When a row straddles the current boundary the next entry must be marked.**
`Residual seen P (x :: xs)` holds exactly when, if `seen` and some entry of `x :: xs` is marked,
then `x` is marked, and `Residual (seen ∨ P x) P xs` holds.

Source: one-step decomposition of the list interval condition proved here. -/
theorem step (seen : Prop) (P : α → Prop) (x : α) (xs : List α) :
    Residual seen P (x::xs) ↔ (seen → (∃ y ∈ x::xs, P y) → P x) ∧
      Residual (seen ∨ P x) P xs := by
  simp only [Residual,Block,Initial,List.pairwise_cons,List.mem_cons]; grind

private theorem initial_iff (P : α → Prop) (l : List α) : Initial P l ↔
    ∀ j k : Fin l.length, j ≤ k → P (l.get k) → P (l.get j) := by
  rw [Initial,List.pairwise_iff_getElem]; constructor
  · intro h j k le; rcases Nat.lt_or_eq_of_le le with lt|eq
    · exact h j k j.isLt k.isLt lt
    · obtain rfl : j = k := Fin.ext eq; exact id
  · intro h j k hj hk lt; exact h ⟨j,hj⟩ ⟨k,hk⟩ (Nat.le_of_lt lt)

/-- **Agreement with the positional definition of contiguity.** `Block P l` holds exactly when, for
all positions `i ≤ j ≤ k` of `l`, if the entries at `i` and `k` satisfy `P` then so does the entry
at `j`.

Source: positional interval definition, related to `Block` by induction here. -/
theorem block_iff (P : α → Prop) (l : List α) : Block P l ↔
    ∀ i j k : Fin l.length, i ≤ j → j ≤ k → P (l.get i) → P (l.get k) → P (l.get j) := by
  induction l with
  | nil => simp [Block]
  | cons x xs ih =>
    rw [Block,ih,initial_iff]; constructor
    · rintro ⟨tail,first⟩ i j k ij jk hi hk
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact hi
        | succ j =>
          cases k using Fin.cases with
          | zero => exact (Nat.not_succ_le_zero _ jk).elim
          | succ k => exact first hi j k (Fin.succ_le_succ_iff.mp jk) hk
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_succ_le_zero _ ij).elim
        | succ j =>
          cases k using Fin.cases with
          | zero => exact (Nat.not_succ_le_zero _ jk).elim
          | succ k =>
            exact tail i j k (Fin.succ_le_succ_iff.mp ij) (Fin.succ_le_succ_iff.mp jk) hi hk
    · intro all; exact ⟨fun i j k ij jk => all i.succ j.succ k.succ (Fin.succ_le_succ_iff.mpr ij)
          (Fin.succ_le_succ_iff.mpr jk),
        fun hx j k jk => all 0 j.succ k.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr jk) hx⟩

end List.OneBlock
