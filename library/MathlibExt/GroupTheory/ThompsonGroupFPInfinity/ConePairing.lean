/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.ConeChains
import Mathlib.Order.Fin.Tuple

/-!
# Pairing cubes in the inverse positive cone

An upper cube has its first label no larger than any index of its base word.
Deleting that label by the one face prepends it to the base, without any
rewriting. This identifies the paired lower cube and recovers its unique
partner. Other one faces stay upper, and zero faces have shorter bases than
the paired lower cube.
-/

@[expose] public section

open ThompsonPositive

namespace ThompsonCubical

/-- The first direction of an upper cube precedes the base's normal word. -/
def IsUpper {n : ℕ} (c : ConeCell (n + 1)) : Prop := ∀ j ∈ normalForm c.2, c.1 0 ≤ j

/-- Upper cubes matching lower cubes in degree `n`. -/
abbrev Upper (n : ℕ) := {c : ConeCell (n + 1) // IsUpper c}

/-- Degree-`n` basis element paired with an upper `(n+1)`-cube. -/
def pivot {n : ℕ} (u : Upper n) : ConeCell n := coneFace 0 true u.val

private theorem prepend_le {i : ℕ} {l : List ℕ} (h : ∀ j ∈ l, i ≤ j) : prepend i l = i :: l := by
  cases l with
  | nil => rfl
  | cons j l => simp [prepend, h j (by simp)]

/-- The first normal letter of the pivot records the deleted direction. -/
theorem pivot_normal {n : ℕ} (u : Upper n) :
    normalForm (pivot u).2 = u.val.1 0 :: normalForm u.val.2 := by
  change normalForm (gen (u.val.1 0 + 0) * u.val.2) = _
  rw [Nat.add_zero, normalForm_gen_mul, prepend_le u.property]

private theorem pivot_label {n : ℕ} (u : Upper n) (i : Fin n) :
    (pivot u).1 i = u.val.1 i.succ := rfl

/-- An upper cube is uniquely determined by its pivot face. -/
theorem pivot_injective (n : ℕ) : Function.Injective (@pivot n) := by
  intro u v h
  have he := congrArg (fun c : ConeCell n ↦ normalForm c.2) h
  change normalForm (pivot u).2 = normalForm (pivot v).2 at he
  rw [pivot_normal, pivot_normal] at he
  obtain ⟨h₀, htail⟩ := List.cons.inj he
  apply Subtype.ext
  apply Prod.ext
  · ext i
    refine Fin.cases h₀ (fun j ↦ ?_) i
    exact congrArg (fun c : ConeCell n ↦ c.1 j) h
  · simpa only [word_normalForm] using congrArg word htail

/-- A pivot of positive dimension is not itself an upper cube. -/
theorem pivot_not_upper {n : ℕ} (u : Upper (n + 1)) : ¬ IsUpper (pivot u) := by
  intro h
  have hm : u.val.1 0 ∈ normalForm (pivot u).2 := by rw [pivot_normal]; exact List.mem_cons_self
  have bad := h _ hm
  rw [pivot_label] at bad
  exact (not_le_of_gt (u.val.1.strictMono (show (0 : Fin (n + 2)) < (0 : Fin (n + 1)).succ
    from Nat.zero_lt_succ _))) bad

private def consLabel {n : ℕ} (i : ℕ) (σ : Label n) (hi : ∀ j, i < σ j) : Label (n + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons i σ) (Fin.strictMono_cons.mpr ⟨hi, σ.strictMono⟩)

/-- If the base word starts strictly before every leaf label, the cell is a pivot. -/
theorem pivot_from_head {n : ℕ} (c : ConeCell n) {i : ℕ} {l : List ℕ}
    (he : normalForm c.2 = i :: l) (hi : ∀ j, i < c.1 j) : c ∈ Set.range (@pivot n) := by
  have hs := pairwise_normalForm c.2
  rw [he, List.pairwise_cons] at hs
  let τ := consLabel i c.1 hi
  let u : Upper n := ⟨(τ, word l), by
    change ∀ j ∈ normalForm (word l), i ≤ j
    rw [normalForm_word hs.2]
    exact hs.1⟩
  refine ⟨u, Prod.ext ?_ ?_⟩
  · ext j
    change Fin.cons (α := fun _ ↦ ℕ) i (fun k ↦ c.1 k) j.succ = _
    rw [Fin.cons_succ]
  · change gen (i + 0) * word l = c.2
    rw [Nat.add_zero, ← word_cons, ← he, word_normalForm]

/-- Every positive-dimensional cone cube is upper or is the pivot of an upper cube. -/
theorem upper_or_pivot {n : ℕ} (c : ConeCell (n + 1)) :
    IsUpper c ∨ c ∈ Set.range (@pivot (n + 1)) := by
  classical
  by_cases hu : IsUpper c
  · exact .inl hu
  right
  cases he : normalForm c.2 with
  | nil => exact False.elim (hu (by simp [IsUpper, he]))
  | cons i l =>
    have hs := pairwise_normalForm c.2
    rw [he, List.pairwise_cons] at hs
    have hi : i < c.1 0 := by
      by_contra! h
      apply hu
      rw [IsUpper, he, List.forall_mem_cons]
      exact ⟨h, fun j hj ↦ h.trans (hs.1 j hj)⟩
    exact pivot_from_head c he fun j ↦ hi.trans_le (c.1.monotone (Fin.zero_le j))

end ThompsonCubical
