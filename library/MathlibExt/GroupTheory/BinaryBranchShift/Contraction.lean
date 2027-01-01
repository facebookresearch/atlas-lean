/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.WordWeight

/-!
# Deep sections and the difference of two sections

A single induction on weight works for two operations. One takes both
sections separately. The other multiplies the section on sheet one by
the inverse of the section on sheet zero. For reduced spellings with more
than three directed letters the combined weight drops. For smaller
counts an explicit finite list suffices.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter Function

/-- Section at a finite binary vertex in the right action. -/
noncomputable def atVertex : Γ → List Bool → Γ
  | g, [] => g
  | g, i :: v => atVertex (sec g i) v

/-- The image of a concatenation is the image of the prefix followed by the action of its
section on the suffix. -/
theorem act_append (g : Γ) (v w : List Bool) :
    act g (v ++ w) = act g v ++ act (atVertex g v) w := by
  induction v generalizing g with
  | nil => simp [atVertex]
  | cons i v ih => simp [act_cons, atVertex, ih]

/-- Restrict first to a prefix, then to a suffix. -/
theorem atVertex_append (g : Γ) (v w : List Bool) :
    atVertex g (v ++ w) = atVertex (atVertex g v) w := by
  induction v generalizing g with
  | nil => rfl
  | cons i v ih => exact ih _

/-- Section of a product at any vertex. -/
theorem atVertex_mul (g h : Γ) (v : List Bool) :
    atVertex (g * h) v = atVertex g v * atVertex h (act g v) := by
  induction v generalizing g h with
  | nil => simp [atVertex]
  | cons i v ih => rw [atVertex, sec_mul, ih, act_cons, atVertex, atVertex]

/-- Every section of the identity is the identity. -/
@[simp] theorem atVertex_one (v : List Bool) : atVertex 1 v = 1 := by
  induction v <;> simp_all [atVertex]

/-- Binary vertices retain their length. -/
@[simp] theorem act_length (g : Γ) (v : List Bool) : (act g v).length = v.length := by
  induction v generalizing g <;> simp_all [act_cons]

/-- A directed step, a root swap, or the identity. -/
def Small (g : Γ) := ∃ x, g = gen x

/-- Every section of a single letter is again represented by one letter. -/
theorem Small.atVertex {g : Γ} (h : Small g) (v : List Bool) : Small (atVertex g v) := by
  obtain ⟨x, rfl⟩ := h
  induction v generalizing x with
  | nil => exact ⟨x, rfl⟩
  | cons i v ih =>
    rw [BinaryBranchShift.atVertex, sec_gen]
    exact ih _

/-- The quotient of the two sections, with the sheet-one section first. -/
noncomputable def turn (g : Γ) := sec g true * (sec g false)⁻¹

private def step (w : List Letter) :=
  red (parts w true ++ (parts w false).reverse)

private lemma eval_step (w : List Letter) : eval (step w) = turn (eval w) := by
  simp [step, turn, sec_eval]

private def shrink : ℕ → List Letter → Bool
  | 0, w => decide (w.length ≤ 1)
  | n + 1, w => shrink n (red (parts w false)) && shrink n (red (parts w true))

private lemma shrink_sound {n : ℕ} {w : List Letter} (h : shrink n w = true)
    (v : List Bool) (hv : n ≤ v.length) : Small (atVertex (eval w) v) := by
  induction n generalizing v w with
  | zero =>
    apply Small.atVertex
    cases w with
    | nil => exact ⟨idle, gen_idle.symm⟩
    | cons x w =>
      cases w
      · exact ⟨x, rfl⟩
      · simp [shrink] at h
  | succ n ih =>
    cases v with
    | nil => simp at hv
    | cons i v =>
      rw [atVertex, sec_eval, ← eval_red]
      simp only [shrink, Bool.and_eq_true] at h
      apply ih _ v (Nat.le_of_succ_le_succ hv)
      cases i
      · exact h.1
      · exact h.2

private def recurrent (w : List Letter) : Bool :=
  [[], [b], [c, a], [d, a]].contains (step^[6] w)

private lemma short_cases : (tails 3).all (fun w => shrink 3 w && recurrent w) = true := by
  decide +kernel

private def Reaches (g : Γ) : Prop := ∃ n : ℕ, turn^[n] g = 1 ∨ turn^[n] g = gen b

private lemma before {g : Γ} (h : Reaches (turn g)) : Reaches g := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by rw [iterate_succ_apply]; exact h⟩

private lemma short_turn {w : List Letter} (h : recurrent w = true) : Reaches (eval w) := by
  have hb : Reaches (eval [b]) := ⟨0, Or.inr rfl⟩
  have hd : Reaches (eval [d, a]) := by
    apply before
    rw [← eval_step]
    exact hb
  have hc : Reaches (eval [c, a]) := by
    apply before
    rw [← eval_step]
    exact hd
  have aux (n : ℕ) (v : List Letter) (hv : step^[n] v ∈ [[], [b], [c, a], [d, a]]) :
      Reaches (eval v) := by
    induction n generalizing v with
    | zero =>
      simp only [iterate_zero_apply, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact hb
      · exact hc
      · exact hd
    | succ n ih =>
      apply before
      rw [← eval_step]
      rw [iterate_succ_apply] at hv
      exact ih (step v) hv
  unfold recurrent at h
  rw [List.contains_iff_mem] at h
  exact aux 6 w h

private def Contracts (g : Γ) : Prop :=
  ∃ n : ℕ, ∀ v : List Bool, n ≤ v.length → Small (atVertex g v)

private lemma decrease (w : List Letter) (hr : Reduced w)
    (ih : ∀ z, weight z < weight w → Contracts (eval z) ∧ Reaches (eval z)) :
    Contracts (eval w) ∧ Reaches (eval w) := by
  by_cases h : count w ≤ 3
  · have hh := List.all_eq_true.mp short_cases w (hr.mem_tails h)
    obtain ⟨hs, ht⟩ := Bool.and_eq_true _ _ |>.mp hh
    exact ⟨⟨3, shrink_sound hs⟩, short_turn ht⟩
  have hl : mass w < weight w := by have := hr.bound; omega
  unfold mass at hl
  obtain ⟨n, hn⟩ := (ih (parts w false) (by omega)).1
  obtain ⟨m, hm⟩ := (ih (parts w true) (by omega)).1
  constructor
  · refine ⟨max n m + 1, ?_⟩
    rintro (_ | ⟨i, v⟩) hv
    · simp at hv
    rw [atVertex, sec_eval]
    cases i
    · exact hn _ (by simp only [List.length_cons] at hv; omega)
    · exact hm _ (by simp only [List.length_cons] at hv; omega)
  · apply before
    rw [← eval_step]
    apply (ih _ _).2
    unfold step
    refine lt_of_le_of_lt (red_le _).1 ?_
    rw [weight_append, weight_reverse, add_comm]
    exact hl

private lemma both (g : Γ) : Contracts g ∧ Reaches g := by
  have aux (n : ℕ) (w : List Letter) (he : weight w = n) :
      Contracts (eval w) ∧ Reaches (eval w) := by
    induction n using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      rw [← eval_red w]
      exact decrease _ (reduced_red w) fun z hz =>
        ih _ (lt_of_lt_of_le hz ((red_le w).1.trans_eq he)) z rfl
  obtain ⟨w, rfl⟩ := spelling g
  exact aux _ w rfl

/-- All sufficiently deep sections of a given element are single letters
or the identity. -/
theorem contracts (g : Γ) : ∃ n : ℕ, ∀ v : List Bool, n ≤ v.length →
    Small (atVertex g v) := (both g).1

/-- The iterated section quotient reaches the identity or `b`. -/
theorem reaches (g : Γ) : ∃ n : ℕ, turn^[n] g = 1 ∨ turn^[n] g = gen b := (both g).2

end MathlibExt.GroupTheory.BinaryBranchShift
