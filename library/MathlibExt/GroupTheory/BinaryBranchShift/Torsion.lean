/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.WordWeight
public import Mathlib.GroupTheory.PGroup

/-!
# Torsion via the two sections

For a root swap, take sections of its square. Each is a product of the
two original sections. On a reduced spelling of length at least two,
if their total weight fails to drop, the two
directed ends can be combined after conjugation.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- Powers of a root fixer still fix the root and restrict to powers on both children. -/
theorem sec_pow {g : Γ} (h : root g false = false) (n : ℕ) (i : Bool) :
    root (g ^ n) i = i ∧ sec (g ^ n) i = sec g i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, root_mul, sec_mul, ih.1, ih.2, root_fix h, pow_succ]
    exact ⟨rfl, rfl⟩

private def Periodic (g : Γ) : Prop := ∃ k : ℕ, g ^ 2 ^ k = 1

private theorem periodic_gen (x : Letter) : Periodic (gen x) := ⟨1, by simp [pow_two]⟩

private theorem periodic_root {g : Γ} (h : root g false = false)
    (hp : ∀ i, Periodic (sec g i)) : Periodic g := by
  obtain ⟨n, hn⟩ := hp false
  obtain ⟨m, hm⟩ := hp true
  refine ⟨n + m, split_ext ((sec_pow h _ false).1.trans (root_one _).symm) ?_⟩
  intro i
  rw [(sec_pow h _ i).2, sec_one]
  cases i
  · rw [pow_add, pow_mul, hn, one_pow]
  · rw [add_comm, pow_add, pow_mul, hm, one_pow]

private theorem periodic_drop {w : List Letter} (hw : mass w < weight w)
    (ih : ∀ v : List Letter, weight v < weight w → Periodic (eval v)) :
    Periodic (eval w) := by
  unfold mass at hw
  cases h : root (eval w) false with
  | false =>
    apply periodic_root h
    intro i
    rw [sec_eval]
    exact ih _ (by cases i <;> omega)
  | true =>
    have he : Periodic (eval w ^ 2) := by
      rw [pow_two]
      apply periodic_root (by rw [root_mul, h, root_flip h]; rfl)
      intro i
      rw [sec_mul, root_flip h, sec_eval, sec_eval, ← eval_append]
      exact ih _ (by rw [weight_append]; cases i <;> simp <;> omega)
    obtain ⟨k, hk⟩ := he
    exact ⟨k + 1, by rw [pow_succ', pow_mul, hk]⟩

private theorem periodic_rotate (x : Letter) (g : Γ) (h : Periodic (g * gen x)) :
    Periodic (gen x * g) := by
  obtain ⟨k, hk⟩ := h
  have h' := congrArg (MulAut.conj (gen x)) hk
  simp only [map_pow, map_one, MulAut.conj_apply, inv_gen, mul_assoc, gen_sq, mul_one] at h'
  exact ⟨k, h'⟩

private theorem periodic_reduced {w : List Letter} (hr : Reduced w)
    (ih : ∀ v : List Letter, weight v < weight w → Periodic (eval v)) :
    Periodic (eval w) := by
  by_cases hc : count w = 0
  · rcases count_zero hc with he | he <;> rw [he]
    · exact ⟨0, by simp⟩
    · exact periodic_gen a
  by_cases hm : mass w < weight w
  · exact periodic_drop hm ih
  cases w with
  | nil => contradiction
  | cons x w =>
    obtain ⟨hx, v, y, hv, hy⟩ := hr.ends (Nat.pos_of_ne_zero hc) (le_of_not_gt hm)
    cases v with
    | nil => exact hv.symm ▸ periodic_gen y
    | cons z v =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hv
      change Periodic (eval (x :: (v ++ [y])))
      rw [eval_cons, eval_append]
      apply periodic_rotate x
      have ht : weight (v ++ push y [x]) < weight (x :: (v ++ [y])) := by
        have hl := push_live hy hx []
        simp at hl ⊢
        omega
      have hh := ih _ ht
      rw [eval_append, eval_push, ← mul_assoc] at hh
      exact hh

/-- Every element of the binary group has order dividing a power of two. -/
theorem torsion : IsPGroup 2 Γ := by
  have h (n : ℕ) (w : List Letter) (hw : weight w = n) : Periodic (eval w) := by
    induction n using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      rw [← eval_red w]
      exact periodic_reduced (reduced_red w) fun v hv =>
        ih _ (lt_of_lt_of_le hv ((red_le w).1.trans_eq hw)) v rfl
  intro g
  obtain ⟨w, rfl⟩ := spelling g
  exact h _ w rfl

end MathlibExt.GroupTheory.BinaryBranchShift
