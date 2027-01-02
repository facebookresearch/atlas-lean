/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.NA.BuchiMichel

/-!
# Unary coding for Michel's automaton

Coding commutes with a finite prefix and with repetition of a nonempty period.
A loop through an accepting state can be repeated even when the visit is
strictly inside a codeword.
-/

@[expose] public section

namespace Cslib.Automata.NA.Buchi.Michel

open ωSequence ωAcceptor

variable {n : ℕ}

/-- Encode the delimiter by itself and numbered letter `i` by `i.val + 1` zeros
followed by a one. The ternary symbols are `none`, `some false` and `some true`. -/
def code : Option (Fin n) → List (Option Bool)
  | none => [none]
  | some i => List.replicate (i.val + 1) (some false) ++ [some true]

/-- Both the delimiter and each numbered letter consume a positive number of symbols. -/
theorem code_pos (x : Option (Fin n)) : 0 < (code x).length := by
  cases x <;> simp [code]

/-- Unary coding of an infinite word by concatenating its successive letter codes. -/
noncomputable def encodeWord (w : ωSequence (Option (Fin n))) : ωSequence (Option Bool) :=
  (w.map code).flatten

/-- Coding a finite prefix uses list concatenation, by `ωSequence.cons_flatten`. -/
theorem encodeWord_append (u : List (Option (Fin n))) (w : ωSequence (Option (Fin n))) :
    encodeWord (u ++ω w) = u.flatMap code ++ω encodeWord w := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.flatMap_cons, append_append_ωSequence, ← ih, cons_append_ωSequence]
    exact (cons_flatten (ls := (x ::ω (u ++ω w)).map code)
      (fun k => code_pos _)).symm

variable {α : Type*} [Inhabited α]

private theorem repeat_unfold {v : List α} (hv : v ≠ []) :
    v ++ω (const v).flatten = (const v).flatten :=
  cons_flatten (ls := const v) (fun _ => List.length_pos_of_ne_nil hv)

private theorem eq_repeat {v : List α} (hv : v ≠ []) {w : ωSequence α}
    (hw : v ++ω w = w) : w = (const v).flatten := by
  have hpos := List.length_pos_of_ne_nil hv
  apply ωSequence.ext
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [← hw, ← repeat_unfold hv]
    rcases lt_or_ge i v.length with hi | hi
    · rw [get_append_left _ _ _ hi, get_append_left _ _ _ hi]
    · rw [get_append_right' hi, get_append_right' hi]
      exact ih _ (by omega)

/-- Coding an infinite repetition of a nonempty block repeats the coded block. -/
theorem encodeWord_repeat {v : List (Option (Fin n))} (hv : v ≠ []) :
    encodeWord (const v).flatten = (const (v.flatMap code)).flatten := by
  apply eq_repeat
  · obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil hv
    simp [List.flatMap_cons, (List.length_pos_iff.mp (code_pos x))]
  · rw [← encodeWord_append, repeat_unfold hv]

/-- Starting at an initial state, follow a prefix to a loop that visits an accepting
state after reading `a` and returns on `b`. If the loop is nonempty then repeating it
is accepting. Rotate the period to apply `Buchi.lasso_mem_language` at the visit. -/
theorem lasso_of_loop_visit {Q : Type*} {B : Buchi Q α} {s q z : Q} {u a b : List α}
    (hs : s ∈ B.start) (hz : z ∈ B.accept) (hu : B.MTr s u q)
    (ha : B.MTr q a z) (hb : B.MTr z b q) (hne : a ++ b ≠ []) :
    u ++ω (const (a ++ b)).flatten ∈ language B := by
  have hne' : b ++ a ≠ [] := by
    simpa only [ne_eq, List.append_eq_nil_iff, and_comm] using hne
  have rotate : a ++ω (const (b ++ a)).flatten = (const (a ++ b)).flatten := by
    apply eq_repeat hne
    rw [append_append_ωSequence, ← append_append_ωSequence b, repeat_unfold hne']
  rw [← rotate, ← append_append_ωSequence]
  exact lasso_mem_language hs hz (hu.comp _ ha) hne' (hb.comp _ ha)

end Cslib.Automata.NA.Buchi.Michel
