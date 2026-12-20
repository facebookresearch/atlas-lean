/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Cancelling opposite neighbors in a binary word

A bit records the sign of a single free generator. We use the free-group deletion step, not
an equivalence relation permitting insertions. Every step discards one letter of each kind.
In a terminal word all letters agree, so the difference of the original counts specifies
the terminal word completely.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 1, Exercise 28(b), p.
17 (PDF p. 22),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a characterization of equal binary multiplicities by one adjacent
unlike-pair deletion or the empty word. The iterated deletion relation and its normal-form
theorem are developed here. -/

@[expose] public section

namespace BinaryCancellation

/-- **One opposite-bit deletion.** Regard `true` and `false` as the two signs of one generator.
One free reduction then removes a neighboring $01$ or $10$, retaining the rest of the word.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 1, Exercise 28(b), p.
17 (PDF p. 22),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about removing either unlike adjacent pair from a binary word. Its encoding as
a single-generator free-group reduction is defined here. -/
abbrev Step (u v : List Bool) : Prop :=
  FreeGroup.Red.Step (u.map (Prod.mk ())) (v.map (Prod.mk ()))

private theorem project_step {a c : List (Unit × Bool)} (h : FreeGroup.Red.Step a c) :
    ∃ (p s : List Bool) (b : Bool), a.map Prod.snd = p ++ b :: (!b) :: s ∧
      c.map Prod.snd = p ++ s := by
  cases h with
  | @not p s _ b => exact ⟨p.map Prod.snd, s.map Prod.snd, b, by simp, by simp⟩

/-- **The context of a deletion.** A step changes $p\,b\,(\lnot b)\,s$ into $p\,s$ for some bit $b$.
Neither the prefix `p` nor the suffix `s` is restricted.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 1, Exercise 28(b), p.
17 (PDF p. 22),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for an equal-count criterion using one adjacent unlike-pair deletion. The
equivalence with a contextual free-reduction step is proved here. -/
theorem step_iff {u v : List Bool} : Step u v ↔
    ∃ (p s : List Bool) (b : Bool), u = p ++ b :: (!b) :: s ∧ v = p ++ s := by
  constructor
  · intro h
    simpa [List.map_map, Function.comp_def] using project_step h
  · rintro ⟨p, s, b, rfl, rfl⟩
    simp only [Step, List.map_append, List.map_cons]
    exact .not

/-- **Termination of opposite-bit deletion.** The relation from a word to its possible next
words is well-founded in the descending direction: no infinite deletion sequence is possible.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 1, Exercise 28(b), p.
17 (PDF p. 22),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about a single deletion in the equal-count criterion. Well-foundedness of
arbitrary successive unlike-pair deletions is proved here. -/
theorem wellFounded_step : WellFounded (fun v u ↦ Step u v) := by
  apply (measure (List.length (α := Bool))).wf.mono
  intro v u h
  have hl : v.length + 2 = u.length := by simpa using h.length
  change v.length < u.length
  omega

private abbrev excess (w : List Bool) : ℤ := (w.count true : ℤ) - w.count false

private theorem excess_eq {u v : List Bool} (h : Relation.ReflTransGen Step u v) :
    excess u = excess v := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    apply ih.trans
    obtain ⟨p, s, b, rfl, rfl⟩ := step_iff.mp h
    cases b <;> simp [excess] <;> omega

private theorem terminal_chain {w : List Bool} (ht : ∀ v, ¬ Step w v) : w.IsChain Eq := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b p s h
  by_contra hab
  have hb : b = !a := by cases a <;> cases b <;> simp_all
  exact ht (p ++ s) (step_iff.mpr ⟨p, s, a, hb ▸ h, rfl⟩)

private theorem terminal_formula {w : List Bool} (ht : ∀ v, ¬ Step w v) :
    w = List.replicate (excess w).natAbs (decide (0 ≤ excess w)) := by
  have hom : ∃ n b, w = List.replicate n b := by
    cases w with
    | nil => exact ⟨0, false, rfl⟩
    | cons b l =>
      exact ⟨_, b, List.isChain_eq_iff_eq_replicate.mp (terminal_chain ht) b rfl⟩
  obtain ⟨n, b, rfl⟩ := hom
  cases b <;> cases n <;> simp [excess, List.count_replicate] <;> omega

private theorem exists_terminal (w : List Bool) :
    ∃ z, Relation.ReflTransGen Step w z ∧ ∀ v, ¬ Step z v := by
  induction w using wellFounded_step.induction with
  | h w ih =>
    by_cases h : ∃ v, Step w v
    · obtain ⟨v, hv⟩ := h
      obtain ⟨z, hz, ht⟩ := ih v hv
      exact ⟨z, hz.head hv, ht⟩
    · exact ⟨w, .refl, fun v hv ↦ h ⟨v, hv⟩⟩

/-- **Unique terminal word from the count difference.** Let `d` be the count of ones minus
the count of zeros, taken in the integers. A word `z` is reachable by zero or more deletions
and admits no further deletion exactly when it consists of $|d|$ copies of the majority bit:
ones for positive `d`, zeros for negative `d`, and no letters for a tie.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 1, Exercise 28(b), p.
17 (PDF p. 22),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the equal-count criterion after one deletion; it does not describe general
terminal words. The integer count-difference classification is proved here. -/
theorem terminal_iff {w z : List Bool} :
    (Relation.ReflTransGen Step w z ∧ ∀ v, ¬ Step z v) ↔
      let d := (w.count true : ℤ) - w.count false
      z = List.replicate d.natAbs (decide (0 ≤ d)) := by
  change _ ↔ z = List.replicate (excess w).natAbs (decide (0 ≤ excess w))
  have formula {y : List Bool} (hy : Relation.ReflTransGen Step w y) (ht : ∀ v, ¬ Step y v) :
      y = List.replicate (excess w).natAbs (decide (0 ≤ excess w)) :=
    excess_eq hy ▸ terminal_formula ht
  constructor
  · rintro ⟨hy, ht⟩
    exact formula hy ht
  · intro hz
    obtain ⟨y, hy, ht⟩ := exists_terminal w
    exact hz.trans (formula hy ht).symm ▸ ⟨hy, ht⟩

/-- **Erasure detects equal multiplicities.** A binary word can reach the empty word by
zero or more opposite-neighbor deletions exactly when its zero and one counts coincide.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 1, Exercise 28(b), p.
17 (PDF p. 22),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a one-step criterion for equal counts. The characterization by repeated
erasure to the empty word is proved here. -/
theorem reaches_nil_iff (w : List Bool) :
    Relation.ReflTransGen Step w [] ↔ w.count true = w.count false := by
  have ht (v : List Bool) : ¬ Step [] v := FreeGroup.Red.not_step_nil
  have h := terminal_iff (w := w) (z := [])
  simpa [ht, eq_comm (a := []), List.replicate_eq_nil_iff, sub_eq_zero, Int.ofNat_inj] using h

/-- **Single-deletion criterion for equal counts.** A binary word has equally many ones and
zeros exactly when it is empty or deleting one adjacent unlike pair leaves equal counts.
The surrounding pieces need not have equal counts individually.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 1, Exercise 28(b), p.
17 (PDF p. 22),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks the reader to prove the equal-count equivalence for an empty word or the
deletion of one adjacent unlike pair. The proof is supplied here. -/
theorem equal_counts_iff_nil_or_delete (w : List Bool) :
    w.count true = w.count false ↔ w = [] ∨ ∃ (p s : List Bool) (b : Bool),
      w = p ++ b :: (!b) :: s ∧ (p ++ s).count true = (p ++ s).count false := by
  rw [← reaches_nil_iff, Relation.ReflTransGen.cases_head_iff]
  apply or_congr_right
  constructor
  · rintro ⟨v, hv, hnil⟩
    obtain ⟨p, s, b, heq, rfl⟩ := step_iff.mp hv
    exact ⟨p, s, b, heq, (reaches_nil_iff _).mp hnil⟩
  · rintro ⟨p, s, b, heq, h⟩
    exact ⟨p ++ s, step_iff.mpr ⟨p, s, b, heq, rfl⟩, (reaches_nil_iff _).mpr h⟩

end BinaryCancellation
