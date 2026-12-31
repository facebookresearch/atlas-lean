/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MulticlassLittlestone

/-!
# Adaptive adversaries against deterministic online learners

Because the learner is deterministic, adaptive adversaries are no stronger than fixed sequences.
An adaptive adversary maps the predictions made so far to the next example, an instance and its
label. Against a deterministic learner its play of $T$ rounds is one sequence of examples with the
same number of mistakes, so when the class realizes the play, its number of mistakes is at most
the supremum over the fixed sequences realized by the class; nonempty fixed sequences are plays of
adversaries that ignore the predictions, so the two suprema agree.

**Setting.** Learners, their mistakes and version spaces are those of `MulticlassLittlestone`. The
adversary sees the predictions of the earlier rounds; since it may encode the learner, it can
compute the current prediction as well.

* `adversaryPlay`, `playExamples`, `playMistakes`: the play, its examples and its mistakes.
* `mistakes_append_singleton`, `playMistakes_adversaryPlay`: the play is one sequence with the same
  number of mistakes.
* `playMistakes_le_iSup`, `iSup_playMistakes_eq`: adaptive adversaries are no stronger than fixed
  sequences, and the two suprema agree.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press (2014), Section 21.1, in substance.
-/

@[expose] public section

namespace Cslib.MachineLearning.Littlestone

open PACLearning

variable {X Y : Type*}

/-- **The play of an adaptive adversary against a deterministic online learner.** An adaptive
adversary maps the list of the learner's predictions so far to the next example, an instance and
its label. In each round the adversary gives the instance, the learner predicts from the earlier
examples and that instance, and the adversary's label is revealed; the play of $T$ rounds is the
list of the triples of instance, prediction and label.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Section 21.1. -/
def adversaryPlay (A : List (X × Y) → X → Y) (adv : List Y → X × Y) : ℕ → List (X × Y × Y)
  | 0 => []
  | T + 1 =>
    (adversaryPlay A adv T) ++
      [((adv ((adversaryPlay A adv T).map fun r => r.2.1)).1,
        A ((adversaryPlay A adv T).map fun r => (r.1, r.2.2))
          (adv ((adversaryPlay A adv T).map fun r => r.2.1)).1,
        (adv ((adversaryPlay A adv T).map fun r => r.2.1)).2)]

/-- **The examples of a play.** The instances and labels of a list of triples of instance,
prediction and label.

Source: introduced here as notation. -/
def playExamples (H : List (X × Y × Y)) : List (X × Y) :=
  H.map fun r => (r.1, r.2.2)

/-- **The mistakes of a play.** The number of triples of instance, prediction and label whose
prediction differs from the label.

Source: introduced here as notation. -/
def playMistakes [DecidableEq Y] (H : List (X × Y × Y)) : ℕ :=
  H.countP fun r => r.2.1 ≠ r.2.2

/-- **The number of mistakes of a deterministic online learner on a sequence followed by one example
is its number on the sequence, plus one when the learner, given the whole sequence, mislabels the
example.**

Source: derived here. -/
theorem mistakes_append_singleton [DecidableEq Y] (A : List (X × Y) → X → Y)
    (S : List (X × Y)) (e : X × Y) :
    mistakes A (S ++ [e]) = mistakes A S + (if A S e.1 = e.2 then 0 else 1) := by
  induction S generalizing A with
  | nil => simp [mistakes_cons, mistakes_nil]
  | cons e' S ih =>
    rw [List.cons_append, mistakes_cons, mistakes_cons, ih]
    omega

/-- **Against a deterministic online learner, the number of mistakes in the play of $T$ rounds of an
adaptive adversary is the number of mistakes of the learner on the sequence of the examples of the
play.**

Source: derived here. -/
theorem playMistakes_adversaryPlay [DecidableEq Y] (A : List (X × Y) → X → Y)
    (adv : List Y → X × Y) (T : ℕ) :
    playMistakes (adversaryPlay A adv T) = mistakes A (playExamples (adversaryPlay A adv T)) := by
  induction T with
  | zero => simp [adversaryPlay, playMistakes, playExamples, mistakes_nil]
  | succ T ih =>
    simp only [adversaryPlay, playExamples, List.map_append, List.map_cons, List.map_nil]
    rw [mistakes_append_singleton, ← playExamples, ← ih, playMistakes, List.countP_append,
      ← playMistakes]
    simp only [playExamples, List.countP_cons, List.countP_nil, decide_not]
    split_ifs <;> simp_all

/-- **Adaptive adversaries are no stronger than fixed sequences: against a deterministic online
learner, the number of mistakes in a play of an adaptive adversary whose examples are realized by
the class is at most the supremum of the number of mistakes over the fixed sequences realized by the
class.**

Source: derived here. -/
theorem playMistakes_le_iSup [DecidableEq Y] {C : ConceptClass X Y} (A : List (X × Y) → X → Y)
    (adv : List Y → X × Y) (T : ℕ)
    (hreal : (versionSpace C (playExamples (adversaryPlay A adv T))).Nonempty) :
    (playMistakes (adversaryPlay A adv T) : ℕ∞) ≤
      ⨆ (S : List (X × Y)) (_ : (versionSpace C S).Nonempty), (mistakes A S : ℕ∞) := by
  rw [playMistakes_adversaryPlay]
  exact le_iSup₂_of_le _ hreal le_rfl

-- The adversary that plays a fixed sequence, after it a fixed example.
private def fixedAdversary (S : List (X × Y)) (e₀ : X × Y) : List Y → X × Y := fun P =>
  S.getD P.length e₀

-- The play of the fixed adversary has the examples of the sequence, and as many predictions.
private theorem adversaryPlay_fixedAdversary (A : List (X × Y) → X → Y) (S : List (X × Y))
    (e₀ : X × Y) : ∀ T, T ≤ S.length →
      playExamples (adversaryPlay A (fixedAdversary S e₀) T) = S.take T ∧
        (adversaryPlay A (fixedAdversary S e₀) T).length = T
  | 0, _ => by simp [adversaryPlay, playExamples]
  | T + 1, hT => by
    obtain ⟨ih, hlen⟩ := adversaryPlay_fixedAdversary A S e₀ T (by omega)
    have hget : S.getD T e₀ = S[T] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : T < S.length)]
      rfl
    refine ⟨?_, ?_⟩
    · simp only [adversaryPlay, playExamples, List.map_append, List.map_cons, List.map_nil,
        fixedAdversary, List.length_map]
      rw [← playExamples, ih, hlen, hget, List.take_add_one, List.getElem?_eq_getElem (by omega)]
      rfl
    · simp [adversaryPlay, hlen]

/-- **Against a deterministic online learner, the supremum of the number of mistakes over the plays
of adaptive adversaries whose examples are realized by the class is the supremum over the fixed
sequences realized by the class.** Nonempty fixed sequences are plays of adversaries that ignore
the predictions, and the empty sequence has no mistake.

Source: derived here. -/
theorem iSup_playMistakes_eq [DecidableEq Y] (C : ConceptClass X Y) (A : List (X × Y) → X → Y) :
    ⨆ (adv : List Y → X × Y) (T : ℕ)
        (_ : (versionSpace C (playExamples (adversaryPlay A adv T))).Nonempty),
        (playMistakes (adversaryPlay A adv T) : ℕ∞) =
      ⨆ (S : List (X × Y)) (_ : (versionSpace C S).Nonempty), (mistakes A S : ℕ∞) := by
  apply le_antisymm
  · exact iSup_le fun adv => iSup₂_le fun T hT => playMistakes_le_iSup A adv T hT
  · refine iSup₂_le fun S hS => ?_
    rcases S with _ | ⟨e₀, S'⟩
    · simp [mistakes_nil]
    · obtain ⟨hex, hlen⟩ := adversaryPlay_fixedAdversary A (e₀ :: S') e₀ (e₀ :: S').length le_rfl
      rw [List.take_length] at hex
      refine le_iSup_of_le (fixedAdversary (e₀ :: S') e₀) (le_iSup₂_of_le (e₀ :: S').length
        (by rw [hex]; exact hS) ?_)
      rw [playMistakes_adversaryPlay, hex]

end Cslib.MachineLearning.Littlestone
