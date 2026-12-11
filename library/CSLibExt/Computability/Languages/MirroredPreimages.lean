/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Regularity

/-!
# Inverse images under mirrored concatenation

Appending a letter on the right multiplies the forward word image on the right and the reverse
word image on the left. A finite recognizer can therefore keep both images in a pair of states.
-/

public section

namespace Cslib.Language

open FreeMonoid

variable {α : Type*} {L : Language α}

private theorem regular_mirror_test (hL : L.IsRegular)
    (P : SyntacticMonoid L → SyntacticMonoid L → Prop) :
    Language.IsRegular {w : List α | P (syntacticMorphism L (ofList w))
      (syntacticMorphism L (ofList w.reverse))} := by
  let φ := syntacticMorphism L
  let D : DFA α (SyntacticMonoid L × SyntacticMonoid L) := {
    start := (1, 1)
    step := fun (x, y) a => (x * φ (of a), φ (of a) * y)
    accept := {s | P s.1 s.2} }
  have run (w : List α) : D.eval w = (φ (ofList w), φ (ofList w.reverse)) := by
    induction w using List.reverseRecOn with
    | nil => simp [D]
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, ih]
      change (_, _) = (_, _)
      simp only [List.reverse_append, List.reverse_singleton, FreeMonoid.ofList_append, map_mul]
      rfl
  let _ := finite_syntacticMonoid_of_isRegular hL
  apply _root_.Language.isRegular_iff.mpr
  refine ⟨_, Fintype.ofFinite _, D, ?_⟩
  ext w
  rw [DFA.mem_accepts, run]
  rfl

/-- **Words whose forward mirror lies in a regular language.** If $L$ is regular, then the
words $w$ such that $ww^R\in L$ form a regular language, where $w^R$ is the reversal of $w$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(y), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of the $ww^R$ preimage over a finite alphabet. The
arbitrary-alphabet result is proved here. -/
theorem IsRegular.append_reverse_preimage (hL : L.IsRegular) :
    Language.IsRegular {w : List α | w ++ w.reverse ∈ L} := by
  have h := regular_mirror_test hL (fun x y => x * y ∈ syntacticAccept L)
  refine (congrArg _root_.Language.IsRegular ?_).mpr h
  ext w
  change w ++ w.reverse ∈ L ↔
    syntacticMorphism L (ofList w) * syntacticMorphism L (ofList w.reverse) ∈ syntacticAccept L
  simpa only [FreeMonoid.ofList_append, map_mul, FreeMonoid.toList_ofList] using
    (syntacticMorphism_mem_accept L (ofList (w ++ w.reverse))).symm

/-- **Words whose reverse mirror lies in a regular language.** If $L$ is regular, then the
words $w$ such that $w^Rw\in L$ form a regular language, where $w^R$ is the reversal of $w$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(z), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of the $w^Rw$ preimage over a finite alphabet. The
arbitrary-alphabet result is proved here. -/
theorem IsRegular.reverse_append_preimage (hL : L.IsRegular) :
    Language.IsRegular {w : List α | w.reverse ++ w ∈ L} := by
  have h := regular_mirror_test hL (fun x y => y * x ∈ syntacticAccept L)
  refine (congrArg _root_.Language.IsRegular ?_).mpr h
  ext w
  change w.reverse ++ w ∈ L ↔
    syntacticMorphism L (ofList w.reverse) * syntacticMorphism L (ofList w) ∈ syntacticAccept L
  simpa only [FreeMonoid.ofList_append, map_mul, FreeMonoid.toList_ofList] using
    (syntacticMorphism_mem_accept L (ofList (w.reverse ++ w))).symm

end Cslib.Language
