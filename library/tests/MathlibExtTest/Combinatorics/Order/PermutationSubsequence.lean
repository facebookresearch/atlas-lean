/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Order.PermutationSubsequence

namespace MathlibExtTest.PermutationSubsequence

open Equiv Set Function

private theorem widthOne : IsLeast ((Equiv.refl (Fin 3)) '' Ici (1 : Fin 3)) 1 := by
  let σ : Perm (Fin 3) := Equiv.refl (Fin 3)
  let color : Fin 3 → Fin 1 := fun _ => 0
  let p : Fin 1 → Fin 3 := fun _ => 1
  have hp : ∀ a b : Fin 1, a < b → p a < p b := by decide
  have hdec : ∀ a b : Fin 1, a < b → σ (p b) < σ (p a) := by decide
  exact σ.isLeast_image_Ici_of_decreasing_subsequence (color := color) (p := p)
    (fun _ _ _ _ _ hab => hab) (@hp) (@hdec)

private def widthThreePerm : Perm (Fin 5) :=
  Equiv.swap (1 : Fin 5) 3

private theorem widthThree : ((Finset.Ici (3 : Fin 5)).map widthThreePerm.toEmbedding).min'
    (Finset.nonempty_Ici.map) = 1 := by
  let color : Fin 5 → Fin 3 := ![0, 0, 1, 2, 0]
  have hc : ∀ a b : Fin 5, a < b → color a = color b → widthThreePerm a < widthThreePerm b := by
    decide
  have hcover : ∃ color : Fin 5 → Fin 3,
      ∀ c, StrictMonoOn widthThreePerm (color ⁻¹' {c}) :=
    ⟨color, fun _ _ ha _ hb hab => hc _ _ hab (ha.trans hb.symm)⟩
  exact (widthThreePerm.eq_min'_map_Ici_of_decreasing_triple hcover
    (p₁ := 1) (p₂ := 2) (i := 3) (by decide) (by decide) (by decide) (by decide)).symm

private def widthFourPerm : Perm (Fin 6) :=
  (Equiv.swap (1 : Fin 6) 4).trans (Equiv.swap 2 3)

private def widthFourColor : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 0]

private theorem widthFourCover (c : Fin 4) :
    StrictMonoOn widthFourPerm (widthFourColor ⁻¹' {c}) := by
  have hc : ∀ a b : Fin 6,
      a < b → widthFourColor a = widthFourColor b → widthFourPerm a < widthFourPerm b := by decide
  exact fun a ha b hb hab => hc a b hab (ha.trans hb.symm)

private theorem widthFour : IsLeast (widthFourPerm '' Ici 4) 1 := by
  let p : Fin 4 → Fin 6 := ![1, 2, 3, 4]
  have hp : ∀ a b : Fin 4, a < b → p a < p b := by decide
  have hdec : ∀ a b : Fin 4, a < b → widthFourPerm (p b) < widthFourPerm (p a) := by decide
  exact widthFourPerm.isLeast_image_Ici_of_decreasing_subsequence (p := p)
    widthFourCover (@hp) (@hdec)

-- The same four-color cover and a length-three witness leave a smaller value in the suffix.
private theorem shorterWitness : (∀ c, StrictMonoOn widthFourPerm (widthFourColor ⁻¹' {c})) ∧
    (∃ p : Fin 3 → Fin 6, StrictMono p ∧ StrictAnti (widthFourPerm ∘ p) ∧ p (Fin.last 2) = 3) ∧
    ¬ IsLeast (widthFourPerm '' Ici 3) (widthFourPerm 3) := by
  let p : Fin 3 → Fin 6 := ![1, 2, 3]
  have hp : ∀ a b : Fin 3, a < b → p a < p b := by decide
  have hdec : ∀ a b : Fin 3, a < b → widthFourPerm (p b) < widthFourPerm (p a) := by decide
  refine ⟨widthFourCover, ⟨p, @hp, @hdec, rfl⟩, ?_⟩
  exact fun h => (show ¬ widthFourPerm 3 ≤ widthFourPerm 4 by decide) (h.2 ⟨4, by decide, rfl⟩)

end MathlibExtTest.PermutationSubsequence
