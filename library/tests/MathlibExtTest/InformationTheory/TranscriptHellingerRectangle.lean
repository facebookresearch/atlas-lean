/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TranscriptHellingerRectangle
import Mathlib.Tactic

open InformationTheory Real

namespace MathlibExtTest.InformationTheory.TranscriptHellingerRectangle

private lemma sum_two_rounds (f : (Fin 2 → Bool × Bool) → ℝ) :
    ∑ w, f w = ∑ x, ∑ y, f ![x, y] := by
  rw [← (finTwoArrowEquiv (Bool × Bool)).symm.sum_comp, Fintype.sum_prod_type]; rfl

private noncomputable abbrev hel (n : ℕ) (P Q : (Fin n → Bool × Bool) → ℝ) : ℝ :=
  ∑ w, (√(P w) - √(Q w)) ^ 2

/-! ### Saturation: four point masses -/

-- One speaker sends the input bit; the second responds to the previous public bit pair.
private abbrev pA : Bool → List (Bool × Bool) → Bool → ℝ := fun i _ x => if x = i then 1 else 0
private abbrev pB : Bool → List (Bool × Bool) → Bool → ℝ :=
  fun j h x => if x = (j ^^ (h.head?.getD (false, false)).1) then 1 else 0

example := transcript_hellinger_rectangle 2 pA pB
  (by intros; simp only [pA]; split <;> norm_num) (by intros; simp only [pB]; split <;> norm_num)
  (by intros; simp [pA]) (by intros; simp [pB])

-- The four transcript laws are distinct point masses, so every distance squared is `2` and the
-- side bound holds with equality.
example : hel 2 (transcriptMass pA pB false false 2 []) (transcriptMass pA pB true true 2 []) = 2 ∧
    hel 2 (transcriptMass pA pB false true 2 []) (transcriptMass pA pB true false 2 []) = 2 ∧
    hel 2 (transcriptMass pA pB false false 2 []) (transcriptMass pA pB true false 2 []) = 2 ∧
    hel 2 (transcriptMass pA pB false true 2 []) (transcriptMass pA pB true true 2 []) = 2 := by
  simp only [hel, sum_two_rounds, Fintype.sum_prod_type, Fintype.univ_bool]
  norm_num [transcriptMass_succ, transcriptMass_zero, Fin.tail, pA, pB]

/-! ### Overlap: noisy first round, echo in the second -/

-- First round: each bit has masses `(1, 0)` on input false and `(9/25, 16/25)` on input true.
-- Second round: the first participant sends false and the second echoes the other's first bit.
private noncomputable abbrev first : Bool → Bool → ℝ := fun i x =>
  if i then (if x then 16/25 else 9/25) else (if x then 0 else 1)
private noncomputable abbrev oA : Bool → List (Bool × Bool) → Bool → ℝ := fun i h x =>
  if h = [] then first i x else if x = false then 1 else 0
private noncomputable abbrev oB : Bool → List (Bool × Bool) → Bool → ℝ := fun j h x =>
  if h = [] then first j x else if x = (h.head?.getD (false, false)).1 then 1 else 0

-- Under inputs `1, 0`, the echo branch has mass `16/25` and the non-echo branch has mass zero.
example : transcriptMass oA oB true false 2 [] ![(true, false), (false, true)] = 16/25 ∧
    transcriptMass oA oB true false 2 [] ![(true, false), (false, false)] = 0 := by
  norm_num [transcriptMass_succ, transcriptMass_zero, Fin.tail, oA, oB, first]

private lemma s9 : √(9/25 : ℝ) = 3/5 := by
  rw [show (9/25 : ℝ) = (3/5)^2 by norm_num, sqrt_sq (by norm_num)]
private lemma s16 : √(16/25 : ℝ) = 4/5 := by
  rw [show (16/25 : ℝ) = (4/5)^2 by norm_num, sqrt_sq (by norm_num)]
private lemma s81 : √(81/625 : ℝ) = 9/25 := by
  rw [show (81/625 : ℝ) = (9/25)^2 by norm_num, sqrt_sq (by norm_num)]
private lemma s144 : √(144/625 : ℝ) = 12/25 := by
  rw [show (144/625 : ℝ) = (12/25)^2 by norm_num, sqrt_sq (by norm_num)]
private lemma s256 : √(256/625 : ℝ) = 16/25 := by
  rw [show (256/625 : ℝ) = (16/25)^2 by norm_num, sqrt_sq (by norm_num)]

-- Both diagonal distances squared are `32/25`; both side distances squared are `4/5`.
example : hel 2 (transcriptMass oA oB false false 2 []) (transcriptMass oA oB true true 2 []) =
      32/25 ∧
    hel 2 (transcriptMass oA oB false true 2 []) (transcriptMass oA oB true false 2 []) = 32/25 ∧
    hel 2 (transcriptMass oA oB false false 2 []) (transcriptMass oA oB true false 2 []) = 4/5 ∧
    hel 2 (transcriptMass oA oB false true 2 []) (transcriptMass oA oB true true 2 []) = 4/5 := by
  simp only [hel, sum_two_rounds, Fintype.sum_prod_type, Fintype.univ_bool]
  norm_num [transcriptMass_succ, transcriptMass_zero, Fin.tail, oA, oB, first,
    s9, s16, s81, s144, s256]

/-! ### Zero rounds -/

-- With no rounds the empty transcript has mass one and every distance is zero.
example (A B : Bool → List (Bool × Bool) → Bool → ℝ) (i j : Bool) :
    transcriptMass A B i j 0 [] Fin.elim0 = 1 := transcriptMass_zero A B i j [] _

example (A B : Bool → List (Bool × Bool) → Bool → ℝ) (i j k l : Bool) :
    hel 0 (transcriptMass A B i j 0 []) (transcriptMass A B k l 0 []) = 0 := by
  simp [hel, transcriptMass_zero]

end MathlibExtTest.InformationTheory.TranscriptHellingerRectangle
