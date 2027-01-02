/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.GoodWord
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tests for first-guarantee scoring

The first column has scores `−1/2, 3/2`, the second `0, 1`. Under the i.i.d. law assigning
`1/4` to `true`, a first-column high letter always passes at threshold `1/2`. After a low
letter, only a second-column high letter passes, exactly at the threshold. The two crossing
masses are therefore `1/4` and `3/16`.
-/

namespace Cslib.Bioinformatics.Motifs.PWM.GoodWordTest

open Finset GoodWord MathlibExt.Probability.FiniteDist

private noncomputable def law (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4

private theorem law_dist : IsDist law := by
  constructor
  · intro b; cases b <;> norm_num [law]
  · norm_num [Fintype.sum_bool, law]

private noncomputable def matrix : Fin 2 → Bool → ℝ :=
  ![fun b => if b then 3 / 2 else -(1 / 2), fun b => if b then 1 else 0]

private theorem sum_one (f : (Fin 1 → Bool) → ℝ) :
    ∑ u, f u = f (fun _ => true) + f (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp f, Fintype.sum_bool]
  rfl

private theorem sum_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ u, f u = f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 => Bool)).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_one, sum_one]
  have hv (b c : Bool) : (Fin.consEquiv (fun _ : Fin 2 => Bool)) (b, fun _ => c) = ![b, c] := by
    funext i; fin_cases i <;> rfl
  simp only [hv]

/-- Direct full-word enumeration, independent of the crossing formula. -/
private theorem directTail : tail law matrix (1 / 2) = 7 / 16 := by
  rw [tail, sum_filter, sum_two]
  norm_num [score, bgLik, Fin.sum_univ_two, Fin.prod_univ_two, matrix, law]

private lemma remFirst : remaining ((0 : Fin 2).castSucc) = univ := by decide
private lemma remMiddle : remaining ((0 : Fin 2).succ) = {1} := by decide
private lemma remBeforeLast : remaining ((1 : Fin 2).castSucc) = {1} := by decide
private lemma remEnd : remaining ((1 : Fin 2).succ) = ∅ := by decide

private lemma minFirst : worst matrix univ = -(1 / 2) := by
  rw [worst, Fin.sum_univ_two]
  norm_num [show (univ : Finset Bool) = {false, true} by decide, matrix, inf'_insert,
    inf'_singleton]

private lemma minLast : worst matrix {1} = 0 := by
  norm_num [worst, show (univ : Finset Bool) = {false, true} by decide, matrix, inf'_insert,
    inf'_singleton]

/-- A first-column high letter guarantees success, even with the worst suffix. -/
example : IsGood matrix (1 / 2) 0 ![true] := by
  unfold IsGood Crosses
  rw [remFirst, remMiddle, minFirst, minLast]
  norm_num [score, matrix]

/-- A mixed word reaches the threshold exactly at full length. The same word with its
letters reversed has already crossed, so it must not be charged at the second column. -/
example : IsGood matrix (1 / 2) 1 ![false, true] ∧ ¬IsGood matrix (1 / 2) 1 ![true, false] := by
  unfold IsGood Crosses
  rw [remBeforeLast, remEnd, minLast]
  change ((score (fun (_ : Fin 1) => matrix 0) (fun _ => false) < _ ∧
    _ ≤ score (fun (_ : Fin 1) => matrix 0) (fun _ => false) + matrix 1 true) ∧
    ¬(score (fun (_ : Fin 1) => matrix 0) (fun _ => true) < _ ∧
    _ ≤ score (fun (_ : Fin 1) => matrix 0) (fun _ => true) + matrix 1 false))
  norm_num [worst, score, matrix]

private theorem massFirst : crossingMass law matrix (1 / 2) 0 = 1 / 4 := by
  classical
  unfold crossingMass
  rw [Fintype.sum_bool]
  let k := (0 : Fin 2).castSucc
  have hs (u : Fin 0 → Bool) : score (Fin.take k k.is_le matrix) u = 0 := by
    change (∑ i : Fin 0, _) = 0
    simp
  have hA : attainable (Fin.take k k.is_le matrix) = {0} := by
    change (univ : Finset (Fin 0 → Bool)).image _ = _
    simp [hs]
  have hQ : scoreMass law (Fin.take k k.is_le matrix) 0 = 1 := by
    unfold scoreMass
    change (∑ u : Fin 0 → Bool with _ = _, bgLik law u) = 1
    simp [hs, bgLik]
  rw [hA]
  unfold Crosses
  rw [remFirst, remMiddle, minFirst, minLast]
  norm_num [sum_filter, matrix, law] at *
  exact hQ

/-- Direct enumeration and the first crossing determine the second contribution. -/
example : crossingMass law matrix (1 / 2) 1 = 3 / 16 := by
  have h := tail_eq_sum_crossingMass law_dist matrix (t := 1 / 2) (by rw [minFirst]; norm_num)
  rw [Fin.sum_univ_two, massFirst, directTail] at h
  linarith

/-- Two distinct mixed words tie at score zero; both contribute. -/
example : scoreMass law (fun (_ : Fin 2) b => if b then 1 else -1) 0 = 3 / 8 := by
  rw [scoreMass, sum_filter, sum_two]
  norm_num [score, bgLik, Fin.sum_univ_two, Fin.prod_univ_two, law]

/-- An attainable high score can have zero probability. -/
example : let W : Fin 1 → Bool → ℝ := fun _ b => if b then 2 else 0
    2 ∈ attainable W ∧ scoreMass (fun b => if b then 0 else 1) W 2 = 0 := by
  dsimp only
  constructor
  · exact mem_image.mpr ⟨fun _ => true, mem_univ _, by simp [score]⟩
  · rw [scoreMass, sum_filter, sum_one]
    norm_num [score, bgLik]

/-- Above the best full score, the tail is empty. -/
example : tail law matrix 3 = 0 := by
  rw [tail, sum_filter, sum_two]
  norm_num [score, Fin.sum_univ_two, matrix]

private abbrev zeroCol : Fin 1 → Bool → ℝ := fun _ _ => 0

/-- Counterexample to the unqualified Lemmas 4–5: at the minimum all words pass but no
positive-length prefix crosses. The proposed sum without the hypothesis really is zero. -/
example : tail law zeroCol 0 = 1 ∧ (∀ w : Fin 1 → Bool, ¬IsGood zeroCol 0 0 w) ∧
    (∑ j, crossingMass law zeroCol 0 j) = 0 := by
  classical
  have hw (J : Finset (Fin 1)) : worst zeroCol J = 0 := by simp [worst]
  refine ⟨tail_eq_one_of_le_worst law_dist (by rw [hw]), ?_, ?_⟩
  · intro w h
    have hlt := h.1
    simp only [hw, sub_zero, score] at hlt
    exact lt_irrefl _ hlt
  · simp [crossingMass, Crosses, hw, attainable, score, sum_filter]

/-- Below the minimum still gives unit tail; the width-zero threshold changes at zero. -/
example : tail law matrix (-1) = 1 ∧ tail law (fun (_ : Fin 0) (_ : Bool) => (0 : ℝ)) 0 = 1 ∧
    tail law (fun (_ : Fin 0) (_ : Bool) => (0 : ℝ)) 1 = 0 := by
  refine ⟨tail_eq_one_of_le_worst law_dist (by rw [minFirst]; norm_num), ?_⟩
  norm_num [tail_empty]

/-- The prefix bound includes zero here although no completion reaches the target singleton:
this distinguishes a necessary lookahead bound from an attainable-score characterization. -/
example : let W : Fin 1 → Bool → ℝ := fun _ b => if b then 2 else 0
    (0 : ℝ) ∈ Set.Icc (1 - best W univ) (1 - worst W univ) ∧
      ∀ w, score W w ≠ 1 := by
  dsimp only
  constructor
  · norm_num [best, worst, show (univ : Finset Bool) = {false, true} by decide,
      inf'_insert, sup'_insert, inf'_singleton, sup'_singleton]
  · intro w
    cases h : w 0 <;> norm_num [score, h]

/-- Swapping the two columns leaves the fiber at `1/2` unchanged, but increases the total
width from `3` to `4` for the target interval `[0,1]`. -/
example : scoreMass law (matrix ∘ Equiv.swap 0 1) (1 / 2) = 3 / 16 ∧
    totalRangeWidth matrix 0 1 = 3 ∧ totalRangeWidth (matrix ∘ Equiv.swap 0 1) 0 1 = 4 := by
  constructor
  · rw [scoreMass_perm, scoreMass, sum_filter, sum_two]
    norm_num [score, bgLik, Fin.sum_univ_two, Fin.prod_univ_two, matrix, law]
  · simp only [totalRangeWidth_eq, Fin.sum_univ_two]
    norm_num [spread, Fintype.oscillation, Function.comp_apply, matrix,
      show (univ : Finset Bool) = {false, true} by decide, sup'_insert, inf'_insert,
      inf'_singleton, sup'_singleton]

/-- Sorting supplies an order satisfying the minimization theorem, including tied spreads. -/
example {m : ℕ} (W : Fin m → Bool → ℝ) (a b : ℝ) (π : Equiv.Perm (Fin m)) :
    let V := W ∘ Tuple.sortDesc (fun i => spread (W i))
    totalRangeWidth V a b ≤ totalRangeWidth (V ∘ π) a b :=
  totalRangeWidth_le_perm _ _ _ (Tuple.antitone_sortDesc (fun i => spread (W i))) _

end Cslib.Bioinformatics.Motifs.PWM.GoodWordTest
