/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JuosanMemNP

/-!
# JUOSAN NP membership tests

The tests decide a `2 × 2` grid forming one territory numbered `2`, a yes-instance (also in an
encoding whose clue number is not canonical), and the same grid numbered `1`, a well-formed
no-instance. From the equivalence in the definition of NP they derive what any certificate bound
and verifier for JUOSAN answer on the noncanonical encoding and on the no-instance; with
`juosan_mem_NP`, some polynomial-time verifier satisfies that equivalence and so gives these
answers. The verifier itself is not evaluated.
-/

namespace CSLibExtTest.Complexity.NPComplete.JuosanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Juosan
open MetaMathlibExt.Complexity.NPComplete.Heyawake (HeyawakeInstance rows cols roomOf WellFormed)

/-- A `2 × 2` grid forming one territory with the number `n`. -/
private abbrev square (n : ℕ) : HeyawakeInstance := ([[0, 0], [0, 0]], [(true, n)])

/-- Every cell of `square n`, and every position outside it, reads territory `0`. -/
private theorem roomOf_square (n r c : ℕ) : roomOf (square n) r c = 0 := by
  change ((List.replicate 2 (List.replicate 2 0)).getD r []).getD c 0 = 0
  by_cases hr : r < 2
  · rw [List.getD_replicate _ hr, List.getD_eq_getElem?_getD,
      List.getElem?_getD_replicate_default_eq]
  · rw [List.getD_eq_default (List.replicate 2 (List.replicate 2 0)) [] (by simp; omega)]
    simp

private theorem wellFormed_square (n : ℕ) : WellFormed (square n) := by
  have h2 : rows (square n) = 2 ∧ cols (square n) = 2 := ⟨rfl, rfl⟩
  refine ⟨by omega, by omega, by simp [cols], by simp, fun k hk => ⟨0, by omega, 0, by omega,
    by rw [roomOf_square]; simp at hk; omega⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [roomOf_square, roomOf_square]⟩

/-- The one territory of `square n` has as many cells with mark `b` as the whole grid. -/
private theorem count_square (n : ℕ) (m : ℕ → ℕ → Bool) (b : Bool) :
    markCount (square n) m 0 b =
      ((Finset.range 2 ×ˢ Finset.range 2).filter fun x => m x.1 x.2 = b).card := by
  unfold markCount
  exact congrArg Finset.card (Finset.filter_congr fun x _ => by simp [roomOf_square])

/-- The two mark counts of `square n` add up to its four cells. -/
private theorem count_square_total (n : ℕ) (m : ℕ → ℕ → Bool) :
    markCount (square n) m 0 true + markCount (square n) m 0 false = 4 := by
  rw [count_square, count_square]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range 2 ×ˢ Finset.range 2)
    (fun x : ℕ × ℕ => m x.1 x.2 = true)
  have he : ((Finset.range 2 ×ˢ Finset.range 2).filter fun x => ¬ m x.1 x.2 = true) =
      (Finset.range 2 ×ˢ Finset.range 2).filter fun x => m x.1 x.2 = false :=
    Finset.filter_congr fun x _ => by simp
  rw [he] at h
  rw [h]
  rfl

/-- The filling `−|` over `|−` has two marks of each kind, so the larger count is `2`. -/
private theorem square_two : juosanDec (bitEncode (square 2)) = true := by
  classical
  simp only [juosanDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨wellFormed_square 2, fun r c => decide (r = c), fun k hk _ => ?_, fun r c hr => ?_,
    fun r c _ hc => ?_⟩
  · obtain rfl : k = 0 := by simpa using hk
    rw [count_square, count_square]
    decide
  · simp [rows] at hr
  · simp [cols] at hc

/-- `square 1` is well formed, but four cells always give one mark kind at least twice, so no
filling has the larger count `1`. -/
private theorem square_one_infeasible : WellFormed (square 1) ∧ ¬ JuosanFeasible (square 1) := by
  refine ⟨wellFormed_square 1, fun hf => ?_⟩
  obtain ⟨m, hnum, -, -⟩ := hf
  have h := hnum 0 (by decide) rfl
  have ht := count_square_total 1 m
  simp only [List.getD_cons_zero] at h
  omega

/-- Hence `square 1` is a no-instance. -/
private theorem square_one : juosanDec (bitEncode (square 1)) = false := by
  simp [juosanDec, bitDecode_bitEncode, square_one_infeasible.2]

/-- The encoding of `square 2` with the clue number `2` written as the noncanonical bit string
`[false]` instead of `[false, true]`. -/
private def squareTwoRaw : List Bool :=
  delimit (bitEncode ([[0, 0], [0, 0]] : List (List ℕ))) ++ delimit (delimit [true] ++ [false])

/-- The noncanonical encoding decodes to `square 2`, so it is a yes-instance too. -/
private theorem squareTwoRaw_yes : juosanDec squareTwoRaw = true := by
  have hdec : bitDecode (α := HeyawakeInstance) squareTwoRaw = some (square 2) := by decide
  simpa only [juosanDec, hdec, bitDecode_bitEncode] using square_two

/-- Any certificate bound `p` and verifier `R` for JUOSAN, in the sense of the definition of NP,
accept some certificate of length at most `p (|x|)` on the noncanonical encoding `x` of
`square 2`, and reject every such certificate on the encoding of `square 1`. -/
private theorem verifier_answers {p : Polynomial ℕ} {R : List Bool × List Bool → Bool}
    (hR : ∀ x, juosanDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) :
    (∃ w : List Bool, w.length ≤ p.eval squareTwoRaw.length ∧ R (squareTwoRaw, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode (square 1)).length →
        R (bitEncode (square 1), w) = false :=
  ⟨(hR _).1 squareTwoRaw_yes, fun w hw => Bool.eq_false_iff.2 fun hr => by
    simpa [square_one] using (hR _).2 ⟨w, hw, hr⟩⟩

/-- There are a certificate bound `p` and a polynomial-time verifier `R` that satisfy the NP
equivalence for JUOSAN (as `juosan_mem_NP` provides), accept some certificate of length at most
`p (|x|)` on the noncanonical encoding `x` of `square 2`, and reject every such certificate on the
encoding of `square 1`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x, juosanDec x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval squareTwoRaw.length ∧ R (squareTwoRaw, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode (square 1)).length →
      R (bitEncode (square 1), w) = false := by
  obtain ⟨p, R, hP, hR⟩ := juosan_mem_NP
  exact ⟨p, R, hP, hR, verifier_answers hR⟩

end CSLibExtTest.Complexity.NPComplete.JuosanMemNP
