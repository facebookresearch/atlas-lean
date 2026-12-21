/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasNegativeOffset
import MathlibExt.Combinatorics.Words.DumontThomasRepresentationRange

namespace MetaMathlibExt

-- The Fibonacci substitution has W_min = 00 and W_max = 01 for this seed and period.
private abbrev fibImage (a : Fin 2) : List (Fin 2) := if a = 0 then [0, 1] else [0]

variable {u : ℤ → Fin 2} (hleft : u (-1) = 1) (hright : u 0 = 0)

-- The sign words have zero transitions. The next two words take the short paths
-- 0 → 0 → 1 and 1 → 0 → 0, respectively, without a forbidden initial block.
example : [0] ∈ dumontThomasLanguage fibImage u 2 ∧ [1] ∈ dumontThomasLanguage fibImage u 2 := by
  simp [mem_dumontThomasLanguage, hleft, lastLetterDigits_fibonacci,
    seedAutomaton_zero_cons, seedAutomaton_one_cons, substitutionAutomaton_nil]

include hleft hright in
example : [0, 0, 1] ∈ dumontThomasLanguage fibImage u 2 ∧
    [1, 0, 0] ∈ dumontThomasLanguage fibImage u 2 := by
  constructor <;> apply (mem_dumontThomasLanguage _ _ _ _).mpr <;> refine ⟨⟨1, rfl⟩, ?_, ?_, ?_⟩ <;>
    simp [hleft, hright, lastLetterDigits_fibonacci, seedAutomaton_zero_cons,
      seedAutomaton_one_cons, substitutionAutomaton_cons, substitutionAutomaton_nil, fibImage]

-- Both padded words are accepted by the automaton, but the language rejects their prefixes.
include hleft hright in
example : seedAutomaton fibImage (u (-1)) (u 0) [0, 0, 0] = some 0 ∧
    [0, 0, 0] ∉ dumontThomasLanguage fibImage u 2 ∧
    seedAutomaton fibImage (u (-1)) (u 0) [1, 0, 1] = some 1 ∧
    [1, 0, 1] ∉ dumontThomasLanguage fibImage u 2 := by
  simp [mem_dumontThomasLanguage, hleft, hright, lastLetterDigits_fibonacci,
    seedAutomaton_zero_cons, seedAutomaton_one_cons, substitutionAutomaton_cons,
    substitutionAutomaton_nil, fibImage]

-- These length-five words are accepted, but each begins with its sign's forbidden block.
include hleft hright in
example : seedAutomaton fibImage (u (-1)) (u 0) [0, 0, 0, 1, 0] = some 0 ∧
    [0, 0, 0, 1, 0] ∉ dumontThomasLanguage fibImage u 2 ∧
    seedAutomaton fibImage (u (-1)) (u 0) [1, 0, 1, 0, 1] = some 1 ∧
    [1, 0, 1, 0, 1] ∉ dumontThomasLanguage fibImage u 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hright, seedAutomaton_zero_cons, substitutionAutomaton_cons,
      substitutionAutomaton_nil, fibImage]
  · intro h
    exact ((mem_dumontThomasLanguage _ _ _ _).mp h).2.2.1 (by decide)
  · simp [hleft, seedAutomaton_one_cons, substitutionAutomaton_cons,
      substitutionAutomaton_nil, fibImage]
  · intro h
    have hprefix := ((mem_dumontThomasLanguage _ _ _ _).mp h).2.2.2
    rw [hleft, lastLetterDigits_fibonacci] at hprefix
    exact hprefix (by decide)

-- An accepted word of the wrong length, and a word of the right length with an invalid digit.
include hright in
example : seedAutomaton fibImage (u (-1)) (u 0) [0, 1] = some 1 ∧
    [0, 1] ∉ dumontThomasLanguage fibImage u 2 ∧ [0, 2, 0] ∉ dumontThomasLanguage fibImage u 2 := by
  simp [mem_dumontThomasLanguage, hright, seedAutomaton_zero_cons, substitutionAutomaton_cons,
    substitutionAutomaton_nil, fibImage]

-- Independently build the two-step expansion for 1. It reads the first letter of 01 at
-- the top and the second at the bottom; only the bottom step contributes a word, namely [0].
private theorem fib_rep_one (h : u 0 = 0) : IsDumontThomasRep fibImage u 2 1 [0, 0, 1] := by
  let s : ℕ → List (Fin 2) × Fin 2 := fun i => if i = 0 then ([0], 1) else ([], 0)
  have hadm : IsAdmissibleSequence fibImage s 1 := by
    apply IsAdmissibleSequence.of_prefixes
    intro i hi
    have he : i = 0 := by omega
    subst i
    decide
  have hs : IsLetterAdmissibleSequence fibImage (u 0) s (2 - 1) := by
    rw [h]
    exact IsLetterAdmissibleSequence.of_top_prefix hadm (by decide)
  have hpre : (List.range 1).map (fun j : ℕ => u j) =
      ((List.range 2).reverse.map fun j => morphIterate fibImage j (s j).1).flatten := by
    rw [List.range_one, show (List.range 2).reverse = [1, 0] by decide]
    have h₁ : (s 1).1 = [] := rfl
    have h₀ : (s 0).1 = [0] := rfl
    simp only [List.map_cons, List.map_nil, Nat.cast_zero, h, List.flatten_cons, List.flatten_nil,
      List.append_nil, h₁, h₀, morphIterate_succ_right, morphExtend_nil, morphIterate_zero,
      List.nil_append]
  exact IsDumontThomasRep.of_pos (by decide) (dvd_refl 2) hs (by decide) hpre

-- Clients exercise both implications on nontrivial words.
include hright in
example (hu : IsPeriodicPointWithGrowingSeed fibImage u 2) :
    [0, 0, 1] ∈ dumontThomasLanguage fibImage u 2 :=
  (range_dumontThomasRep fibImage u 2 hu [0, 0, 1]).mp ⟨1, fib_rep_one hright⟩

include hleft in
example (hu : IsPeriodicPointWithGrowingSeed fibImage u 2) :
    ∃ n, IsDumontThomasRep fibImage u 2 n [1, 0, 0] := by
  apply (range_dumontThomasRep fibImage u 2 hu _).mpr
  apply (mem_dumontThomasLanguage _ _ _ _).mpr
  refine ⟨⟨1, rfl⟩, ?_, by decide, ?_⟩
  · simp [hleft, seedAutomaton_one_cons, substitutionAutomaton_cons, substitutionAutomaton_nil,
      fibImage]
  · simpa only [hleft, lastLetterDigits_fibonacci] using
      (by decide : ¬ [1, 0, 1] <+: ([1, 0, 0] : List ℕ))

private theorem fib_extend_cons (a : Fin 2) (w : List (Fin 2)) :
    morphExtend fibImage (a :: w) = fibImage a ++ morphExtend fibImage w := by
  rw [← List.singleton_append, morphExtend_append, morphExtend_singleton]

-- From the left seed 1 the digits 0010 choose the path 1 → 0 → 0 → 1 → 0.
-- Only the third step contributes a prefix, [0], whose one-step image is 01.
include hleft in
example (hu : IsPeriodicPointWithGrowingSeed fibImage u 2) :
    IsDumontThomasRep fibImage u 2 (-3) [1, 0, 0, 1, 0] ∧
      [1, 0, 0, 1, 0] ∈ dumontThomasLanguage fibImage u 2 := by
  constructor
  · let s : ℕ → List (Fin 2) × Fin 2 := fun i => if i = 1 then ([0], 1) else ([], 0)
    have hs : IsLetterAdmissibleSequence fibImage (u (-1)) s (4 - 1) := by
      rw [hleft]
      refine IsLetterAdmissibleSequence.of_top_prefix (IsAdmissibleSequence.of_prefixes ?_)
        (by decide)
      intro i hi
      have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases he with rfl | rfl | rfl <;> decide
    have hnil (j : ℕ) : morphIterate fibImage j [] = [] := by
      induction j with
      | zero => exact morphIterate_zero _ _
      | succ j ih => rw [morphIterate_succ, ih, morphExtend_nil]
    have h₀ : fibImage 0 = [0, 1] := by decide
    have h₁ : fibImage 1 = [0] := by decide
    have hi₁ : morphIterate fibImage 1 [0] = [0, 1] := by
      rw [morphIterate_succ fibImage 0, morphIterate_zero, morphExtend_singleton, h₀]
    have hi₂ : morphIterate fibImage 2 [1] = [0, 1] := by
      rw [morphIterate_succ_right fibImage 1, morphExtend_singleton, h₁, hi₁]
    have hi₄ : morphIterate fibImage 4 [u (-1)] = [0, 1, 0, 0, 1] := by
      rw [hleft, morphIterate_succ fibImage 3, morphIterate_succ fibImage 2, hi₂]
      simp [fib_extend_cons, morphExtend_nil, h₀, h₁]
    have htop : ((List.range 2).map fun t => morphIterate fibImage (2 - 1 - t)
        (s (4 - 1 - t)).1).flatten ++ [(s (4 - 2)).2] ≠ morphIterate fibImage 2 [u (-1)] := by
      rw [hleft, hi₂, show List.range 2 = [0, 1] by decide]
      simp [s, hnil]
    have hpre : ((List.range 4).reverse.map fun j => morphIterate fibImage j (s j).1).flatten =
        [0, 1] := by
      rw [show (List.range 4).reverse = [3, 2, 1, 0] by decide]
      simp [s, hnil, hi₁]
    have hbound : (((List.range 4).reverse.map fun j =>
        morphIterate fibImage j (s j).1).flatten).length + 2 ≤
        (morphIterate fibImage 4 [u (-1)]).length := by
      rw [hpre, hi₄]
      decide
    have h := IsDumontThomasRep.of_neg_offset hu.isTwoSidedPeriodicPoint (by decide) (by decide)
      hs htop hbound
    rw [hpre, hi₄] at h
    exact h
  · apply (mem_dumontThomasLanguage _ _ _ _).mpr
    refine ⟨⟨2, rfl⟩, ?_, by decide, ?_⟩
    · simp [hleft, seedAutomaton_one_cons, substitutionAutomaton_cons, substitutionAutomaton_nil,
        fibImage]
    · simpa only [hleft, lastLetterDigits_fibonacci] using
        (by decide : ¬ [1, 0, 1] <+: ([1, 0, 0, 1, 0] : List ℕ))

end MetaMathlibExt
