/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.EDT0L
public import Mathlib.Computability.ContextFreeGrammar
import CSLibExt.Computability.Languages.ContextFree.Pumping

/-!
# The binary copy language is not context-free

`Cslib.Language.EDT0L.copySystem_not_isContextFree` states that the output language of
`Cslib.Language.EDT0L.copySystem`, which consists of the words `tt` for binary words `t`, is not
context-free.

The proof applies the pumping lemma `Cslib.Language.IsContextFree.pumping` with bound `n` to the
word `0ⁿ1 0ⁿ1 0ⁿ1 0ⁿ1` and removes both pumped factors. If the shortened word were `tt`, then its
letters at positions `i` and `i + |t|` would agree for every `i < |t|`. One position refutes this
in each case: the last letter of the first `t` when the pumping window lies in the first half of
the original word, the second `1` of the original word when the window lies in the second half,
and the first `1` when the window meets both halves.

## Main results

* `Cslib.Language.EDT0L.copySystem_not_isContextFree`: the binary copy language is not
  context-free.

## References

* [L. Ciobanu, V. Diekert and M. Elder, *Solution sets for equations over free groups
  are EDT0L languages* (§1.3, Example 1, p. 5)][ciobanu2015edt0l].
-/

public section

namespace Cslib.Language.EDT0L

/-- The letter at position `i` of the word `0ⁿ1 0ⁿ1 0ⁿ1 0ⁿ1`. -/
private def mark (n i : ℕ) : Bool :=
  decide (i = n ∨ i = 2 * n + 1 ∨ i = 3 * n + 2 ∨ i = 4 * n + 3)

/-- The word `0ⁿ1 0ⁿ1 0ⁿ1 0ⁿ1`, listed by its letters. -/
private def fourBlocks (n : ℕ) : List Bool :=
  (List.range (4 * n + 4)).map (mark n)

private theorem length_fourBlocks (n : ℕ) : (fourBlocks n).length = 4 * n + 4 := by
  simp [fourBlocks]

private theorem getElem?_fourBlocks {n i : ℕ} (hi : i < 4 * n + 4) :
    (fourBlocks n)[i]? = some (mark n i) := by
  simp [fourBlocks, hi]

/-- The word `0ⁿ1 0ⁿ1 0ⁿ1 0ⁿ1` consists of two copies of `0ⁿ1 0ⁿ1`. -/
private theorem fourBlocks_eq_append_self (n : ℕ) :
    ∃ t : List Bool, fourBlocks n = t ++ t := by
  refine ⟨(List.range (2 * n + 2)).map (mark n), ?_⟩
  rw [fourBlocks, show 4 * n + 4 = 2 * n + 2 + (2 * n + 2) by omega, List.range_add,
    List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  simp only [Function.comp_apply, mark, decide_eq_decide]
  omega

/-- Split `0ⁿ1 0ⁿ1 0ⁿ1 0ⁿ1` as `uvxyz` with `vy` nonempty and `|vxy| ≤ n`. Then `uxz` does not
consist of two copies of one word. -/
private theorem not_append_self_of_window {n : ℕ} {u v x y z t : List Bool}
    (hsplit : fourBlocks n = u ++ v ++ x ++ y ++ z) (hne : v ++ y ≠ [])
    (hshort : (v ++ x ++ y).length ≤ n) : u ++ x ++ z ≠ t ++ t := by
  intro ht
  have hpos := List.length_pos_iff.mpr hne
  have hfull := congrArg List.length hsplit
  have hsmall := congrArg List.length ht
  simp only [length_fourBlocks, List.length_append] at hpos hfull hsmall hshort
  -- Before the window the letters are unchanged; after it they are shifted by `|v| + |y|`.
  have hleft {i : ℕ} (hi : i < u.length) : (u ++ x ++ z)[i]? = some (mark n i) := by
    rw [← getElem?_fourBlocks (by omega), hsplit]
    simp only [List.append_assoc, List.getElem?_append_left hi]
  have hright {i : ℕ} (hi : u.length + x.length ≤ i) (hi' : i + v.length + y.length < 4 * n + 4) :
      (u ++ x ++ z)[i]? = some (mark n (i + v.length + y.length)) := by
    rw [← getElem?_fourBlocks hi', hsplit, List.getElem?_append_right (by simpa using hi),
      List.getElem?_append_right (by simp only [List.length_append]; omega)]
    congr 1
    simp only [List.length_append]
    omega
  have hshift {i : ℕ} (hi : i < t.length) : (u ++ x ++ z)[i]? = (u ++ x ++ z)[i + t.length]? := by
    rw [ht, List.getElem?_append_left hi, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel]
  rcases le_or_gt (u ++ v ++ x ++ y).length (2 * n + 2) with h₁ | h₁ <;>
    simp only [List.length_append] at h₁
  · -- The window lies in the first half: compare the last letters of the two copies.
    have h := hshift (i := t.length - 1) (by omega)
    rw [hright (by omega) (by omega), hright (by omega) (by omega)] at h
    simp only [mark, Option.some.injEq, decide_eq_decide] at h
    omega
  rcases le_or_gt (2 * n + 2) u.length with h₂ | h₂
  · -- The window lies in the second half: compare the letter `1` at position `2n + 1`.
    have h := hshift (i := 2 * n + 1 - t.length) (by omega)
    rw [hleft (by omega), hleft (by omega)] at h
    simp only [mark, Option.some.injEq, decide_eq_decide] at h
    omega
  · -- The window meets both halves: compare the letter `1` at position `n`.
    have h := hshift (i := n) (by omega)
    rw [hleft (by omega), hright (by omega) (by omega)] at h
    simp only [mark, Option.some.injEq, decide_eq_decide, true_or, true_iff] at h
    omega

/-- **Target: the binary copy language is not context-free.** No context-free grammar generates
exactly the outputs of the copy system, namely the words $vv$ where $v$ ranges over all
binary words, including the empty word. There is no separator between the copies.

Source: [L. Ciobanu, V. Diekert and M. Elder, *Solution sets for equations over free groups
are EDT0L languages* (§1.3, Example 1, p. 5)][ciobanu2015edt0l]. -/
public theorem copySystem_not_isContextFree : ¬ copySystem.language.IsContextFree := by
  intro hCF
  obtain ⟨n, -, pump⟩ := IsContextFree.pumping hCF
  obtain ⟨u, v, x, y, z, hsplit, hne, hshort, hpump⟩ := pump (fourBlocks n)
    ((mem_copySystem_language_iff _).mpr (fourBlocks_eq_append_self n))
    (by rw [length_fourBlocks]; omega)
  obtain ⟨t, ht⟩ := (mem_copySystem_language_iff _).mp (hpump 0)
  refine not_append_self_of_window hsplit hne hshort (t := t) ?_
  simpa only [List.replicate_zero, List.flatten_nil, List.append_nil] using ht

end Cslib.Language.EDT0L
