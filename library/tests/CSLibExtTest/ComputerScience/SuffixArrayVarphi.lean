/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SuffixArrayVarphi

/-!
# Tests for cyclic suffix-array row movement

The text `[2, 1, 2]` has suffix array `[1, 2, 0]`, verified using public
sorting lemmas. These tests apply `varphi_spec` to its bijection and inverse
laws, both predecessor and successor branches, and bounded iterations,
including an interval with a positive lower endpoint.

Source: Travis Gagie, Gonzalo Navarro, Nicola Prezza, *Fully Functional Suffix Trees
and Optimal Text Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020),
SODA (2018), arXiv:1809.02792.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.ComputerScience.SuffixArrayVarphi

open Cslib.Algorithms.Lean.SuffixArray

private def text : List Nat := [2, 1, 2]

private theorem suffixArray_text : suffixArray text = [1, 2, 0] := by
  change ([0, 1] ++ [2]).mergeSort (fun i j => decide (suffix text i ≤ suffix text j)) = _
  rw [List.mergeSort_append _ _ (by decide) (by decide), List.mergeSort_pair,
    ite_eq_right (by decide), List.mergeSort_singleton,
    List.cons_merge_cons_pos _ _ _ (by decide), List.cons_merge_cons_neg _ _ _ (by decide),
    List.merge_right]

private theorem text_length : text.length = 3 := rfl

example : Set.BijOn (varphi text) (Set.Iio 3) (Set.Iio 3) :=
  (varphi_spec text (by decide)).1

example (i : Nat) (hi : i < 3) :
    varphiInverse text (varphi text i) = i ∧ varphi text (varphiInverse text i) = i :=
  (varphi_spec text (by decide)).2.1 i hi

example : varphi text 1 = 0 := by
  simpa [suffixArray_text, text_length] using (varphi_spec text (by decide)).2.2.1 0 (by decide)

example : varphi text 2 = 1 := by
  simpa [suffixArray_text, text_length] using (varphi_spec text (by decide)).2.2.1 1 (by decide)

example : varphi text 0 = 2 := by
  simpa [suffixArray_text, text_length] using (varphi_spec text (by decide)).2.2.1 2 (by decide)

example : varphiInverse text 1 = 2 := by
  simpa [suffixArray_text, text_length] using (varphi_spec text (by decide)).2.2.2.1 0 (by decide)

example : varphiInverse text 2 = 0 := by
  simpa [suffixArray_text, text_length] using (varphi_spec text (by decide)).2.2.2.1 1 (by decide)

example : varphiInverse text 0 = 1 := by
  simpa [suffixArray_text, text_length] using (varphi_spec text (by decide)).2.2.2.1 2 (by decide)

example : (varphi text)^[1] 0 = 2 := by
  simpa [suffixArray_text, text_length] using
    (varphi_spec text (by decide)).2.2.2.2 1 2 1 (by decide) (by decide) (by decide)

example : (varphi text)^[2] 0 = 1 := by
  simpa [suffixArray_text, text_length] using
    (varphi_spec text (by decide)).2.2.2.2 0 2 2 (by decide) (by decide) (by decide)

end CSLibExtTest.ComputerScience.SuffixArrayVarphi
