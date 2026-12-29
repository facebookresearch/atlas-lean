/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MinimalSupportDecodingMoves
import Mathlib.Tactic

/-! # Minimal moves for binary decoding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133; §5.5, Problem 5.4(2), pp. 160–161. Vadhan defines Hamming distance and asks about minimum weight for linear codes. The disjoint decomposition and the weight equivalences for minimal members are proved here. -/

open MathlibExt.InformationTheory.MinimalSupportDecodingMoves Finset
open scoped symmDiff
namespace MinimalSupportDecodingMovesTest

-- Two disjoint repetition blocks give codeword supports ∅, 01, 23, and 0123. The largest
-- can improve or tie the score only through its elementary constituents.
private def table : Finset (Finset (Fin 4)) := {∅,{0,1},{2,3},univ}
private def C : Set (Finset (Fin 4)) := (table : Set (Finset (Fin 4)))
private lemma closed : ∀ S ∈ C, ∀ T ∈ C, S ∆ T ∈ C := by
  change ∀ S ∈ table, ∀ T ∈ table, S ∆ T ∈ table; decide +kernel
example : Atom C {0,1} ∧ ¬ Atom C univ := by
  change (_ ∈ table ∧ _ ∧ ∀ T ∈ table, T ⊂ {0,1} → ¬T.Nonempty) ∧
    ¬ (univ ∈ table ∧ _ ∧ ∀ T ∈ table, T ⊂ univ → ¬T.Nonempty)
  decide +kernel
example (w : Fin 4 → ℝ) (h : ∀ S, Atom C S → 0 < ∑ i ∈ S, w i) :
    0 < ∑ i : Fin 4, w i := (optimal C closed w).2.mpr h univ (by change univ ∈ table; decide +kernel) univ_nonempty
end MinimalSupportDecodingMovesTest
