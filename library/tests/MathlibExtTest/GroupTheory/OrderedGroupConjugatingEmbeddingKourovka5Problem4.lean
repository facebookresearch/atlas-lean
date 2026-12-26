/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Group.Synonym
import Mathlib.Order.Prod.Lex.Basic
import MathlibExt.GroupTheory.OrderedGroupThreeClassesEmbeddingKourovka11Problem68
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

open MathlibExt.GroupTheory
open MathlibExt.GroupTheory.OrderedGroupConjugatingEmbeddingKourovka5Problem4Wanted

example : ¬ positiveElementsConjugateInExtension := positiveElementsConjugateInExtension_refuted

-- Use the actual dilation from the square-root obstruction. Check its square in the
-- lexicographic overgroup and compute what a putative conjugator would do in any overgroup.
example : ∃ (G : Type) (_ : Group G) (_ : LinearOrder G) (_ : MulLeftMono G) (_ : MulRightMono G)
    (d : G), 1 < d ^ 2 ∧ 1 < d ∧ ¬ IsSquare (toLex (d, 1) : G ×ₗ G) ∧
      ∀ (H : Type) [Group H] [LinearOrder H] [MulLeftMono H] [MulRightMono H]
        (f : G →* H), StrictMono f → ¬ IsConj (f (d ^ 2)) (f d) := by
  obtain ⟨G, _, _, _, _, d, hd, hroot⟩ := exists_positive_not_isSquare_in_ordered_extension
  refine ⟨G, ‹_›, ‹_›, ‹_›, ‹_›, d, one_lt_pow' hd (k := 2) (by decide), hd, ?_, ?_⟩
  · intro hsq
    obtain ⟨s, hs⟩ := hsq.exists_mul_self
    apply hroot G (MonoidHom.id G) Function.injective_id
    exact (isSquare_iff_exists_mul_self _).mpr
      ⟨(ofLex s).1, congrArg (fun p : G ×ₗ G => (ofLex p).1) hs⟩
  · intro H _ _ _ _ f hf hc
    obtain ⟨c, hc⟩ := isConj_iff.mp hc
    apply hroot H f hf.injective
    refine (isSquare_iff_exists_mul_self _).mpr ⟨c * f d * c⁻¹, ?_⟩
    calc
      f d = c * f (d ^ 2) * c⁻¹ := hc.symm
      _ = _ := by rw [map_pow, pow_two]; simp [mul_assoc]
