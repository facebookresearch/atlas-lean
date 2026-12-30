/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DomainNotEmbeddableSkewField
import MathlibExt.Algebra.WordSeries.Division
import MathlibExt.Algebra.WordSeries.Obstruction

open MathlibExt.Algebra.DomainNotEmbeddableSkewFieldKourovka1Problem4Wanted

-- Check the original quantifiers and the two *different* kinds of embedding.
example : ∃ (R : Type) (_ : Ring R), IsDomain R ∧
    (¬ ∃ (D : Type) (_ : DivisionRing D) (f : R →+* D), Function.Injective f) ∧
    ∃ (H : Type) (_ : Group H) (f : nonZeroDivisors R →* H), Function.Injective f :=
  existsDomainGroupEmbeddableNotSkewFieldEmbeddable_holds

-- In particular, no unital map from the witness into a skew field has trivial kernel.
example {D : Type} [DivisionRing D] (f : WordSeries.Series →+* D) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! h
  apply WordSeries.Series.not_injective f
  intro x y hxy
  exact sub_eq_zero.mp (by by_contra hn; exact h _ hn (by rw [map_sub, hxy, sub_self]))
