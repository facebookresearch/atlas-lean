/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.TateCohomology.LongExactSequence

open CategoryTheory TateCohomology

-- Both statements elaborate.
#check @TateCohomology.exact₂
#check @TateCohomology.longExactSequence

variable {G : Type} [Group G] [Fintype G]

-- For `G`-modules (`R = ℤ`), the long exact sequence gives exactness at `Ĥⁿ(G, C)` and at
-- `Ĥⁿ⁺¹(G, A)`, with the connecting map `δ`.
example {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk _ _ (map_δ hS n)).Exact ∧ (ShortComplex.mk _ _ (δ_map hS n)).Exact :=
  ⟨(longExactSequence hS n).2.1, (longExactSequence hS n).2.2⟩

-- Its first conjunct is the exactness at `Ĥⁿ(G, B)` of `exact₂`, here in degree `-1`.
example {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact) :
    (longExactSequence hS (-1)).1 = exact₂ hS (-1) :=
  rfl
