/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticMonoidFactorizationLengths

open MetaMathlibExt

example (a : noncoprimeMonoid 6) (L M : List (noncoprimeMonoid 6)) (hL : L.prod=a)
    (hM : M.prod=a) (l : ∀ x ∈ L, Irreducible x) (m : ∀ x ∈ M, Irreducible x) :
    L.length=M.length := ((noncoprime_monoid_factorization_length (by decide) a).2 L hL l).trans
      ((noncoprime_monoid_factorization_length (by decide) a).2 M hM m).symm

-- At m=6 the shortest length stays bounded even when the ratio exceeds one hundred.
example : ∃ L M : List (multiplesMonoid 6), L.prod=M.prod ∧ 100*M.length<L.length := by
  obtain ⟨L,M,_,_,h,hr,_⟩ := multiples_monoid_unbounded_elasticity (m := 6) (p := 2) (q := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 100
  exact ⟨L,M,h,hr⟩
