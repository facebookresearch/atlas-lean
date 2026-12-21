/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ReducedPairSequence

/-! # Tests for the bottom of the reduced homology sequence -/

open AlgebraicTopology CategoryTheory

-- Even for a disconnected ambient space every relative degree-zero class has a reduced lift.
example (P : TopPair.{0}) (h : Nonempty P.snd)
    (c : (relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 0).obj P) :
    ∃ x : reducedSingularHomology AddCommGrpCat (AddCommGrpCat.of ℤ) 0 P.fst,
      singularHomologyPairQuotientMap _ (AddCommGrpCat.of ℤ) P 0
        ((reducedSingularHomologyι _ (AddCommGrpCat.of ℤ) 0).app P.fst x) = c :=
  (reducedSingularHomology_pair_exact P h).2.2.2 c

-- In degree one, forgetting that the boundary has augmentation zero recovers the usual boundary.
example (P : TopPair.{0}) (c : (relativeSingularHomologyFunctor _ (AddCommGrpCat.of ℤ) 1).obj P) :
    (reducedSingularHomologyι _ (AddCommGrpCat.of ℤ) 0).app P.snd
        (reducedRelativeSingularBoundary P 0 c) =
      (relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 0).app P c :=
  ConcreteCategory.congr_hom (reducedRelativeSingularBoundary_comp_ι P 0) c
