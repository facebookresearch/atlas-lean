/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.Relative

/-! # Relative singular cochains: restriction, pullback, and empty subspace -/

open CategoryTheory Limits Opposite AlgebraicTopology

universe u

variable (G : AddCommGrpCat.{u})

-- An ambient cochain that restricts to zero has a relative lift with exactly that pullback.
example (P : TopPair.{u}) (n : ℕ) (φ : (singularIntegralChainFunctor.obj P.fst).X n ⟶ G)
    (h : (singularIntegralChainFunctor.map P.map).f n ≫ φ = 0) :
    ∃ ψ : ((relativeSingularCochainFunctor G).obj (op P)).X n,
      (relativeSingularChainQuotient _ singularIntegralCoefficients P).f n ≫ ψ = φ := by
  let e := relativeSingularCochainKernelIso G P n
  let y : ((preadditiveYoneda.obj G).map
    ((singularIntegralChainFunctor.map P.map).f n).op).hom.ker := ⟨φ, h⟩
  refine ⟨e.inv y, ?_⟩
  have hy : e.hom (e.inv y) = y := ConcreteCategory.congr_hom e.inv_hom_id y
  exact (relativeSingularCochainKernelIso_hom_val G P n (e.inv y)).symm.trans
    (congrArg Subtype.val hy)

-- A pullback of pairs commutes with relative coboundary, including the first coboundary.
example {P Q : TopPair.{u}} (f : P ⟶ Q) :
    let C := relativeSingularCochainFunctor G
    (C.obj (op Q)).d 0 1 ≫ (C.map f.op).f 1 = (C.map f.op).f 0 ≫ (C.obj (op P)).d 0 1 :=
  ((relativeSingularCochainFunctor G).map f.op).comm 0 1 |>.symm

-- With an empty subspace, the quotient recovers the usual integral-chain Hom cohomology.
noncomputable example (X : TopCat.{u}) (n : ℕ) :
    (relativeSingularCohomologyFunctor G n).obj (op (TopPair.incl.obj X)) ≅
      ((HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G ⋙
        (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
        (op (singularIntegralChainFunctor.obj X))).homology n := by
  have : IsEmpty (TopPair.incl.obj X).snd := inferInstanceAs (IsEmpty PEmpty)
  exact relativeSingularCohomologyEmptyIso G n (TopPair.incl.obj X)
