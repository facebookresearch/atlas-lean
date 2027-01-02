/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolKoszulSheaves

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open DeligneSymbolModels CanonicalKoszulDeterminants

variable {X : Scheme.{0}} {m : ℕ} {N : Fin m → X.Modules} {s : ∀ i, Γ(N i, ⊤)}
  (A B : FullSectionKoszul N s)

-- The empty tensor contributes the unit, so the first insertion is also determined.
example (j : Fin m) : A.insertion ∅ j (by simp) = B.insertion ∅ j (by simp) :=
  A.insertion_eq B _ _ _

-- Composing two comparisons still fixes each original summand.
example (C : FullSectionKoszul N s) (t : Finset (Fin m)) :
    A.toKoszulSubsetTerms.inclusion t ≫
      ((A.comparison B).hom ≫ (B.comparison C).hom).f (subsetDegree t) =
        C.toKoszulSubsetTerms.inclusion t := by
  rw [HomologicalComplex.comp_f, ← Category.assoc, A.inclusion_comparison, B.inclusion_comparison]
