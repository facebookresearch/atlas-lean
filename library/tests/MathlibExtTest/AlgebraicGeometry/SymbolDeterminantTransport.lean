/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolDeterminantTransport

open CategoryTheory MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants CanonicalKoszulDeterminants

-- The same determinant map carries the adapted and assembled vectors.
example {K : Type} [Field K] [ProjectiveSources K] {C D : Complex K}
    (e : C.cochain ≅ D.cochain) {m : ℕ} {Q : Finset (Fin m) → Complex K}
    (E : SumExactSources K Q) (T : TermAssembly K C Q) (T' : TermAssembly K D Q)
    (A : AdaptedBases K C) (B : FreeSubsetBases K Q)
    (h : ∀ i, LinearMap.det (e.hom.f i ≫ (T'.termIso i).hom ≫ (T.termIso i).inv).hom = 1)
    (x : K) (hx : acyclicTorsion K C A = x • assembledVector K C Q E T B) :
    acyclicTorsion K D (A.transport e) = x • assembledVector K D Q E T' B := by
  rw [← acyclicTorsion_transport e, hx, map_smul, assembledVector_transport e E T T' B h]
