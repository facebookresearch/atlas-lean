/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerTransversalTransfer

open Field AlgebraicGeometry BrauerCoefficients BrauerCorestriction

variable {K L : Type} [Field K] [Field L] [Algebra K L] [PerfectField L]
  {σ : L →ₐ[K] SeparableClosure K} (P : FiniteFieldPair K L σ)
  [Fintype (absoluteGaloisGroup K ⧸ fixingSubgroup K L σ)]
  (t s : {t : (absoluteGaloisGroup K ⧸ fixingSubgroup K L σ) → absoluteGaloisGroup K //
    ∀ u, (QuotientGroup.mk (t u) : (absoluteGaloisGroup K ⧸ fixingSubgroup K L σ)) = u})

example {c d : TwoCocycles L} (h : cocycleClass L c = cocycleClass L d) :
    cocycleClass K (transferCocycles P t c) = cocycleClass K (transferCocycles P s d) :=
  (transfer_congr P t h).trans (transfer_independent P s t d)

example (g h : absoluteGaloisGroup K) : transferValue K L σ P t.val t.property 0 g h = 0 := by
  rw [← transfer_value P t, map_zero, inhomogeneousValue_zero]
