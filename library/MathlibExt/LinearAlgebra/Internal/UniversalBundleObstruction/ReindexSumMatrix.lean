/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Reindexing matrices over a disjoint sum of finite ordinals
-/

namespace MathlibExt.LinearAlgebra.ExtensionGluingMatrix.Internal

open Matrix

variable {K : Type*} [CommRing K] {m l n : ℕ}

-- Reindexing a square matrix on `Fin m ⊕ Fin l` by `Fin (m + l)`.
abbrev reidx (A : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) K) : Matrix (Fin
    (m + l)) (Fin (m + l)) K :=
  reindex finSumFinEquiv finSumFinEquiv A

end MathlibExt.LinearAlgebra.ExtensionGluingMatrix.Internal
