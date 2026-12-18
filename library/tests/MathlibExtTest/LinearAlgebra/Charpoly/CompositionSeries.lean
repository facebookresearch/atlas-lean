/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Charpoly.CompositionSeries

-- The block-triangular product formula, over a field.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) (f : V →ₗ[K] V) (hf : W ≤ W.comap f) :
    f.charpoly = (f.restrict hf).charpoly * (W.mapQ W f hf).charpoly :=
  LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W f hf

-- The product over the composition factors, for an algebra over a field.
example {K A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] [FiniteDimensional K M]
    (s : CompositionSeries (Submodule A M)) (hs₀ : s.head = ⊥) (hs : s.last = ⊤) (a : A) :
    (DistribSMul.toLinearMap K M a).charpoly =
      ∏ i : Fin s.length, (DistribSMul.toLinearMap K (↥(s i.succ) ⧸
        Submodule.comap (Submodule.subtype (s i.succ)) (s i.castSucc)) a).charpoly :=
  Module.End.charpoly_eq_prod_compositionSeries s hs₀ hs a

-- A submodule over an algebra inherits finite dimension over the base field.
example {K A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] [FiniteDimensional K M] (Q : Submodule A M) :
    FiniteDimensional K Q :=
  inferInstance
