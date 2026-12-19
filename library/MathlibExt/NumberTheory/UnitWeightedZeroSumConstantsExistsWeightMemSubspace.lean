/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ConsecutiveOrthogonal
public import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
public import MathlibExt.Combinatorics.Additive.DavenportElementaryTwo
public import MathlibExt.Combinatorics.Additive.DavenportModuleProd
public import MathlibExt.NumberTheory.EvenIntersectionSubset
public import MathlibExt.NumberTheory.UnitWeightedZeroSumOfDivPrime
public import MathlibExt.NumberTheory.UnitWeightedZeroSumOfEvenUnits
public import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity
public import MathlibExt.NumberTheory.WeightedZeroSumCosets
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import MathlibExt.Combinatorics.Additive.ConsecutiveIntervalWeights
public import MathlibExt.Combinatorics.Additive.ConsecutiveWeightedZeroSumRingProd
public import MathlibExt.NumberTheory.UnitWeightedConsecutiveExtremalHalves
public import MathlibExt.NumberTheory.ConsecutiveOddWeights
public import MathlibExt.NumberTheory.WeightOrthogonal
public import MathlibExt.NumberTheory.PowerWeightedDavenportPrime
public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsExistsUnitWeightedZeroSumCard
public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsGaoUnitConstantOfEven

/-!
# Fixed-weight vectors in binary subspaces

`MetaMathlibExt.exists_weight_mem_subspace` gives a vector of weight `m` in every
`m`-dimensional binary subspace of length `m + a` when `m` is even and `2 ^ a ≤ m`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Every $m$-dimensional subspace of $\mathbb{Z}_2^{m+a}$ has a vector of weight $m$.** Let
$\mathbb{Z}_2 = \mathbb{Z}/2\mathbb{Z}$ and let $m$ be even with $2^a \le m$. Then every subspace
$W$ of $\mathbb{Z}_2^{m+a}$ of dimension $m$ contains a vector with exactly $m$ coordinates equal
to $1$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 5.7 (`integers-2024-A38-cor-5-7`). -/
public theorem exists_weight_mem_subspace {a m : ℕ} (hme : Even m) (hm : 2 ^ a ≤ m)
    (W : Submodule (ZMod 2) (Fin (m + a) → ZMod 2)) (hW : Module.finrank (ZMod 2) W = m) :
    ∃ v ∈ W, (Finset.univ.filter fun j => v j = 1).card = m
    := by
  by_contra! hav
  have hle : m ≤ m - 1 := (max_finrank_avoiding_weight hme hm).2 ⟨W, hW, hav⟩
  have hpos : 0 < m := (pow_pos (by decide) a).trans_le hm
  omega

end

end MetaMathlibExt
