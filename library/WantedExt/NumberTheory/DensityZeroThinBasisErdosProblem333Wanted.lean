/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Thin bases for sets of density zero (Erdős Problem 333)

Erdős Problem 333: let `A ⊆ ℕ` have density zero. Is there `B` with `A ⊆ B + B` and `|B ∩ {1, …, N}|
= o(N^{1/2})`?
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.DensityZeroThinBasisErdosProblem333
