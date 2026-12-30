/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_LinearMap_sum_roots_charpoly_map_pow_eq_trace_pow.lean`
and
`P2M/Sol/S_LinearMap_sum_roots_charpoly_map_pow_eq_trace_pow.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.TensorProduct.Tower
import MathlibExt.LinearAlgebra.Eigenspace.PolynomialPrimaryMapping

@[expose] public section

open Polynomial

namespace LinearMap

/-- Newton identity form: the sum of the `n`-th powers of the roots of the
characteristic polynomial of `T` (counted with multiplicity, in an algebraic
closure) equals the trace of `T ^ n`. -/
public theorem sum_roots_charpoly_map_pow_eq_trace_pow {L : Type*} [Field L] {V : Type*}
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] (E : Type*) [Field E] [Algebra L E]
    [IsAlgClosed E] (T : V →ₗ[L] V) (n : ℕ) :
    (((T.charpoly).map (algebraMap L E)).roots.map (fun z => z ^ n)).sum =
      algebraMap L E (LinearMap.trace L V (T ^ n)) := by
  rw [← LinearMap.charpoly_baseChange, ← LinearMap.trace_baseChange, LinearMap.baseChange_pow,
    Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply congrArg Multiset.sum
  simpa only [eval_pow, eval_X, map_pow, aeval_X] using
    (Module.End.roots_charpoly_aeval (T.baseChange E) (X ^ n)).symm

end LinearMap
