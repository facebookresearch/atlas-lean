/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialKorselt

open Polynomial
open scoped Polynomial

example {K : Type*} [Field K] [Finite K] {f : K[X]} (hf : 0 < f.natDegree)
    (h : ∀ a : K[X], f ∣ a ^ (Nat.card K ^ f.natDegree) - a) : Squarefree f :=
  ((korselt_all_residues_iff hf).mp h).1

#print axioms Polynomial.korselt_all_residues_iff
