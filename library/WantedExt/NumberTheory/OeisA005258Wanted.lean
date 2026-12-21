/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Batteries.Util.ProofWanted

/-!
# OEIS A005258

Source: https://oeis.org/A005258
Attribution: Zhi-Wei Sun (2013); sequence: N. J. A. Sloane.

-/

@[expose] public section
open Polynomial
open scoped Polynomial
namespace MathlibExt.NumberTheory.OeisA005258Wanted
/-- Integer coefficient sums for the Apéry polynomial family. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k
/-- The rational Apéry polynomial with coefficients binomial(n,k)^2 binomial(n+k,k). -/
noncomputable def aperyPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((n.choose k) ^ 2 * ((n + k).choose k) : ℕ) : ℚ) * X ^ k
/-- Irreducibility over the rationals for every positive-index Apéry polynomial. -/
def aperyPolynomialsIrreducible : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n), Irreducible (aperyPoly n)

/-- Irreducibility over the rationals for every positive-index Apéry polynomial.

Moved from `OpenConjectures/NumberTheory/OeisA005258`. -/
public theorem_wanted aperyPolynomialsIrreducible_holds : aperyPolynomialsIrreducible
end MathlibExt.NumberTheory.OeisA005258Wanted
