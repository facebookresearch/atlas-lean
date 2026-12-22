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
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Batteries.Util.ProofWanted

/-!
# OEIS A115257

Source: https://oeis.org/A115257
Attribution: Zhi-Wei Sun (2013); sequence: Paul Barry.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA115257Wanted
/-- Sum squared central binomial coefficients from degree zero through the given index. -/
def a (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum (fun k => (Nat.centralBinom k) ^ 2)
/-- The polynomial `∑_{k=0}^{n} binomial(2k, k)^2 X^k` in `ℚ[X]`
(`Nat.centralBinom k = (2k).choose k`). -/
noncomputable def polyP (n : ℕ) : Polynomial ℚ :=
  (Finset.range (n + 1)).sum
    (fun k => Polynomial.C ((Nat.centralBinom k : ℚ) ^ 2) * Polynomial.X ^ k)
/-- The polynomial `∑_{k=0}^{n} (binomial(2k, k)^2 / (k + 1)) X^k` in `ℚ[X]`, the division taken in
`ℚ`. -/
noncomputable def polyQ (n : ℕ) : Polynomial ℚ :=
  (Finset.range (n + 1)).sum
    (fun k => Polynomial.C (((Nat.centralBinom k : ℚ) ^ 2) / (k + 1 : ℚ)) *
      Polynomial.X ^ k)
/-- For every `n ≥ 1`, `polyP n = ∑_{k=0}^{n} binomial(2k, k)^2 X^k` is irreducible in `ℚ[X]`: the
first family in Zhi-Wei Sun's conjecture (OEIS A115257, Mar 23 2013). -/
def centralBinomialPIrreducible : Prop :=
  ∀ n : ℕ, 1 ≤ n → Irreducible (polyP n)

/-- For every `n ≥ 1`, `polyP n = ∑_{k=0}^{n} binomial(2k, k)^2 X^k` is irreducible in `ℚ[X]`: the
first family in Zhi-Wei Sun's conjecture (OEIS A115257, Mar 23 2013).

Moved from `OpenConjectures/NumberTheory/OeisA115257`. -/
public theorem_wanted centralBinomialPIrreducible_holds : centralBinomialPIrreducible

/-- For every `n ≥ 1`, `polyQ n = ∑_{k=0}^{n} binomial(2k, k)^2 X^k / (k + 1)` is irreducible in
`ℚ[X]`: the second family in Zhi-Wei Sun's conjecture (OEIS A115257, Mar 23 2013). -/
def centralBinomialQIrreducible : Prop :=
  ∀ n : ℕ, 1 ≤ n → Irreducible (polyQ n)

/-- For every `n ≥ 1`, `polyQ n = ∑_{k=0}^{n} binomial(2k, k)^2 X^k / (k + 1)` is irreducible in
`ℚ[X]`: the second family in Zhi-Wei Sun's conjecture (OEIS A115257, Mar 23 2013).

Moved from `OpenConjectures/NumberTheory/OeisA115257`. -/
public theorem_wanted centralBinomialQIrreducible_holds : centralBinomialQIrreducible
end MathlibExt.NumberTheory.OeisA115257Wanted
