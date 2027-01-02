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
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Central binomial-cube sums: definitions

The definition used by the statements of `WantedExt.NumberTheory.OeisA79727Wanted`, moved here
unchanged from that module so that their proofs can import it.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA79727Wanted

/-- Σ_{k=0}^{n} C(2k,k)³. -/
def centralBinomialCubeSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k) ^ 3

end MathlibExt.NumberTheory.OeisA79727Wanted
