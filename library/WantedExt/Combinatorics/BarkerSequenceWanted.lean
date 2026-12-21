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

/- The Meta notice covers integration changes; the original notice covers upstream code. -/

module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.List.Basic
public import Batteries.Util.ProofWanted
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Barker sequences

For a binary sequence a of length n, the aperiodic autocorrelation at lag k
is the sum of a_j a_(j+k) over j = 1,…,n−k. A Barker sequence has all nonzero
lags below n of magnitude at most one. Willms, Section 1, starts at n > 1.
This definition also permits lengths zero and one; these satisfy the bound
automatically, and the test module checks equivalence with the restricted claim.
The retrieved paper describes the general length bound as conjectural.
The three concrete example proofs below are retained from the attributed upstream file.

References and upstream attribution:

* https://arxiv.org/abs/2104.00502
* https://doi.org/10.1007/s10623-015-0104-4
* https://en.wikipedia.org/wiki/Barker_code
* https://github.com/google-deepmind/formal-conjectures/blob/2c817e975be7a95478b72a8429155ca568e1a3de/FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean
* Jürgen Willms, A note on Barker sequences of even length, arXiv:2104.00502v1, Section 1.
* https://arxiv.org/abs/2104.00502v1
* https://oeis.org/A091704
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BarkerSequenceWanted

/-- Aperiodic correlation: zip truncates the product sum to the overlap with the k-shift. -/
def aperiodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
  (List.zipWith (fun x y ↦ x * y) a (a.drop k)).sum

/-- A list of ±1 entries whose nontrivial aperiodic correlations have magnitude at most one. -/
def IsBarkerSequence (a : List ℤ) : Prop :=
  (∀ x ∈ a, x = 1 ∨ x = -1) ∧
    ∀ k : ℕ, 0 < k → k < a.length → |aperiodicAutocorrelation a k| ≤ 1

/-- The known length-thirteen Barker sequence (upstream example and proof). -/
theorem isBarkerSequence_length_thirteen :
    IsBarkerSequence [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1] := by
  constructor
  · simp
  · intro k hkpos hklen
    norm_num at hklen
    interval_cases k <;>
      norm_num [aperiodicAutocorrelation] at hkpos ⊢

/-- The list [1,1,1,−1] is a Barker sequence (upstream example and proof). -/
theorem isBarkerSequence_length_four : IsBarkerSequence [1, 1, 1, -1] := by
  constructor
  · simp
  · intro k hkpos hklen
    norm_num at hklen
    interval_cases k <;>
      norm_num [aperiodicAutocorrelation] at hkpos ⊢

/-- The constant length-four list is not Barker (upstream example and proof). -/
theorem not_isBarkerSequence_constant_four : ¬ IsBarkerSequence [1, 1, 1, 1] := by
  intro ha
  have h := ha.2 1 (by norm_num) (by norm_num)
  norm_num [aperiodicAutocorrelation] at h

/-- Every Barker sequence has length at most thirteen. -/
def conjecture : Prop :=
  ∀ a : List ℤ, IsBarkerSequence a → a.length ≤ 13

/-- Every Barker sequence has length at most thirteen.

Moved from `OpenConjectures/Combinatorics/BarkerSequence`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.BarkerSequenceWanted
