/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.RE
public import MathlibExt.Computability.KleeneO

/-!
# Computable well-order types and Kleene notations

We use strict comparisons for `Ordinal.type`. On the domain, adjoining equality recovers
non-strict comparison. Since membership in the domain is computable, a comparison procedure
on it can be extended to all pairs of naturals by returning false outside the domain.
-/

namespace KleeneO

/-- **Computable well-order types have Kleene notations.** An ordinal `α` is the order type
of a computable well-order on a computable subset `D` of the natural numbers if and only if
some notation in Kleene's `O` denotes `α`. The strict order on `D` is the restriction of a
computable binary predicate on naturals. The domain may be empty or finite. No uniform
procedure for finding a notation from an index of the order is asserted.

Source: [R. Weisshaar, *Some Results in Computability Theory*
(version 1, §1.2.2, pp. 4–5)][weisshaar2019computability]. -/
theorem_wanted computable_wellOrder_type_iff_exists_denote (α : Ordinal.{0}) :
    (∃ (D : Set ℕ) (r : ℕ → ℕ → Prop),
      ComputablePred (fun n ↦ n ∈ D) ∧ ComputablePred (fun p : ℕ × ℕ ↦ r p.1 p.2) ∧
      ∃ h : IsWellOrder D (Subrel r (· ∈ D)), @Ordinal.type D (Subrel r (· ∈ D)) h = α) ↔
    ∃ a : O, denote a = α

end KleeneO
