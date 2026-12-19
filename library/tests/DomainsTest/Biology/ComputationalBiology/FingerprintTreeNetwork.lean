/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.FingerprintTreeNetwork

@[expose] public section

/-!
# Tests for covariance-matched joint tables on a fingerprint tree network

* The entry `q₁₁` of the clamped table from the definition, in each regime of the clamp:

| `p` | `p'` | `c` | `c + p p'` | `q₁₁` | covariance `q₁₁ - p p'` |
|---|---|---|---|---|---|
| `1/2` | `1/2` | `1/10` | `7/20` | `7/20`, the target | `1/10` |
| `1/2` | `1/2` | `1` | `5/4` | `1/2 = min p p'` | `1/4` |
| `1/2` | `1/2` | `-1` | `-3/4` | `0` | `-1/4` |
| `9/10` | `4/5` | `-1` | `-7/25` | `7/10 = p + p' - 1` | `-1/50` |
| `0` | `3/5` | `1` | `1` | `0` | `0` |

* The unclamped table for `p = p' = 1/2` and `c = 1`, with `q₁₁ = 5/4`, is no pair table, and the
  clamped one is; pair tables as couplings of the two fair weight vectors, both ways; the
  closest-covariance clause against the independent table, and the exact match for `c = 1/10`, from
  `clamped_pair_tables`; the validity also from the stating theorem, at universe `0` for its network
  part; and one degree of freedom, a unique table with prescribed sums for a given `q₁₁`.
* A network of two properties `X₀ → X₁` whose root is never present (`p₀ = 0`): its joint law
  vanishes where `x₀ = 1`, through a quotient `0 / 0`, sums to `1`, and gives `X₁` its marginal.
-/

open Domains.Biology.ComputationalBiology.FingerprintTreeNetwork InformationTheory Finset

namespace DomainsTest.Biology.ComputationalBiology.FingerprintTreeNetwork

/-! ### The clamp -/

example : clampedTable (1 / 2) (1 / 2) (1 / 10) true true = 7 / 20 := by
  norm_num [clampedTable]
example : clampedTable (1 / 2) (1 / 2) 1 true true = 1 / 2 := by
  norm_num [clampedTable]
example : clampedTable (1 / 2) (1 / 2) (-1) true true = 0 := by
  norm_num [clampedTable]
example : clampedTable (9 / 10) (4 / 5) (-1) true true = 7 / 10 := by
  norm_num [clampedTable]
example : clampedTable 0 (3 / 5) 1 true true = 0 := by
  norm_num [clampedTable]

/-- The other entries for `p = 9/10`, `p' = 4/5`, `c = -1`: `q₁₀ = 1/5`, `q₀₁ = 1/10`,
`q₀₀ = 0`. -/
example : clampedTable (9 / 10) (4 / 5) (-1) true false = 1 / 5 ∧
    clampedTable (9 / 10) (4 / 5) (-1) false true = 1 / 10 ∧
    clampedTable (9 / 10) (4 / 5) (-1) false false = 0 := by
  norm_num [clampedTable]

/-! ### Pair tables -/

/-- The table that solves Eqs. (4) and (5) for `p = p' = 1/2` and `c = 1` has `q₁₁ = 5/4`. -/
noncomputable def unclamped : Bool → Bool → ℝ
  | true, true => 5 / 4
  | true, false => -3 / 4
  | false, true => -3 / 4
  | false, false => 5 / 4

example : ¬ IsPairTable (1 / 2) (1 / 2) unclamped := by
  rintro ⟨h, -⟩
  have := (h true true).2
  norm_num [unclamped] at this

/-- The independent table with marginals `1/2` and `1/2`. -/
noncomputable def independent : Bool → Bool → ℝ := fun _ _ ↦ 1 / 4

theorem isPairTable_independent : IsPairTable (1 / 2) (1 / 2) independent := by
  refine ⟨fun a b ↦ ?_, ?_, ?_, ?_⟩ <;> norm_num [independent]

example : IsPairTable (1 / 2) (1 / 2) (clampedTable (1 / 2) (1 / 2) 1) :=
  (clamped_pair_tables (c := 1) (by norm_num) (by norm_num)).2.2.1

/-- The same from the stating theorem, whose network part fixes a universe. -/
example : IsPairTable (1 / 2) (1 / 2) (clampedTable (1 / 2) (1 / 2) 1) :=
  (covariance_matched_joint_tables.{0}.1 _ _ _ (by norm_num) (by norm_num)).2.2.1

/-- One degree of freedom: exactly one table with sum `1` and marginal sums `1/2` has
`q₁₁ = 7/20`. -/
example : ∃! q : Bool → Bool → ℝ, (∑ a, ∑ b, q a b = 1 ∧ q true true + q true false = 1 / 2 ∧
    q true true + q false true = 1 / 2) ∧ q true true = 7 / 20 :=
  (clamped_pair_tables (c := 0) (by norm_num) (by norm_num)).1 _

/-- The clamped table for `p = p' = 1/2` and `c = 1` is a coupling of the two fair weight
vectors. -/
example : MathlibExt.Probability.FiniteTransport.IsCoupling
    (fun b ↦ if b then (1 / 2 : ℝ) else 1 - 1 / 2) (fun b ↦ if b then (1 / 2 : ℝ) else 1 - 1 / 2)
    (clampedTable (1 / 2) (1 / 2) 1) :=
  (isPairTable_iff_isCoupling _ _ _).mp
    (clamped_pair_tables (c := 1) (by norm_num) (by norm_num)).2.2.1

/-- A coupling of the two fair weight vectors, the independent table, is a pair table. -/
example : IsPairTable (1 / 2) (1 / 2) independent :=
  (isPairTable_iff_isCoupling _ _ _).mpr
    ⟨fun _ _ ↦ by norm_num [independent], fun a ↦ by cases a <;> norm_num [independent],
      fun b ↦ by cases b <;> norm_num [independent]⟩

/-- The clamped covariance `1/4` is closer to the target `1` than the independent table's `0`. -/
example : |clampedTable (1 / 2) (1 / 2) 1 true true - 1 / 2 * (1 / 2) - 1| ≤
    |independent true true - 1 / 2 * (1 / 2) - 1| :=
  (clamped_pair_tables (by norm_num) (by norm_num)).2.2.2.2.2.1 _ isPairTable_independent

/-- The target covariance `1/10` is met, as the table with `q₁₁ = 7/20` shows it can be. -/
example : clampedTable (1 / 2) (1 / 2) (1 / 10) true true - 1 / 2 * (1 / 2) = 1 / 10 := by
  refine (clamped_pair_tables (by norm_num) (by norm_num)).2.2.2.2.2.2
    ⟨clampedTable (1 / 2) (1 / 2) (1 / 10), ?_, ?_⟩
  · exact (clamped_pair_tables (by norm_num) (by norm_num)).2.2.1
  · norm_num [clampedTable]

/-! ### A network whose root is never present -/

/-- The tree `X₀ → X₁`. -/
def edge : DependenceForest (Fin 2) where
  parent i := if i = 0 then none else some 0
  rank i := i.val
  rank_lt i j h := by
    split_ifs at h with h0
    cases h
    exact Nat.pos_of_ne_zero fun h' ↦ h0 (Fin.ext h')

theorem edge_root : edge.parent 0 = none := rfl

theorem edge_only_root (i : Fin 2) (h : edge.parent i = none) : i = 0 := by
  by_contra hi
  simp [edge, hi] at h

/-- `p₀ = 0` and `p₁ = 3/5`. -/
noncomputable def marginals : Fin 2 → ℝ := ![0, 3 / 5]

theorem marginals_mem (i : Fin 2) : marginals i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [marginals]

/-- At `x = (1, 1)` the factors are `p₀ = 0` and `q₁₁ / p₀ = 0 / 0 = 0`. -/
example : jointLaw edge marginals (fun _ _ ↦ 1) ![true, true] = 0 := by
  norm_num [jointLaw, DependenceForest.tableLaw, edge, marginals, clampedTable]

example : ∑ x, jointLaw edge marginals (fun _ _ ↦ 1) x = 1 :=
  (covariance_matched_joint_tables.2 edge 0 edge_root edge_only_root marginals marginals_mem
    _).2.1

example : ∑ x with x 1 = true, jointLaw edge marginals (fun _ _ ↦ 1) x = 3 / 5 := by
  rw [(covariance_matched_joint_tables.2 edge 0 edge_root edge_only_root marginals marginals_mem
    _).2.2.1 1 true]
  norm_num [marginals]

end DomainsTest.Biology.ComputationalBiology.FingerprintTreeNetwork
