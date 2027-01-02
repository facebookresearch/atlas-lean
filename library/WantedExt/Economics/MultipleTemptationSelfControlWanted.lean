/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Economics.PositiveStateMaximizerWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Domains.Economics.Preference.UtilityRepresentation
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace MathlibExt.Economics.MultipleTemptationSelfControl

open Convexity ExpectedUtility

open MathlibExt.Economics.PositiveStateMaximizerWanted (LotteryMenu)

def normalizedUtilities (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | (∑ z, u z) = 0 ∧ (∑ z, (u z) ^ 2) = 1}

def HasNoUncertaintyRepresentation {Z : Type*} [Fintype Z]
    (P : Preference (LotteryMenu Z)) : Prop :=
  ∃ (n : ℕ) (v : Z → ℝ) (t : Fin n → Z → ℝ) (V : LotteryMenu Z → ℝ),
    P.Represents V ∧ ∀ A : LotteryMenu Z, ∃ (b : ℝ) (m : Fin n → ℝ),
      IsGreatest ((fun p => expectedUtility v p + ∑ i, expectedUtility (t i) p) '' A.val) b ∧
      (∀ i, IsGreatest (expectedUtility (t i) '' A.val) (m i)) ∧
      V A = b - ∑ i, m i

def HasStateDependentRegretRepresentation {Z : Type*} [Fintype Z]
    (P : Preference (LotteryMenu Z)) : Prop :=
  ∃ (n : ℕ) (u : Fin n → Z → ℝ) (K α : Fin n → ℝ) (V : LotteryMenu Z → ℝ),
    (∀ i, u i ∈ normalizedUtilities Z) ∧
    (∀ i, 0 ≤ K i) ∧ (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
    P.Represents V ∧ ∀ A : LotteryMenu Z, ∃ m : Fin n → ℝ,
      (∀ i, IsGreatest (expectedUtility (u i) '' A.val) (m i)) ∧
      IsGreatest ((fun p => ∑ i, α i *
        (expectedUtility (u i) p - K i * (m i - expectedUtility (u i) p))) '' A.val) (V A)

/-- **Multiple-temptation self-control and state-dependent regret are the same preferences.**
Let `Z` be a finite prize type with at least two elements, and let menus be the nonempty
closed subsets of the lottery simplex `Convexity.StdSimplex ℝ Z`, with its coordinate topology.
Expected utility is `u(p) = ∑ z, p.weights z * u z`, and the normalized utility vectors are
`𝒰 = {u : Z → ℝ | ∑ z, u z = 0 ∧ ∑ z, (u z)^2 = 1}`.

A complete transitive menu preference under which some two menus are not indifferent has a
no-uncertainty representation if and only if it has a state-dependent regret representation.
The former is a function representing the preference of the form
`V(A) = max_{p ∈ A} [v(p) + ∑ i, t_i(p)] - ∑ i, max_{q ∈ A} t_i(q)`,
with finitely many expected-utility functions `v` and `t_i`. The latter is a function
representing the preference of the form
`V(A) = max_{p ∈ A} ∑ i, α_i [u_i(p) - K_i (max_{q ∈ A} u_i(q) - u_i(p))]`,
with finitely many `u_i ∈ 𝒰`, `K_i ≥ 0`, `α_i ≥ 0`, and `∑ i, α_i = 1`.
Here representation means `A ≿ B ↔ V(B) ≤ V(A)`, and each maximum is encoded as an
attained greatest element of the image of the menu. Finite index sets are enumerated by
`Fin n`; the two representations may use different indices, parameters, and value functions.

Source: T. Sarver, *Anticipating regret: why fewer options may be better*, Econometrica
76(2) (2008), 263–305, Section 4.3, Definition 5 and Theorem 7.
https://doi.org/10.1111/j.1468-0262.2008.00834.x -/
public theorem_wanted hasNoUncertaintyRepresentation_iff_hasStateDependentRegretRepresentation
    (Z : Type*) [Fintype Z] (hZ : 2 ≤ Fintype.card Z) (P : Preference (LotteryMenu Z))
    (hNontrivial : ∃ A B : LotteryMenu Z, ¬ P.Indiff A B) :
    HasNoUncertaintyRepresentation P ↔ HasStateDependentRegretRepresentation P

end MathlibExt.Economics.MultipleTemptationSelfControl
