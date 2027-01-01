/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.SupportIdealCube.Examples
import Mathlib.Tactic

open Set Function Filter Topology Order Topology.SupportIdealCube
open scoped Topology

namespace SupportIdealCubeTest
variable {A : Type*} {J : Order.Ideal (Set A)}
local notation "X" => {x : A → Bool // x ⁻¹' singleton true ∈ J}

example (D : Set A) : IsCompact (block D) := compact_block D

example (D : Set A) (x : A → Bool) : cut D x ⁻¹' {true} = x ⁻¹' {true} ∩ D := support_cut D x

example (D : Set A) (x : A → Bool) (i : A) (hi : i ∉ D) : cut D x i = false := by simp [cut, hi]

example (D : Set A) (h : D ∈ J) : Continuous (fill D h) := fill_cont D h

example (fin : AdmitsFinite J) : DenseRange (Subtype.val : X → A → Bool) := dense_core fin

example (fin : AdmitsFinite J) : CompactSpace X ↔ univ ∈ J := (compact_criterion fin).2

example (h : ClosedUnderUnions J) (u : ℕ → X) : ∃ D ∈ J, ∀ n, (u n).val ⁻¹' {true} ⊆ D :=
  block_capture h u

example : CountablyCompactSpace X ↔ ClosedUnderUnions J := (union_criterion J).1

example (all : AdmitsCountable J) (f : C(X, ℝ)) : ∃ F : Finset A, ∀ x y : X,
    EqOn x.val y.val F → dist (f x) (f y) < 1 := finite_control all f zero_lt_one

example (all : AdmitsCountable J) (f : C(X, ℚ)) :
    ∃ g : C(A → Bool, ℚ), ∀ x : X, g x.val = f x := by
  obtain ⟨_, _, g, _, e, _⟩ := metric_extension all f; exact ⟨g, e⟩

example (fin : AdmitsFinite J) (bad : ¬ AdmitsCountable J) : ∃ e : ℕ ↪ A, range e ∉ J :=
  missing_range fin bad

example (fin : AdmitsFinite J) (bad : ¬ AdmitsCountable J) : ∃ f : C(X, ℝ), ¬ BddAbove (range f) :=
  (obstructions fin bad).1

example (p : X) : comparison J (stoneCechUnit p) = p.val := unit_value p

example (fin : AdmitsFinite J) : Surjective (comparison J) := (comparison_criterion fin).1

example (all : AdmitsCountable J) : Injective (comparison J) := injective_above all

example (fin : AdmitsFinite J) : IsHomeomorph (comparison J) ↔ AdmitsCountable J :=
  (comparison_criterion fin).2.2

example (fin : AdmitsFinite J) : (∀ f : C(X, ℝ), Bornology.IsBounded (range f)) ↔
    AdmitsCountable J := bounded_criterion fin

example (D : Set A) : D ∈ countableSupports A ↔ D.Countable := Iff.rfl

example : IsHomeomorph (comparison (countableSupports A)) := (sigma_product A).2.1

example : IsHomeomorph (comparison rowIdeal) := separating_example.1

example : ¬ CountablyCompactSpace {x : ℕ × ℝ → Bool // x ⁻¹' {true} ∈ rowIdeal} :=
  separating_example.2.2

end SupportIdealCubeTest
