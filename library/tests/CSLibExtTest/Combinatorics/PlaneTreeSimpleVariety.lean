/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.PlaneTreeSimpleVariety

/-! # Tests for simple varieties of plane trees -/

namespace PlaneTreeSimpleVarietyTest

open Cslib.Combinatorics.PlaneTreeSimpleVariety Cslib.Algorithms.Lean

/-- Binary trees: one node type of arity $0$ and one of arity $2$. -/
private def binary : NodeTypeCounts where
  count j := if j = 0 ∨ j = 2 then 1 else 0
  one_le_count_zero := by simp

/-- The leaf type $(0, 1)$. -/
private def leafType : NodeType binary := ⟨(0, 1), by simp [binary]⟩

/-- The binary type $(2, 1)$. -/
private def binType : NodeType binary := ⟨(2, 1), by simp [binary]⟩

private def leaf : EulerTourTree.Tree (NodeType binary) := .node leafType []

private def cherry : EulerTourTree.Tree (NodeType binary) := .node binType [leaf, leaf]

private theorem isTyped_leaf : IsTyped binary leaf :=
  .node leafType [] rfl (by simp)

private theorem isTyped_cherry : IsTyped binary cherry :=
  .node binType [leaf, leaf] rfl (by simpa using isTyped_leaf)

/-- The tree with root $(2, 1)$ and two leaves is a typed plane tree. -/
example : TypedPlaneTree binary := ⟨cherry, isTyped_cherry⟩

/-- A leaf type with a child is not typed. -/
example : ¬ IsTyped binary (.node leafType [leaf]) := by
  rintro ⟨_, _, h, _⟩
  simp [NodeType.arity, leafType] at h

/-- The size map of the simple variety is the number of vertices. -/
example (t : TypedPlaneTree binary) :
    (simpleVariety binary).size t = EulerTourTree.Tree.size t.val := rfl

/-- The coefficients of the characteristic series are the counts $a_j$. -/
example (j : ℕ) : PowerSeries.coeff j (characteristicSeries binary) = (binary.count j : ℤ) := by
  simp [characteristicSeries]

/-- The one-vertex tree is $\{0, 2\}$-restricted. -/
example : IsRestricted {0, 2} (.node () []) := .node () [] (by simp) (by simp)

/-- A vertex with one child is not $\{0, 2\}$-restricted. -/
example : ¬ IsRestricted {0, 2} (.node () [.node () []]) := by
  rintro ⟨_, _, h, _⟩
  simp at h

end PlaneTreeSimpleVarietyTest
