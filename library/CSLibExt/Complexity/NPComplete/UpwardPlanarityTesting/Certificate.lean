/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTestingDefs
public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Order

/-!
# Triangular extensions of the active input vertices

The order of the positions orients the edges. Only the labels of arc endpoints have to be
represented, so an instance with many isolated vertices can have a small certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open SimpleGraph.UpwardFaces

/-- At each vertex the strictly lower neighbors are connected by link steps in either
sense whose endpoints are both lower. -/
def LowerLinks {k : ℕ} (F : Fin k → Fin k → Fin k → Prop) : Prop :=
  ∀ x i j, Edge F x i → Edge F x j → i < x → j < x →
    Relation.ReflTransGen (fun u v => u < x ∧ v < x ∧ (F x u v ∨ F x v u)) i j

/-- The input arcs occur in increasing order in a spherical triangular map on at most
`2 * i.2.length + 3` positions, with connected lower links, an outer face containing all
sources and sinks on the support, and distinct labels below `i.1 + 3`. -/
def Extension (i : UpwardPlanarityTestingInstance) : Prop :=
  ∃ k ≤ 2 * i.2.length + 3, ∃ (F : Fin k → Fin k → Fin k → Prop) (o p r : Fin k)
    (label : Fin k → ℕ), Ordered F o p r ∧ LowerLinks F ∧ Function.Injective label ∧
    (∀ x, label x < i.1 + 3) ∧
    ∀ e ∈ i.2, ∃ x y, label x = e.1 ∧ label y = e.2 ∧ x < y ∧ Edge F x y

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
