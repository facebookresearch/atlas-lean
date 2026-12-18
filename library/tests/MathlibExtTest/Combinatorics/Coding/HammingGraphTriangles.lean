/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HammingGraphTriangles
import Mathlib.Data.Fin.VecNotation

/-!
# Triangles of the three-dimensional binary cube and its square

At strict threshold two, only cube edges are present and no triangle occurs. At threshold three,
only the four antipodal pairs are missing among distinct vertices. Taking three different
antipodal pairs and one vertex from each gives $32$ unordered triangles.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace HammingGraphTrianglesTest

open MathlibExt.Combinatorics.Coding.HammingGraphTriangles
open MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound Finset

/-- **Triangles at two different cube thresholds.**
In binary length three, the graph joining distinct words at distance strictly below three has
$192$ ordered triangles and $32$ unordered ones. If the strict threshold is two, there are none.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91 (diagnostic chosen here). -/
theorem cube_counts : (orderedTriangles (graph 3 3)).card = 192 ∧
    ((graph 3 3).cliqueFinset 3).card = 32 ∧ (orderedTriangles (graph 3 2)).card = 0 := by
  have h : (orderedTriangles (graph 3 3)).card = 192 := by decide +kernel
  refine ⟨h, ?_, by decide +kernel⟩
  rw [card_orderedTriangles_eq_six_mul] at h; omega

-- The exceptional-size bound floor(3r/2) is attained at r=2.
example : let u : Fin 3 → Bool := ![false, false, false]
    let v := ![true, true, false]
    let w := ![false, true, true]
    (u, v, w) ∈ orderedTriangles (graph 3 3) ∧ (exceptions u v w).card = 3 := by decide +kernel

-- The exact multinomial sum counts 24 completions per anchor. The enclosing quaternary
-- radius-three ball has 64 pairs; the support-envelope inequality is not an equality here.
example : (∑ s ∈ triangleTypes 3 3, Nat.factorial 3 /
    ∏ a, ((s : Multiset (Bool × Bool)).count a).factorial) = 24 := by
  have h := exact_count 3 3
  rw [cube_counts.1] at h
  omega

end HammingGraphTrianglesTest
