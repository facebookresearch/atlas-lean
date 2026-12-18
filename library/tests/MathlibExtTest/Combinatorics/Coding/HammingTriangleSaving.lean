/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HammingTriangleSaving

/-!
# A finite triangle saving and strict-cutoff checks

At length $300$, even the conservative shell on $290$ coordinates is sufficient to certify
an improvement by a factor of ten over $N\Delta^2$ for ordered triangles.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace HammingTriangleSavingTest

open MathlibExt.Combinatorics.Coding.HammingTriangleSaving
open MathlibExt.Combinatorics.SimpleGraph.GoodmanTriangleBound

/-- **A tenfold saving at length three hundred.**
For the binary length-$300$ graph joining distinct words at distance below $60$, ten times the
number of ordered triangles is at most $2^{300}\Delta^2$. Here $\Delta$ is the actual maximum
degree of this graph, not the size of an ambient ball with a different cutoff.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.10(3), pp. 90–91 asks for an asymptotic saving.
The finite tenfold bound for ordered triangles at $n=300$ is a diagnostic proved here. -/
theorem tenfold : let G := fifthGraph 300
    10 * (orderedTriangles G).card ≤ 2 ^ 300 * G.maxDegree ^ 2 := by
  intro G
  have ht : (orderedTriangles G).card * 7 ^ 210 ≤ 20 ^ 300 := weighted_count 300 30 (by decide)
  have hd : Nat.choose 290 58 ≤ G.maxDegree := shell_le_degree (b := 29) (by decide) (by decide)
  have hc : 10 * 20 ^ 300 ≤ 2 ^ 300 * Nat.choose 290 58 ^ 2 * 7 ^ 210 := by
    rw [Nat.choose_eq_fast_choose]; decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 7 ^ 210 from Nat.pow_pos (by decide))
  calc
    _ = 10 * ((orderedTriangles G).card * 7 ^ 210) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ ht
    _ ≤ _ := hc
    _ ≤ _ := by gcongr

private def oneBit {n : ℕ} (i : Fin n) (j : Fin n) : Bool := decide (j = i)

-- At length 15, distance two is permitted; the two singleton words and zero form a triangle.
example : ((fun _ ↦ false), oneBit 0, oneBit 1) ∈ orderedTriangles (fifthGraph 15) := by
  rw [mem_orderedTriangles]; change (_ ≠ _ ∧ _ < 3) ∧ (_ ≠ _ ∧ _ < 3) ∧ (_ ≠ _ ∧ _ < 3)
  decide +kernel

-- At length 14 the strict integer cutoff is two, and the same pair is not adjacent.
example : ¬(fifthGraph 14).Adj (oneBit 0) (oneBit 1) := by
  change ¬(_ ≠ _ ∧ hammingDist (oneBit (0 : Fin 14)) (oneBit 1) < 2)
  decide +kernel

end HammingTriangleSavingTest
