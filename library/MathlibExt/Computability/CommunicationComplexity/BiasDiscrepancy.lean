/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Minimax
public import MathlibExt.Computability.CommunicationComplexity.Discrepancy

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Convexity Discrepancy

/-- **Discrepancy from bias.** Let $S$ be a set of input pairs of a Boolean function $g$, drawn
from a finite joint distribution $\mu$. If some bit accounts for at least a $1-\varepsilon$
fraction of the mass of $S$, the absolute signed mass of $S$ is at least
$(1-2\varepsilon)\mu(S)$. The mass formulation includes $\mu(S)=0$.

Source: Rao and Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft of 2016-02-22, Chapter 5, Fact 5.1, p. 63, stated
there for rectangles and cylinder intersections. -/
theorem discrepancy_ge_of_biased {X Y : Type*} (μ : StdSimplex ℝ (X × Y)) (g : X → Y → Bool)
    (S : Finset (X × Y)) (b : Bool) (ε : ℝ)
    (h : (1 - ε) * (∑ z ∈ S, μ.weights z) ≤ ∑ z ∈ S, if g z.1 z.2 = b then μ.weights z else 0) :
    (1 - 2 * ε) * (∑ z ∈ S, μ.weights z) ≤ |∑ z ∈ S, μ.weights z * bitSign (g z.1 z.2)| := by
  let D := ∑ z ∈ S, μ.weights z * bitSign (g z.1 z.2)
  have he : bitSign b * D =
      2 * (∑ z ∈ S, if g z.1 z.2 = b then μ.weights z else 0) - ∑ z ∈ S, μ.weights z := by
    simp only [D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases b <;> cases e : g z.1 z.2 <;> simp [bitSign] <;> ring
  have bound : bitSign b * D ≤ |D| := by cases b <;> simp [bitSign, le_abs_self, neg_le_abs]
  change _ ≤ |D|
  linarith [he, bound]

end MathlibExt.Computability.CommunicationComplexity
