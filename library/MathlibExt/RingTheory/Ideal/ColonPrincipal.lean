/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Span

/-!
# An ideal inside a principal ideal is that ideal times a colon

Let `R` be a commutative ring, `J` a principal ideal and `I ≤ J` an ideal. Then
`I = J * (I : J)`, where `(I : J) = {x ∈ R | x J ⊆ I}` is the colon ideal
(`Submodule.colon I J`).

The product `J * (I : J)` always lies in `I`. Conversely, if `J = (a)` and `x ∈ I`, then
`x = r a` for some `r`, and `r ∈ (I : J)` because `r a = x ∈ I`; so `x = a r ∈ J (I : J)`.

## Main results

* `Ideal.eq_mul_colon_of_le_of_isPrincipal`

## References

* [The Stacks project authors, *The Stacks project* (Lemma 10.28.1, Tag 05K8)][stacksproject]
-/

@[expose] public section

namespace Ideal

/-- **An ideal inside a principal ideal is that ideal times a colon.** Let $R$ be a commutative
ring, let $J$ be a principal ideal of $R$, and let $I$ be an ideal of $R$ with $I \subseteq J$.
Then $I = J\,(I : J)$, where $(I : J) = \{x \in R : xJ \subseteq I\}$ is the colon ideal and
$J\,(I : J)$ is the product of ideals.

Source: [The Stacks project authors, *The Stacks project* (Lemma 10.28.1, Tag 05K8)][stacksproject],
with its proof. -/
theorem eq_mul_colon_of_le_of_isPrincipal {R : Type*} [CommRing R] {I J : Ideal R}
    (hJ : J.IsPrincipal) (hIJ : I ≤ J) : I = J * I.colon (J : Set R) := by
  obtain ⟨a, rfl⟩ := hJ
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨r, rfl⟩ := mem_span_singleton'.mp (hIJ hx)
    have hr : r ∈ I.colon ((span {a} : Ideal R) : Set R) := by
      rw [Submodule.mem_colon]
      intro s hs
      obtain ⟨t, rfl⟩ := mem_span_singleton'.mp hs
      simpa [smul_eq_mul, mul_left_comm] using I.mul_mem_left t hx
    rw [mul_comm r a]
    exact mul_mem_mul (mem_span_singleton_self a) hr
  · rw [Submodule.mul_le]
    intro j hj c hc
    rw [mul_comm]
    exact (Submodule.mem_colon.mp hc) j hj

end Ideal
