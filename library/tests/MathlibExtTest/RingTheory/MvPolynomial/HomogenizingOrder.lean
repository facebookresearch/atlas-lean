/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPolynomial.HomogenizingOrder

/-! Total weight, reversed homogenizing exponent and the original tie breaker. -/

open HomogenizingOrder Finsupp

universe u

variable (K : Type*) [Field K]

include K in
/-- With weight two on $x$, the extended order places $t^2$ below $x$ and $x$ below $t^3$. -/
example (o : MonomialOrder.{0, u} (Fin 1)) :
    ∃ b : MonomialOrder.{0, u} (Option (Fin 1)),
      b.toSyn (single none 2) < b.toSyn (single (Option.some 0) 1) ∧
      b.toSyn (single (Option.some 0) 1) < b.toSyn (single none 3) := by
  obtain ⟨_, _, b, _, hb⟩ := rules K (fun _ ↦ 2) (fun _ ↦ by decide) o
  refine ⟨b, (hb _ _).mpr (.inr ⟨?_, .inl ?_⟩), (hb _ _).mpr (.inl ?_)⟩ <;>
    simp [weight_single]

/-- If the original weights agree, multiplying both monomials by the same power of $t$
leaves their comparison to the original order. -/
example {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (o : MonomialOrder (Fin n))
    (x y : Fin n →₀ ℕ) (h : weight w x = weight w y) (i : ℕ) :
    let b := (orders K w hw o).val.2
    b.toSyn (x.optionElim i) < b.toSyn (y.optionElim i) ↔ o.toSyn x < o.toSyn y := by
  intro b
  rw [(orders K w hw o).property.2]
  simp [h]
