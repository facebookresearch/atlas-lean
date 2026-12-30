/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import MathlibExt.Algebra.Group.Indicator
public import MathlibExt.Combinatorics.Additive.RepresentationCount
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

/-!
# Convolution of Functions on ℕ

This file defines the sum convolution of functions `ℕ → R`.

## Main Definitions
* `AdditiveCombinatorics.sumConv`: The sum convolution of two functions.

## TODO

* `f ∘ g` for `diffConv f g`.
-/


namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- **Sum convolution.** Let $R$ be a non-unital non-associative semiring (for example, any
semiring). The sum convolution, or Cauchy product, of two functions
$f, g \colon \mathbb{N} \to R$ is the function $\mathbb{N} \to R$ whose value at
$n \in \mathbb{N}$ is
$$\sum_{a + b = n} f(a)\, g(b),$$
where the sum runs over all pairs $(a, b)$ of natural numbers with $a + b = n$. -/
def sumConv {R : Type*} [NonUnitalNonAssocSemiring R] (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

/-- Total of the sum convolution over the padded horizon
`range (n + m)` (one trailing zero step), for finitely
supported `f` and `g`: the sum of `sumConv f g` over `range (n + m)` is
the product of the totals. No commutativity is needed. -/
theorem sum_range_sumConv (f g : ℕ → R) {n m : ℕ}
    (hf : ∀ i : ℕ, n ≤ i → f i = 0) (hg : ∀ j : ℕ, m ≤ j → g j = 0) :
    ∑ k ∈ Finset.range (n + m), sumConv f g k
      = (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range m, g j) := by
  simp only [sumConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => f i * g j]
  rw [Finset.sum_range_diag_flip (n + m) fun i j => f i * g j,
    Finset.eventually_constant_sum (N := n) (fun i hi => by simp [hf i hi]) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, Finset.eventually_constant_sum hg]
  have := Finset.mem_range.mp hi
  omega

open PowerSeries

theorem orderedRepresentationCount_eq_powerSeries_coeff (A : Set ℕ) (n : ℕ) :
    (orderedRepresentationCount A n : ℕ) =
    ((PowerSeries.mk (𝟙_A)) * (PowerSeries.mk (𝟙_A)) : PowerSeries ℕ).coeff n := by
  classical
  unfold orderedRepresentationCount
  simp only [indicatorOne, indicator, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    mul_ite, mul_one, mul_zero]
  push_cast [← ite_and, card_filter, and_comm]
  congr!

/-- Agreement with Mathlib's generic discrete convolution
(`DiscreteConvolution.addRingConvolution`, the additive-index
ring convolution, specialized to `ℕ`): on `ℕ` the generic
`tsum`-based convolution is the finite sum convolution. -/
theorem sumConv_eq_addRingConvolution {R : Type*}
    [NonUnitalNonAssocSemiring R] [TopologicalSpace R] (f g : ℕ → R) :
    sumConv f g = DiscreteConvolution.addRingConvolution f g := by
  ext n
  simp only [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal]
  rfl

/-- The explicit finite range formula for the sum convolution. -/
@[simp]
theorem sumConv_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (f g : ℕ → R) (n : ℕ) :
    sumConv f g n = ∑ k ∈ Finset.range (n + 1), f k * g (n - k) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => f k * g l) n

@[simp]
theorem zero_sumConv {R : Type*} [NonUnitalNonAssocSemiring R]
    (g : ℕ → R) : sumConv 0 g = 0 := by
  ext n
  simp

@[simp]
theorem sumConv_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    (f : ℕ → R) : sumConv f 0 = 0 := by
  ext n
  simp

/-- Unit-sample identity, left: convolution with the unit sample
`Pi.single 0 1` (the sequence that is `1` at time `0` and `0`
elsewhere) is the identity. -/
theorem single_zero_sumConv {R : Type*} [NonAssocSemiring R]
    (f : ℕ → R) : sumConv (Pi.single 0 1) f = f := by
  let _ : TopologicalSpace R := ⊥
  rw [sumConv_eq_addRingConvolution, DiscreteConvolution.single_addRingConvolution]

/-- Unit-sample identity, right. -/
theorem sumConv_single_zero {R : Type*} [NonAssocSemiring R]
    (f : ℕ → R) : sumConv f (Pi.single 0 1) = f := by
  let _ : TopologicalSpace R := ⊥
  rw [sumConv_eq_addRingConvolution, DiscreteConvolution.addRingConvolution_single]

/-- The sum convolution is commutative when the value multiplication
is. -/
theorem sumConv_comm {R : Type*} [NonUnitalNonAssocCommSemiring R]
    (f g : ℕ → R) : sumConv f g = sumConv g f := by
  let _ : TopologicalSpace R := ⊥
  simp only [sumConv_eq_addRingConvolution, DiscreteConvolution.addRingConvolution_comm f g]

/-- The sum convolution is associative over any (not necessarily
unital) semiring: the proof uses only distributivity, additive
commutativity, and associativity of the value multiplication. -/
theorem sumConv_assoc {R : Type*} [NonUnitalSemiring R] (f g h : ℕ → R) :
    sumConv (sumConv f g) h = sumConv f (sumConv g h) := by
  ext n
  simp only [sumConv_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  convert Finset.sum_range_diag_flip (n + 1) fun i j => f i * (g j * h (n - i - j)) using 4 <;>
    grind

end AdditiveCombinatorics
