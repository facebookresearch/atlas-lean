/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.TraceOfMaximalIdealPow
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-!
# The trace of a power of the maximal ideal of a DVR extension

Let `A → B` be an extension of discrete valuation rings with ramification index `e`, and suppose
that the different ideal of `B` over `A` is `𝔪_B ^ m`. This file proves that the trace sends
`𝔪_B ^ n` into `𝔪_A ^ ⌊(m + n) / e⌋` for every natural number `n`, with the floor written as the
natural-number division `(m + n) / e`: for the trace `Tr_{L/K}` of the fraction fields, when
`L/K` is finite separable and `B` is the integral closure of `A` in `L`; for the integral trace
`Algebra.intTrace A B`, when `B` is finite and torsion-free over `A` with separable extension of
fraction fields; and for `Algebra.trace A B`, when `B` is moreover free over `A`.

It is the integral form of `IsDiscreteValuationRing.map_trace_maximalIdeal_zpow`
(J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft,
Corollary 1.79), as it is used in the proof of Corollary 1.99 there (§1.4.2, p. 38): for a
layer `K_{n+1}/K_n` of a totally ramified `ℤ_p`-extension, with
`𝔇_{K_{n+1}/K_n} = 𝔪_{n+1} ^ d`, one has `Tr(𝔪_{n+1} ^ i) ⊆ 𝔪_n ^ j` with
`j = ⌊(i + d) / p⌋`.

## Main results

* `IsDiscreteValuationRing.trace_algebraMap_mem_coe_maximalIdeal_pow`: for `x ∈ 𝔪_B ^ n`,
  `Tr_{L/K}(x)` lies in the image of `𝔪_A ^ ((m + n) / e)` in `K`.
* `IsDiscreteValuationRing.intTrace_mem_maximalIdeal_pow`: for `x ∈ 𝔪_B ^ n`,
  `Algebra.intTrace A B x ∈ 𝔪_A ^ ((m + n) / e)`.
* `IsDiscreteValuationRing.trace_mem_maximalIdeal_pow`: the same for `Algebra.trace A B`, when
  `B` is free over `A`.
-/

@[expose] public section

open IsLocalRing
open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace IsDiscreteValuationRing

section Fields

variable (A K L B : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra K L] [Algebra A K] [Algebra A L] [Algebra B L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsDomain A] [IsDomain B] [IsFractionRing A K]
  [IsFractionRing B L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
  [Module.IsTorsionFree A B]

/-- **Trace of a power of the maximal ideal, over the fraction fields.** Let $A$ and $B$ be
discrete valuation rings with maximal ideals $\mathfrak{m}_A$, $\mathfrak{m}_B$ and fraction
fields $K$, $L$, where $L/K$ is a finite separable extension, $B$ is the integral closure of $A$
in $L$, and $B$ is torsion-free as an $A$-module. Let $e$ be the ramification index of
$\mathfrak{m}_B$ over $A$, and suppose that the different ideal of $B$ over $A$ is
$\mathfrak{m}_B^m$. Then for every natural number $n$ and every $x \in \mathfrak{m}_B^n$, the
trace $\operatorname{Tr}_{L/K}(x)$ lies in the image in $K$ of $\mathfrak{m}_A^r$, where
$r = \lfloor (m + n)/e \rfloor$, written as the natural-number division `(m + n) / e`. -/
theorem trace_algebraMap_mem_coe_maximalIdeal_pow (m : ℕ)
    (hm : differentIdeal A B = maximalIdeal B ^ m) {n : ℕ} {x : B}
    (hx : x ∈ maximalIdeal B ^ n) :
    Algebra.trace K L (algebraMap B L x) ∈
      (((maximalIdeal A ^ ((m + n) / (maximalIdeal B).ramificationIdx A) : Ideal A) :
        FractionalIdeal A⁰ K) : Submodule A K) := by
  have hx' : algebraMap B L x ∈ ((((maximalIdeal B : FractionalIdeal B⁰ L) ^ (n : ℤ) :
      FractionalIdeal B⁰ L) : Submodule B L).restrictScalars A) := by
    rw [zpow_natCast, ← FractionalIdeal.coeIdeal_pow]
    exact (FractionalIdeal.mem_coeIdeal B⁰).mpr ⟨x, hx, rfl⟩
  have h := Submodule.mem_map_of_mem (f := (Algebra.trace K L).restrictScalars A) hx'
  rw [map_trace_maximalIdeal_zpow A K L B m hm n] at h
  -- the integer floor of `(m + n) / e` is the natural-number quotient
  have hfloor : ⌊(((m : ℤ) + (n : ℤ) : ℤ) : ℚ) / ((maximalIdeal B).ramificationIdx A : ℚ)⌋ =
      (((m + n) / (maximalIdeal B).ramificationIdx A : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_intCast]
    push_cast
    rfl
  rwa [hfloor, zpow_natCast, ← FractionalIdeal.coeIdeal_pow] at h

end Fields

variable (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
  [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] [Algebra A B]
  [Module.IsTorsionFree A B] [Module.Finite A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- **Integral trace of a power of the maximal ideal.** Let $A$ and $B$ be discrete valuation
rings with maximal ideals $\mathfrak{m}_A$ and $\mathfrak{m}_B$, and let $B$ be an $A$-algebra
that is finite and torsion-free as an $A$-module, such that the extension of fraction fields is
separable. Let $e$ be the ramification index of $\mathfrak{m}_B$ over $A$, and suppose that the
different ideal of $B$ over $A$ is $\mathfrak{m}_B^m$. Then for every natural number $n$ and every
$x \in \mathfrak{m}_B^n$, the integral trace of $x$ lies in $\mathfrak{m}_A^r$, where
$r = \lfloor (m + n)/e \rfloor$, written as the natural-number division `(m + n) / e`.

Specialising to a totally ramified layer with $e = p$ gives the inclusion used in the proof of
Corollary 1.99 of Fontaine–Ouyang: for a layer $K_{n+1}/K_n$ of a totally ramified
$\mathbb{Z}_p$-extension with different $\mathfrak{m}_{n+1}^d$,
$\operatorname{Tr}(\mathfrak{m}_{n+1}^i) \subseteq \mathfrak{m}_n^j$ with
$j = \lfloor (i + d)/p \rfloor$. -/
theorem intTrace_mem_maximalIdeal_pow (m : ℕ)
    (hm : differentIdeal A B = maximalIdeal B ^ m) {n : ℕ} {x : B}
    (hx : x ∈ maximalIdeal B ^ n) :
    Algebra.intTrace A B x ∈ maximalIdeal A ^ ((m + n) / (maximalIdeal B).ramificationIdx A) := by
  have h := trace_algebraMap_mem_coe_maximalIdeal_pow A (FractionRing A) (FractionRing B) B m
    hm hx
  rw [← Algebra.algebraMap_intTrace (A := A)] at h
  obtain ⟨a, ha, hax⟩ := (FractionalIdeal.mem_coeIdeal A⁰).mp h
  rwa [← IsFractionRing.injective A (FractionRing A) hax]

/-- **Trace of a power of the maximal ideal of a free extension.** Let $A$ and $B$ be discrete
valuation rings with maximal ideals $\mathfrak{m}_A$ and $\mathfrak{m}_B$, and let $B$ be an
$A$-algebra that is finite, free and torsion-free as an $A$-module, such that the extension of
fraction fields is separable. Let $e$ be the ramification index of $\mathfrak{m}_B$ over $A$, and
suppose that the different ideal of $B$ over $A$ is $\mathfrak{m}_B^m$. Then for every natural
number $n$ and every $x \in \mathfrak{m}_B^n$, the trace $\operatorname{Tr}_{B/A}(x)$ lies in
$\mathfrak{m}_A^r$, where $r = \lfloor (m + n)/e \rfloor$, written as the natural-number
division `(m + n) / e`. -/
theorem trace_mem_maximalIdeal_pow [Module.Free A B] (m : ℕ)
    (hm : differentIdeal A B = maximalIdeal B ^ m) {n : ℕ} {x : B}
    (hx : x ∈ maximalIdeal B ^ n) :
    Algebra.trace A B x ∈ maximalIdeal A ^ ((m + n) / (maximalIdeal B).ramificationIdx A) := by
  rw [← Algebra.intTrace_eq_trace]
  exact intTrace_mem_maximalIdeal_pow A B m hm hx

end IsDiscreteValuationRing
