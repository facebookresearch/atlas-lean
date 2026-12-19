/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomials of bounded total degree

Closure properties of `MvPolynomial.restrictTotalDegree σ R d`, the submodule of polynomials of
total degree at most `d` over a commutative semiring `R`: it contains `1`, a product `f * g` with
`deg f + deg g ≤ d` and a power `f ^ k` with `k * deg f ≤ d`, and it grows with `d`.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {d d' : ℕ}

theorem one_mem_restrictTotalDegree (d : ℕ) :
    (1 : MvPolynomial σ R) ∈ restrictTotalDegree σ R d :=
  (mem_restrictTotalDegree _ _ _).mpr (totalDegree_one.trans_le (Nat.zero_le d))

theorem mul_mem_restrictTotalDegree {f g : MvPolynomial σ R}
    (h : f.totalDegree + g.totalDegree ≤ d) : f * g ∈ restrictTotalDegree σ R d :=
  (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul f g).trans h)

theorem pow_mem_restrictTotalDegree {f : MvPolynomial σ R} {k : ℕ}
    (h : k * f.totalDegree ≤ d) : f ^ k ∈ restrictTotalDegree σ R d :=
  (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_pow f k).trans h)

theorem restrictTotalDegree_mono (h : d ≤ d') :
    restrictTotalDegree σ R d ≤ restrictTotalDegree σ R d' :=
  restrictSupport_mono R fun _ hm => le_trans hm h

end MvPolynomial
