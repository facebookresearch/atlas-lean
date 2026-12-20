/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Alternating functions on non-bipartite connected graphs vanish

If a preconnected simple graph has a closed walk of odd length, then every real function with
`f u + f v = 0` along each edge is identically zero: along any walk of length `ℓ`, `f` changes by
the factor `(-1) ^ ℓ`, so the odd closed walk forces `f v₀ = -f v₀`.

## Main results

* `SimpleGraph.eq_zero_of_add_eq_zero_of_odd_closed_walk`
-/

@[expose] public section

namespace SimpleGraph

/-- If `G` is preconnected, `w` is a closed walk of odd length and `f u + f v = 0` whenever
`G.Adj u v`, then `f v = 0` for all `v`. -/
theorem eq_zero_of_add_eq_zero_of_odd_closed_walk {V : Type*}
  (G : SimpleGraph V)
  (hconn : G.Preconnected)
  (v₀ : V) (w : G.Walk v₀ v₀) (hodd : Odd w.length)
  (f : V → ℝ)
  (hf : ∀ u v, G.Adj u v → f u + f v = 0) :
  ∀ v, f v = 0 := by
  have key : ∀ {a b : V} (p : G.Walk a b), f b = (-1 : ℝ) ^ p.length * f a := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v w hadj tail ih =>
      have h1 := hf u v hadj
      have h2 : f v = -(f u) := by linarith
      rw [SimpleGraph.Walk.length_cons, pow_succ, ih, h2]
      ring
  have hv0 : f v₀ = 0 := by
    have h := key w
    have hpow : (-1 : ℝ) ^ w.length = -1 := Odd.neg_one_pow hodd
    nlinarith
  intro v
  exact (hconn v₀ v).elim fun p => by
    have h := key p
    rw [hv0] at h
    linarith [mul_zero ((-1 : ℝ) ^ p.length)]

end SimpleGraph
