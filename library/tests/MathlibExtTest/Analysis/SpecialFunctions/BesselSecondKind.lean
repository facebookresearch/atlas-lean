/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.BesselSecondKind
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Tests for Bessel functions of the second kind at integer order

* The denominator `sin (π p)` does not vanish at a noninteger order `p`.
* The nonintegers accumulate at every integer, so the order limit is taken along a nontrivial
  filter.
* When the quotient tends to `L` as `p` tends to `n` through nonintegers, `besselY n x = L`.
-/

open Filter Topology Real MathlibExt.Analysis.SpecialFunctions

namespace MathlibExtTest.Analysis.SpecialFunctions.BesselSecondKind

example {p : ℝ} (hp : ∀ k : ℤ, p ≠ k) : Real.sin (π * p) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  exact hp k (mul_left_cancel₀ Real.pi_ne_zero (by rw [← hk, mul_comm]))

-- The nonintegers accumulate at every integer.
instance neBot_nhdsWithin_nonint (n : ℤ) : (𝓝[{p : ℝ | ∀ k : ℤ, p ≠ k}] (n : ℝ)).NeBot := by
  have hset : {p : ℝ | ∀ k : ℤ, p ≠ k} = (Set.range fun k : ℤ => (k : ℝ))ᶜ := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_range, not_exists]
    exact forall_congr' fun k => ne_comm
  rw [hset]
  apply mem_closure_iff_nhdsWithin_neBot.1
  rw [((Set.countable_range _).dense_compl ℝ).closure_eq]
  exact Set.mem_univ _

example (n : ℤ) (x : ℝ) (L : ℂ)
    (h : Tendsto (fun p : ℝ =>
        ((Real.cos (π * p) : ℂ) * MetaMathlibExt.besselJ p x - MetaMathlibExt.besselJ (-p) x) /
          (Real.sin (π * p) : ℂ))
      (𝓝[{p : ℝ | ∀ k : ℤ, p ≠ k}] (n : ℝ)) (𝓝 L)) :
    besselY n x = L :=
  h.limUnder_eq

end MathlibExtTest.Analysis.SpecialFunctions.BesselSecondKind
