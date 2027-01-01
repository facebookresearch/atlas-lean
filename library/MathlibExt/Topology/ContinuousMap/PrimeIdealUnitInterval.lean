/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Prime ideals of C([0, 1], ℝ) vanish at no more than one point

A prime ideal of `C(Set.Icc 0 1, ℝ)` cannot have two distinct common zeros: for `a ≠ b` and
`c` their midpoint, the functions `max (x - c) 0` and `min (x - c) 0` multiply to `0`, so one lies
in the ideal, yet each is nonzero at `a` or at `b`.

## Main results

* `ContinuousMap.false_of_isPrime_of_forall_apply_eq_zero`
-/

@[expose] public section

namespace ContinuousMap

/-- If `P` is a prime ideal of `C(Set.Icc (0 : ℝ) 1, ℝ)` and every `f ∈ P` vanishes at both `a`
and `b`, then `a = b` (stated as `a ≠ b → False`). -/
theorem false_of_isPrime_of_forall_apply_eq_zero {a b : Set.Icc (0 : ℝ) 1} (hab : a ≠ b)
    (P : Ideal C(Set.Icc (0 : ℝ) 1, ℝ))
    (hP : P.IsPrime)
    (ha : ∀ f ∈ P, f a = 0)
    (hb : ∀ f ∈ P, f b = 0) :
    False := by
  let c : ℝ := ((a : ℝ) + (b : ℝ)) / 2
  let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x => (x : ℝ) - c, continuous_subtype_val.sub continuous_const⟩
  have hmul : (φ ⊔ 0) * (φ ⊓ 0) = 0 := by
    ext x
    exact (max_mul_min (φ x) 0).trans (mul_zero _)
  refine hab (Subtype.ext ?_)
  rcases hP.mem_or_mem_of_mul_eq_zero hmul with h | h
  all_goals
    have ha' := ha _ h
    have hb' := hb _ h
    simp [φ, c] at ha' hb'
    linarith

end ContinuousMap
