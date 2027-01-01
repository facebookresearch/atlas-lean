/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PerfectoidUntilt

/-! The construction of untilts, for the generators `p` and `p - [π]`. -/

open MathlibExt.RingTheory.CompleteHuberPairModels WittVector

variable {p : ℕ} [Fact p.Prime] (Q : CharPPerfectoidPair p)

private theorem exists_isPseudouniformizer :
    ∃ π : Q.powerbounded, HuberPair.IsPseudouniformizer (π : Q.ring) :=
  ⟨⟨_, Q.pseudoUniformizer_bound⟩, Q.pseudoUniformizer.isUnit, Q.pseudoUniformizer_nilpotent⟩

-- The generator `p` gives back the pair: the powerbounded subring of the untilt is `Q°`.
example : ∃ U : PerfectoidPair p, (p : U.ring) = 0 ∧
    Nonempty (Q.powerbounded ≃+* U.powerbounded) := by
  obtain ⟨π, hπ⟩ := exists_isPseudouniformizer Q
  obtain ⟨U, θ, hθ, hker, -⟩ := CharPPerfectoidPair.exists_untilt hπ 0
  rw [mul_zero, add_zero, ← ker_constantCoeff] at hker
  have h0 : θ p = 0 := by
    rw [← RingHom.mem_ker, hker, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  refine ⟨U, congrArg Subtype.val ((map_natCast θ p).symm.trans h0), ⟨?_⟩⟩
  have hs : Function.Surjective (constantCoeff : WittVector p Q.powerbounded →+* Q.powerbounded) :=
    fun b => ⟨teichmuller p b, teichmuller_coeff_zero p b⟩
  exact (RingHom.quotientKerEquivOfSurjective hs).symm.trans
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hθ))

-- The generator `p - [π]` gives an untilt in which `p` is a pseudouniformizer.
example : ∃ U : PerfectoidPair p, HuberPair.IsPseudouniformizer (p : U.ring) := by
  obtain ⟨π, hπ⟩ := exists_isPseudouniformizer Q
  obtain ⟨U, θ, -, hker, -, ht⟩ := CharPPerfectoidPair.exists_untilt hπ (-1)
  have h : θ (p + teichmuller p π * -1) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self _
  have h' : θ (teichmuller p π) = p := by
    rw [map_add, map_mul, map_neg, map_one, map_natCast] at h
    linear_combination -h
  rw [h'] at ht
  exact ⟨U, ht⟩
