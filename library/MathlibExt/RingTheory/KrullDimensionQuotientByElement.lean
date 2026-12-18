/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.KrullDimension.Regular

/-!
# The dimension of the quotient by one element

For a Noetherian local ring `R` and `x` in its maximal ideal, `dim R ≤ dim R/xR + 1`, with equality
when `x` lies in no minimal prime of `R`. Mathlib states the inequality with the ideal `x • ⊤`, and
the equality for finite modules (`Module.supportDim`); for the module `R`, the support dimension is
the Krull dimension and the annihilator is `0`.

Source: The Stacks Project, Lemma 10.60.13 (Tag 00KW).
-/

namespace MetaMathlibExt

open Pointwise

@[expose] public section

/-- **The dimension of a quotient by one element.** Let $(R, \mathfrak m)$ be a commutative
Noetherian local ring and let $x \in \mathfrak m$. Then $\dim R \le \dim R/xR + 1$. If moreover $x$
lies in none of the minimal prime ideals of $R$, for example if $x$ is a nonzerodivisor of $R$,
then equality holds: $\dim R = \dim R/xR + 1$. Here $\dim$ is the Krull dimension.

Source: The Stacks Project, version 58aa526, Section 10.60, Lemma 10.60.13
(<https://stacks.math.columbia.edu/tag/00KW>). -/
public theorem ringKrullDim_le_quotient_span_singleton_add_one {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 ∧
      ((∀ p ∈ minimalPrimes R, x ∉ p) →
        ringKrullDim R = ringKrullDim (R ⧸ Ideal.span {x}) + 1) := by
  have hspan : (x • (⊤ : Submodule R R)) = Ideal.span {x} := by
    ext z
    simp [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton', mul_comm, eq_comm]
  refine ⟨?_, fun hmin => ?_⟩
  · have h := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hx
    rwa [hspan] at h
  · have hann : Module.annihilator R R = ⊥ := by
      rw [Module.annihilator_eq_bot]
      infer_instance
    have h := Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
      (M := R) (x := x) (fun p hp => hmin p (by rwa [hann] at hp)) hx
    rw [Module.supportDim_self_eq_ringKrullDim] at h
    have h2 : Module.supportDim R (QuotSMulTop x R) = ringKrullDim (R ⧸ Ideal.span {x}) := by
      change Module.supportDim R (R ⧸ x • (⊤ : Submodule R R)) = _
      rw [hspan]
      exact Module.supportDim_quotient_eq_ringKrullDim _
    rw [← h, h2]

end

end MetaMathlibExt
