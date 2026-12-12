/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.ShortedOperator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Analysis.InnerProductSpace.ShortedOperator ContinuousLinearMap
open scoped InnerProductSpace

namespace ShortedOperatorTest

-- If A is positive and already has range in S, A itself is admissible and is the maximum.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ClosedSubmodule ℂ H) (A : H →L[ℂ] H) (hA : 0 ≤ A) (hr : A.range ≤ S.toSubmodule) :
    let B := CFC.sqrt A
    B * (S.comap B).toSubmodule.starProjection * B = A := by
  have h := isGreatest_shortedOperator A hA S
  exact le_antisymm h.1.2.1 (h.2 ⟨hA, le_rfl, hr⟩)

private abbrev E := EuclideanSpace ℂ (Fin 2)
private def line (v : E) : ClosedSubmodule ℂ E := ⟨ℂ ∙ v, (ℂ ∙ v).isClosed_of_finiteDimensional⟩
private noncomputable def u : E := EuclideanSpace.single 0 1
private noncomputable def v : E := WithLp.toLp 2 ![(3/5 : ℂ), 4/5]

-- Short the projection onto span(3/5, 4/5) to the first coordinate axis. The short is zero,
-- while compression acts on the first coordinate vector by the scalar 9/25.
example :
    let S := line u
    let A := (line v).toSubmodule.starProjection
    let B := CFC.sqrt A
    B * (S.comap B).toSubmodule.starProjection * B = 0 ∧
      (S.toSubmodule.starProjection * A * S.toSubmodule.starProjection) u = (9/25 : ℂ) • u := by
  intro S A B
  have hp : IsStarProjection A := isStarProjection_starProjection
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.single]
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖ ^ 2 = 1 := by norm_num [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg v]
  have hbot : S.toSubmodule ⊓ (line v).toSubmodule = ⊥ := by
    change (ℂ ∙ u) ⊓ (ℂ ∙ v) = ⊥
    apply Disjoint.eq_bot; apply Submodule.disjoint_span_singleton.mpr
    rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have h := congrArg (fun w : E ↦ w 1) hc
    norm_num [u, v, EuclideanSpace.single, Pi.single_apply] at h
  let T := B * (S.comap B).toSubmodule.starProjection * B
  have ht := (isGreatest_shortedOperator A hp.nonneg S).1
  change 0 ≤ T ∧ T ≤ A ∧ T.range ≤ S.toSubmodule at ht
  have hAT := (hp.mul_right_and_mul_left_of_nonneg_of_le ht.1 ht.2.1).2
  constructor
  · apply ContinuousLinearMap.ext; intro x
    have hr : T x ∈ S.toSubmodule ⊓ (line v).toSubmodule :=
      ⟨ht.2.2 ⟨x, rfl⟩, Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun hAT x)⟩
    rw [hbot] at hr; exact hr
  · change (ℂ ∙ u).starProjection ((ℂ ∙ v).starProjection ((ℂ ∙ u).starProjection u)) = _
    have hsu : (ℂ ∙ u).starProjection u = u :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self u)
    rw [hsu, Submodule.starProjection_unit_singleton ℂ hv, map_smul,
      Submodule.starProjection_unit_singleton ℂ hu, smul_smul]
    have h2 : ⟪u, v⟫_ℂ = 3/5 := by norm_num [v, u, EuclideanSpace.inner_single_left]
    have h1 : ⟪v, u⟫_ℂ = 3/5 := by
      rw [← inner_conj_symm, h2, map_div₀, map_ofNat, map_ofNat]
    rw [h1, h2]; norm_num

end ShortedOperatorTest
