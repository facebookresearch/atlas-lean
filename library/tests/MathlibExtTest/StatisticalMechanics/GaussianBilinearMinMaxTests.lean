/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.StatisticalMechanics.GaussianBilinearMinMax
import Mathlib.Topology.Order.Compact

open Matrix ProbabilityTheory Set
open scoped RealInnerProductSpace

private lemma exists_minMax_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B] {f : A × B → ℝ}
    (hf : Continuous f) : ∃ a b, (⨅ a, ⨆ b, f (a, b)) = f (a, b) := by
  have hc : Continuous (fun a ↦ sSup ((fun b : B ↦ f (a, b)) '' univ)) :=
    isCompact_univ.continuous_sSup hf
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_sInf_image_eq univ_nonempty hc.continuousOn
  have hb : Continuous (fun b ↦ f (a, b)) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨b, -, huv⟩ := isCompact_univ.exists_sSup_image_eq univ_nonempty hb.continuousOn
  exact ⟨a, b, by simpa only [iInf, iSup, image_univ] using ha.trans huv⟩

section

variable {m n : ℕ} {sW : Set (EuclideanSpace ℝ (Fin n))} {sU : Set (EuclideanSpace ℝ (Fin m))}
  [CompactSpace sW] [CompactSpace sU] [Nonempty sW] [Nonempty sU] (ψ : C(sW × sU, ℝ))

-- The real infimum and supremum in each definition give an attained objective value.
example (G : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (w : sW) (u : sU), (gaussianBilinearMinMaxValues sW sU ψ).1 G =
      u.1.ofLp ⬝ᵥ (G *ᵥ w.1.ofLp) + ψ (w, u) := by
  refine exists_minMax_eq (f := fun p : sW × sU ↦
    p.2.1.ofLp ⬝ᵥ (G *ᵥ p.1.1.ofLp) + ψ p) ?_
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

example (g : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    ∃ (w : sW) (u : sU), (gaussianBilinearMinMaxValues sW sU ψ).2 g h =
      ‖w.1‖ * ⟪g, u.1⟫ + ‖u.1‖ * ⟪h, w.1⟫ + ψ (w, u) := by
  exact exists_minMax_eq (f := fun p : sW × sU ↦
    ‖p.1.1‖ * ⟪g, p.2.1⟫ + ‖p.2.1‖ * ⟪h, p.1.1⟫ + ψ p) (by fun_prop)

end
