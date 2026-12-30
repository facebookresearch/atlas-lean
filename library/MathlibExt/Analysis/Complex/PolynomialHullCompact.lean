/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PolynomialHull
import Mathlib.Topology.Algebra.Polynomial

/-!
# Compactness of the planar polynomial hull

Each polynomial cuts out a closed sublevel set. The identity polynomial alone bounds the hull.
-/

open WantedExt.Analysis.PolynomialHullWanted
open scoped ENNReal NNReal

/-- **The planar polynomial hull is a compact superset.** If $K$ is a compact subset of
$\mathbb{C}$, then $\widehat K$ is compact and $K \subseteq \widehat K$.

Source: [Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*
(§9.3, Proposition 9.3.2, pp. 214–215)][lebl2026gcca]. -/
public theorem IsCompact.polynomialHull_and_subset {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (polynomialHull K hK).val ∧ K ⊆ (polynomialHull K hK).val := by
  have hClosed : IsClosed (polynomialHull K hK).val := by
    have hHull : (polynomialHull K hK).val =
        {z | ∀ p : Polynomial ℂ, ‖p.eval z‖ₑ ≤ ⨆ w : K, ‖p.eval w.val‖ₑ} :=
      Set.ext (polynomialHull K hK).property
    rw [hHull, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le p.continuous.eNorm continuous_const
  obtain ⟨R, hR⟩ := (hK.image continuous_nnNorm).bddAbove
  refine ⟨(isCompact_closedBall (0 : ℂ) (R : ℝ)).of_isClosed_subset hClosed ?_, ?_⟩
  · intro z hz
    have hX := ((polynomialHull K hK).property z).mp hz Polynomial.X
    simp only [Polynomial.eval_X] at hX
    have hRad : (⨆ w : K, (‖w.val‖₊ : ℝ≥0∞)) ≤ R :=
      iSup_le fun w => ENNReal.coe_le_coe.mpr (hR (Set.mem_image_of_mem _ w.property))
    exact mem_closedBall_zero_iff.mpr (ENNReal.coe_le_coe.mp (hX.trans hRad))
  · exact fun z hz => ((polynomialHull K hK).property z).mpr fun p =>
      le_iSup (fun w : K => (‖p.eval w.val‖₊ : ℝ≥0∞)) ⟨z, hz⟩
