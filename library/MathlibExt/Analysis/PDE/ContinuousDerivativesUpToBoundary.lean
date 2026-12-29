/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Continuous derivatives up to the boundary

The bounded open set need not have a regular boundary. Partial derivatives are taken on the open
set and extended by their interior limits, not by differentiating on the closure.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MetaMathlibExt

variable {n : ℕ} {k : ℕ} {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}

/-- **Continuous derivatives up to the boundary.** A real-valued function belongs to
$C^k(\overline U)$ if $U\subseteq\mathbb R^n$ is bounded and open, the function is continuous
on $\overline U$ and $C^k$ on $U$, and every mixed partial through order $k$ is uniformly
continuous on $U$. The order-$j$ partial for a list of $j$ coordinate indices is the
order-$j$ Fréchet derivative evaluated on the corresponding coordinate vectors; order zero
is the function itself. No derivatives on the exterior or across the boundary are required.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, University of California, Davis lecture notes, 18 June 2014
(18 June 2014, §1.2, pp. 1–2, and §1.8, multi-index notation) (not read; unverified). -/
def ContDiffUpToBoundary (k : ℕ) (f : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn f (closure U) ∧ ContDiffOn ℝ k f U ∧
    ∀ j ≤ k, ∀ axes : Fin j → Fin n, UniformContinuousOn
      (fun x ↦ iteratedFDerivWithin ℝ j f U x (fun i ↦ Pi.single (axes i) 1)) U

/-- **Independence of the exterior representative.** If two functions agree on the closure of
$U$ and one has continuous derivatives up to the boundary through order $k$, then the other has
this property as well.

The independence of the ambient Lean representative is proved here.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, University of California, Davis lecture notes, 18 June 2014
(18 June 2014, §1.2, pp. 1–2) (not read; unverified). -/
theorem ContDiffUpToBoundary.congr (hf : ContDiffUpToBoundary k f U)
    (h : EqOn f g (closure U)) : ContDiffUpToBoundary k g U := by
  obtain ⟨ho, hb, hc, hd, hu⟩ := hf
  have hi := h.mono subset_closure
  refine ⟨ho, hb, hc.congr (fun x hx ↦ (h hx).symm),
    hd.congr (fun x hx ↦ (hi hx).symm), fun j hj axes ↦ (hu j hj axes).congr ?_⟩
  intro x hx
  simp only [iteratedFDerivWithin_congr (𝕜 := ℝ) hi hx j]

/-- **Continuous extension of a mixed partial.** If $f$ has continuous derivatives up to the
boundary through order $k$, take any order $j\le k$ and any list of $j$ coordinate indices.
Extending that partial derivative by its limit within $U$ gives a continuous function on
$\overline U$ that agrees with the partial derivative on $U$.

Source: J. K. Hunter, *Notes on Partial Differential Equations*, University of California, Davis lecture notes, 18 June 2014
(18 June 2014, §1.2, p. 2, extension of the partial derivatives to the closure) (not read; unverified). -/
theorem ContDiffUpToBoundary.continuousOn_extendFrom_partial (hf : ContDiffUpToBoundary k f U)
    {j : ℕ} (hj : j ≤ k) (axes : Fin j → Fin n) :
    let p := fun x ↦ iteratedFDerivWithin ℝ j f U x (fun i ↦ Pi.single (axes i) 1)
    ContinuousOn (extendFrom U p) (closure U) ∧ EqOn (extendFrom U p) p U := by
  intro p
  have hu : UniformContinuousOn p U := hf.2.2.2.2 j hj axes
  refine ⟨continuousOn_extendFrom (fun _ hx ↦ hx) ?_, extendFrom_extends hu.continuousOn⟩
  intro x hx
  let : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hc : Cauchy (𝓝[U] x) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact cauchy_map_iff_exists_tendsto.mp (hc.map_of_le hu inf_le_right)

end MetaMathlibExt
