/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace InformationTheory

open Real MeasureTheory

/-- **Finite source and reconstruction distortion give a common moment center.**
For a source $S$ and reconstruction $Y$ on one probability space with values in a pseudometric
space, let distortion be distance to the real power $q\ge1$. Suppose $Y$ is almost everywhere
strongly measurable, the expected distortion from $S$ to one fixed center $o$
is finite, and the expected distortion between $S$ and $Y$ is finite. Then $o$ is also a
moment center for $Y$: its $q$th distance moment is at most $2^{q-1}$ times the sum of those
two expectations. The same coefficient bounds the distortion between arbitrary points by
the sum of their distortions to $o$. More generally the integral bound needs no
normalization of the underlying measure.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §26.3, Theorem 26.7 and its proof, p. 518, give the powered triangle
inequality and the resulting reconstruction moment bound for metric distortion under a
probability law. This formalization proves integrability and the same bound for a pseudometric
and an arbitrary measure.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem metric_distortion_centers {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) (S Y : Ω → E) (o : E) {q : ℝ} (hq : 1 ≤ q)
    (hy : AEStronglyMeasurable Y μ)
    (h₁ : Integrable (fun ω => dist (S ω) o ^ q) μ)
    (h₂ : Integrable (fun ω => dist (S ω) (Y ω) ^ q) μ) :
    (∀ x y : E, dist x y ^ q ≤ 2 ^ (q - 1) * (dist x o ^ q + dist o y ^ q)) ∧
      Integrable (fun ω => dist o (Y ω) ^ q) μ ∧
      (∫ ω, dist o (Y ω) ^ q ∂μ) ≤ 2 ^ (q - 1) *
        ((∫ ω, dist (S ω) o ^ q ∂μ) + ∫ ω, dist (S ω) (Y ω) ^ q ∂μ) := by
  have tri (x c y : E) : dist x y ^ q ≤ 2 ^ (q-1) * (dist x c ^ q + dist c y ^ q) := by
    refine (rpow_le_rpow (dist_nonneg : 0≤dist x y) (dist_triangle x c y)
      (by linarith : 0≤q)).trans ?_
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (nndist x c) (nndist c y) hq
  let f := fun ω => dist (S ω) o ^ q + dist (S ω) (Y ω) ^ q
  have fi : Integrable f μ := h₁.add h₂
  have le ω : dist o (Y ω) ^ q ≤ 2 ^ (q-1) * f ω := by
    simpa only [f, dist_comm o (S ω)] using tri o (S ω) (Y ω)
  have meas : AEStronglyMeasurable (fun ω => dist o (Y ω) ^ q) μ :=
    (continuous_rpow_const (by linarith : 0≤q)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.dist hy)
  have yi := (fi.const_mul ((2:ℝ)^(q-1))).mono' meas (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg dist_nonneg _)]; exact le ω)
  refine ⟨fun x y => tri x o y,yi,?_⟩
  have h := integral_mono yi (fi.const_mul ((2:ℝ)^(q-1))) (fun ω => le ω)
  simpa only [integral_const_mul,f, integral_add h₁ h₂] using h

end InformationTheory
