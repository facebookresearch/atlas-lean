/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real MeasureTheory

/-- **Subtracting an independent copy increases the norm of a shifted centered test.**
Let $X$ be a real random variable of mean zero on a probability space, with finite
$q$-moment for a real $q\ge1$. For any real shift $a$, the $q$-norm of $a+X$ is at most
that of the difference $a+X-X'$. Here the second coordinate of the product probability
space supplies a fresh draw $X'$ from the same law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Lemma 10.14, p. 290. -/
theorem independent_copy_symmetrization {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (q : ℝ) (hq : 1 ≤ q) (hm : MemLp X (ENNReal.ofReal q) μ)
    (center : (∫ x, X x ∂μ) = 0) (a : ℝ) :
    (∫ x, |a+X x|^q ∂μ)^(1/q) ≤ (∫ z : Ω × Ω, |a+X z.1-X z.2|^q ∂μ.prod μ)^(1/q) := by
  let Q := ENNReal.ofReal q
  have pos : 0 < q := zero_lt_one.trans_le hq
  have one : 1 ≤ Q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have int (f : Ω → ℝ) (mem : MemLp f Q μ) : Integrable (fun x => |f x|^q) μ := by
    simpa only [Q,ENNReal.toReal_ofReal pos.le,Real.norm_eq_abs] using mem.integrable_norm_rpow'
  have aff : MemLp (fun x => a+X x) Q μ := (memLp_const a).add hm
  have shift (b : ℝ) : MemLp (fun y => b-X y) Q μ := (memLp_const b).sub hm
  have pair : MemLp (fun z : Ω × Ω => a+X z.1-X z.2) Q (μ.prod μ) :=
    (aff.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))).sub
      (hm.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ)))
  have pi : Integrable (fun z : Ω × Ω => |a+X z.1-X z.2|^q) (μ.prod μ) := by
    simpa only [Q,ENNReal.toReal_ofReal pos.le,Real.norm_eq_abs] using pair.integrable_norm_rpow'
  apply rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _ (by positivity)
  rw [integral_prod _ pi]; apply integral_mono (int _ aff) pi.integral_prod_left
  intro x; let b := a+X x; let Y y := b-X y
  have Yi : Integrable Y μ := (shift b).integrable one
  have Ey : (∫ y,Y y ∂μ)=b := by
    simp [Y,integral_sub (integrable_const _) (hm.integrable one),center]
  have first : |b| ≤ ∫ y,|Y y| ∂μ := by
    simpa only [Real.norm_eq_abs,Ey] using norm_integral_le_integral_norm (μ := μ) Y
  apply (rpow_le_rpow (abs_nonneg b) first pos.le).trans
  exact (convexOn_rpow hq).map_integral_le (continuous_rpow_const pos.le).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun y => abs_nonneg (Y y)) Yi.abs (int _ (shift b))

end MathlibExt.Complexity
