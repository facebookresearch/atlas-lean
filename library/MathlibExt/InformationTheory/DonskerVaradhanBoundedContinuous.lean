/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Polish
import MathlibExt.InformationTheory.DonskerVaradhanFormula
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The Donsker–Varadhan formula over bounded continuous functions

For probability measures `P` and `Q` on a Polish space with its Borel σ-algebra,

`KL(P ‖ Q) = sup_f (∫ f dP - log ∫ exp f dQ)`,

the supremum being over bounded continuous `f`.

## Proof idea

The inequality `≥` is `ofReal_integral_sub_log_integral_exp_le_klDiv`, since a bounded continuous
function is bounded and measurable. For `≤`, start from the formula over bounded measurable
functions (`klDiv_eq_iSup`). A bounded measurable `f` with `|f| ≤ M` is approximated in
`L¹(P + Q)` by bounded continuous functions (`Integrable.exists_boundedContinuous_integral_sub_le`;
finite measures on a Polish space are weakly regular). Clipping the approximants to `[-M, M]`
keeps them continuous and only shrinks the error, and `exp` is `exp M`-Lipschitz on
`(-∞, M]`, so both `∫ g dP` and `∫ exp g dQ` converge to those of `f`.

## References

* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
  (§4.3, Theorem 4.6, (4.12), pp. 72–73)][polyanskiy2024itbook]

## Main results

* `klDiv_eq_iSup_boundedContinuous`: the Donsker–Varadhan formula over bounded continuous
  functions, as an equality in the extended reals.
-/

@[expose] public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace MathlibExt.InformationTheory.DonskerVaradhan

private theorem abs_exp_sub_le {C x y : ℝ} (hx : x ≤ C) (hy : y ≤ C) :
    |Real.exp x - Real.exp y| ≤ Real.exp C * |x - y| := by
  simp only [← Real.norm_eq_abs]
  apply (convex_Iic C).norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (fun x _ => Real.differentiableAt_exp) _ hy hx
  intro z hz
  rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr hz

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

-- The formula with the positive part, in `ℝ≥0∞`.
private theorem klDiv_eq_iSup_ofReal_boundedContinuous (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ f : X →ᵇ ℝ, ENNReal.ofReal ((∫ x, f x ∂P) -
        Real.log (∫ x, Real.exp (f x) ∂Q)) := by
  refine le_antisymm ?_ (iSup_le fun f => ?_)
  swap
  · exact ofReal_integral_sub_log_integral_exp_le_klDiv f.continuous.measurable
      (fun x => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  rw [klDiv_eq_iSup]
  refine iSup₂_le fun f ⟨hf, C, hC⟩ => ?_
  -- Clip the continuous approximants so that exponentiation preserves L¹ convergence.
  let M := |C|
  have hM : ∀ x, |f x| ≤ M := fun x => (hC x).trans (le_abs_self C)
  let μ := Q + P
  have hi : Integrable f μ := (integrable_of_bounded hf hM).1
  have hApprox (n : ℕ) : ∃ g : X →ᵇ ℝ, (∫ x, ‖f x - g x‖ ∂μ) ≤ ((n : ℝ) + 1)⁻¹ ∧
      Integrable g μ :=
    hi.exists_boundedContinuous_integral_sub_le
      (show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
  choose g hgn hgi using hApprox
  let clip (t : ℝ) := min (max (-M) t) M
  have hclip : LipschitzWith 1 clip := (LipschitzWith.id.const_max (-M)).min_const M
  let v (n : ℕ) := BoundedContinuousFunction.comp clip hclip (g n)
  have hclip_id (x : X) : clip (f x) = f x := by
    have hx := abs_le.mp (hM x)
    simp [clip, max_eq_right hx.1, min_eq_left hx.2]
  have hv (n : ℕ) (x : X) : |v n x| ≤ M := by
    apply abs_le.mpr
    have hM0 : 0 ≤ M := abs_nonneg C
    change -M ≤ clip (g n x) ∧ clip (g n x) ≤ M
    exact ⟨le_min (le_max_left _ _) (neg_nonpos.mpr hM0 |>.trans hM0), min_le_right _ _⟩
  have herr (n : ℕ) (x : X) : ‖f x - v n x‖ ≤ ‖f x - g n x‖ := by
    change ‖f x - clip (g n x)‖ ≤ _
    simpa only [dist_eq_norm, hclip_id, NNReal.coe_one, one_mul] using
      hclip.dist_le_mul (f x) (g n x)
  have hErr (ν : Measure X) (hle : ν ≤ μ) (n : ℕ) :
      (∫ x, ‖f x - v n x‖ ∂ν) ≤ ((n : ℝ) + 1)⁻¹ := by
    have hi' : Integrable (fun x => ‖f x - g n x‖) μ := (hi.sub (hgi n)).norm
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hi'.mono_measure hle) (Eventually.of_forall (herr n))).trans
      ((integral_mono_measure hle (Eventually.of_forall fun _ => norm_nonneg _) hi').trans (hgn n))
  have hQ : Q ≤ μ := by intro s; simp [μ]
  have hP : P ≤ μ := by intro s; simp [μ]
  have hz : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have htP : Tendsto (fun n => ∫ x, v n x ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
    rw [norm_sub_rev, ← integral_sub (hi.mono_measure hP)
      (integrable_of_bounded (v n).continuous.measurable (hv n)).1]
    exact (norm_integral_le_integral_norm _).trans (hErr _ hP n)
  have htQ : Tendsto (fun n => ∫ x, Real.exp (v n x) ∂Q) atTop
      (𝓝 (∫ x, Real.exp (f x) ∂Q)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hz.const_mul (Real.exp M))
    rw [norm_sub_rev, ← integral_sub (integrable_of_bounded hf hM).2
      (integrable_of_bounded (v n).continuous.measurable (hv n)).2]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, Real.exp M * ‖f x - v n x‖ ∂Q := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        · exact (((hi.mono_measure hQ).sub
            (integrable_of_bounded (v n).continuous.measurable (hv n)).1).norm).const_mul _
        · exact Eventually.of_forall fun x => by
            simpa only [Real.norm_eq_abs] using abs_exp_sub_le
              ((abs_le.mp (hM x)).2) ((abs_le.mp (hv n x)).2)
      _ ≤ _ := by rw [integral_const_mul]; gcongr; exact hErr _ hQ n
  have hpos : 0 < ∫ x, Real.exp (f x) ∂Q := integral_exp_pos (integrable_of_bounded hf hM).2
  apply le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
    (htP.sub (htQ.log hpos.ne')))
  exact Eventually.of_forall fun n => le_iSup (f := fun u : X →ᵇ ℝ =>
    ENNReal.ofReal ((∫ x, u x ∂P) - Real.log (∫ x, Real.exp (u x) ∂Q))) (v n)

/-- **Donsker–Varadhan formula over bounded continuous functions on a Polish space.** Let $X$ be
a Polish space, that is, a separable topological space whose topology is induced by a complete
metric, with its Borel σ-algebra, and let $P$ and $Q$ be probability measures on $X$. Write
$\mathrm{KL}(P \,\|\, Q) \in [0, \infty]$ for the Kullback–Leibler divergence of $P$ from $Q$ and
$\log$ for the natural logarithm. Then
$$\mathrm{KL}(P \,\|\, Q) = \sup_{f} \Bigl( \int_X f \, dP - \log \int_X e^{f} \, dQ \Bigr),$$
the supremum being taken in $[-\infty, \infty]$ over all bounded continuous functions
$f \colon X \to \mathbb{R}$.

Source claims: The source states the formula for probability measures on a normal topological
space, for example a metric space, with its Borel σ-algebra, and takes $\log$ and $\exp$ to a
common base (Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Theorem 4.6,
(4.12), p. 72; general conventions, p. 1). Its proof approximates simple functions by bounded
continuous ones through compact sets inside and open sets around the sets where a simple function
is constant, which, it notes, exist for finite measures on Polish spaces (pp. 72–73). The
assumption that $X$ is Polish and the base $e$ are this statement's choices.

Sources: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§4.3,
Theorem 4.6, (4.12), p. 72, with its proof on pp. 72–73; general conventions,
p. 1)][polyanskiy2024itbook]. -/
theorem klDiv_eq_iSup_boundedContinuous (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (klDiv P Q : EReal) =
      ⨆ f : X →ᵇ ℝ, (((∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q) : ℝ) : EReal) := by
  set a : (X →ᵇ ℝ) → ℝ := fun f => (∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q)
  have H := klDiv_eq_iSup_ofReal_boundedContinuous P Q
  change (klDiv P Q : EReal) = ⨆ f, (a f : EReal)
  change klDiv P Q = ⨆ f, ENNReal.ofReal (a f) at H
  have ha0 : a 0 = 0 := by simp [a]
  have hS0 : (0 : EReal) ≤ ⨆ f, (a f : EReal) := by
    simpa [ha0] using le_iSup (fun f => (a f : EReal)) 0
  refine le_antisymm ?_ (iSup_le fun f => ?_)
  · rw [← EReal.coe_toENNReal hS0, EReal.coe_ennreal_le_coe_ennreal_iff, H]
    refine iSup_le fun f => ?_
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
      EReal.coe_toENNReal hS0, EReal.coe_strictMono.monotone.map_max, EReal.coe_zero]
    exact max_le (le_iSup (fun f => (a f : EReal)) f) hS0
  · refine (EReal.coe_le_coe_iff.mpr (le_max_left (a f) 0)).trans ?_
    rw [← EReal.coe_ennreal_ofReal, EReal.coe_ennreal_le_coe_ennreal_iff, H]
    exact le_iSup (fun f => ENNReal.ofReal (a f)) f

end MathlibExt.InformationTheory.DonskerVaradhan
