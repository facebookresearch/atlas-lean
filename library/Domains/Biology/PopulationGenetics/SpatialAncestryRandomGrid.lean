/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A stationary allele-frequency field without quadratic covariance loss -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology Interval

namespace SpatialAncestry

noncomputable section

/-- Sample a uniform shift in each coordinate of the unit square grid, independently of an
independent fair binary label on every cell of `ℤ²`. The phase measure is Lebesgue measure on
`[0,1)`, which has total mass one.

Sources:
- Counterexample constructed here for the local approximation in Bhaskar, Javanmard, Courtade
  and Tse, doi:10.1093/bioinformatics/btw720, Supplementary Information, equations (16)–(18). -/
def gridLaw : Measure ((ℝ × ℝ) × ((ℤ × ℤ) → Bool)) :=
  let U := volume.restrict (Ico (0 : ℝ) 1)
  (U.prod U).prod (Measure.infinitePi fun _ : ℤ × ℤ ↦
    bernoulliMeasure true false ⟨1/2, by norm_num⟩)

/-- The allele frequency at `z` is `3/4` for a true label and `1/4` for a false one, with cell
index `floor(z+u)` coordinatewise for the sampled phase `u`.

Sources:
- Constructed here for the stationary model of Bhaskar, Javanmard, Courtade and Tse,
  doi:10.1093/bioinformatics/btw720, equation (10). -/
def gridFrequency (z : ℝ × ℝ) (w : (ℝ × ℝ) × ((ℤ × ℤ) → Bool)) : ℝ :=
  if w.2 (⌊w.1.1 + z.1⌋, ⌊w.1.2 + z.2⌋) then 3/4 else 1/4

private abbrev U : Measure ℝ := volume.restrict (Ico 0 1)
private abbrev coin := bernoulliMeasure true false (⟨1/2, by norm_num⟩ : unitInterval)
private abbrev colors : Measure ((ℤ × ℤ) → Bool) := Measure.infinitePi fun _ : ℤ × ℤ ↦ coin
private abbrev shade (b : Bool) : ℝ := if b then 3/4 else 1/4
private abbrev cell (u z : ℝ × ℝ) : ℤ × ℤ := (⌊u.1 + z.1⌋, ⌊u.2 + z.2⌋)

private instance : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ico]⟩

/-- The product of the two uniform shifts and the independent fair cell labels has mass one.

Sources:
- Product-measure construction given here for the counterexample to deriving the local
  approximation in Bhaskar et al., doi:10.1093/bioinformatics/btw720, from stationarity alone. -/
instance gridProbability : IsProbabilityMeasure gridLaw := by
  change IsProbabilityMeasure ((U.prod U).prod colors)
  infer_instance

private lemma measurable_grid (z : ℝ × ℝ) : Measurable (gridFrequency z) := by
  have hc : Measurable fun w : (ℝ × ℝ) × ((ℤ × ℤ) → Bool) ↦ cell w.1 z := by
    unfold cell; fun_prop
  have hs : {w : (ℝ × ℝ) × ((ℤ × ℤ) → Bool) | w.2 (cell w.1 z) = true} =
      ⋃ k : ℤ × ℤ, {w | cell w.1 z = k} ∩ {w | w.2 k = true} := by ext w; simp
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet {w : (ℝ × ℝ) × ((ℤ × ℤ) → Bool) | w.2 (cell w.1 z) = true}
  rw [hs]
  apply MeasurableSet.iUnion
  intro k
  apply (hc (measurableSet_singleton k)).inter
  have hm : Measurable (fun w : (ℝ × ℝ) × ((ℤ × ℤ) → Bool) ↦ w.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact hm (t := {true}) (measurableSet_singleton true)

private lemma shade_mean (k : ℤ × ℤ) : (∫ w, shade (w k) ∂colors) = 1/2 := by
  have h := integral_map_of_stronglyMeasurable (μ := colors) (measurable_pi_apply k)
    (measurable_of_countable shade).stronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h
  rw [← h, integral_bernoulliMeasure]
  norm_num [shade]

private lemma shade_cov (i j : ℤ × ℤ) :
    (∫ w, (shade (w i) - 1/2) * (shade (w j) - 1/2) ∂colors) = if i = j then 1/16 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    calc _ = ∫ _w, (1 / 16 : ℝ) ∂colors := by
                apply integral_congr_ae
                exact ae_of_all _ fun w ↦ by cases h : w i <;> norm_num [shade, h]
         _ = _ := by simp
  · let f (b : Bool) := shade b - 1/2
    have hf := measurable_of_countable f
    have h := (iIndepFun_infinitePi (P := fun _ : ℤ × ℤ ↦ coin) (X := fun _ ↦ f)
      (fun _ ↦ hf)).indepFun hij
    rw [h.integral_fun_mul_eq_mul_integral ((hf.comp (measurable_pi_apply i)).aestronglyMeasurable)
      ((hf.comp (measurable_pi_apply j)).aestronglyMeasurable)]
    simp only [hij, ite_false]
    have hm (k : ℤ × ℤ) : (∫ w, f (w k) ∂colors) = 0 := by
      have hh := integral_map_of_stronglyMeasurable (μ := colors) (measurable_pi_apply k)
        hf.stronglyMeasurable
      rw [Measure.infinitePi_map_eval] at hh
      rw [← hh, integral_bernoulliMeasure]
      norm_num [f,shade]
    rw [hm, zero_mul]

private def sameCell (a b u : ℝ) : ℝ := if ⌊u + a⌋ = ⌊u + b⌋ then 1 else 0

private lemma sameCell_mean (a b : ℝ) :
    (∫ u, sameCell a b u ∂U) = max (1 - |b-a|) 0 := by
  let d := b-a
  let f (u : ℝ) : ℝ := if ⌊u⌋ = ⌊u+d⌋ then 1 else 0
  have hper : Function.Periodic f 1 := by
    intro u; dsimp [f]; rw [show u + 1 + d = (u+d)+1 by ring]; simp [Int.floor_add_one]
  have hshift : (∫ u in (0:ℝ)..1, sameCell a b u) = ∫ u in (0:ℝ)..1, f u := by
    have heq : sameCell a b = fun u ↦ f (u+a) := by
      funext u; dsimp [sameCell,f,d]; rw [show u+a+(b-a) = u+b by ring]
    rw [heq, intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm 1 a] using hper.intervalIntegral_add_eq a 0
  change (∫ u in Ico 0 1, sameCell a b u) = _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hshift,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  have he : EqOn f ((Ico (-d) (1-d)).indicator (fun _ ↦ (1:ℝ))) (Ico 0 1) := by
    intro u hu
    have hiff : ⌊u⌋ = ⌊u+d⌋ ↔ u ∈ Ico (-d) (1-d) := by
      rw [Int.floor_eq_zero_iff.mpr hu, eq_comm, Int.floor_eq_zero_iff]
      change 0 ≤ u+d ∧ u+d < 1 ↔ -d ≤ u ∧ u < 1-d
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [f, hiff, indicator_apply]
  rw [setIntegral_congr_fun measurableSet_Ico he, integral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Ico_inter_Ico, Real.volume_real_Ico]
  dsimp [d]
  rcases le_total 0 (b-a) with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith : -(b-a) ≤ 0),
      min_eq_left (by linarith : 1-(b-a) ≤ 1), sub_zero]
  · rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ -(b-a)),
      min_eq_right (by linarith : 1 ≤ 1-(b-a))]

private lemma grid_bound (z : ℝ × ℝ) (w) : |gridFrequency z w| ≤ 1 := by
  unfold gridFrequency; split <;> norm_num

/-- The shifted, independently labeled square grid has allele frequency `1/2` in expectation
at every position, and covariance `(1-|h₁|)₊ (1-|h₂|)₊ / 16` at displacement `h`. In
particular its first and second moments are stationary on the whole plane.

Sources:
- Constructed and computed here for comparison with Bhaskar, Javanmard, Courtade and Tse,
  doi:10.1093/bioinformatics/btw720, equations (10) and (16). -/
theorem stationaryGridMoments (z z' : ℝ × ℝ) :
    (∫ w, gridFrequency z w ∂gridLaw) = 1/2 ∧
    cov[gridFrequency z, gridFrequency z'; gridLaw] =
      max (1 - |z'.1-z.1|) 0 * max (1 - |z'.2-z.2|) 0 / 16 := by
  have hm (a : ℝ × ℝ) : (∫ w, gridFrequency a w ∂gridLaw) = 1/2 := by
    have hi : Integrable (gridFrequency a) gridLaw := Integrable.of_bound
      (measurable_grid a).aestronglyMeasurable 1 (ae_of_all _ (by simpa using grid_bound a))
    rw [show gridLaw = (U.prod U).prod colors from rfl, integral_prod _ hi]
    change (∫ u, ∫ w, shade (w (cell u a)) ∂colors ∂U.prod U) = _
    simp only [shade_mean, integral_const, probReal_univ, one_smul]
  refine ⟨hm z, ?_⟩
  rw [covariance, hm z, hm z']
  let g (w : (ℝ × ℝ) × ((ℤ × ℤ) → Bool)) :=
    (gridFrequency z w - 1/2) * (gridFrequency z' w - 1/2)
  have hi : Integrable g gridLaw := Integrable.of_bound
    (((measurable_grid z).sub_const _).mul ((measurable_grid z').sub_const _)).aestronglyMeasurable
    1 (ae_of_all _ fun w ↦ by dsimp [g,gridFrequency]; split <;> split <;> norm_num)
  change (∫ w, g w ∂(U.prod U).prod colors) = _
  rw [integral_prod _ hi]
  change (∫ u, (∫ w, (shade (w (cell u z)) - 1/2) * (shade (w (cell u z')) - 1/2) ∂colors)
    ∂U.prod U) = _
  simp_rw [shade_cov]
  have hsplit (u : ℝ × ℝ) : (if cell u z = cell u z' then (1:ℝ)/16 else 0) =
      (sameCell z.1 z'.1 u.1 * sameCell z.2 z'.2 u.2) / 16 := by
    simp only [cell, Prod.mk.injEq, sameCell]; split_ifs <;> simp_all
  simp_rw [hsplit]; rw [integral_div, integral_prod_mul, sameCell_mean, sameCell_mean]

/-- For the stationary shifted grid and a horizontal separation of `|t| ≤ 1`, the loss of
covariance is exactly `|t|/16`; in particular it is not second order at zero.

Sources:
- Derived here for the model of Bhaskar, Javanmard, Courtade and Tse,
  doi:10.1093/bioinformatics/btw720, Supplementary Information, equations (10) and (16). -/
theorem stationaryGridLoss {t : ℝ} (ht : |t| ≤ 1) :
    cov[gridFrequency 0, gridFrequency 0; gridLaw] -
      cov[gridFrequency 0, gridFrequency (t,0); gridLaw] = |t|/16 := by
  rw [(stationaryGridMoments 0 0).2, (stationaryGridMoments 0 (t,0)).2]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero, max_eq_left zero_le_one,
    max_eq_left (sub_nonneg.mpr ht), mul_one]; ring

/-- No real quadratic coefficient gives a cubic-order approximation to the horizontal covariance
loss of the stationary grid. This rules out every fixed linear change of coordinates, since its
squared norm on a horizontal displacement is a constant times `t²`.

Sources:
- Counterexample derived here to inferring equation (16) from stationarity alone in Bhaskar,
  Javanmard, Courtade and Tse, doi:10.1093/bioinformatics/btw720. -/
theorem stationaryGridNotQuadratic (a : ℝ) :
    ¬ (fun t : ℝ ↦ cov[gridFrequency 0, gridFrequency 0; gridLaw] -
      cov[gridFrequency 0, gridFrequency (t,0); gridLaw] - a*t^2) =O[𝓝 0] fun t ↦ |t|^3 := by
  intro h
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp h
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hb
  let t := min (min (δ/2) (1/2)) (1/(32*(C+|a|+1)))
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := (min_le_left ..).trans_lt ((min_le_left ..).trans_lt (by linarith))
  have ht1 : t ≤ 1 := (min_le_left ..).trans ((min_le_right ..).trans (by norm_num))
  have hsmall : t*(32*(C+|a|+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have H := hd (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htδ)
  rw [stationaryGridLoss (by rwa [abs_of_pos ht])] at H
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos ht] at H
  have HH := (le_abs_self _).trans H
  have hcube : C*t^3 ≤ C*t^2 := by
    nlinarith only [mul_nonneg (mul_nonneg hC.le (sq_nonneg t)) (sub_nonneg.mpr ht1)]
  have hq : 1/16 ≤ (C+|a|)*t := by
    apply (mul_le_mul_iff_of_pos_right ht).mp
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg t)]
  nlinarith only [hq, hsmall, ht]

/-- No linear transformation `J` from the plane to a real normed space gives a cubic-order
remainder for the covariance loss along horizontal displacements `(t,0)` in the stationary grid.

Sources:
- Derived here for the local-distance expression in Bhaskar, Javanmard, Courtade and Tse,
  doi:10.1093/bioinformatics/btw720, equation (17). -/
theorem stationaryGridNotLinearDistance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : (ℝ × ℝ) →ₗ[ℝ] E) :
    ¬ (fun t : ℝ ↦ cov[gridFrequency 0, gridFrequency 0; gridLaw] -
      cov[gridFrequency 0, gridFrequency (t,0); gridLaw] - ‖J (t,0)‖ ^ 2) =O[𝓝 0]
        fun t ↦ |t|^3 := by
  have hj (t : ℝ) : ‖J (t,0)‖^2 = ‖J (1,0)‖^2 * t^2 := by
    rw [show (t,(0:ℝ)) = t • ((1,0) : ℝ × ℝ) by simp, map_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, mul_comm]
  intro h
  apply stationaryGridNotQuadratic (‖J (1,0)‖^2)
  convert h using 2 with t
  rw [hj t]

end

end SpatialAncestry
