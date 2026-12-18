/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.TruncatedGaussianCopula
import MathlibExt.Probability.Statistics.KendallTau
import MathlibExt.Probability.Statistics.TruncatedGaussianCopulaFit
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Probability.Distributions.Gaussian.Fernique

open ProbabilityTheory ProbabilityTheory.TruncatedGaussianCopula MeasureTheory

noncomputable section

-- Values below and exactly at the cutoff collapse to the same point; a survivor is unshifted.
example : observe 2 (-4) = 0 ∧ observe 2 2 = 0 ∧ observe 2 3 = 3 := by norm_num [observe]

-- A tie in just one coordinate scores zero even when the other one is strictly ordered.
example : kendallTauKernel ![(observe 2 1, (7 : ℝ)), (observe 2 2, 1)] = 0 := by
  norm_num [kendallTauKernel, observe, Real.sign]

-- A zero versus a survivor is not a tie. These orders disagree, so the contribution is -1.
example : kendallTauKernel ![(observe 2 2, (7 : ℝ)), (observe 2 3, 1)] = -1 := by
  norm_num [kendallTauKernel, observe, Real.sign]

-- Strictly ordered survivors in both coordinates contribute +1.
example : kendallTauKernel ![(observe 1 4, observe 2 8), (observe 1 3, observe 2 7)] = 1 := by
  norm_num [kendallTauKernel, observe, Real.sign]

-- A nonidentity transform distinguishes the raw cutoff 1 from the normal cutoff -2.
example {P : Measure (Fin 2 → ℝ)} {S} (h : IsCopulaLaw P (fun _ u => u - 3) S) :
    P.real {u | observe 1 (u 0) = 0} = cdf (gaussianReal 0 1) (-2) := by
  convert h.prob_zero 0 (by norm_num : (0 : ℝ) < 1) using 1; norm_num

example {P : Measure (Fin 2 → ℝ)} {f S} (h : IsCopulaLaw P f S) :
    P {u | observe 1 (u 0) = 3} = 0 := h.measure_singleton_of_ne_zero 0 1 (by norm_num)

-- Coordinates 0 and 1 in A are independent; in B their covariance is r.
-- The last pair of signs also differs, at the same nonzero r.
example : sigmaA (1/2) 0 1 = 0 ∧ sigmaB (1/2) 0 1 = 1/2 ∧
    sigmaA (1/2) 2 3 = -(1/2) ∧ sigmaB (1/2) 2 3 = 1/2 := by
  norm_num [sigmaA, sigmaB]

example (a : ℝ) : bridge a (-2) 0 = 0 := bridge_zero _ _

-- A nonzero-correlation oracle, using only Gaussian marginals and covariance.
-- At r = 1 the last two A coordinates are opposites: its lower orthant is null.
-- In B the first two coordinates agree, as do the last two. At cutoffs -1 the
-- remaining two half-spaces have masses Φ(1) and 1/2, whose sum exceeds one.
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)
private abbrev coord (i : Fin 4) (z : E₄) : ℝ := z i

private lemma standard_coord {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (i : Fin 4) (hd : S i i = 1) :
    HasLaw (coord i) (gaussianReal 0 1) (multivariateGaussian 0 S) := by
  simpa [coord, hd] using (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).hasLaw

-- Perfect (anti)correlation makes the appropriate coordinate difference (sum) identically
-- zero almost surely, by its variance and its mean. Parameterize the sign by a Boolean so
-- the same moment calculation applies in both orthants.
private lemma coord_perfect {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (i j : Fin 4) (hi : S i i = 1) (hj : S j j = 1) (same : Bool)
    (hij : S i j = if same then 1 else -1) :
    ∀ᵐ z ∂multivariateGaussian 0 S, coord i z = if same then coord j z else -coord j z := by
  have li := standard_coord hS i hi
  have lj := standard_coord hS j hj
  have mi := li.memLp IsGaussian.memLp_two_id
  have mj := lj.memLp IsGaussian.memLp_two_id
  have ei : ∫ z, coord i z ∂multivariateGaussian 0 S = 0 :=
    li.integral_eq.trans integral_id_gaussianReal
  have ej : ∫ z, coord j z ∂multivariateGaussian 0 S = 0 :=
    lj.integral_eq.trans integral_id_gaussianReal
  have vi := (variance_eval_multivariateGaussian (μ := 0) hS i).trans hi
  have vj := (variance_eval_multivariateGaussian (μ := 0) hS j).trans hj
  have cij := (covariance_eval_multivariateGaussian (μ := 0) hS i j).trans hij
  cases same
  · have hv : variance (fun z => coord i z + coord j z) (multivariateGaussian 0 S) = 0 := by
      rw [variance_fun_add mi mj, vi, vj, cij]; norm_num
    have he := ae_eq_integral_of_variance_eq_zero (mi.add mj) hv
    filter_upwards [he] with z hz
    change coord i z + coord j z = ∫ w, coord i w + coord j w ∂multivariateGaussian 0 S at hz
    rw [integral_add (mi.integrable (by norm_num)) (mj.integrable (by norm_num)), ei, ej] at hz
    simpa using eq_neg_of_add_eq_zero_left (by simpa using hz)
  · have hv : variance (fun z => coord i z - coord j z) (multivariateGaussian 0 S) = 0 := by
      rw [variance_fun_sub mi mj, vi, vj, cij]; norm_num
    have he := ae_eq_integral_of_variance_eq_zero (mi.sub mj) hv
    filter_upwards [he] with z hz
    change coord i z - coord j z = ∫ w, coord i w - coord j w ∂multivariateGaussian 0 S at hz
    rw [integral_sub (mi.integrable (by norm_num)) (mj.integrable (by norm_num)), ei, ej] at hz
    simpa using sub_eq_zero.mp (by simpa using hz)

namespace MathlibExtTest.TruncatedGaussianCopula

/-- A sign-sensitive regression for the actual bridge, not for its deferred identification
with population tau. With unit correlation and latent cutoffs `-1`, `B` has positive mass
and `A` has zero mass. -/
public theorem bridge_negative_cutoffs_pos : 0 < bridge (-1) (-1) 1 := by
  obtain ⟨ha, hb⟩ := bridge_matrices_posSemidef (r := 1) (by constructor <;> norm_num)
  have ha23 := coord_perfect ha 2 3 (by rfl) (by rfl) false (by norm_num [sigmaA])
  have hb01 := coord_perfect hb 0 1 (by rfl) (by rfl) true (by rfl)
  have hb23 := coord_perfect hb 2 3 (by rfl) (by rfl) true (by rfl)
  have a0 : thresholdCdf (sigmaA 1) (-1) (-1) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
    have hz := (standard_coord ha 2 rfl).measure_eq (p := fun z => z = 0)
      (measurableSet_singleton 0)
    apply (measureReal_eq_zero_iff).2
    apply measure_mono_null_ae _ (hz.trans (measure_singleton 0))
    filter_upwards [ha23] with z he
    rintro ⟨_, _, h₂, h₃⟩
    change z 2 = -z 3 at he
    change z 2 = 0
    linarith
  let μ := multivariateGaussian 0 (sigmaB 1)
  let L := {z : E₄ | z 0 ≤ 1}
  let H := {z : E₄ | z 2 ≤ 0}
  have hL : μ.real L = cdf (gaussianReal 0 1) 1 := by
    rw [cdf_eq_real]; exact (standard_coord hb 0 rfl).measureReal_eq measurableSet_Iic
  have hH : μ.real H = 1 / 2 := by
    rw [← cdf_gaussianReal_zero, cdf_eq_real]
    exact (standard_coord hb 2 rfl).measureReal_eq measurableSet_Iic
  have hbCDF : thresholdCdf (sigmaB 1) (-1) (-1) = μ.real (L ∩ H) := by
    apply measureReal_congr
    filter_upwards [hb01, hb23] with z he₁ he₂
    change z 0 = z 1 at he₁
    change z 2 = z 3 at he₂
    simp [L, H, he₁, he₂]
  have hh : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  have hu := measureReal_union_add_inter (μ := μ) (s := L) hh
  have hu1 : μ.real (L ∪ H) ≤ 1 := by
    simpa only [probReal_univ] using (measureReal_mono (μ := μ) (Set.subset_univ (L ∪ H)))
  have hs := strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero (by norm_num : (0 : ℝ) < 1)
  rw [cdf_gaussianReal_zero] at hs
  rw [bridge, a0, hbCDF]
  linarith

#print axioms bridge_negative_cutoffs_pos

end MathlibExtTest.TruncatedGaussianCopula

-- Endpoint zero fractions do not silently become the finite threshold zero.
example : thresholdEstimate ![(0 : ℝ), 0] = none ∧ thresholdEstimate ![(1 : ℝ), 2] = none := by
  norm_num [thresholdEstimate, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

example : thresholdEstimate ![(0 : ℝ), 2] = some (cdfQuantile (gaussianReal 0 1) (1/2)) := by
  norm_num [thresholdEstimate, Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]

-- A support gap: even at a positive value below the cutoff, the CDF is just the zero mass.
example {P : Measure (Fin 2 → ℝ)} {f S} (h : IsCopulaLaw P f S) :
    P.real {u | observe 2 (u 0) ≤ 1} = cdf (gaussianReal 0 1) (f 0 2) := by
  rw [h.observed_cdf 0 (by norm_num : (0 : ℝ) < 2)]
  norm_num

-- A nonempty model: the identity transform and identity covariance give an actual copula law.
example : IsCopulaLaw (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (fun _ u => u) 1 where
  strictMono _ := strictMono_id
  posSemidef := Matrix.PosSemidef.one
  diag_one _ := by simp
  gaussian := by
    constructor
    · change AEMeasurable (WithLp.toLp 2) _
      fun_prop
    · simpa using (map_pi_eq_stdGaussian (ι := Fin 2))

-- A column with no zeros has no finite threshold, hence cannot supply a finite pair fit.
example (r : ℝ) : ¬ IsPairFit ![(1 : ℝ), 2] ![0, 1] r := by
  rintro ⟨_, _, a, b, ha, _⟩
  norm_num [thresholdEstimate, Finset.univ_fin2,
    Finset.filter_insert, Finset.filter_singleton] at ha

-- The one-coordinate elementwise fit has no off-diagonal equations.
example : IsElementwiseFit (fun _ : Fin 2 => fun _ : Fin 1 => (0 : ℝ)) 1 := by
  refine ⟨Matrix.isSymm_one, fun _ => by simp, fun j k h => ?_⟩
  exact (h (Subsingleton.elim j k)).elim

-- With one coordinate, a neighborhood fit must set its sole coefficient to zero.
example : UsesSparseFit (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 := by
  refine ⟨by norm_num, Or.inl (fun j => ⟨rfl, fun v hv => ?_⟩)⟩
  have he : v = 0 := funext fun i => (congrArg v (Subsingleton.elim i j)).trans hv
  subst v
  exact le_rfl

-- Projecting the identity can leave it unchanged; the objective is nonnegative.
example : IsNearestCorrelation (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  refine ⟨Matrix.PosSemidef.one, fun _ => by simp, fun B _ _ => ?_⟩
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  positivity

-- Both zero fractions are interior. Use a 2 × 2 factorial sample, so there is one
-- concordant and one discordant unordered pair; the other four pairs have a tie.
private abbrev colX : Fin 4 → ℝ := ![0, 2, 0, 2]
private abbrev colY : Fin 4 → ℝ := ![0, 0, 3, 3]

private lemma grid_mean (x y : Fin 4 → ℝ) (h : (x = colX ∧ y = colY) ∨
    (x = colY ∧ y = colX)) : uStatistic kendallTauKernel (fun i => (x i, y i)) = 0 := by
  let flip := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)
  let e := Equiv.embeddingCongr (Equiv.refl (Fin 2)) flip
  let K := fun f : Fin 2 ↪ Fin 4 => kendallTauKernel ((fun i => (x i, y i)) ∘ f)
  have hflip (f : Fin 2 ↪ Fin 4) : K f = -K (e f) := by
    change kendallTauKernel _ = -kendallTauKernel _
    change Real.sign (x (f 0) - x (f 1)) * Real.sign (y (f 0) - y (f 1)) =
      -(Real.sign (x (flip (f 0)) - x (flip (f 1))) * Real.sign (y (flip (f 0)) - y (flip (f 1))))
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      generalize f 0 = a <;> generalize f 1 = b <;> fin_cases a <;> fin_cases b <;>
      norm_num [flip, Equiv.trans_apply, Equiv.swap_apply_def, Real.sign, colX, colY]
  have hs := Fintype.sum_equiv e K (fun f => -K f) hflip
  rw [Finset.sum_neg_distrib] at hs
  change (∑ f, K f) / _ = 0
  rw [show (∑ f, K f) = 0 by linarith, zero_div]

private lemma grid_fit (x y : Fin 4 → ℝ) (h : (x = colX ∧ y = colY) ∨
    (x = colY ∧ y = colX)) : IsPairFit x y 0 := by
  let q := cdfQuantile (gaussianReal 0 1) (1 / 2)
  have univ4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have tx : thresholdEstimate colX = some q := by
    norm_num [thresholdEstimate, q, colX, univ4, Finset.filter_insert, Finset.filter_singleton]
  have ty : thresholdEstimate colY = some q := by
    norm_num [thresholdEstimate, q, colY, univ4, Finset.filter_insert, Finset.filter_singleton]
  refine ⟨by decide, ⟨by norm_num, by norm_num⟩, q, q, ?_, ?_, ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · dsimp only
    intro s _
    rw [grid_mean x y h, bridge_zero]
    simpa using sq_nonneg (bridge q q s)

example : IsPairFit colX colY 0 := grid_fit _ _ (Or.inl ⟨rfl, rfl⟩)

example : IsElementwiseFit (fun i => ![colX i, colY i]) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨Matrix.isSymm_one, fun _ => by simp, fun j k hjk => ?_⟩
  fin_cases j <;> fin_cases k <;> first | exact (hjk rfl).elim |
    exact grid_fit _ _ (Or.inl ⟨rfl, rfl⟩) | exact grid_fit _ _ (Or.inr ⟨rfl, rfl⟩)

-- Projecting R with off-diagonals 2 has positive squared distance, not zero. Testing
-- both a true and a false candidate distinguishes a wrong reference matrix in the objective.
private abbrev rawMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
private abbrev onesMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

-- The same sample cannot admit arbitrary off-diagonal entries just because the diagonal is one.
example : ¬ IsElementwiseFit (fun i => ![colX i, colY i]) rawMatrix := by
  intro h
  have h₀₁ := (h.2.2 0 1 (by decide)).2.1.2
  norm_num [rawMatrix] at h₀₁

private lemma ones_psd : onesMatrix.PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℝ)) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [onesMatrix, Matrix.vecMulVec]

example : IsNearestCorrelation rawMatrix onesMatrix := by
  refine ⟨ones_psd, fun i => by fin_cases i <;> rfl, fun B hB hd => ?_⟩
  have hsym : B 0 1 = B 1 0 := Matrix.IsSymm.ext_iff.mp (Matrix.isHermitian_iff_isSymm.mp hB.1) 1 0
  have hp := hB.dotProduct_mulVec_nonneg ![(1 : ℝ), -1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd, hsym] at hp
  norm_num [Fin.sum_univ_two, onesMatrix, rawMatrix, hd, hsym]
  nlinarith [sq_nonneg (1 - B 1 0)]

example : ¬ IsNearestCorrelation rawMatrix 1 := by
  intro h
  have hbad := h.2.2 onesMatrix ones_psd (fun i => by fin_cases i <;> rfl)
  norm_num [Fin.sum_univ_two, onesMatrix, rawMatrix, Matrix.one_apply] at hbad

-- Both rows have a strictly nonzero optimal off-diagonal coefficient. Its objective
-- is t² - t + |t|/2: subtract the value at 1/4 and complete the square.
example : UsesSparseFit !![1, 1/2; 1/2, 1] (1/2) !![0, 1/4; 1/4, 0] := by
  refine ⟨by norm_num, Or.inl (fun j => ⟨?_, fun v hv => ?_⟩)⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> norm_num at hv <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv] <;>
      first | nlinarith [sq_nonneg (v 0 - 1/4), le_abs_self (v 0)] |
        nlinarith [sq_nonneg (v 1 - 1/4), le_abs_self (v 1)]

-- The graphical-lasso alternative is also attainable, with a nonzero covariance off-diagonal.
-- At penalty 1/2 the off-diagonal subgradient -1 balances that covariance at precision I.
example : UsesSparseFit !![1, 1/2; 1/2, 1] (1/2) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨by norm_num, Or.inr ?_⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 0 else 1/2
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]
  change MathlibExt.Probability.Statistics.GraphicalLasso.IsGraphicalLassoEstimate P S 1
  apply (MathlibExt.Probability.Statistics.GraphicalLasso.isGraphicalLassoEstimate_iff
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [P])
    (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl) Matrix.PosDef.one).2
  refine ⟨!![1, -1; -1, 1], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Real.sign]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Set.mem_Icc]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, S, Matrix.one_apply, Matrix.hadamard_apply]

#print axioms grid_fit

example {C : Matrix (Fin 2) (Fin 2) ℝ} (h : C.PosSemidef) : (shrink (1/100) C).PosDef :=
  Matrix.PosDef.posSemidef_add (h.smul (by norm_num)) (Matrix.PosDef.one.smul (by norm_num))

-- Endpoints are legitimate singular covariance matrices, not a fallback to a Dirac law.
example : (sigmaA (-1)).PosSemidef ∧ (sigmaB 1).PosSemidef :=
  ⟨(bridge_matrices_posSemidef (r := -1) (by constructor <;> norm_num)).1,
   (bridge_matrices_posSemidef (r := 1) (by constructor <;> norm_num)).2⟩

example {P : Measure (Fin 2 → ℝ)} {f S} (h : IsCopulaLaw P f S) :
    (2 : ℝ) ∈ (P.map (fun u => observe 2 (u 0))).support := by
  rw [h.support_observed 0 (by norm_num : (0 : ℝ) < 2)]
  exact Or.inr le_rfl

#print axioms IsCopulaLaw.mean_zeroFraction
#print axioms IsCopulaLaw.support_observed
#print axioms IsCopulaLaw.marginal
#print axioms IsCopulaLaw.prob_zero_pos
#print axioms observe_mem
#print axioms observe_eq_zero_iff
#print axioms observe_lt_iff
#print axioms bridge_matrices_posSemidef
#print axioms IsCopulaLaw.observed_cdf
#print axioms IsCopulaLaw.prob_zero
#print axioms IsCopulaLaw.measure_singleton_of_ne_zero
#print axioms sign_observe_sub
#print axioms integral_sampleKendallTau
#print axioms bridge_zero
#print axioms unique_fit_on_image
