/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.ContinuousDistributions
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.GaussianTwoSigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

-- It suffices for the proposed fit to beat the single equatorial competitor.
private lemma head_zero_of_equator_comparison
    {V : Type*} [NormedAddCommGroup V]
    {a y t : ℝ} {z w : V} (ha : 0 < a) (hz : 2 ≤ ‖z‖)
    (hcut : a * |y| ≤ 2 * (‖z‖ - 2))
    (hw : ‖w‖ ≤ 2 - (2 / a) * |t|)
    (hfit : (y - t) ^ 2 + ‖z - w‖ ^ 2 ≤ y ^ 2 + (‖z‖ - 2) ^ 2) :
    t = 0 := by
  have hcoef : |y| ≤ (2 / a) * (‖z‖ - 2) := by
    calc
      |y| ≤ (2 * (‖z‖ - 2)) / a := (le_div_iff₀ ha).2 (by linarith)
      _ = _ := by ring
  have hgap : (‖z‖ - 2) + (2 / a) * |t| ≤ ‖z - w‖ := by
    linarith only [norm_sub_norm_le z w, hw]
  have hgap0 : 0 ≤ (‖z‖ - 2) + (2 / a) * |t| :=
    add_nonneg (sub_nonneg.mpr hz) (mul_nonneg (by positivity) (abs_nonneg _))
  have hs := pow_le_pow_left₀ hgap0 hgap 2
  have hcross : y * t ≤ |y| * |t| := by
    simpa only [abs_mul] using le_abs_self (y * t)
  have hcross' := mul_le_mul_of_nonneg_right hcoef (abs_nonneg t)
  by_contra ht
  nlinarith only [hfit, hs, hcross, hcross', sq_nonneg ((2 / a) * |t|),
    sq_pos_of_ne_zero ht]

-- Chi-square concentration with a coarse constant; no asymptotic approximation.
private lemma squared_tail_mass {m : ℕ} (hm : 32 ≤ m) :
    let Q := Measure.pi fun _ : Fin m => gaussianReal 0 1
    3 / 4 ≤ Q.real {x : Fin m → ℝ | (m : ℝ) / 2 ≤ ∑ i, x i ^ 2} := by
  classical
  intro Q
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let S := fun x : Fin m → ℝ => ∑ i, x i ^ 2
  have h32 : (32 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : 0 < (m : ℝ) := by linarith
  have ha : 0 < (m : ℝ) / 2 := by positivity
  have hr : 0 < (1 / 2 : ℝ) := by norm_num
  have hSm : Measurable S := by dsimp [S]; fun_prop
  have hl : HasLaw S (chiSquareMeasure m) Q := by
    refine ⟨hSm.aemeasurable, ?_⟩
    simpa only [S, Q, Finset.card_univ, Fintype.card_fin] using
      (pi_gaussianReal_map_sum_sq (ι := Fin m) (s := Finset.univ) Finset.univ_nonempty)
  have lp : MemLp S 2 Q := by
    apply hl.memLp
    rw [chiSquareMeasure]
    exact memLp_id_gammaMeasure ha hr
  have mean : (∫ x, S x ∂Q) = (m : ℝ) := by
    rw [hl.integral_eq, chiSquareMeasure, integral_id_gammaMeasure ha hr]
    ring
  have var : variance S Q = 2 * m := by
    rw [hl.variance_eq, chiSquareMeasure, variance_id_gammaMeasure ha hr]
    ring
  have cheb := meas_ge_le_variance_div_sq lp ha
  rw [mean, var] at cheb
  have sub : {x | S x < (m : ℝ) / 2} ⊆
      {x | (m : ℝ) / 2 ≤ |S x - m|} := by
    intro x hx
    change S x < (m : ℝ) / 2 at hx
    change (m : ℝ) / 2 ≤ |S x - m|
    rw [abs_of_nonpos (by linarith)]
    linarith
  have bad : Q.real {x | S x < (m : ℝ) / 2} ≤ 1 / 4 := by
    calc
      _ ≤ (2 * (m : ℝ)) / ((m : ℝ) / 2) ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono sub).trans cheb)
      _ = 8 / (m : ℝ) := by field_simp [hmR.ne'] ; ring
      _ ≤ _ := (div_le_iff₀ hmR).2 (by linarith)
  have hset : {x | (m : ℝ) / 2 ≤ S x} = {x | S x < (m : ℝ) / 2}ᶜ := by
    ext x
    simp
  change 3 / 4 ≤ Q.real {x | (m : ℝ) / 2 ≤ S x}
  rw [hset, probReal_compl_eq_one_sub (measurableSet_lt hSm measurable_const)]
  linarith

/-- **Bounded risk and large projection risk on a tapered Gaussian parameter set.**

Split $d=m+1$ real coordinates into a scalar and a Euclidean tail. Let $a^4=d$
and $a\ge8$. The feasible means $(t,w)$ satisfy $|t|\le a$ and
$\|w\|_2\le2-2|t|/a$. Under independent standard Gaussian coordinate noise,
keeping the observed scalar and setting the tail to zero has expected squared
loss at most $5$ for every feasible mean. At the tip $(a,0)$, every rule selecting
a feasible point of least squared residual has nonnegative expected squared loss
at least $a^2/2$. The comparison rule has unrestricted Euclidean output.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.15(a,b), p. 667, asks for a bounded minimax risk
and a worst-case projection risk growing at least as the square root of dimension. The tip,
finite-dimensional constants and comparison event are given here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem tapered_gaussian_projection {m : ℕ} (a : ℝ) (ha : 8 ≤ a)
    (hdim : a ^ 4 = (m : ℝ) + 1) :
    let Q := Measure.pi fun _ : Fin m => gaussianReal 0 1
    let P := (gaussianReal 0 1).prod Q
    let feasible := fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      |p.1| ≤ a ∧ ‖p.2‖ ≤ 2 - (2 / a) * |p.1|
    let loss := fun (y : ℝ) (z : EuclideanSpace ℝ (Fin m))
        (p : ℝ × EuclideanSpace ℝ (Fin m)) =>
      (y - p.1) ^ 2 + ‖z - p.2‖ ^ 2
    (∀ p, feasible p →
      (∫ ω : ℝ × (Fin m → ℝ), ((p.1 + ω.1) - p.1) ^ 2 + ‖p.2‖ ^ 2 ∂P) ≤ 5) ∧
    ∀ M : ℝ → EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m),
      (∀ y z, feasible (M y z) ∧ ∀ p, feasible p → loss y z (M y z) ≤ loss y z p) →
      ENNReal.ofReal (a ^ 2 / 2) ≤
        ∫⁻ ω : ℝ × (Fin m → ℝ),
          ENNReal.ofReal (loss a 0 (M (a + ω.1) (WithLp.toLp 2 ω.2))) ∂P := by
  classical
  intro Q P feasible loss
  have ha0 : 0 < a := by linarith
  have ha4 : (8 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha 4
  have hmR : (32 : ℝ) ≤ m := by norm_num at ha4; linarith
  have hm : 32 ≤ m := by exact_mod_cast hmR
  constructor
  · intro p hp
    have hw : ‖p.2‖ ≤ 2 := by
      have h := hp.2
      linarith [mul_nonneg (show 0 ≤ 2 / a by positivity) (abs_nonneg p.1)]
    have hf : HasLaw (fun ω : ℝ × (Fin m → ℝ) => ω.1) (gaussianReal 0 1) P :=
      measurePreserving_fst.hasLaw
    have hi : Integrable (fun u : ℝ => u ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have he : (∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1) = 1 := by
      simpa using
        MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 1
    simp only [add_sub_cancel_left]
    calc
      _ = ∫ u : ℝ, u ^ 2 + ‖p.2‖ ^ 2 ∂gaussianReal 0 1 :=
        hf.integral_comp (f := fun u : ℝ => u ^ 2 + ‖p.2‖ ^ 2) (by fun_prop)
      _ = 1 + ‖p.2‖ ^ 2 := by rw [integral_add hi (integrable_const _), he]; simp
      _ ≤ _ := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2]
  · intro M hM
    let B := {x : Fin m → ℝ | (m : ℝ) / 2 ≤ ∑ i, x i ^ 2}
    let C := Ioo (-2 : ℝ) 2 ×ˢ B
    have hBm : MeasurableSet B :=
      measurableSet_le measurable_const (by fun_prop)
    have hCm : MeasurableSet C := measurableSet_Ioo.prod hBm
    have hhead : 19 / 20 < (gaussianReal 0 1).real (Ioo (-2 : ℝ) 2) := by
      simpa using gaussianReal_Ioo_two_sigma_gt 0 (v := 1) one_ne_zero
    have htail : 3 / 4 ≤ Q.real B := squared_tail_mass hm
    have hmass : 1 / 2 ≤ P.real C := by
      change 1 / 2 ≤ ((gaussianReal 0 1).prod Q).real (Ioo (-2 : ℝ) 2 ×ˢ B)
      rw [measureReal_prod_prod]
      calc
        (1 / 2 : ℝ) ≤ (19 / 20) * (3 / 4) := by norm_num
        _ ≤ _ := mul_le_mul hhead.le htail (by norm_num) measureReal_nonneg
    have onC (ω : ℝ × (Fin m → ℝ)) (hω : ω ∈ C) :
        a ^ 2 ≤ loss a 0 (M (a + ω.1) (WithLp.toLp 2 ω.2)) := by
      let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ω.2
      let y := a + ω.1
      let p := M y z
      have hhead' : -2 < ω.1 ∧ ω.1 < 2 := hω.1
      have hsq : (m : ℝ) / 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact hω.2
      have hy : |y| ≤ a + 2 := by
        dsimp only [y]
        rw [abs_of_nonneg (by linarith [hhead'.1])]
        linarith [hhead'.2]
      have hz : 2 ≤ ‖z‖ := by
        by_contra! h
        nlinarith only [hsq, hmR,
          mul_pos (sub_pos.mpr h) (show 0 < 2 + ‖z‖ by positivity)]
      have hnum : a ^ 2 + 2 * a + 4 ≤ (4 / 3 : ℝ) * a ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha)
          (show 0 ≤ a + 2 by linarith)]
      have hrad : (4 / 3 : ℝ) * a ^ 2 ≤ 2 * ‖z‖ := by
        by_contra! h
        have hpos : 0 < (4 / 3 : ℝ) * a ^ 2 + 2 * ‖z‖ := by positivity
        nlinarith only [mul_pos (sub_pos.mpr h) hpos, hsq, hdim, ha4]
      have hcut : a * |y| ≤ 2 * (‖z‖ - 2) := by
        nlinarith only [mul_le_mul_of_nonneg_left hy ha0.le, hnum, hrad]
      let c := 2 / ‖z‖
      have hr : 0 < ‖z‖ := by linarith
      have hc : 0 ≤ c := div_nonneg (by norm_num) hr.le
      have hc1 : c ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
      have hlen : ‖c • z‖ = 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
        exact div_mul_cancel₀ _ hr.ne'
      have hres : ‖z - c • z‖ = ‖z‖ - 2 := by
        rw [show z - c • z = (1 - c) • z by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc1)]
        change (1 - 2 / ‖z‖) * ‖z‖ = _
        field_simp [hr.ne']
      have hf : feasible (0, c • z) := by
        change |(0 : ℝ)| ≤ a ∧ ‖c • z‖ ≤ 2 - (2 / a) * |(0 : ℝ)|
        simp [hlen, ha0.le]
      have hbest := (hM y z).2 (0, c • z) hf
      change (y - p.1) ^ 2 + ‖z - p.2‖ ^ 2 ≤
        (y - 0) ^ 2 + ‖z - c • z‖ ^ 2 at hbest
      rw [sub_zero, hres] at hbest
      have hzero : p.1 = 0 :=
        head_zero_of_equator_comparison ha0 hz hcut (hM y z).1.2 hbest
      change a ^ 2 ≤ (a - p.1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin m)) - p.2‖ ^ 2
      rw [hzero, sub_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    calc
      ENNReal.ofReal (a ^ 2 / 2) ≤ ENNReal.ofReal (a ^ 2 * P.real C) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_le_mul_of_nonneg_left hmass (sq_nonneg a)]
      _ = ∫⁻ _ω in C, ENNReal.ofReal (a ^ 2) ∂P := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg a), ofReal_measureReal]
      _ ≤ ∫⁻ ω in C,
          ENNReal.ofReal (loss a 0 (M (a + ω.1) (WithLp.toLp 2 ω.2))) ∂P :=
        setLIntegral_mono' hCm fun ω hω => ENNReal.ofReal_le_ofReal (onC ω hω)
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end InformationTheory
