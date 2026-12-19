/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Distributions.WishartTrace
import MathlibExt.Probability.Martingale.BipowerVariation
import MathlibExt.Probability.SudakovMinoration
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import MathlibExt.Probability.BrownianQuadraticVariationMoments
import MathlibExt.Probability.ContinuousDistributions
import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Fintype.CardEmbedding
import MathlibExt.Analysis.CoveringNumbers
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Norms of Gaussian matrices and their columns

Source: A. S. Bandeira, Ten Lectures and Forty-Two Open Problems in the Mathematics of Data Science
(2015-2016), Open Problem 4.2, https://afonsobandeira.wordpress.com/2015/10/25/10l42concentration/.
UnsolvedMath record UM-02800402 (`AMR-027-0402`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The entries `X i j = b i j g_{min(i,j), max(i,j)}` (symmetric `b`, independent standard Gaussians
`g`) are independent centered Gaussians on and above the diagonal with arbitrary variances `b i j ^
2`, the setting of the problem and of Latała-van Handel-Youssef. `‖X‖` is the spectral norm
(`Matrix.Norms.L2Operator`) and `≲` means `≤ C ·` with a universal constant `C`.

The largest column controls both the largest column variance sum (after taking its square root)
and the level sets of the individual coefficients. Normalize these two bounds to one. On nearby
layers a Bandeira–van Handel comparison of closed-walk moments reduces each principal block to a
standard Gaussian matrix. The layers grow doubly exponentially, so the decreasing coefficients
pay for the increasing moment orders. On distant layers the rowwise maximum coefficients are
summable; a second-moment bound on the centered Gram matrix controls this part instead.
-/

@[expose] public section

namespace MathlibExt.Probability.GaussianMatrixNormMaxColumnAMR27Problem0402Wanted

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- The symmetric Gaussian matrix with independent centered entries `X i j = b i j g (min i j)
(max i j)` (`i ≤ j`) of variances `b i j ^ 2`, for a symmetric `b`. -/
def gaussianMatrix {d : ℕ} (b : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => b i j * g (min i j) (max i j)

/-- The largest Euclidean norm of a column, `max_k ‖A e_k‖₂`. -/
noncomputable def maxColumnNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⨆ k : Fin d, Real.sqrt (∑ i, A i k ^ 2)

/-- The Latała-Riemer-Schütt problem, with a positive answer: there is a universal constant `C`
such that every symmetric Gaussian matrix `X` with independent centered entries of arbitrary
variances satisfies `E ‖X‖ ≤ C E max_k ‖X e_k‖₂` (`‖X‖` the spectral norm, `g` independent standard
Gaussians). -/
def gaussianMatrixNormLeMaxColumn : Prop :=
  ∃ C : ℝ, ∀ (d : ℕ) (b : Matrix (Fin d) (Fin d) ℝ), b.IsSymm →
    ∫ g, ‖gaussianMatrix b g‖ ∂(Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1) ≤
      C * ∫ g, maxColumnNorm (gaussianMatrix b g) ∂(Measure.pi fun _ : Fin d =>
        Measure.pi fun _ : Fin d => gaussianReal 0 1)

variable {d : ℕ}

private lemma curry_preserves (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) ℝ)
      (Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1) (Wishart.matrixLaw n n 1) := by
  refine ⟨(MeasurableEquiv.curry ..).measurable, ?_⟩
  simpa only [Measure.infinitePi_eq_pi] using
    Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin n) => gaussianReal 0 1)

private lemma coord_preserving (i j : Fin d) :
    MeasurePreserving (fun g : Fin d → Fin d → ℝ => g i j)
      (Wishart.matrixLaw d d 1) (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).comp
    (measurePreserving_eval _ i)

private lemma entry_integrable (b : Matrix (Fin d) (Fin d) ℝ) (i k : Fin d) :
    Integrable (fun g => gaussianMatrix b g i k) (Wishart.matrixLaw d d 1) :=
  ((coord_preserving (min i k) (max i k)).integrable_comp_of_integrable
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))).const_mul (b i k)

private lemma abs_entry_le_maxColumn (A : Matrix (Fin d) (Fin d) ℝ) (i k : Fin d) :
    |A i k| ≤ maxColumnNorm A := by
  refine le_trans ?_ (Finite.le_ciSup (fun k => Real.sqrt (∑ j, A j k ^ 2)) k)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (A j k)) (Finset.mem_univ i))

private lemma integrable_maxColumn (b : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun g => maxColumnNorm (gaussianMatrix b g)) (Wishart.matrixLaw d d 1) := by
  classical
  cases isEmpty_or_nonempty (Fin d) with
  | inl h => simp [maxColumnNorm]
  | inr h =>
    let X := gaussianMatrix b
    have hm (i k : Fin d) : Measurable (fun g => X g i k) := by unfold X gaussianMatrix; fun_prop
    have hsup := Measurable.iSup (fun k : Fin d =>
      (show Measurable (fun g => Real.sqrt (∑ i, X g i k ^ 2)) by fun_prop))
    refine (integrable_finsetSum Finset.univ (fun k _ => integrable_finsetSum Finset.univ
      (fun i _ => (entry_integrable b i k).abs))).mono' hsup.aestronglyMeasurable ?_
    refine ae_of_all _ fun g => ?_
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => Real.sqrt (∑ i, X g i k ^ 2))
    change ‖⨆ k, Real.sqrt (∑ i, X g i k ^ 2)‖ ≤ ∑ l, ∑ i, |X g i l|
    rw [← hk, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑ i, |X g i l|)
      (fun l _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ k))
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i => |X g i k|) (fun i _ => abs_nonneg _)

private lemma variance_column_le (b : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    Real.sqrt (2 / Real.pi) * Real.sqrt (∑ i, b i k ^ 2) ≤
      ∫ g, maxColumnNorm (gaussianMatrix b g) ∂Wishart.matrixLaw d d 1 := by
  let μ := Wishart.matrixLaw d d 1
  let r := Real.sqrt (∑ i, b i k ^ 2)
  let f (i : Fin d) (g : Fin d → Fin d → ℝ) := |b i k| * |gaussianMatrix b g i k|
  have hf (i : Fin d) : Integrable (f i) μ := (entry_integrable b i k).abs.const_mul _
  have hi (i : Fin d) : ∫ g, f i g ∂μ = b i k ^ 2 * Real.sqrt (2 / Real.pi) := by
    have he := (coord_preserving (min i k) (max i k)).hasLaw.integral_comp
      (f := fun z => |z|) (by fun_prop)
    change ∫ g, |g (min i k) (max i k)| ∂μ = _ at he
    simp only [f, gaussianMatrix, abs_mul, integral_const_mul, he,
      MathlibExt.Probability.Martingale.integral_abs_gaussianReal]
    rw [← mul_assoc, ← sq, sq_abs]
  have h (g : Fin d → Fin d → ℝ) : ∑ i, f i g ≤ r * maxColumnNorm (gaussianMatrix b g) := by
    have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |b i k|)
      (fun i => |gaussianMatrix b g i k|)
    simp only [sq_abs] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left
      (Finite.le_ciSup (fun j => Real.sqrt (∑ i, gaussianMatrix b g i j ^ 2)) k)
      (Real.sqrt_nonneg _))
  have H := integral_mono (integrable_finsetSum Finset.univ fun i _ => hf i)
    ((integrable_maxColumn b).const_mul r) h
  change (∫ g, ∑ i, f i g ∂μ) ≤ ∫ g, r * maxColumnNorm (gaussianMatrix b g) ∂μ at H
  rw [integral_finsetSum _ fun i _ => hf i, integral_const_mul] at H
  simp only [hi, ← Finset.sum_mul] at H
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ∑ i, b i k ^ 2 := Real.sq_sqrt (by positivity)
  change Real.sqrt (2 / Real.pi) * r ≤ ∫ g, maxColumnNorm (gaussianMatrix b g) ∂μ
  rcases hr.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact integral_nonneg fun g => (abs_nonneg _).trans (abs_entry_le_maxColumn _ k k)
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [← hr2] at H
    calc
      _ = r ^ 2 * Real.sqrt (2 / Real.pi) := by ring
      _ ≤ _ := H

private lemma iid_sup_lower :
    ∃ L : ℝ, 0 < L ∧ ∀ (T : Type) [Fintype T] [Nonempty T],
      1 / L * Real.sqrt (Real.log (Fintype.card T)) ≤
        ∫ x, ⨆ i : T, x i ∂Measure.pi (fun _ : T => gaussianReal 0 1) := by
  obtain ⟨L, hL, hSud⟩ := MathlibExt.Probability.MajorizingMeasureWanted.sudakov_minoration
  refine ⟨L, hL, ?_⟩
  intro T _ _
  let P := Measure.pi fun _ : T => gaussianReal 0 1
  let X (i : T) (x : T → ℝ) := x i
  have law (i : T) : HasLaw (X i) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : T => gaussianReal 0 1) i).hasLaw
  have ind : iIndepFun X P := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hG := iIndepFun.hasGaussianLaw (fun i => (law i).hasGaussianLaw) ind
  have hm (i : T) : Measurable (X i) := measurable_pi_apply i
  have hlp (i : T) := (law i).hasGaussianLaw.memLp_two
  have hmean (i : T) : ∫ x, X i x ∂P = 0 := (law i).integral_eq.trans integral_id_gaussianReal
  refine hSud _ P T X 1 hm hG.isGaussian_map hmean zero_le_one ?_
  intro i j hij
  rw [MathlibExt.Probability.GenericChaining.canonicalDist_eq_ofReal_sqrt ((hlp i).sub (hlp j))]
  apply ENNReal.ofReal_le_ofReal
  have hcov := (ind.indepFun hij).covariance_eq_zero (hlp i) (hlp j)
  have hv (i : T) : variance (X i) P = 1 := by simp [(law i).variance_eq, variance_id_gaussianReal]
  have hvar := variance_fun_sub (hlp i) (hlp j)
  rw [hv, hv, hcov, variance_eq_integral (X := fun x => X i x - X j x) (by fun_prop),
    integral_sub ((hlp i).integrable one_le_two) ((hlp j).integrable one_le_two),
    hmean, hmean] at hvar
  simp only [sub_self, sub_zero, mul_zero] at hvar
  rw [hvar]
  exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)

private lemma entry_packing_lower :
    ∃ L : ℝ, 0 < L ∧ ∀ (d : ℕ) (b : Matrix (Fin d) (Fin d) ℝ)
      (S : Finset (Fin d × Fin d)) (_ : S.Nonempty) (a : ℝ), 0 ≤ a →
      (∀ p ∈ S, p.1 ≤ p.2 ∧ a ≤ |b p.1 p.2|) →
      a * (1 / L * Real.sqrt (Real.log S.card)) ≤
        ∫ g, maxColumnNorm (gaussianMatrix b g) ∂Wishart.matrixLaw d d 1 := by
  classical
  obtain ⟨L, hL, hmax⟩ := iid_sup_lower
  refine ⟨L, hL, ?_⟩
  intro d b S hS a ha hp
  let : Nonempty S := hS.to_subtype
  let P := Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1
  let c := MeasurableEquiv.curry (Fin d) (Fin d) ℝ
  have hc : MeasurePreserving c P (Wishart.matrixLaw d d 1) := curry_preserves d
  let X (t : S) (x : Fin d × Fin d → ℝ) := x t.1
  have hind : iIndepFun X P :=
    (iIndepFun_pi (μ := fun _ : Fin d × Fin d => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => aemeasurable_id)).precomp Subtype.val_injective
  have law (t : S) : HasLaw (X t) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin d × Fin d => gaussianReal 0 1) t.1).hasLaw
  have joint := hind.hasLaw_pi law
  let M (x : Fin d × Fin d → ℝ) := ⨆ t : S, X t x
  have hm : Integrable M P := by
    have htInt (t : S) := (law t).hasGaussianLaw.integrable.norm
    refine (integrable_finsetSum Finset.univ fun t _ => htInt t).mono'
      (Measurable.iSup (fun t : S => measurable_pi_apply t.1)).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun j : S => X j x)
    change ‖⨆ j : S, X j x‖ ≤ ∑ j : S, ‖X j x‖
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (X j x)) (Finset.mem_univ t)
  let Y := fun g => maxColumnNorm (gaussianMatrix b g)
  have hy : Integrable Y (Wishart.matrixLaw d d 1) := integrable_maxColumn b
  have hyc : Integrable (Y ∘ c) P := hc.integrable_comp_of_integrable hy
  have hmEq := joint.integral_comp (f := fun x : S → ℝ => ⨆ t, x t)
    (Measurable.iSup (fun t : S => measurable_pi_apply t)).aestronglyMeasurable
  change (∫ x, M x ∂P) = _ at hmEq
  calc
    _ ≤ a * ∫ x, M x ∂P := by
      rw [hmEq]
      exact mul_le_mul_of_nonneg_left (by simpa using hmax S) ha
    _ = ∫ x, a * M x ∂P := (integral_const_mul _ _).symm
    _ ≤ ∫ x, Y (c x) ∂P := by
      apply integral_mono (hm.const_mul a) hyc
      intro x
      obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun j : S => X j x)
      have ht' : M x = X t x := ht.symm
      change a * M x ≤ Y (c x)
      rw [ht']
      obtain ⟨hij, hab⟩ := hp _ t.2
      have he := abs_entry_le_maxColumn (gaussianMatrix b (c x)) t.1.1 t.1.2
      simp only [gaussianMatrix, min_eq_left hij, max_eq_right hij, abs_mul] at he
      exact (mul_le_mul_of_nonneg_left (le_abs_self (X t x)) ha).trans
        ((mul_le_mul_of_nonneg_right hab (abs_nonneg _)).trans he)
    _ = _ := hc.hasLaw.integral_comp hy.aestronglyMeasurable

private lemma pair_stats (i h : Fin d) :
    let P := Measure.pi fun _ : Fin d => gaussianReal 0 1
    let f := fun z : Fin d → ℝ => z i * z h
    MemLp f 2 P ∧ (∫ z, f z ∂P) = (if i = h then 1 else 0) ∧ variance f P ≤ 2 := by
  let P := Measure.pi fun _ : Fin d => gaussianReal 0 1
  let q (i : Fin d) (z : Fin d → ℝ) := z i
  have mp (i : Fin d) : MeasurePreserving (q i) P (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  have lp (i : Fin d) : MemLp (q i) 4 P := (memLp_id_gaussianReal 4).comp_measurePreserving (mp i)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    change (↑(4 : NNReal) : ENNReal)⁻¹ + (↑(4 : NNReal) : ENNReal)⁻¹ =
      (↑(2 : NNReal) : ENNReal)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4 : NNReal) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : NNReal) ≠ 0), ← ENNReal.coe_add]
    norm_num⟩
  have hp : MemLp (fun z => q i z * q h z) 2 P := (lp i).mul (lp h)
  have hs : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa using MathlibExt.Probability.ContinuousDistributions.integral_sub_sq_gaussianReal 0 1
  refine ⟨hp, ?_⟩
  by_cases he : i = h
  · subst h
    simp only [ite_true, ← sq]
    constructor
    · exact ((mp i).hasLaw.integral_comp (f := fun x => x ^ 2) (by fun_prop)).trans hs
    · calc
        _ = variance (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
          (mp i).variance_fun_comp (f := fun x => x ^ 2) (by fun_prop)
        _ ≤ _ := by rw [variance_fun_sq_gaussianReal]; norm_num
  · have ind := (iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1) (X := fun _ => id)
        (fun _ => aemeasurable_id)).indepFun he
    have factor (F : ℝ → ℝ) (hm : Measurable F) :
        (∫ z, F (q i z) * F (q h z) ∂P) = (∫ x, F x ∂gaussianReal 0 1) ^ 2 := by
      calc _ = (∫ z, F (q i z) ∂P) * ∫ z, F (q h z) ∂P :=
              ind.integral_fun_comp_mul_comp (measurable_pi_apply i).aemeasurable
                (measurable_pi_apply h).aemeasurable hm.aestronglyMeasurable hm.aestronglyMeasurable
           _ = _ := by
             rw [sq]
             exact congrArg₂ (· * ·) ((mp i).hasLaw.integral_comp hm.aestronglyMeasurable)
               ((mp h).hasLaw.integral_comp hm.aestronglyMeasurable)
    have hzero : ∫ z, q i z * q h z ∂P = 0 := by simpa using factor id measurable_id
    refine ⟨by simpa [he] using hzero, ?_⟩
    change variance (fun z => q i z * q h z) P ≤ 2
    rw [variance_eq_sub hp, hzero]
    simp only [Pi.pow_apply, mul_pow, zero_pow (by decide : 2 ≠ 0), sub_zero]
    have hh := factor (fun x : ℝ => x ^ 2) (by fun_prop)
    rw [hs] at hh
    exact hh.trans_le (by norm_num)

private lemma gram_stats (c : Matrix (Fin d) (Fin d) ℝ) (i h : Fin d) :
    let P := Wishart.matrixLaw d d 1
    let G := fun g : Fin d → Fin d → ℝ => ∑ j, (c i j * c h j) * (g j i * g j h)
    MemLp G 2 P ∧ (∫ g, G g ∂P) = (if i = h then ∑ j, c i j ^ 2 else 0) ∧
      variance G P ≤ 2 * ∑ j, (c i j ^ 2) * (c h j ^ 2) := by
  let ν := Measure.pi fun _ : Fin d => gaussianReal 0 1
  let P := Wishart.matrixLaw d d 1
  let f := fun z : Fin d → ℝ => z i * z h
  obtain ⟨hlp, hm, hv⟩ := pair_stats i h
  let W (j : Fin d) (g : Fin d → Fin d → ℝ) := (c i j * c h j) * f (g j)
  have mp (j : Fin d) : MeasurePreserving (fun g : Fin d → Fin d → ℝ => g j) P ν :=
    measurePreserving_eval (fun _ : Fin d => ν) j
  have hw (j : Fin d) : MemLp (W j) 2 P := (hlp.comp_measurePreserving (mp j)).const_mul _
  have ind : iIndepFun W P := iIndepFun_pi (X := fun j z => (c i j * c h j) * f z)
    (fun j => by dsimp [f]; fun_prop)
  have hvar (j : Fin d) : variance (W j) P ≤ 2 * (c i j ^ 2 * c h j ^ 2) := by
    change variance (fun g => (c i j * c h j) * f (g j)) P ≤ _
    rw [variance_const_mul, (mp j).variance_fun_comp (f := f) (by dsimp [f]; fun_prop)]
    calc _ ≤ (c i j * c h j) ^ 2 * 2 := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
         _ = _ := by ring
  change MemLp (fun g => ∑ j, W j g) 2 P ∧ _ ∧ _
  refine ⟨memLp_finsetSum _ fun j _ => hw j, ?_, ?_⟩
  · change (∫ g, ∑ j, W j g ∂P) = _
    rw [integral_finsetSum _ fun j _ => (hw j).integrable one_le_two]
    have he (j : Fin d) : ∫ g, W j g ∂P = (c i j * c h j) * (if i = h then 1 else 0) := by
      change (∫ g, (c i j * c h j) * f (g j) ∂P) = _
      rw [integral_const_mul]
      exact congrArg ((c i j * c h j) * ·)
        (((mp j).hasLaw.integral_comp (f := f) (by dsimp [f]; fun_prop)).trans hm)
    simp_rw [he]
    split_ifs with hij
    · subst h; simp [sq]
    · simp
  · change variance (fun g => ∑ j, W j g) P ≤ _
    rw [show (fun g => ∑ j, W j g) = ∑ j, W j by ext; simp,
      IndepFun.variance_sum (fun j _ => hw j) (fun _ _ _ _ hj => ind.indepFun hj), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hvar j

private lemma variance_mass_le (c : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i) (he : ∀ i j, |c i j| ≤ u i) (hr : ∀ i, ∑ j, c i j ^ 2 ≤ 1)
    (i h : Fin d) : ∑ j, c i j ^ 2 * c h j ^ 2 ≤ u i * u h := by
  have hb (r : Fin d) : Real.sqrt (∑ j, (c r j ^ 2) ^ 2) ≤ u r := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hu r, ?_⟩
    calc
      _ ≤ ∑ j, u r ^ 2 * c r j ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [sq (c r j ^ 2)]
        have he' := abs_le.mp (he r j)
        exact mul_le_mul_of_nonneg_right (sq_le_sq' he'.1 he'.2) (sq_nonneg _)
      _ = u r ^ 2 * ∑ j, c r j ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hr r) (sq_nonneg (u r))
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans
    (mul_le_mul (hb i) (hb h) (Real.sqrt_nonneg _) (hu i))

private lemma opNorm_le_sqrt_mass (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) A).opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq x, Finset.sum_mul]
  change (∑ i, (∑ j, A i j * x j) ^ 2) ≤ _
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- A normalized Gaussian rectangle is bounded in expected operator norm if its
rowwise maximum coefficients have summable mass. Columns are sampled independently. -/
private lemma far_band_estimate (c : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (hu : ∀ i, 0 ≤ u i) (he : ∀ i j, |c i j| ≤ u i) (hr : ∀ i, ∑ j, c i j ^ 2 ≤ 1)
    (hs : ∑ i, u i ≤ 1) :
    ∫ g : Fin d → Fin d → ℝ, ‖Matrix.of (fun i j => c i j * g j i)‖
      ∂Wishart.matrixLaw d d 1 ≤ 5 := by
  classical
  let P := Wishart.matrixLaw d d 1
  let Y (g : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j => c i j * g j i
  let D := Matrix.diagonal (fun i => ∑ j, c i j ^ 2)
  let G (g : Fin d → Fin d → ℝ) := Y g * (Y g).transpose
  let A (g : Fin d → Fin d → ℝ) := G g - D
  have hG (g i h) : G g i h = ∑ j, (c i j * c h j) * (g j i * g j h) := by
    change (∑ j, (c i j * g j i) * (c h j * g j h)) = _
    exact Finset.sum_congr rfl fun j _ => by ring
  have stats (i h : Fin d) :
      MemLp (fun g => G g i h) 2 P ∧ (∫ g, G g i h ∂P) = D i h ∧
      variance (fun g => G g i h) P ≤ 2 * (u i * u h) := by
    obtain ⟨h₁, h₂, h₃⟩ := gram_stats c i h
    simp_rw [hG]
    refine ⟨h₁, ?_, h₃.trans ?_⟩
    · simpa only [D, Matrix.diagonal_apply] using h₂
    · exact mul_le_mul_of_nonneg_left (variance_mass_le c u hu he hr i h) (by norm_num)
  have hsq (i h : Fin d) : Integrable (fun g => A g i h ^ 2) P :=
    ((stats i h).1.sub (memLp_const (D i h))).integrable_sq
  have hi (i h : Fin d) : (∫ g, A g i h ^ 2 ∂P) ≤ 2 * (u i * u h) := by
    have H := (stats i h).2.2
    rwa [variance_eq_integral (stats i h).1.aemeasurable, (stats i h).2.1] at H
  have hD : ‖D‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (c i j))] using hr i
  have hdom (g) : ‖Y g‖ ≤ 3 + ∑ i, ∑ h, A g i h ^ 2 := by
    have hstar : ‖G g‖ = ‖Y g‖ * ‖Y g‖ := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using (CStarRing.norm_self_mul_star (x := Y g))
    have htriangle : ‖G g‖ ≤ ‖A g‖ + ‖D‖ := by
      simpa [A] using norm_add_le (A g) D
    have hF := opNorm_le_sqrt_mass (A g)
    have hm : 0 ≤ ∑ i, ∑ h, A g i h ^ 2 := by positivity
    nlinarith only [htriangle, hstar, hD, hF, Real.sq_sqrt hm,
      sq_nonneg (‖Y g‖ - 1 / 2), sq_nonneg (Real.sqrt (∑ i, ∑ h, A g i h ^ 2) - 1 / 2)]
  have hsum (i : Fin d) := integrable_finsetSum Finset.univ fun h _ => hsq i h
  have hsum₂ := integrable_finsetSum Finset.univ fun i _ => hsum i
  change (∫ g, ‖Y g‖ ∂P) ≤ 5
  calc
    _ ≤ ∫ g, 3 + ∑ i, ∑ h, A g i h ^ 2 ∂P := integral_mono_of_nonneg
      (ae_of_all _ fun g => norm_nonneg (Y g)) ((integrable_const 3).add hsum₂) (ae_of_all _ hdom)
    _ ≤ 3 + ∑ i, ∑ h, 2 * (u i * u h) := by
      rw [integral_add (integrable_const _) hsum₂, integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun i _ => hsum i]
      apply add_le_add_right
      apply Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ fun h _ => hsq i h]
      exact Finset.sum_le_sum fun h _ => hi i h
    _ ≤ _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      nlinarith [sq_le_sq₀ (Finset.sum_nonneg fun i _ => hu i) zero_le_one |>.2 hs]

private noncomputable def heavyNeighbors (b : Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (i : Fin d) :
    Finset (Fin d) := Finset.univ.filter fun j => 1 / (N : ℝ) ^ 2 < |b i j|

private lemma heavyNeighbors_card (b : Matrix (Fin d) (Fin d) ℝ) {N : ℕ} (hN : 0 < N)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1) (i : Fin d) : (heavyNeighbors b N i).card ≤ N ^ 4 := by
  let S := heavyNeighbors b N i
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have h (j : Fin d) (hj : j ∈ S) : (1 : ℝ) ≤ (N : ℝ) ^ 4 * b i j ^ 2 := by
    have he := (Finset.mem_filter.mp hj).2.le
    have h1 := (div_le_iff₀ (sq_pos_of_pos hp)).mp he
    have h2 := mul_self_le_mul_self zero_le_one h1
    nlinarith only [h2, sq_abs (b i j), congrArg (· * (N : ℝ) ^ 4) (sq_abs (b i j))]
  have hh : (S.card : ℝ) ≤ (N : ℝ) ^ 4 := calc
    _ = ∑ _j ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ S, (N : ℝ) ^ 4 * b i j ^ 2 := Finset.sum_le_sum h
    _ ≤ ∑ j, (N : ℝ) ^ 4 * b i j ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left (hr i) (by positivity : 0 ≤ (N : ℝ) ^ 4)
  exact_mod_cast hh

private lemma grow_band (b : Matrix (Fin d) (Fin d) ℝ) {N : ℕ} (hN : 4 ≤ N)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1) (V seed : Finset (Fin d))
    (hV : V.card ≤ 2 * N) (hseed : seed.card ≤ N ^ 8) :
    ∃ W : Finset (Fin d), V ⊆ W ∧ seed ⊆ W ∧ W.card ≤ 2 * N ^ 8 ∧
      ∀ i ∈ V, ∀ j ∉ W, |b i j| ≤ 1 / (N : ℝ) ^ 2 := by
  classical
  let B := V.biUnion (heavyNeighbors b N)
  let W := V ∪ seed ∪ B
  have hB : B.card ≤ V.card * N ^ 4 := calc
    _ ≤ ∑ i ∈ V, (heavyNeighbors b N i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ V, N ^ 4 := Finset.sum_le_sum fun i _ => heavyNeighbors_card b (by omega) hr i
    _ = _ := by simp
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · exact (Finset.subset_union_left (s₂ := seed)).trans Finset.subset_union_left
  · exact (Finset.subset_union_right (s₁ := V)).trans Finset.subset_union_left
  · have hh : W.card ≤ V.card + seed.card + B.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h4 : 1 ≤ N ^ 4 := Nat.one_le_of_lt (pow_pos (by omega : 0 < N) 4)
    have hk : 4 * N ≤ N ^ 4 := by
      have hcube : 4 ≤ N ^ 3 := by nlinarith [Nat.pow_le_pow_left hN 3]
      nlinarith [Nat.mul_le_mul_right N hcube]
    calc
      _ ≤ V.card + seed.card + B.card := hh
      _ ≤ 2 * N + N ^ 8 + (2 * N) * N ^ 4 :=
        Nat.add_le_add (Nat.add_le_add hV hseed) (hB.trans (Nat.mul_le_mul_right _ hV))
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (N ^ 4) hk, Nat.mul_le_mul_left (2 * N) h4]
  · intro i hi j hj
    by_contra! hh
    exact hj (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hh⟩⟩))

/-- A sufficient deterministic-profile estimate. The two hypotheses on the normalized profile
bound the largest column length and the upper-triangular coefficient level sets, respectively. -/
private def ProfileUpperBound : Prop :=
  ∃ U : ℝ, 0 < U ∧ ∀ (d : ℕ) (b : Matrix (Fin d) (Fin d) ℝ), b.IsSymm →
    ∀ K : ℝ, 0 ≤ K → (∀ k, Real.sqrt (∑ i, b i k ^ 2) ≤ K) →
    (∀ (S : Finset (Fin d × Fin d)), S.Nonempty → ∀ a : ℝ, 0 ≤ a →
      (∀ p ∈ S, p.1 ≤ p.2 ∧ a ≤ |b p.1 p.2|) → a * Real.sqrt (Real.log S.card) ≤ K) →
    ∫ g, ‖gaussianMatrix b g‖ ∂Wishart.matrixLaw d d 1 ≤ U * K

private lemma of_profile_upper (hUpper : ProfileUpperBound) : gaussianMatrixNormLeMaxColumn := by
  obtain ⟨U, hU, hup⟩ := hUpper
  obtain ⟨L, hL, hpack⟩ := entry_packing_lower
  let c := Real.sqrt (2 / Real.pi)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  refine ⟨U * (c⁻¹ + L), ?_⟩
  intro d b hb
  let M := ∫ g, maxColumnNorm (gaussianMatrix b g) ∂Wishart.matrixLaw d d 1
  have hM : 0 ≤ M := by
    apply integral_nonneg
    intro g
    cases isEmpty_or_nonempty (Fin d) with
    | inl h => simp [maxColumnNorm]
    | inr h =>
      let k := Classical.arbitrary (Fin d)
      exact (abs_nonneg _).trans (abs_entry_le_maxColumn (gaussianMatrix b g) k k)
  let K := (c⁻¹ + L) * M
  have hcol (k : Fin d) : Real.sqrt (∑ i, b i k ^ 2) ≤ K := by
    have h := variance_column_le b k
    change c * _ ≤ M at h
    calc
      _ ≤ M / c := (le_div_iff₀ hc).2 (by rwa [mul_comm])
      _ = c⁻¹ * M := div_eq_inv_mul ..
      _ ≤ K := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) hM
  have hsize (S : Finset (Fin d × Fin d)) (hS : S.Nonempty) (a : ℝ) (ha : 0 ≤ a)
      (hp : ∀ p ∈ S, p.1 ≤ p.2 ∧ a ≤ |b p.1 p.2|) : a * Real.sqrt (Real.log S.card) ≤ K := by
    have h := hpack d b S hS a ha hp
    calc
      _ = L * (a * (1 / L * Real.sqrt (Real.log S.card))) := by field_simp
      _ ≤ L * M := mul_le_mul_of_nonneg_left h hL.le
      _ ≤ K := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (inv_nonneg.mpr hc.le)) hM
  have h := hup d b hb K (mul_nonneg (add_nonneg (inv_nonneg.mpr hc.le) hL.le) hM) hcol hsize
  exact h.trans_eq (mul_assoc U (c⁻¹ + L) M).symm

/-- Once each block norm, divided by a common scale, has a controlled moment of order at
least its level plus one, taking the maximum costs a numerical factor, not the number of levels. -/
private lemma maximum_of_graded_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [Nonempty (Fin n)] (X : Fin n → Ω → ℝ) (p : Fin n → ℕ)
    (hX : ∀ k ω, 0 ≤ X k ω) (hp : ∀ k, k.val + 1 ≤ p k)
    (hi : ∀ k, Integrable (fun ω => X k ω ^ p k) P) (hm : ∀ k, ∫ ω, X k ω ^ p k ∂P ≤ 1) :
    ∫ ω, ⨆ k, X k ω ∂P ≤ 4 := by
  classical
  let w (k : Fin n) := (1 / 2 : ℝ) ^ k.val
  let Z (k : Fin n) (ω : Ω) := w k * X k ω ^ p k
  have hw (k : Fin n) : 0 ≤ w k := by dsimp [w]; positivity
  have hz (k : Fin n) (ω : Ω) : 0 ≤ Z k ω := mul_nonneg (hw k) (pow_nonneg (hX k ω) _)
  have hzi (k : Fin n) : Integrable (Z k) P := (hi k).const_mul _
  have hdom (ω : Ω) : (⨆ k, X k ω) ≤ 2 + ∑ k, Z k ω := by
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => X k ω)
    rw [← hk]
    rcases le_or_gt (X k ω) 2 with hx | hx
    · exact hx.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hz j ω))
    have h1 : 1 ≤ (1 / 2 : ℝ) * X k ω := by linarith
    have hle : X k ω ≤ Z k ω := calc
      _ ≤ ((1 / 2 : ℝ) * X k ω) ^ k.val * X k ω :=
        le_mul_of_one_le_left (hX k ω) (one_le_pow₀ h1)
      _ = w k * X k ω ^ (k.val + 1) := by simp only [w, mul_pow, pow_succ, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (hp k)) (hw k)
    exact hle.trans ((Finset.single_le_sum (fun j _ => hz j ω) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (by norm_num)))
  have hgeom : (∑ k, w k) ≤ 2 :=
    (Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) n).trans_le (sum_geometric_two_le n)
  have hint := integrable_finsetSum Finset.univ fun k _ => hzi k
  calc
    _ ≤ ∫ ω, 2 + ∑ k, Z k ω ∂P := integral_mono_of_nonneg
      (ae_of_all _ fun ω => (hX (Classical.arbitrary _) ω).trans
        (Finite.le_ciSup (fun j => X j ω) _)) ((integrable_const 2).add hint) (ae_of_all _ hdom)
    _ ≤ 2 + ∑ k, w k := by
      rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun k _ => hzi k]
      apply add_le_add_right
      refine Finset.sum_le_sum fun k _ => ?_
      change (∫ ω, w k * X k ω ^ p k ∂P) ≤ w k
      rw [integral_const_mul]
      simpa using mul_le_mul_of_nonneg_left (hm k) (hw k)
    _ ≤ _ := by linarith

open Finset in
private lemma gaussian_monomial_integrable {T : Type*} [Fintype T]
    (e : T → Fin d × Fin d) (a : T → ℝ) :
    Integrable (fun g : Fin d → Fin d → ℝ => ∏ t, a t * g (e t).1 (e t).2)
      (Wishart.matrixLaw d d 1) := by
  classical
  let P := Wishart.matrixLaw d d 1
  let X (t : T) (g : Fin d → Fin d → ℝ) := a t * g (e t).1 (e t).2
  let m := Fintype.card T
  have hm (t : T) : Measurable (X t) := by dsimp [X]; fun_prop
  have hl (t : T) : MemLp (X t) (m : ENNReal) P :=
    ((memLp_id_gaussianReal _).comp_measurePreserving
      (coord_preserving (e t).1 (e t).2)).const_mul _
  have hs : MemLp (fun g => ∑ t, ‖X t g‖) (m : ENNReal) P :=
    memLp_finsetSum _ fun t _ => (hl t).norm
  have hb : Integrable (fun g => ‖∑ t, ‖X t g‖‖ ^ m) P := by
    rcases m.eq_zero_or_pos with hz | hp
    · simp [hz]
    · exact hs.integrable_norm_pow (by exact_mod_cast hp.ne')
  refine hb.mono' (Finset.measurable_prod _ (fun t _ => hm t)).aestronglyMeasurable ?_
  refine ae_of_all _ fun g => ?_
  change ‖∏ t, X t g‖ ≤ _
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ _t : T, (∑ j, ‖X j g‖) := Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) fun t _ =>
      Finset.single_le_sum (fun j _ => norm_nonneg (X j g)) (Finset.mem_univ t)
    _ = _ := by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ => norm_nonneg (X t g))]
      simp [m]

private noncomputable def normalMoment (n : ℕ) : ℝ := ∫ x : ℝ, x ^ n ∂gaussianReal 0 1

private lemma normalMoment_odd {n : ℕ} (hn : Odd n) : normalMoment n = 0 := by
  have hp : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have h := hp.hasLaw.integral_comp (f := fun x : ℝ => x ^ n) (by fun_prop)
  change (∫ x : ℝ, (-x) ^ n ∂gaussianReal 0 1) = normalMoment n at h
  simp_rw [hn.neg_pow, integral_neg] at h
  unfold normalMoment at *
  linarith

private lemma normalMoment_nonneg (n : ℕ) : 0 ≤ normalMoment n := by
  rcases Nat.even_or_odd n with he | ho
  · exact integral_nonneg fun x => he.pow_nonneg x
  · rw [normalMoment_odd ho]

private def sortedPair {V : Type*} [LinearOrder V] (x y : V) : V × V := (min x y, max x y)

private lemma sortedPair_inj_iff {V : Type*} [LinearOrder V] (a b c e : V) :
    sortedPair a b = sortedPair c e ↔ (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  rcases le_total a b with h | h <;> rcases le_total c e with g | g <;>
    simp [sortedPair, h, g] <;> grind

open Finset in
private lemma integral_shape_product {T V : Type*} [Fintype T] [LinearOrder V]
    (e : T → V × V) (he : ∀ t, (e t).1 ≤ (e t).2) (l : V ↪ Fin d)
    (b : Matrix (Fin d) (Fin d) ℝ) :
    (∫ g, ∏ t, gaussianMatrix b g (l (e t).1) (l (e t).2) ∂Wishart.matrixLaw d d 1) =
      (∏ t, b (l (e t).1) (l (e t).2)) *
        ∏ p ∈ univ.image e, normalMoment ((univ.filter fun t => e t = p).card) := by
  classical
  let E := univ.image e
  let F (p : E) := sortedPair (l p.val.1) (l p.val.2)
  have hord (p : E) : p.val.1 ≤ p.val.2 := by
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp p.2
    exact ht ▸ he t
  have hinj : Function.Injective F := by
    intro p q h
    apply Subtype.ext
    rcases (sortedPair_inj_iff ..).1 h with h | h
    · exact Prod.ext (l.injective h.1) (l.injective h.2)
    · obtain ⟨h₁, h₂⟩ := And.intro (l.injective h.1) (l.injective h.2)
      have hp := hord p
      have hq := hord q
      exact Prod.ext (by order) (by order)
  let P := Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1
  let c := MeasurableEquiv.curry (Fin d) (Fin d) ℝ
  have hc : MeasurePreserving c P (Wishart.matrixLaw d d 1) := curry_preserves d
  let X (p : E) (x : Fin d × Fin d → ℝ) := x (F p)
  let m (p : V × V) := (univ.filter fun t => e t = p).card
  have ind : iIndepFun X P := (iIndepFun_pi (μ := fun _ : Fin d × Fin d => gaussianReal 0 1)
    (X := fun _ => id) (fun _ => aemeasurable_id)).precomp hinj
  have hprod (x : Fin d × Fin d → ℝ) :
      (∏ t, x (sortedPair (l (e t).1) (l (e t).2))) = ∏ p : E, X p x ^ m p.val := by
    rw [Finset.prod_comp (fun p : V × V => x (sortedPair (l p.1) (l p.2))) e]
    exact (Finset.prod_coe_sort E _).symm
  have hmean := iIndepFun.integral_fun_prod_comp (𝕜 := ℝ) (𝓧 := fun _ => ℝ)
    (f := fun (p : E) (z : ℝ) => z ^ m p.val) ind
    (fun p => (measurable_pi_apply (F p)).aemeasurable)
    (fun p => (continuous_pow _).aestronglyMeasurable)
  have hp (p : E) : (∫ x, X p x ^ m p.val ∂P) = normalMoment (m p.val) :=
    (measurePreserving_eval (fun _ : Fin d × Fin d => gaussianReal 0 1) (F p)).hasLaw.integral_comp
      (f := fun z : ℝ => z ^ m p.val) (by fun_prop)
  change (∫ x, ∏ p : E, X p x ^ m p.val ∂P) = ∏ p : E, ∫ x, X p x ^ m p.val ∂P at hmean
  simp_rw [hp] at hmean
  have hmeas : Measurable (fun g => ∏ t, gaussianMatrix b g (l (e t).1) (l (e t).2)) := by
    unfold gaussianMatrix
    fun_prop
  rw [← hc.hasLaw.integral_comp hmeas.aestronglyMeasurable]
  change (∫ x, ∏ t, b (l (e t).1) (l (e t).2) * x (sortedPair (l (e t).1) (l (e t).2)) ∂P) = _
  simp_rw [Finset.prod_mul_distrib, hprod]
  rw [integral_const_mul, hmean]
  exact congrArg (_ * ·) (Finset.prod_coe_sort E (fun p => normalMoment (m p)))

open Finset in
private lemma integral_trace_walks (b : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) [NeZero k] :
    (∫ g, ((gaussianMatrix b g) ^ k).trace ∂Wishart.matrixLaw d d 1) =
      ∑ w : Fin k → Fin d,
        ∫ g, ∏ t, gaussianMatrix b g (w t) (w (t + 1)) ∂Wishart.matrixLaw d d 1 := by
  simp_rw [Matrix.trace_pow_eq_sum_prod_cyclic]
  exact integral_finsetSum _ fun w _ => gaussian_monomial_integrable
    (fun t => sortedPair (w t) (w (t + 1))) (fun t => b (w t) (w (t + 1)))

private def wordEquiv {T D : Type*} (R : Setoid T) :
    {f : T → D // Setoid.ker f = R} ≃ (Quotient R ↪ D) where
  toFun f := {
    toFun := Quotient.lift f.val (fun a b h => by
      have hh : R.r a b ↔ f.val a = f.val b :=
        (congrArg (fun S : Setoid T => S.r a b) f.2.symm).to_iff
      exact hh.1 h)
    inj' := by
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          intro h
          apply Quotient.sound
          change R.r a b
          rw [← f.2]
          exact h }
  invFun l := ⟨fun t => l (Quotient.mk R t), by
    ext a b
    change l (Quotient.mk R a) = l (Quotient.mk R b) ↔ _
    exact l.injective.eq_iff.trans Quotient.eq⟩
  left_inv _ := rfl
  right_inv l := by
    ext v
    induction v using Quotient.inductionOn with | _ t => rfl

open Classical in
private lemma sum_by_word_shape {T D : Type*} [Fintype T] [Fintype D] [DecidableEq T]
    [Fintype (Setoid T)] (F : (T → D) → ℝ) :
    (∑ f, F f) = ∑ R : Setoid T, ∑ l : Quotient R ↪ D, F (fun t => l (Quotient.mk R t)) := by
  rw [← Fintype.sum_fiberwise (fun f : T → D => Setoid.ker f) F]
  exact Finset.sum_congr rfl fun R _ =>
    ((wordEquiv R).symm.sum_comp (fun f => F f.val)).symm

private lemma sortedPair_apply_symm {V : Type*} [LinearOrder V] (l : V → Fin d)
    (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm) (u v : V) (g : Fin d → Fin d → ℝ) :
    gaussianMatrix b g (l u) (l v) =
      gaussianMatrix b g (l (sortedPair u v).1) (l (sortedPair u v).2) := by
  rcases le_total u v with h | h
  · simp [sortedPair, min_eq_left h, max_eq_right h]
  · simp only [sortedPair, min_eq_right h, max_eq_left h, gaussianMatrix]
    rw [hb.apply (l u) (l v), min_comm, max_comm]

open Finset in
private lemma word_cross {k : ℕ} [NeZero k] {V : Type*} [Fintype V] [LinearOrder V]
    (q : Fin k → V) (hq : Function.Surjective q) (S : Finset V) (hne : S.Nonempty)
    (hnot : S ≠ univ) : ∃ u ∈ S, ∃ v ∉ S,
      sortedPair u v ∈ univ.image (fun t => sortedPair (q t) (q (t + 1))) := by
  classical
  by_contra! hn
  have step (t : Fin k) : q (t + 1) ∈ S ↔ q t ∈ S := by
    have h := mem_image_of_mem (fun t : Fin k => sortedPair (q t) (q (t + 1))) (mem_univ t)
    constructor
    · intro ht
      by_contra hc
      have hswap (a b : V) : sortedPair a b = sortedPair b a := by
        simp [sortedPair, min_comm, max_comm]
      exact hn _ ht _ hc (hswap _ _ ▸ h)
    · intro ht
      by_contra hc
      exact hn _ ht _ hc h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne k)
  have hall (t : Fin (m + 1)) : q t ∈ S ↔ q 0 ∈ S := by
    induction t using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hs : (i.castSucc + 1 : Fin (m + 1)) = i.succ := by
        cases m with
        | zero => exact Fin.elim0 i
        | succ m =>
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ]
          apply Nat.mod_eq_of_lt
          omega
      exact (hs ▸ step i.castSucc).trans ih
  obtain ⟨u, hu⟩ := hne
  obtain ⟨t, rfl⟩ := hq u
  exact hnot (eq_univ_iff_forall.mpr fun v => by
    obtain ⟨j, rfl⟩ := hq v
    exact (hall j).2 ((hall t).1 hu))

open Finset in
private lemma graph_mass_aux {V : Type*} [LinearOrder V] [Fintype V]
    (E : Finset (V × V)) (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm)
    (he : ∀ i j, |b i j| ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hr : ∀ i, ∑ j, b i j ^ 2 ≤ s)
    (hc : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, sortedPair u v ∈ E)
    (S : Finset V) (hS : S.Nonempty) (z : V → Fin d) :
    ∑ f ∈ univ.filter (fun f : V ↪ Fin d => ∀ i ∈ S, f i = z i),
      ∏ e ∈ E, (if e.1 ∈ S ∧ e.2 ∈ S then 1 else b (f e.1) (f e.2) ^ 2) ≤
      s ^ (Fintype.card V - S.card) := by
  classical
  let F (A : Finset V) (y : V → Fin d) := univ.filter (fun f : V ↪ Fin d => ∀ i ∈ A, f i = y i)
  let a (A : Finset V) (f : V ↪ Fin d) (e : V × V) :=
    if e.1 ∈ A ∧ e.2 ∈ A then (1 : ℝ) else b (f e.1) (f e.2) ^ 2
  have ha (A f e) : 0 ≤ a A f e := by dsimp [a]; split <;> positivity
  have hsmall (i j) : b i j ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
  change (∑ f ∈ F S z, ∏ e ∈ E, a S f e) ≤ _
  generalize hn : Fintype.card V - S.card = n
  induction n generalizing S z with
  | zero =>
    have hfull : S = univ := Finset.eq_univ_of_card _ (by have := S.card_le_univ; omega)
    subst S
    have hsingle : (F univ z).card ≤ 1 := card_le_one.mpr fun f hf g hg => by
      apply Function.Embedding.ext
      intro i
      exact ((mem_filter.mp hf).2 i (mem_univ _)).trans ((mem_filter.mp hg).2 i (mem_univ _)).symm
    simpa [a] using (show ((F univ z).card : ℝ) ≤ 1 by exact_mod_cast hsingle)
  | succ n ih =>
    have hnot : S ≠ univ := by rintro rfl; simp at hn
    obtain ⟨u, hu, v, hv, hE⟩ := hc S hS hnot
    let p := sortedPair u v
    let A := insert v S
    have hn' : Fintype.card V - A.card = n := by simp only [A, card_insert_of_notMem hv]; omega
    have hA : A.Nonempty := insert_nonempty _ _
    have hfiber (j : Fin d) : (F S z).filter (fun f => f v = j) = F A (Function.update z v j) := by
      ext f
      simp only [F, mem_filter, mem_univ, true_and, A, forall_mem_insert]
      constructor
      · rintro ⟨hf, hj⟩
        exact ⟨by simpa using hj, fun i hi => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hv)]
          exact hf i hi⟩
      · rintro ⟨hj, hf⟩
        exact ⟨fun i hi => by
          simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi hv)] using hf i hi,
          by simpa using hj⟩
    have hsimp (f : V ↪ Fin d) : a S f p = b (f u) (f v) ^ 2 ∧ a A f p = 1 := by
      rcases le_total u v with h | h
      · simp [a, p, sortedPair, min_eq_left h, max_eq_right h, hu, hv, A]
      · simp [a, p, sortedPair, min_eq_right h, max_eq_left h, hu, hv, A, hb.apply (f v) (f u)]
    have hmono (f : V ↪ Fin d) (e : V × V) : a S f e ≤ a A f e := by
      dsimp [a]; split_ifs with h h' h'
      · exact le_rfl
      · exact (h' ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2⟩).elim
      · exact hsmall _ _
      · exact le_rfl
    have hterm (f : V ↪ Fin d) : (∏ e ∈ E, a S f e) ≤ b (f u) (f v) ^ 2 * ∏ e ∈ E, a A f e := by
      rw [← mul_prod_erase E (a S f) hE, ← mul_prod_erase E (a A f) hE,
        (hsimp f).1, (hsimp f).2, one_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun e _ => ha _ _ _) (fun e _ => hmono f e)) (sq_nonneg _)
    rw [← sum_fiberwise_of_maps_to (g := fun f : V ↪ Fin d => f v) (t := univ)
      (fun _ _ => mem_univ _) (fun f => ∏ e ∈ E, a S f e)]
    calc
      _ ≤ ∑ j : Fin d, b (z u) j ^ 2 * s ^ n := sum_le_sum fun j _ => by
        rw [hfiber]
        let y := Function.update z v j
        calc
          _ ≤ ∑ f ∈ F A y, b (z u) j ^ 2 * ∏ e ∈ E, a A f e := sum_le_sum fun f hf => by
            have hh : ∀ i ∈ A, f i = y i := (mem_filter.mp hf).2
            have h₁ : f u = z u := by
              simpa [y, Function.update_of_ne (ne_of_mem_of_not_mem hu hv)] using
                hh u (mem_insert_of_mem hu)
            have h₂ : f v = j := by simpa [y] using hh v (mem_insert_self _ _)
            simpa only [h₁, h₂] using hterm f
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ih A hA y hn') (sq_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ, mul_comm (s ^ n)]
        exact mul_le_mul_of_nonneg_right (hr _) (pow_nonneg hs n)

open Finset in
private lemma graph_mass {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    (E : Finset (V × V)) (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm)
    (he : ∀ i j, |b i j| ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hr : ∀ i, ∑ j, b i j ^ 2 ≤ s)
    (hc : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, sortedPair u v ∈ E) :
    (∑ f : V ↪ Fin d, ∏ e ∈ E, b (f e.1) (f e.2) ^ 2) ≤ d * s ^ (Fintype.card V - 1) := by
  classical
  let u : V := Classical.arbitrary V
  rw [← sum_fiberwise_of_maps_to (g := fun f : V ↪ Fin d => f u) (t := univ)
    (fun _ _ => mem_univ _) (fun f => ∏ e ∈ E, b (f e.1) (f e.2) ^ 2)]
  calc
    _ ≤ ∑ _j : Fin d, s ^ (Fintype.card V - 1) := sum_le_sum fun j _ => by
      have h := graph_mass_aux E b hb he hs hr hc {u} (singleton_nonempty u) (fun _ => j)
      simp only [mem_singleton, forall_eq, card_singleton] at h
      refine le_trans (sum_le_sum fun f _ => Finset.prod_le_prod₀ (fun e _ => sq_nonneg _) ?_) h
      intro e _
      split_ifs
      · simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (he (f e.1) (f e.2)) 2
      · exact le_rfl
    _ = _ := by simp

private lemma descFactorial_ge {k r v : ℕ} (hv : 0 < v) (hvk : v ≤ k)
    (s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ (r - k : ℕ)) :
    (r : ℝ) * s ^ (v - 1) ≤ r.descFactorial v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hv.ne'
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hle := ih (by omega) (by omega : m + 1 ≤ k)
    have hz : s ≤ ((r - (m + 1) : ℕ) : ℝ) :=
      hsr.trans (by exact_mod_cast Nat.sub_le_sub_left (by omega : m + 1 ≤ k) r)
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, ← mul_assoc,
      mul_comm (((r - (m + 1) : ℕ) : ℝ))]
    exact mul_le_mul hle hz hs (Nat.cast_nonneg _)

open Finset in
private lemma compare_walk_shape {k r : ℕ} [NeZero k] {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] (q : Fin k → V) (hq : Function.Surjective q) (b : Matrix (Fin d) (Fin d) ℝ)
    (hb : b.IsSymm) (he : ∀ i j, |b i j| ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ s) (hsr : s ≤ (r - k : ℕ)) :
    (r : ℝ) * (∑ f : V ↪ Fin d, ∫ g, ∏ t, gaussianMatrix b g (f (q t)) (f (q (t + 1)))
        ∂Wishart.matrixLaw d d 1) ≤
      d * (∑ f : V ↪ Fin r, ∫ g, ∏ t, gaussianMatrix (fun _ _ => 1) g (f (q t)) (f (q (t + 1)))
        ∂Wishart.matrixLaw r r 1) := by
  classical
  let e (t : Fin k) := sortedPair (q t) (q (t + 1))
  let E := univ.image e
  let m (p : V × V) := (univ.filter fun t => e t = p).card
  let M := ∏ p ∈ E, normalMoment (m p)
  have herr (p : V × V) (hp : p ∈ E) : 0 < m p := by
    obtain ⟨t, -, ht⟩ := mem_image.mp hp
    exact card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  have hexp {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (ha : a.IsSymm) (f : V ↪ Fin n) :
      (∫ g, ∏ t, gaussianMatrix a g (f (q t)) (f (q (t + 1))) ∂Wishart.matrixLaw n n 1) =
        (∏ p ∈ E, a (f p.1) (f p.2) ^ m p) * M := by
    calc
      _ = ∫ g, ∏ t, gaussianMatrix a g (f (e t).1) (f (e t).2) ∂Wishart.matrixLaw n n 1 :=
        integral_congr_ae (ae_of_all _ fun g => prod_congr rfl fun t _ =>
          sortedPair_apply_symm f a ha _ _ g)
      _ = _ := by
        rw [integral_shape_product e (fun _ => min_le_max) f a]
        exact congrArg (· * M) (Finset.prod_comp (fun p : V × V => a (f p.1) (f p.2)) e)
  have hunit (f : V ↪ Fin r) :
      (∫ g, ∏ t, gaussianMatrix (fun _ _ => 1) g (f (q t)) (f (q (t + 1)))
        ∂Wishart.matrixLaw r r 1) = M := by
    refine (hexp (n := r) (fun _ _ => 1) rfl f).trans ?_
    simp
  simp_rw [hexp b hb, hunit]
  simp only [sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin, ← sum_mul]
  by_cases hzero : M = 0
  · simp [hzero]
  have hm2 (p : V × V) (hp : p ∈ E) : 2 ≤ m p := by
    by_contra! h
    have h1 : m p = 1 := by have := herr p hp; omega
    exact hzero (prod_eq_zero hp (by rw [h1, normalMoment_odd (by decide : Odd 1)]))
  have bound (f : V ↪ Fin d) :
      (∏ p ∈ E, b (f p.1) (f p.2) ^ m p) ≤ ∏ p ∈ E, b (f p.1) (f p.2) ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p hp => ?_
    let x := b (f p.1) (f p.2)
    change |x ^ m p| ≤ x ^ 2
    rw [abs_pow, ← sq_abs x]
    exact pow_le_pow_of_le_one (abs_nonneg _) (he _ _) (hm2 p hp)
  have hg := (sum_le_sum fun f _ => bound f).trans
    (graph_mass E b hb he hs hr (word_cross q hq))
  have hd := descFactorial_ge (v := Fintype.card V) Fintype.card_pos
    (by simpa using Fintype.card_le_of_surjective q hq) s hs hsr
  have hM : 0 ≤ M := prod_nonneg fun p _ => normalMoment_nonneg _
  calc
    _ ≤ (r : ℝ) * ((d * s ^ (Fintype.card V - 1)) * M) := by gcongr
    _ = d * ((r * s ^ (Fintype.card V - 1)) * M) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
-- The two quotient-indexed dependent sums are elaborated at different matrix dimensions.
/-- Trace comparison with a unit-variance symmetric Gaussian matrix in dimension `r`.
The shape of each closed walk is the kernel of its vertex-labeling function. -/
private lemma trace_moment_comparison {k r : ℕ} [NeZero k] (b : Matrix (Fin d) (Fin d) ℝ)
    (hb : b.IsSymm) (he : ∀ i j, |b i j| ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ s) (hsr : s ≤ (r - k : ℕ)) :
    (r : ℝ) * (∫ g, ((gaussianMatrix b g) ^ k).trace ∂Wishart.matrixLaw d d 1) ≤
      d * ∫ g, ((gaussianMatrix (fun _ _ => 1) g) ^ k).trace ∂Wishart.matrixLaw r r 1 := by
  classical
  let : Fintype (Setoid (Fin k)) := Fintype.ofInjective
    (fun R : Setoid (Fin k) => fun x y => decide (R.r x y)) (by
      intro R S h
      ext x y
      simpa using congrFun (congrFun h x) y)
  have decomp {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) :
      (∫ g, ((gaussianMatrix a g) ^ k).trace ∂Wishart.matrixLaw n n 1) =
        ∑ R : Setoid (Fin k), ∑ f : Quotient R ↪ Fin n, ∫ g, ∏ t,
          gaussianMatrix a g (f (Quotient.mk R t)) (f (Quotient.mk R (t + 1)))
          ∂Wishart.matrixLaw n n 1 :=
    (integral_trace_walks a k).trans (sum_by_word_shape (T := Fin k) (D := Fin n)
      (fun w => ∫ g, ∏ t, gaussianMatrix a g (w t) (w (t + 1)) ∂Wishart.matrixLaw n n 1))
  rw [decomp b, decomp (n := r) (fun _ _ => 1), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro R _
  let : LinearOrder (Quotient R) := LinearOrder.lift' Quotient.out Quotient.out_injective
  exact compare_walk_shape (Quotient.mk R)
    (fun v => Quotient.inductionOn v fun t => ⟨t, rfl⟩) b hb he s hs hr hsr

open scoped InnerProductSpace NNReal

private abbrev EVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def upperCoeff {r : ℕ} (x y : EVec r) (p : Fin r × Fin r) : ℝ :=
  if p.1 ≤ p.2 then x p.1 * y p.2 else 0

private noncomputable def lowerCoeff {r : ℕ} (x y : EVec r) (p : Fin r × Fin r) : ℝ :=
  if p.1 < p.2 then x p.2 * y p.1 else 0

private noncomputable def bilinearCoeff {r : ℕ} (x y : EVec r) (p : Fin r × Fin r) : ℝ :=
  upperCoeff x y p + lowerCoeff x y p

private lemma bilinearCoeff_mass {r : ℕ} (x y : EVec r) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (∑ p, bilinearCoeff x y p ^ 2) ≤ 4 := by
  classical
  let A := upperCoeff x y
  let B := lowerCoeff x y
  have mass (a b : EVec r) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      (∑ p : Fin r × Fin r, (a p.1 * b p.2) ^ 2) ≤ 1 := by
    calc
      _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
        simp only [Fintype.sum_prod_type, mul_pow, Finset.mul_sum]
      _ ≤ 1 := by
        simpa using mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 2)
          (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _) (by positivity)
  have hA : (∑ p, A p ^ 2) ≤ 1 := le_trans (Finset.sum_le_sum (g := fun p => (x p.1 * y p.2) ^ 2)
    (fun p _ => by dsimp [A, upperCoeff]; split_ifs <;> simp [sq_nonneg])) (mass x y hx hy)
  have hB : (∑ p, B p ^ 2) ≤ 1 := le_trans (Finset.sum_le_sum (g := fun p => (y p.1 * x p.2) ^ 2)
    (fun p _ => by dsimp [B, lowerCoeff]; split_ifs <;> simp [mul_comm, sq_nonneg]))
    (mass y x hy hx)
  calc
    _ ≤ ∑ p, (2 * A p ^ 2 + 2 * B p ^ 2) := Finset.sum_le_sum fun p _ => by
      change (A p + B p) ^ 2 ≤ _
      nlinarith only [sq_nonneg (A p - B p)]
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith

private lemma flat_mgf {r : ℕ} (w : Fin r × Fin r → ℝ) (hw : (∑ p, w p ^ 2) ≤ 4) :
    HasSubgaussianMGF (fun g => ∑ p, w p * g p) 4
      (Measure.pi fun _ : Fin r × Fin r => gaussianReal 0 1) := by
  classical
  let P := Measure.pi fun _ : Fin r × Fin r => gaussianReal 0 1
  let c (p : Fin r × Fin r) : ℝ≥0 := ⟨w p ^ 2, sq_nonneg _⟩
  let X (p : Fin r × Fin r) (g : Fin r × Fin r → ℝ) := g p
  have hind : iIndepFun X P := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hunit (p : Fin r × Fin r) : HasSubgaussianMGF (X p) 1 P := by
    have mp := measurePreserving_eval (fun _ : Fin r × Fin r => gaussianReal 0 1) p
    constructor
    · intro t
      exact mp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal t)
    · intro t
      have h := mp.hasLaw.integral_comp (f := fun z : ℝ => Real.exp (t * z)) (by fun_prop)
      change mgf (X p) P t = mgf id (gaussianReal 0 1) t at h
      rw [h, mgf_id_gaussianReal]; simp
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) (c := c)
    (hind.comp (fun p z => w p * z) fun _ => measurable_const.mul measurable_id)
    (fun p _ => by
      have h := (hunit p).const_mul (w p)
      convert! h using 1
      ext
      change w p ^ 2 = w p ^ 2 * 1
      rw [mul_one])
  refine ⟨hsum.integrable_exp_mul, fun t => (hsum.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  push_cast
  change (∑ p, w p ^ 2) * t ^ 2 / 2 ≤ 4 * t ^ 2 / 2
  gcongr

private lemma bilinear_expansion {r : ℕ} (x y : EVec r) (g : Fin r × Fin r → ℝ) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (gaussianMatrix (fun _ _ => 1) (fun i j => g (i, j))) y⟫_ℝ =
      ∑ p, bilinearCoeff x y p * g p := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [bilinearCoeff, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type,
    upperCoeff, lowerCoeff, gaussianMatrix,
    Matrix.mulVec, dotProduct, one_mul, Finset.mul_sum, ite_mul, zero_mul]
  rw [Finset.sum_comm (f := fun i j : Fin r => if i < j then (x j * y i) * g (i, j) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_or_gt i j with h | h
  · simp [h, not_lt.mpr h]; ring
  · simp [h, h.not_ge, min_eq_right h.le, max_eq_left h.le]; ring

/-- A bilinear form of the standard symmetric Gaussian matrix on unit vectors
has sub-Gaussian variance proxy at most four. -/
private lemma gaussian_bilinear {r : ℕ} (x y : EVec r) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let P := Measure.pi fun _ : Fin r × Fin r => gaussianReal 0 1
    let B := fun g : Fin r × Fin r → ℝ =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianMatrix (fun _ _ => 1) (fun i j => g (i, j)))
    HasSubgaussianMGF (fun g => ⟪x, B g y⟫_ℝ) 4 P := by
  exact (flat_mgf (bilinearCoeff x y) (bilinearCoeff_mass x y hx hy)).congr
    (ae_of_all _ fun g => (bilinear_expansion x y g).symm)

private lemma norm_le_net {r : ℕ} (N : Finset (EVec r)) (hN : ∀ x ∈ N, ‖x‖ ≤ 1)
    (hc : ∀ x : EVec r, ‖x‖ ≤ 1 → ∃ a ∈ N, dist x a ≤ 1 / 4) (T : EVec r →L[ℝ] EVec r)
    {z : ℝ} (hz : 0 ≤ z) (hp : ∀ a ∈ N, ∀ b ∈ N, ⟪a, T b⟫_ℝ ≤ z) : ‖T‖ ≤ 2 * z := by
  have h : ‖T‖ ≤ z + ‖T‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
    intro x y hx hy
    obtain ⟨a, ha, hxa⟩ := hc x hx.le
    obtain ⟨b, hb, hyb⟩ := hc y hy.le
    rw [dist_eq_norm] at hxa hyb
    have he₁ := (real_inner_le_norm y (T (x - a))).trans (mul_le_mul_of_nonneg_left
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxa (norm_nonneg _))) (norm_nonneg _))
    have he₂ := (real_inner_le_norm (y - b) (T a)).trans (mul_le_mul hyb ((T.le_opNorm a).trans
      (by simpa using mul_le_mul_of_nonneg_left (hN a ha) (norm_nonneg T)))
      (norm_nonneg _) (by norm_num))
    simp only [hy, one_mul, map_sub, inner_sub_right, inner_sub_left] at he₁ he₂
    change ⟪T x, y⟫_ℝ ≤ _
    rw [real_inner_comm]
    linarith [hp b hb a ha]
  linarith

open scoped InnerProductSpace in
private lemma reference_net_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (T : Ω → EVec r →L[ℝ] EVec r) (hm : ∀ x y : EVec r, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun g => ⟪x, T g y⟫_ℝ) 4 P) :
    ∫ g, ‖T g‖ ^ k ∂P ≤ 2 * (64 * Real.sqrt r) ^ k := by
  classical
  obtain ⟨N, hN, hc, hcard⟩ := euclidean_ball_net (m := r) (R := 1) (ε := 1 / 4)
    (by norm_num) (by norm_num)
  norm_num at hcard
  let v := Real.sqrt r
  have hv : 0 < v := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hv2 : v ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
  let c := 64 * v
  have hcpos : 0 < c := by dsimp [c]; positivity
  let U := N ×ˢ N
  let Z (p : EVec r × EVec r) (g : Ω) := Real.exp (v * ⟪p.1, T g p.2⟫_ℝ)
  have hmg (p) (hp : p ∈ U) := hm p.1 p.2 (hN _ (Finset.mem_product.mp hp).1)
    (hN _ (Finset.mem_product.mp hp).2)
  have hi (p) (hp : p ∈ U) : Integrable (Z p) P := (hmg p hp).integrable_exp_mul v
  have hb (p) (hp : p ∈ U) : ∫ g, Z p g ∂P ≤ Real.exp (2 * r) := by
    have h := (hmg p hp).mgf_le v
    change (∫ g, Z p g ∂P) ≤ Real.exp ((4 : ℝ) * v ^ 2 / 2) at h
    rwa [hv2, show (4 : ℝ) * r / 2 = 2 * r by ring] at h
  have hu : (U.card : ℝ) ≤ Real.exp (8 * r) := by
    have hn : (9 : ℝ) ≤ Real.exp 4 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 3 ≤ Real.exp 2)]
    have hn' := hcard.trans (pow_le_pow_left₀ (by norm_num) hn r)
    have hu' := mul_self_le_mul_self (by positivity : 0 ≤ (N.card : ℝ)) hn'
    rw [← Real.exp_nat_mul, ← Real.exp_add] at hu'
    simpa [U, Finset.card_product, show (r : ℝ) * 4 + r * 4 = 8 * r by ring] using hu'
  let w := Real.exp (-(10 * r : ℝ))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have dom (g) : (‖T g‖ / c) ^ k ≤ 1 + w * ∑ p ∈ U, Z p g := by
    let a := ‖T g‖ / c
    have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hcpos.le
    have H : a * c = ‖T g‖ := div_mul_cancel₀ _ hcpos.ne'
    have hsum : 0 ≤ ∑ p ∈ U, Z p g := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    rcases le_or_gt a 1 with h | h
    · exact (pow_le_one₀ ha h).trans (le_add_of_nonneg_right (mul_nonneg hw hsum))
    have hex : ∃ p ∈ U, ‖T g‖ / 4 < ⟪p.1, T g p.2⟫_ℝ := by
      by_contra! hh
      have hnet := norm_le_net N hN hc (T g) (by positivity : 0 ≤ ‖T g‖ / 4)
        (fun x hx y hy => hh (x, y) (Finset.mem_product.mpr ⟨hx,hy⟩))
      have hpos : 0 < ‖T g‖ := H ▸ mul_pos (by linarith) hcpos
      linarith
    obtain ⟨p, hp, hval⟩ := hex
    have hexp : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc
      _ ≤ (Real.exp a) ^ k := pow_le_pow_left₀ ha hexp k
      _ = Real.exp (k * a) := (by rw [Real.exp_nat_mul])
      _ ≤ w * Z p g := by
        dsimp only [w, Z]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h' := mul_le_mul_of_nonneg_left hval.le hv.le
        have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ r) ha
        have hv' := congrArg (fun t : ℝ => t * v) H
        dsimp only [c] at hv'
        nlinarith only [hh, hv', h', congrArg (fun t : ℝ => a * t) hv2,
          mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg r : 0 ≤ (r : ℝ))]
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun p => Z p g) (fun p _ => (Real.exp_pos _).le) hp) hw).trans
        (le_add_of_nonneg_left zero_le_one)
  have hsumInt := integrable_finsetSum U hi
  have hx := integral_mono_of_nonneg
    (ae_of_all P fun g => pow_nonneg (div_nonneg (norm_nonneg _) hcpos.le) k)
    ((integrable_const (1 : ℝ)).add (hsumInt.const_mul w)) (ae_of_all _ dom)
  change (∫ g, (‖T g‖ / c) ^ k ∂P) ≤ ∫ g, 1 + w * (∑ p ∈ U, Z p g) ∂P at hx
  rw [integral_add (integrable_const _) (hsumInt.const_mul w), integral_const_mul,
    integral_finsetSum _ hi] at hx
  simp only [integral_const, probReal_univ, one_smul] at hx
  have hsz : (∑ p ∈ U, ∫ g, Z p g ∂P) ≤ (U.card : ℝ) * Real.exp (2 * r) := by
    simpa using Finset.sum_le_sum hb
  have hh := mul_le_mul_of_nonneg_left (hsz.trans
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)) hw
  rw [show w * (Real.exp (8 * r) * Real.exp (2 * r)) = 1 by
    dsimp [w]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero] at hh
  simp_rw [div_pow] at hx
  rw [integral_div] at hx
  exact (div_le_iff₀ (pow_pos hcpos k)).mp (by linarith)

private lemma trace_bounds {p : ℕ} (hp : 0 < p) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsHermitian) :
    ‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace ∧ (A ^ (2 * p)).trace ≤ d * ‖A‖ ^ (2 * p) := by
  classical
  have tr : (A ^ (2 * p)).trace = ∑ i, (hA.eigenvalues i) ^ (2 * p) := by
    calc
      _ = (Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ (2 * p))).trace := by
        rw [map_pow, ← hA.spectral_theorem]
      _ = _ := by
        rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
          one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
        rfl
  have hn : ‖A‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    rfl
  have hab (x : ℝ) : ‖x‖ ^ (2 * p) = x ^ (2 * p) := by
    rw [Real.norm_eq_abs, pow_mul, sq_abs, pow_mul]
  rw [tr, hn]
  constructor
  · cases isEmpty_or_nonempty (Fin d) with
    | inl h => simp [Subsingleton.elim hA.eigenvalues 0, Nat.ne_of_gt hp]
    | inr h =>
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖hA.eigenvalues i‖)
      have hb : ‖hA.eigenvalues‖ ≤ ‖hA.eigenvalues i‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
          (Finite.le_ciSup (fun t => ‖hA.eigenvalues t‖) j).trans_eq hi.symm
      refine (pow_le_pow_left₀ (norm_nonneg _) hb _).trans ?_
      rw [hab]
      exact Finset.single_le_sum (f := fun j => hA.eigenvalues j ^ (2 * p))
        (fun j _ => by rw [← hab]; positivity) (Finset.mem_univ i)
  · calc
      _ ≤ ∑ _i : Fin d, ‖hA.eigenvalues‖ ^ (2 * p) := Finset.sum_le_sum fun i _ => by
        rw [← hab]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _
      _ = _ := by simp

private lemma gaussian_symm (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm)
    (g : Fin d → Fin d → ℝ) : (gaussianMatrix b g).IsHermitian := by
  ext i j
  change b j i * g (min j i) (max j i) = b i j * g (min i j) (max i j)
  rw [hb.apply i j, min_comm, max_comm]

private lemma integrable_trace (b : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) [NeZero k] :
    Integrable (fun g => ((gaussianMatrix b g) ^ k).trace) (Wishart.matrixLaw d d 1) := by
  simp_rw [Matrix.trace_pow_eq_sum_prod_cyclic]
  exact integrable_finsetSum _ fun w _ => gaussian_monomial_integrable
    (fun t => sortedPair (w t) (w (t + 1))) (fun t => b (w t) (w (t + 1)))

private lemma measurable_gaussian_norm (b : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun g => ‖gaussianMatrix b g‖) := by
  have h : Continuous (gaussianMatrix b) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j; unfold gaussianMatrix; fun_prop
  exact h.norm.measurable

/-- The reference estimate is used after the comparison: a `k`th moment with `k ≤ r`
costs a constant times `√r` after taking the `k`th root. -/
private lemma standard_norm_moment {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) :
    (∫ g, ‖gaussianMatrix (fun _ _ => 1) g‖ ^ k ∂Wishart.matrixLaw r r 1) ≤
      2 * (64 * Real.sqrt r) ^ k := by
  let P := Measure.pi fun _ : Fin r × Fin r => gaussianReal 0 1
  let c := MeasurableEquiv.curry (Fin r) (Fin r) ℝ
  have hc : MeasurePreserving c P (Wishart.matrixLaw r r 1) := curry_preserves r
  let a : Matrix (Fin r) (Fin r) ℝ := fun _ _ => 1
  let T (g : Fin r × Fin r → ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianMatrix a (c g))
  have H := reference_net_moment P hr hk T (fun x y hx hy => gaussian_bilinear x y hx hy)
  have hh := hc.hasLaw.integral_comp ((measurable_gaussian_norm a).pow_const k).aestronglyMeasurable
  exact hh.symm.trans_le H

private lemma near_norm_moment {p r : ℕ} (hp : 0 < p) (b : Matrix (Fin d) (Fin d) ℝ)
    (hb : b.IsSymm) (he : ∀ i j, |b i j| ≤ 1) (s : ℝ) (hs : 0 ≤ s)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ s) (hkr : 2 * p ≤ r) (hsr : s ≤ (r - 2 * p : ℕ)) :
    (∫ g, ‖gaussianMatrix b g‖ ^ (2 * p) ∂Wishart.matrixLaw d d 1) ≤
      d * (2 * (64 * Real.sqrt r) ^ (2 * p)) := by
  let : NeZero (2 * p) := ⟨by omega⟩
  let a : Matrix (Fin r) (Fin r) ℝ := fun _ _ => 1
  have hA : a.IsSymm := rfl
  have hlo := integral_mono_of_nonneg
    (ae_of_all (Wishart.matrixLaw d d 1) fun g =>
      pow_nonneg (norm_nonneg (gaussianMatrix b g)) (2 * p))
    (integrable_trace b (2 * p)) (ae_of_all _ fun g => (trace_bounds hp _ (gaussian_symm b hb g)).1)
  have hi : Integrable (fun g => ‖gaussianMatrix a g‖ ^ (2 * p)) (Wishart.matrixLaw r r 1) := by
    refine (integrable_trace a (2 * p)).mono'
      ((measurable_gaussian_norm a).pow_const _).aestronglyMeasurable ?_
    refine ae_of_all _ fun g => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact (trace_bounds hp _ (gaussian_symm a hA g)).1
  have hu := integral_mono (integrable_trace a (2 * p)) (hi.const_mul (r : ℝ))
    (fun g => (trace_bounds hp _ (gaussian_symm a hA g)).2)
  change _ ≤ ∫ g, (r : ℝ) * ‖gaussianMatrix a g‖ ^ (2 * p) ∂Wishart.matrixLaw r r 1 at hu
  rw [integral_const_mul] at hu
  have hc := trace_moment_comparison b hb he s hs hr hsr
  have hh := standard_norm_moment (by omega : 0 < r) hkr
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast (show 0 < r by omega) : (0 : ℝ) < r)).mp
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg r)
    _ ≤ _ := hc
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d)
    _ ≤ d * (r * (2 * (64 * Real.sqrt r) ^ (2 * p))) := by gcongr
    _ = _ := by ring

/-- A normalized near block, after choosing its moment order. The cardinality cost
is paid by the moment order rather than by the number of blocks. -/
private lemma near_block_scaled {p : ℕ} (hp : 0 < p) (b : Matrix (Fin d) (Fin d) ℝ)
    (hb : b.IsSymm) (u : ℝ) (hu : 0 < u) (he : ∀ i j, |b i j| ≤ u)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ (p : ℝ) * u ^ 2) :
    (∫ g, ‖gaussianMatrix b g‖ ^ (2 * p) ∂Wishart.matrixLaw d d 1) ≤
      d * (2 * (64 * u * Real.sqrt (3 * p : ℕ)) ^ (2 * p)) := by
  let a : Matrix (Fin d) (Fin d) ℝ := fun i j => b i j / u
  have ha : a.IsSymm := by ext i j; exact congrArg (· / u) (hb.apply i j)
  have hu' : ∀ i j, |a i j| ≤ 1 := fun i j => by
    change |b i j / u| ≤ 1
    rw [abs_div, abs_of_pos hu, div_le_one hu]
    exact he i j
  have hr' (i) : ∑ j, a i j ^ 2 ≤ (p : ℝ) := by
    dsimp only [a]; simp_rw [div_pow]; rw [← Finset.sum_div]
    exact (div_le_iff₀ (sq_pos_of_pos hu)).2 (hr i)
  have H := near_norm_moment (r := 3 * p) hp a ha hu' p (Nat.cast_nonneg _) hr' (by omega)
    (by exact_mod_cast (show p ≤ 3 * p - 2 * p by omega))
  have hscale (g : Fin d → Fin d → ℝ) : gaussianMatrix b g = u • gaussianMatrix a g := by
    ext i j
    change b i j * _ = u * ((b i j / u) * _)
    field_simp
  simp_rw [hscale, norm_smul, Real.norm_of_nonneg hu.le, mul_pow, integral_const_mul]
  calc
    _ ≤ u ^ (2 * p) * (d * (2 * (64 * Real.sqrt (3 * p : ℕ)) ^ (2 * p))) :=
      mul_le_mul_of_nonneg_left H (pow_nonneg hu.le _)
    _ = _ := by simp only [mul_pow]; ring

/-- A simultaneous set of heavy rows and columns obtained directly from the upper-triangular
level sets, without making a choice of a rank ordering for tied entries. -/
private lemma seed_by_packing (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm)
    (hsize : ∀ S : Finset (Fin d × Fin d), S.Nonempty → ∀ a : ℝ, 0 ≤ a →
      (∀ p ∈ S, p.1 ≤ p.2 ∧ a ≤ |b p.1 p.2|) → a * Real.sqrt (Real.log S.card) ≤ 1)
    (m : ℕ) (hm : 1 < m) : ∃ V : Finset (Fin d), V.card ≤ 2 * m ∧
      ∀ i ∉ V, ∀ j, |b i j| ≤ (Real.sqrt (Real.log m))⁻¹ := by
  classical
  let a := (Real.sqrt (Real.log m))⁻¹
  let S := Finset.univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2 ∧ a < |b p.1 p.2|
  have hpos : 0 < Real.sqrt (Real.log m) := Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast hm))
  have hcard : S.card ≤ m := by
    by_contra! h
    have hn := Finset.card_pos.mp (by omega : 0 < S.card)
    have hle := hsize S hn a (inv_nonneg.mpr hpos.le) (fun p hp =>
      ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.le⟩)
    have hlt : Real.sqrt (Real.log m) < Real.sqrt (Real.log S.card) :=
      Real.sqrt_lt_sqrt (Real.log_pos (by exact_mod_cast hm)).le
        (Real.log_lt_log (by exact_mod_cast Nat.zero_lt_of_lt hm : (0 : ℝ) < m)
          (by exact_mod_cast h))
    have hh := mul_le_mul_of_nonneg_left hle hpos.le
    dsimp only [a] at hh
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at hh
    exact hlt.not_ge hh
  let V := S.image Prod.fst ∪ S.image Prod.snd
  refine ⟨V, (Finset.card_union_le _ _).trans ?_, ?_⟩
  · have h₁ := (Finset.card_image_le (s := S) (f := Prod.fst)).trans hcard
    have h₂ := (Finset.card_image_le (s := S) (f := Prod.snd)).trans hcard
    omega
  · intro i hi j
    by_contra! h
    rcases le_total i j with hij | hji
    · have hp : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h⟩
      exact hi (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
    · have hp : (j, i) ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hji, by simpa only [hb.apply i j] using h⟩
      exact hi (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp))

private lemma sample_coords {r : ℕ} (l : (Fin r × Fin r) ↪ (Fin d × Fin d)) :
    MeasurePreserving (fun g : Fin d → Fin d → ℝ => fun i j => g (l (i, j)).1 (l (i, j)).2)
      (Wishart.matrixLaw d d 1) (Wishart.matrixLaw r r 1) := by
  let X (i : Fin r × Fin r) (g : Fin d × Fin d → ℝ) := g (l i)
  let P := Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1
  have ind : iIndepFun X P := (iIndepFun_pi (μ := fun _ : Fin d × Fin d => gaussianReal 0 1)
    (X := fun _ => id) (fun _ => aemeasurable_id)).precomp l.injective
  have law (i : Fin r × Fin r) : HasLaw (X i) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin d × Fin d => gaussianReal 0 1) (l i)).hasLaw
  have mp : MeasurePreserving (fun g i => X i g) P
      (Measure.pi fun _ : Fin r × Fin r => gaussianReal 0 1) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply (l i), (ind.hasLaw_pi law).map_eq⟩
  exact (curry_preserves r).comp (mp.comp (curry_preserves d).symm)

/-- If the block dimension is at most `2^p`, row variance is at most one and every
coefficient is at most `B/√p`, the normalized block satisfies the graded-moment hypothesis. -/
private lemma near_graded {p : ℕ} (hp : 0 < p) (hd : d ≤ 2 ^ p)
    (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm) (B : ℝ) (hB : 1 ≤ B)
    (he : ∀ i j, |b i j| ≤ B / Real.sqrt p) (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1) :
    ∫ g, (‖gaussianMatrix b g‖ / (256 * B)) ^ (2 * p) ∂Wishart.matrixLaw d d 1 ≤ 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsp := Real.sqrt_pos.mpr hp'
  have hu : 0 < B / Real.sqrt p := div_pos (by linarith) hsp
  have hd' : (d : ℝ) ≤ 2 ^ p := by exact_mod_cast hd
  have hrow (i) : ∑ j, b i j ^ 2 ≤ (p : ℝ) * (B / Real.sqrt p) ^ 2 := by
    have eq : (p : ℝ) * (B / Real.sqrt p) ^ 2 = B ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp'.le]; field_simp
    rw [eq]
    exact (hr i).trans (one_le_pow₀ hB)
  have H := near_block_scaled hp b hb _ hu he hrow
  have hu' : 64 * (B / Real.sqrt p) * Real.sqrt (3 * p : ℕ) ≤ 128 * B := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), ← mul_assoc]
    have hh : 64 * (B / Real.sqrt p) * Real.sqrt (3 : ℕ) * Real.sqrt p =
        64 * B * Real.sqrt 3 := by push_cast; field_simp
    rw [hh]
    have hs : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ B) (sub_nonneg.mpr hs)]
  have ha : (d : ℝ) * 2 ≤ (2 : ℝ) ^ (2 * p) := calc
    _ ≤ 2 ^ p * 2 := mul_le_mul_of_nonneg_right hd' (by norm_num)
    _ = (2 : ℝ) ^ (p + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  simp_rw [div_pow, integral_div]
  apply (div_le_one (pow_pos (by linarith : 0 < 256 * B) _)).2
  refine H.trans ?_
  rw [← mul_assoc, show (256 : ℝ) * B = 2 * (128 * B) by ring,
    mul_pow (2 : ℝ) (128 * B) (2 * p)]
  exact mul_le_mul ha (pow_le_pow_left₀ (by positivity) hu' (2 * p))
    (by positivity) (by positivity)

private lemma norm_block_diagonal {n : ℕ} (m : Fin n → ℕ)
    (f : (k : Fin n) → Fin (m k) → Fin d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hsum : ∀ z : Fin d → ℝ, ∑ i, z i = ∑ k, ∑ j, z (f k j))
    (hoff : ∀ k l, k ≠ l → ∀ i j, A (f k i) (f l j) = 0) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ k, ‖A.submatrix (f k) (f k)‖ ≤ B) : ‖A‖ ≤ B := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let S (k : Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ) (A.submatrix (f k) (f k))
  let y (k : Fin n) : EVec (m k) := WithLp.toLp 2 (fun j => x (f k j))
  have heq (k i) : (T x) (f k i) = S k (y k) i := by
    change (∑ j, A (f k i) j * x j) = ∑ j, A (f k i) (f k j) * x (f k j)
    rw [hsum]
    apply Finset.sum_eq_single k
    · intro l _ hl
      simp only [hoff k l hl.symm, zero_mul, Finset.sum_const_zero]
    · simp
  have hloc (k : Fin n) : ∑ j, (T x (f k j)) ^ 2 ≤ B ^ 2 * ∑ j, (x (f k j)) ^ 2 := by
    have h₁ := (S k).le_opNorm (y k)
    have h₂ : ‖S k‖ ≤ B := hb k
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (mul_le_mul_of_nonneg_right h₂
      (norm_nonneg _))) 2
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq] at h₃
    simpa only [heq] using h₃
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  change ‖T x‖ ^ 2 ≤ (B * ‖x‖) ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
    hsum (fun i => T x i ^ 2), hsum (fun i => x i ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hloc k

/-- On an oriented set of unordered pairs, the symmetric Gaussian array restricts to
independent entries. A coordinate permutation, not an independence assumption about
both halves of the symmetric matrix, transports the far-band bound. -/
private lemma far_band_oriented (c : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ)
    (ho : ∀ i j, i ≠ j → c i j ≠ 0 → c j i = 0)
    (hu : ∀ i, 0 ≤ u i) (he : ∀ i j, |c i j| ≤ u i) (hr : ∀ i, ∑ j, c i j ^ 2 ≤ 1)
    (hs : ∑ i, u i ≤ 1) : ∫ g, ‖gaussianMatrix c g‖ ∂Wishart.matrixLaw d d 1 ≤ 5 := by
  classical
  let F (p : Fin d × Fin d) :=
    if c (min p.1 p.2) (max p.1 p.2) = 0 then p else p.swap
  have hF : Function.Involutive F := by
    rintro ⟨i,j⟩
    by_cases h : c (min i j) (max i j) = 0
    · simp [F, h]
    · simp [F, h, min_comm j i, max_comm j i]
  let l : (Fin d × Fin d) ↪ (Fin d × Fin d) := ⟨F, hF.injective⟩
  let Y (g : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j => c i j * g j i
  have hm : Continuous Y := by
    apply continuous_pi; intro i; apply continuous_pi; intro j; dsimp [Y]; fun_prop
  have hY (g : Fin d → Fin d → ℝ) : gaussianMatrix c g =
      Y (fun i j => g (l (i, j)).1 (l (i, j)).2) := by
    ext i j
    by_cases hz : c i j = 0
    · simp [Y, gaussianMatrix, hz]
    rcases le_or_gt i j with hij | hji
    · simp [Y, gaussianMatrix, l, F, min_eq_left hij, max_eq_right hij,
        min_eq_right hij, max_eq_left hij, hz]
    · have hz' := ho i j hji.ne' hz
      simp [Y, gaussianMatrix, l, F, min_eq_left hji.le, max_eq_right hji.le,
        min_eq_right hji.le, max_eq_left hji.le, hz']
  have hEq := (sample_coords l).hasLaw.integral_comp hm.norm.measurable.aestronglyMeasurable
  simp_rw [hY]
  exact hEq.trans_le (far_band_estimate c u hu he hr hs)

private def levelSize : ℕ → ℕ
  | 0 => 4
  | k + 1 => levelSize k ^ 8

private lemma levelSize_ge (k : ℕ) : 4 ≤ levelSize k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (by decide : 4 ≤ 4 ^ 8).trans (Nat.pow_le_pow_left ih _)

/-- Build nested sets including prescribed seeds; after one extra growth step all
large neighbors of every member of the preceding level have been absorbed. -/
private lemma nested_bands (b : Matrix (Fin d) (Fin d) ℝ) (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1)
    (seed : ℕ → Finset (Fin d)) (hs : ∀ k, (seed k).card ≤ levelSize k) :
    ∃ V : ℕ → Finset (Fin d), ∀ k, seed k ⊆ V k ∧ (V k).card ≤ 2 * levelSize k ∧
      V k ⊆ V (k+1) ∧ ∀ i ∈ V k, ∀ j ∉ V (k+1), |b i j| ≤ 1 / (levelSize k : ℝ) ^ 2 := by
  classical
  let Level (k : ℕ) := {S : Finset (Fin d) // S.card ≤ 2 * levelSize k}
  have step (k : ℕ) (S : Level k) : ∃ W : Level (k+1), S.val ⊆ W.val ∧ seed (k+1) ⊆ W.val ∧
      ∀ i ∈ S.val, ∀ j ∉ W.val, |b i j| ≤ 1 / (levelSize k : ℝ) ^ 2 := by
    obtain ⟨W, h₁, h₂, h₃, h₄⟩ := grow_band b (levelSize_ge k) hr S.val (seed (k+1)) S.2 (hs _)
    exact ⟨⟨W, h₃⟩, h₁, h₂, h₄⟩
  choose nextV hn using step
  let V : (k : ℕ) → Level k := Nat.rec ⟨seed 0, (hs 0).trans (by decide : 4 ≤ 2 * 4)⟩ nextV
  refine ⟨fun k => (V k).val, fun k => ⟨?_, (V k).2, (hn k (V k)).1, (hn k (V k)).2.2⟩⟩
  cases k with
  | zero => exact Finset.Subset.rfl
  | succ k => exact (hn k (V k)).2.1

/-- Graded moments control the maximum over an arbitrary family of principal submatrices;
there is no independence hypothesis between different members of the family. -/
private lemma near_family {n : ℕ} [Nonempty (Fin n)] (b : Matrix (Fin d) (Fin d) ℝ)
    (hb : b.IsSymm) (r p : Fin n → ℕ) (l : (k : Fin n) → Fin (r k) ↪ Fin d)
    (hl : ∀ k, StrictMono (l k)) (hp : ∀ k, k.val + 1 ≤ p k) (hd : ∀ k, r k ≤ 2 ^ p k)
    (B : ℝ) (hB : 1 ≤ B) (he : ∀ k i j, |b (l k i) (l k j)| ≤ B / Real.sqrt (p k))
    (hr : ∀ k i, ∑ j, b (l k i) (l k j) ^ 2 ≤ 1) :
    (∫ g, ⨆ k, (‖(gaussianMatrix b g).submatrix (l k) (l k)‖ / (256 * B))
      ∂Wishart.matrixLaw d d 1) ≤ 4 := by
  let P := Wishart.matrixLaw d d 1
  let a (k : Fin n) := b.submatrix (l k) (l k)
  have ha (k : Fin n) : (a k).IsSymm := by ext i j; exact hb.apply (l k i) (l k j)
  let X (k : Fin n) (g : Fin d → Fin d → ℝ) :=
    ‖(gaussianMatrix b g).submatrix (l k) (l k)‖ / (256 * B)
  have hpos (k : Fin n) : 0 < p k := by have := hp k; omega
  have hn : 0 < 256 * B := by linarith
  have hsub (k : Fin n) (g : Fin d → Fin d → ℝ) : (gaussianMatrix b g).submatrix (l k) (l k) =
      gaussianMatrix (a k) (fun i j => g (l k i) (l k j)) := by
    ext i j
    simp only [Matrix.submatrix_apply, gaussianMatrix, a, (hl k).monotone.map_min,
      (hl k).monotone.map_max]
  have hint (k : Fin n) : Integrable (fun g => (‖gaussianMatrix (a k) g‖ / (256 * B)) ^ (2 * p k))
      (Wishart.matrixLaw (r k) (r k) 1) := by
    let : NeZero (2 * p k) := ⟨by have := hpos k; omega⟩
    simp_rw [div_pow]
    apply Integrable.div_const
    refine (integrable_trace (a k) (2 * p k)).mono'
      (((measurable_gaussian_norm (a k)).pow_const _).aestronglyMeasurable) ?_
    refine ae_of_all _ fun g => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact (trace_bounds (hpos k) _ (gaussian_symm _ (ha k) g)).1
  apply maximum_of_graded_moments P X (fun k => 2 * p k)
    (fun k g => div_nonneg (norm_nonneg _) hn.le)
    (fun k => (hp k).trans (by omega))
  · intro k
    dsimp only [X]; simp_rw [hsub]
    exact (sample_coords ((l k).prodMap (l k))).integrable_comp_of_integrable (hint k)
  · intro k
    dsimp only [X]; simp_rw [hsub]
    exact ((sample_coords ((l k).prodMap (l k))).hasLaw.integral_comp
      (hint k).aestronglyMeasurable).trans_le
        (near_graded (hpos k) (hd k) _ (ha k) B hB (he k) (hr k))

private def momentOrder (k : ℕ) := 17 * 8 ^ k

private lemma levelSize_eq (k : ℕ) : levelSize k = 2 ^ (2 * 8 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [levelSize, ih, ← pow_mul, pow_succ 8, Nat.mul_assoc]

private lemma level_exp_ge (k : ℕ) : k + 1 ≤ 8 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private lemma levelSize_lower (k : ℕ) : 2 ^ (k + 2) ≤ levelSize k := by
  rw [levelSize_eq]
  exact Nat.pow_le_pow_right (by decide) (by have := level_exp_ge k; omega)

private lemma level_dimension (k : ℕ) : 2 * levelSize (k+1) ≤ 2 ^ momentOrder k := by
  rw [levelSize_eq, show 2 * 2 ^ (2 * 8 ^ (k + 1)) = 2 ^ (2 * 8 ^ (k+1) + 1) by
    exact (mul_comm _ _).trans (pow_succ 2 _).symm]
  apply Nat.pow_le_pow_right (by decide)
  simp only [momentOrder, pow_succ]
  have := level_exp_ge k
  omega

private lemma seed_decay (k : ℕ) : (Real.sqrt (Real.log ((2 ^ (8 ^ k) : ℕ) : ℝ)))⁻¹ ≤
    32 / Real.sqrt (momentOrder (k+1)) := by
  have hlog : (1:ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  let m : ℕ := 2 ^ (8 ^ k)
  have hm : 1 < m := Nat.one_lt_pow (by positivity) (by decide)
  have h := Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hm : (1:ℝ) < m))
  have hg : 0 < momentOrder (k+1) := by unfold momentOrder; positivity
  have hg' : (0:ℝ) < momentOrder (k+1) := by exact_mod_cast hg
  have hl : Real.log (m : ℝ) = (8:ℝ)^k * Real.log 2 := by simp [m, Real.log_pow]
  have hs : (momentOrder (k+1) : ℝ) ≤ 32 ^ 2 * Real.log (m : ℝ) := by
    simp only [momentOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, hl]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (8:ℝ)^k),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 8) k]
  change (Real.sqrt (Real.log (m : ℝ)))⁻¹ ≤ _
  rw [← one_div, div_le_div_iff₀ h (Real.sqrt_pos.mpr hg'), one_mul]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rwa [mul_pow, Real.sq_sqrt hg'.le, Real.sq_sqrt (Real.log_pos (by exact_mod_cast hm)).le]

private lemma build_levels (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1)
    (hsize : ∀ S : Finset (Fin d × Fin d), S.Nonempty → ∀ a : ℝ, 0 ≤ a →
      (∀ p ∈ S, p.1 ≤ p.2 ∧ a ≤ |b p.1 p.2|) → a * Real.sqrt (Real.log S.card) ≤ 1) :
    ∃ t : Fin d → Fin (d+1),
      (∀ k, (Finset.univ.filter fun i => (t i).val ≤ k).card ≤ 2 * levelSize k) ∧
      (∀ i j k, k ≤ (t i).val → |b i j| ≤ 32 / Real.sqrt (momentOrder k)) ∧
      (∀ i j, (t i).val + 1 < (t j).val → |b i j| ≤ 1 / (levelSize (t i).val : ℝ) ^ 2) := by
  classical
  have hs (k : ℕ) : ∃ S : Finset (Fin d), S.card ≤ levelSize k ∧ (d ≤ levelSize k → S = .univ) ∧
      ∀ i ∉ S, ∀ j, |b i j| ≤ 32 / Real.sqrt (momentOrder (k+1)) := by
    by_cases h : d ≤ levelSize k
    · exact ⟨.univ, by simpa using h, fun _ => rfl, by simp⟩
    let m : ℕ := 2 ^ (8 ^ k)
    have hm : 1 < m := Nat.one_lt_pow (by positivity) (by decide)
    obtain ⟨S, hS, hsmall⟩ := seed_by_packing b hb hsize m hm
    refine ⟨S, hS.trans ?_, fun hd => (h hd).elim, fun i hi j => (hsmall i hi j).trans
      (seed_decay k)⟩
    rw [levelSize_eq, two_mul (8 ^ k), pow_add]
    exact Nat.mul_le_mul_right m hm
  choose seed hseed using hs
  obtain ⟨V, hV⟩ := nested_bands b hr seed (fun k => (hseed k).1)
  have hlarge : d ≤ levelSize d := by
    have h (n : ℕ) : n + 1 ≤ 2 ^ (n + 2) := by
      induction n with
      | zero => decide
      | succ d ih => rw [show (d+1)+2 = (d+2)+1 by omega, pow_succ]; omega
    exact (Nat.le_succ d).trans ((h d).trans (levelSize_lower d))
  have hmem (i : Fin d) : i ∈ V d := (hV d).1 (by rw [(hseed d).2.1 hlarge]; simp)
  have hex (i : Fin d) : ∃ k, i ∈ V k := ⟨d, hmem i⟩
  let t (i : Fin d) : Fin (d+1) := ⟨Nat.find (hex i), Nat.lt_succ_of_le (Nat.find_min' _ (hmem i))⟩
  have hmono : Monotone V := monotone_nat_of_le_succ fun k => (hV k).2.2.1
  have hiff (i : Fin d) (k : ℕ) : (t i).val ≤ k ↔ i ∈ V k :=
    ⟨fun h => hmono h (Nat.find_spec (hex i)), fun h => Nat.find_min' _ h⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · intro k
    exact (Finset.card_le_card (fun i hi => (hiff i k).1 (Finset.mem_filter.mp hi).2)).trans
      (hV k).2.1
  · intro i j k hk
    cases k with
    | zero =>
      have hsq := (Finset.single_le_sum (f := fun j => b i j ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ j)).trans (hr i)
      have h1 : |b i j| ≤ 1 := by nlinarith [sq_abs (b i j), abs_nonneg (b i j)]
      refine h1.trans ?_
      change (1:ℝ) ≤ 32 / Real.sqrt 17
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), one_mul]
      exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    | succ k =>
      apply (hseed k).2.2 i _ j
      exact fun hi => (by omega : ¬ (t i).val ≤ k) ((hiff i k).2 ((hV k).1 hi))
  · intro i j hij
    exact (hV (t i).val).2.2.2 i ((hiff i _).1 le_rfl) j (fun hj =>
      (Nat.not_le_of_lt hij) ((hiff j _).2 hj))

private lemma integrable_gaussian_norm (b : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun g => ‖gaussianMatrix b g‖) (Wishart.matrixLaw d d 1) := by
  let X := gaussianMatrix b
  let P := Wishart.matrixLaw d d 1
  have hi (i j : Fin d) : Integrable (fun g => X g i j ^ 2) P :=
    (((memLp_id_gaussianReal 2).comp_measurePreserving
      (coord_preserving (min i j) (max i j))).const_mul (b i j)).integrable_sq
  have hsum := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hi i j
  refine ((integrable_const (1:ℝ)).add hsum).mono' (measurable_gaussian_norm b).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  let s := ∑ i, ∑ j, X g i j ^ 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  change ‖‖X g‖‖ ≤ 1 + s
  rw [norm_norm]
  refine (opNorm_le_sqrt_mass _).trans ?_
  change Real.sqrt s ≤ 1 + s
  nlinarith only [Real.sq_sqrt hs, sq_nonneg (Real.sqrt s - 1)]

private def principalMask {n : ℕ} (b : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → Fin n) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => if f i = f j then b i j else 0

/-- Increasing enumerations of a partition identify its compressed blocks with principal
submatrices; the block diagonal pays for the largest block, not for their sum. -/
private lemma partition_estimate {n : ℕ} [Nonempty (Fin n)] (b : Matrix (Fin d) (Fin d) ℝ)
    (hb : b.IsSymm) (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1) (f : Fin d → Fin n)
    (hd : ∀ k, (Finset.univ.filter fun i => f i = k).card ≤ 2 ^ momentOrder k.val)
    (he : ∀ i j, |b i j| ≤ 32 / Real.sqrt (momentOrder (f i).val)) :
    ∫ g, ‖gaussianMatrix (principalMask b f) g‖ ∂Wishart.matrixLaw d d 1 ≤ 32768 := by
  classical
  let S (k : Fin n) := Finset.univ.filter fun i => f i = k
  let m (k : Fin n) := (S k).card
  let e (k : Fin n) : Fin (m k) ≃o S k := (S k).orderIsoOfFin rfl
  let l (k : Fin n) : Fin (m k) ↪ Fin d :=
    (e k).toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hl (k : Fin n) : StrictMono (l k) := fun _ _ h => (e k).strictMono h
  have hkey (k : Fin n) (j : Fin (m k)) : f (l k j) = k :=
    (Finset.mem_filter.mp ((e k j).property)).2
  have sum_key (k : Fin n) (z : Fin d → ℝ) : ∑ j, z (l k j) = ∑ i ∈ S k, z i :=
    ((e k).toEquiv.sum_comp (fun i => z i.val)).trans (Finset.sum_coe_sort (S k) z)
  have hsum (z : Fin d → ℝ) : ∑ i, z i = ∑ k, ∑ j, z (l k j) := by
    simp_rw [sum_key]
    exact (Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _) z).symm
  let P := Wishart.matrixLaw d d 1
  let X (k : Fin n) (g : Fin d → Fin d → ℝ) := ‖(gaussianMatrix b g).submatrix (l k) (l k)‖ / 8192
  have hnear : (∫ g, ⨆ k, X k g ∂P) ≤ 4 := by
    change (∫ g, ⨆ k, (‖(gaussianMatrix b g).submatrix (l k) (l k)‖ / 8192) ∂P) ≤ 4
    rw [show (8192:ℝ) = 256 * 32 by norm_num]
    apply near_family b hb m (fun k => momentOrder k.val) l hl
      (fun k => (level_exp_ge _).trans (by unfold momentOrder; omega)) hd 32 (by norm_num)
    · intro k i j
      simpa only [hkey] using he (l k i) (l k j)
    · intro k i
      rw [sum_key k (fun j => b (l k i) j ^ 2)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        sq_nonneg _).trans (hr _)
  have hint (k : Fin n) : Integrable (X k) P := by
    have hsub (g : Fin d → Fin d → ℝ) : (gaussianMatrix b g).submatrix (l k) (l k) =
        gaussianMatrix (b.submatrix (l k) (l k)) (fun i j => g (l k i) (l k j)) := by
      ext i j
      simp only [Matrix.submatrix_apply, gaussianMatrix, (hl k).monotone.map_min,
        (hl k).monotone.map_max]
    dsimp only [X]; simp_rw [hsub]
    exact ((sample_coords ((l k).prodMap (l k))).integrable_comp_of_integrable
      (integrable_gaussian_norm _)).div_const _
  have hnn (k : Fin n) (g) : 0 ≤ X k g := div_nonneg (norm_nonneg _) (by norm_num)
  let Z (g : Fin d → Fin d → ℝ) := ⨆ k, X k g
  have hZ : Integrable Z P := by
    apply (integrable_finsetSum Finset.univ fun k _ => hint k).mono'
    · exact (AEMeasurable.iSup fun k => (hint k).aemeasurable).aestronglyMeasurable
    · refine ae_of_all _ fun g => ?_
      obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => X k g)
      change ‖⨆ k, X k g‖ ≤ ∑ j, X j g
      rw [← hk, Real.norm_of_nonneg (hnn k g)]
      exact Finset.single_le_sum (fun j _ => hnn j g) (Finset.mem_univ _)
  have hdom (g) : ‖gaussianMatrix (principalMask b f) g‖ ≤ 8192 * Z g := by
    have hpos : 0 ≤ Z g := (hnn (Classical.arbitrary _) g).trans
      (Finite.le_ciSup (fun k => X k g) _)
    refine norm_block_diagonal m (fun k => l k) _ hsum ?_ (mul_nonneg (by norm_num) hpos) ?_
    · intro k q hk i j
      simp [gaussianMatrix, principalMask, hkey, hk]
    · intro k
      have hmat : (gaussianMatrix (principalMask b f) g).submatrix (l k) (l k) =
          (gaussianMatrix b g).submatrix (l k) (l k) := by
        ext i j; simp [gaussianMatrix, principalMask, hkey]
      rw [hmat, mul_comm]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 8192)).mp (Finite.le_ciSup (fun k => X k g) k)
  have hh := integral_mono (integrable_gaussian_norm (principalMask b f)) (hZ.const_mul 8192) hdom
  change _ ≤ ∫ g, 8192 * Z g ∂P at hh
  rw [integral_const_mul] at hh
  change (∫ g, Z g ∂P) ≤ 4 at hnear
  linarith

private def farMask (b : Matrix (Fin d) (Fin d) ℝ) {n : ℕ} (t : Fin d → Fin n) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => if (t i).val + 1 < (t j).val then b i j else 0

private lemma far_estimate {n : ℕ} (b : Matrix (Fin d) (Fin d) ℝ) (t : Fin d → Fin n)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1)
    (hc : ∀ k, (Finset.univ.filter fun i => (t i).val ≤ k).card ≤ 2 * levelSize k)
    (hf : ∀ i j, (t i).val + 1 < (t j).val → |b i j| ≤ 1 / (levelSize (t i).val : ℝ) ^ 2) :
    ∫ g, ‖gaussianMatrix (farMask b t) g‖ ∂Wishart.matrixLaw d d 1 ≤ 5 := by
  classical
  let u (k : Fin n) : ℝ := 1 / (levelSize k.val : ℝ) ^ 2
  have hu (k : Fin n) : 0 ≤ u k := by dsimp [u]; positivity
  refine far_band_oriented _ (fun i => u (t i)) ?_ (fun i => hu _) ?_ ?_ ?_
  · intro i j _ h
    have hij : (t i).val + 1 < (t j).val := by
      by_contra hx
      simp [farMask, hx] at h
    simp [farMask, show ¬ (t j).val + 1 < (t i).val by omega]
  · intro i j
    by_cases h : (t i).val + 1 < (t j).val
    · simpa [farMask, h, u] using hf i j h
    · simpa [farMask, h] using hu (t i)
  · intro i
    refine (Finset.sum_le_sum (g := fun j => b i j ^ 2) (fun j _ => ?_)).trans (hr i)
    by_cases h : (t i).val + 1 < (t j).val <;> simp [farMask, h, sq_nonneg]
  · have hgeom : (∑ k : Fin n, (1 / 2 : ℝ) ^ k.val) ≤ 2 :=
      (Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ k) n).trans_le (sum_geometric_two_le n)
    let S (k : Fin n) := Finset.univ.filter fun i => t i = k
    have hcard (k : Fin n) : (S k).card ≤ 2 * levelSize k.val := by
      refine (Finset.card_le_card (t := Finset.univ.filter fun i => (t i).val ≤ k.val) ?_).trans
        (hc _)
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_of_eq (congrArg Fin.val (Finset.mem_filter.mp hi).2)⟩
    have hterm (k : Fin n) : ∑ i ∈ S k, u (t i) ≤ (1/2:ℝ)^k.val / 2 := by
      let N : ℝ := levelSize k.val
      have hp : 0 < N := by
        dsimp only [N]
        exact_mod_cast (show 0 < levelSize k.val by have := levelSize_ge k.val; omega)
      have hN : (2:ℝ)^(k.val+2) ≤ N := by dsimp only [N]; exact_mod_cast levelSize_lower k.val
      have hs : ((S k).card : ℝ) ≤ 2 * N := by dsimp only [N]; exact_mod_cast hcard k
      calc
        _ = ∑ _i ∈ S k, u k := Finset.sum_congr rfl fun i hi =>
          congrArg u (Finset.mem_filter.mp hi).2
        _ = (S k).card * (1/N^2) := by simp [u, N]
        _ ≤ (2*N) * (1/N^2) := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = 2 / N := by field_simp
        _ ≤ _ := by
          rw [div_pow, one_pow, div_div, div_le_div_iff₀ hp (by positivity)]
          rw [pow_add, pow_two] at hN
          linarith
    calc
      _ = ∑ k, ∑ i ∈ S k, u (t i) := (Finset.sum_fiberwise_of_maps_to (g := t)
        (fun _ _ => Finset.mem_univ _) (fun i => u (t i))).symm
      _ ≤ ∑ k : Fin n, (1/2:ℝ)^k.val / 2 := Finset.sum_le_sum fun k _ => hterm k
      _ ≤ _ := by rw [← Finset.sum_div]; linarith

/-- Consecutive layers occur together in exactly one of the two pair partitions, and each
layer occurs in both. Subtracting the single-layer mask therefore leaves precisely the
three central block diagonals. -/
private lemma unit_profile (b : Matrix (Fin d) (Fin d) ℝ) (hb : b.IsSymm)
    (hr : ∀ i, ∑ j, b i j ^ 2 ≤ 1)
    (hsize : ∀ S : Finset (Fin d × Fin d), S.Nonempty → ∀ a : ℝ, 0 ≤ a →
      (∀ p ∈ S, p.1 ≤ p.2 ∧ a ≤ |b p.1 p.2|) → a * Real.sqrt (Real.log S.card) ≤ 1) :
    ∫ g, ‖gaussianMatrix b g‖ ∂Wishart.matrixLaw d d 1 ≤ 100000 := by
  classical
  obtain ⟨t, hcard, hentry, hfar⟩ := build_levels b hb hr hsize
  let f (i : Fin d) : Fin (d+1) := ⟨(t i).val / 2 * 2, by have := (t i).isLt; omega⟩
  let q (i : Fin d) : Fin (d+1) := ⟨((t i).val + 1) / 2 * 2 - 1, by have := (t i).isLt; omega⟩
  let P := Wishart.matrixLaw d d 1
  let X (a : Matrix (Fin d) (Fin d) ℝ) := gaussianMatrix a
  let A := principalMask b f
  let B := principalMask b q
  let C := principalMask b t
  let F := farMask b t
  have hpart (s : Fin d → Fin (d+1)) (h : ∀ i, (s i).val ≤ (t i).val ∧
      (t i).val ≤ (s i).val + 1) : (∫ g, ‖X (principalMask b s) g‖ ∂P) ≤ 32768 := by
    apply partition_estimate b hb hr s _ (fun i j => hentry i j _ (h i).1)
    intro k
    refine (Finset.card_le_card (t := Finset.univ.filter fun i => (t i).val ≤ k.val + 1) ?_).trans
      ((hcard _).trans (level_dimension k.val))
    intro i hi
    have hk := (Finset.mem_filter.mp hi).2
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← hk] using (h i).2
  have hA := hpart f (fun i => by dsimp [f]; omega)
  have hB := hpart q (fun i => by dsimp [q]; omega)
  have hC := hpart t (fun _ => ⟨le_rfl, Nat.le_succ _⟩)
  have hF := far_estimate b t hr hcard hfar
  have decomp (g) : X b g = (X A g + X B g - X C g) + X F g + (X F g).transpose := by
    ext i j
    simp only [X, A, B, C, F, gaussianMatrix, principalMask, farMask, Matrix.add_apply,
      Matrix.sub_apply, Matrix.transpose_apply, hb.apply i j, min_comm j i, max_comm j i,
      Fin.ext_iff, f, q]
    split_ifs <;> first | (exfalso; omega) | ring
  have dom (g) : ‖X b g‖ ≤ (‖X A g‖ + ‖X B g‖ + ‖X C g‖) + ‖X F g‖ + ‖X F g‖ := by
    have ht : ‖(X F g).transpose‖ = ‖X F g‖ := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using norm_star (X F g)
    rw [decomp]
    calc
      _ ≤ ‖X A g + X B g - X C g + X F g‖ + ‖(X F g).transpose‖ := norm_add_le ..
      _ ≤ _ := by linarith only [norm_add_le (X A g) (X B g),
                    norm_sub_le (X A g + X B g) (X C g),
                    norm_add_le (X A g + X B g - X C g) (X F g), ht]
  have hi (a) : Integrable (fun g => ‖X a g‖) P := integrable_gaussian_norm a
  have hiAB : Integrable (fun g => ‖X A g‖ + ‖X B g‖) P := (hi A).add (hi B)
  have hiABC : Integrable (fun g => ‖X A g‖ + ‖X B g‖ + ‖X C g‖) P := hiAB.add (hi C)
  have hiABCF : Integrable (fun g => ‖X A g‖ + ‖X B g‖ + ‖X C g‖ + ‖X F g‖) P :=
    hiABC.add (hi F)
  have hh := integral_mono (hi b) (hiABCF.add (hi F)) dom
  change _ ≤ ∫ g, (‖X A g‖ + ‖X B g‖ + ‖X C g‖) + ‖X F g‖ + ‖X F g‖ ∂P at hh
  rw [integral_add hiABCF (hi F), integral_add hiABC (hi F), integral_add hiAB (hi C),
    integral_add (hi A) (hi B)] at hh
  change (∫ g, ‖X A g‖ ∂P) ≤ _ at hA
  change (∫ g, ‖X B g‖ ∂P) ≤ _ at hB
  change (∫ g, ‖X C g‖ ∂P) ≤ _ at hC
  change (∫ g, ‖X F g‖ ∂P) ≤ _ at hF
  change (∫ g, ‖X b g‖ ∂P) ≤ _
  linarith

private lemma profile_upper : ProfileUpperBound := by
  refine ⟨100000, by norm_num, ?_⟩
  intro d b hb K hK hcol hsize
  have hrow (i : Fin d) : (∑ j, b i j ^ 2) ≤ K ^ 2 := by
    have h := (Real.sqrt_le_iff.mp (hcol i)).2
    simpa only [hb.apply i] using h
  rcases hK.eq_or_lt with hz | hp
  · have hzero (i j : Fin d) : b i j = 0 := by
      have := (Finset.single_le_sum (f := fun j => b i j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (hrow i)
      nlinarith [hz]
    have hg (g : Fin d → Fin d → ℝ) : gaussianMatrix b g = 0 := by ext; simp [gaussianMatrix, hzero]
    simp [hg, ← hz]
  let a : Matrix (Fin d) (Fin d) ℝ := fun i j => b i j / K
  have ha : a.IsSymm := by ext i j; exact congrArg (· / K) (hb.apply i j)
  have hr (i : Fin d) : ∑ j, a i j ^ 2 ≤ 1 := by
    dsimp only [a]; simp_rw [div_pow]; rw [← Finset.sum_div, div_le_one (sq_pos_of_pos hp)]
    exact hrow i
  have hs (S : Finset (Fin d × Fin d)) (hS : S.Nonempty) (v : ℝ) (hv : 0 ≤ v)
      (he : ∀ p ∈ S, p.1 ≤ p.2 ∧ v ≤ |a p.1 p.2|) : v * Real.sqrt (Real.log S.card) ≤ 1 := by
    have h := hsize S hS (v*K) (mul_nonneg hv hp.le) (fun p h => ⟨(he p h).1, by
      have hh := (he p h).2
      change v ≤ |b p.1 p.2 / K| at hh
      rwa [abs_div, abs_of_pos hp, le_div_iff₀ hp] at hh⟩)
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa only [one_mul, mul_right_comm v] using h
  have H := unit_profile a ha hr hs
  have hscale (g : Fin d → Fin d → ℝ) : gaussianMatrix b g = K • gaussianMatrix a g := by
    ext i j
    change b i j * _ = K * ((b i j / K) * _)
    field_simp
  simp_rw [hscale, norm_smul, Real.norm_of_nonneg hp.le, integral_const_mul]
  simpa only [mul_comm K (100000:ℝ)] using mul_le_mul_of_nonneg_left H hp.le

/--
Resolved true: Latała, van Handel and Youssef prove, for symmetric matrices with independent
centered Gaussian entries of arbitrary variances, `E ‖X‖ ≍ E max_i (∑_j X_ij²)^{1/2}` with universal
constants (the case `p = ∞` of their main theorem), which settles Latała's conjecture. Source: A. S.
Bandeira, Ten Lectures and Forty-Two Open Problems in the Mathematics of Data Science (2015-2016),
Open Problem 4.2, https://afonsobandeira.wordpress.com/2015/10/25/10l42concentration/; resolution:
R. Latała, R. van Handel and P. Youssef, The dimension-free structure of nonhomogeneous random
matrices, Invent. Math. 214 (2018); arXiv:1711.00807, abstract: for a symmetric random matrix X with
independent centered Gaussian entries, E‖X‖_{S_p} ≍ E[(∑ᵢ (∑ⱼ X_ij²)^{p/2})^{1/p}] with universal
constants for 2 ≤ p ≤ ∞; the case p = ∞ (spectral norm, E maxᵢ (∑ⱼ X_ij²)^{1/2}) settles the
conjecture of the first author, https://doi.org/10.1007/s00222-018-0817-x.
-/
public theorem gaussianMatrixNormLeMaxColumn_holds : gaussianMatrixNormLeMaxColumn :=
  of_profile_upper profile_upper

end MathlibExt.Probability.GaussianMatrixNormMaxColumnAMR27Problem0402Wanted
