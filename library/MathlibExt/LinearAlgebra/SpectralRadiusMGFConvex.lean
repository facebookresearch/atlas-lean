/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula


/-!
# Convexity of the spectral radius of moment-generating matrices

For measurable real random variables on a probability space, the common integrability domain
of finitely many moment-generating functions contains zero
and is convex. Nonnegative coefficient multiples give a matrix whose complex spectral radius,
taken in real numbers, is convex on this domain.

## Main results

* `MathlibExt.LinearAlgebra.SpectralRadiusMGFConvex.convexOn_spectralRadius_mgf`:
  zero membership and convexity of the spectral radius on the common integrability domain.

## Proof helpers

The following are private proof helpers of this module.

* `sum_holder`:
  weighted Hölder inequality for nonnegative finite sums.
* `mgf_holder`:
  weighted Hölder inequality for moment-generating functions.
* `powers_holder`:
  propagation of the entrywise bound through matrix powers.
* `row_le_norm`:
  a nonnegative row sum is bounded by the complex operator norm.
* `norm_holder`:
  weighted Hölder bound for complex operator norms.
* `spectral_holder`:
  the corresponding bound for spectral radii, using Gelfand's formula.

## References

B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models
driven by Markov multiplicative processes", Econometrica 90(4):1811–1833, 2022,
Section 4, p. 1816, (9), and Appendix A, p. 1823, proof of Proposition 1
(DOI: 10.3982/ECTA17984). Their proof invokes J. F. C. Kingman, "A convexity property of
positive matrices", The Quarterly Journal of Mathematics 12(1):283–284, 1961
(DOI: 10.1093/qmath/12.1.283), cited here through Beare and Toda.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.SpectralRadiusMGFConvex

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.Operator ENNReal NNReal Topology

private lemma sum_holder {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∑ i ∈ s, (f i) ^ a * (g i) ^ b ≤
      (∑ i ∈ s, f i) ^ a * (∑ i ∈ s, g i) ^ b := by
  have hpq : (1 / a).HolderConjugate (1 / b) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div ha).mpr (by linarith), by simpa using hab⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (fun i hi => Real.rpow_nonneg (hf i hi) a)
    (fun i hi => Real.rpow_nonneg (hg i hi) b)
  have hfa : ∑ i ∈ s, (f i ^ a) ^ (1 / a) = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hf i hi), mul_one_div_cancel ha.ne', Real.rpow_one]
  have hgb : ∑ i ∈ s, (g i ^ b) ^ (1 / b) = ∑ i ∈ s, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hg i hi), mul_one_div_cancel hb.ne', Real.rpow_one]
  simpa only [hfa, hgb, one_div_one_div] using h

private lemma mgf_holder {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hX : Measurable X) {x y a b : ℝ}
    (hx : x ∈ integrableExpSet X μ) (hy : y ∈ integrableExpSet X μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mgf X μ (a * x + b * y) ≤ (mgf X μ x) ^ a * (mgf X μ y) ^ b := by
  have hz : a * x + b * y ∈ integrableExpSet X μ := by
    simpa only [smul_eq_mul] using convex_integrableExpSet hx hy ha hb hab
  have he (t : ℝ) (ht : t ∈ integrableExpSet X μ) :
      ENNReal.ofReal (mgf X μ t) = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal ht (ae_of_all μ fun _ => (Real.exp_pos _).le)
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg mgf_nonneg _) (Real.rpow_nonneg mgf_nonneg _))).mp
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg mgf_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg mgf_nonneg ha,
    ← ENNReal.ofReal_rpow_of_nonneg mgf_nonneg hb, he _ hx, he _ hy, he _ hz]
  convert ENNReal.lintegral_mul_norm_pow_le
    ((hX.const_mul x).exp.ennreal_ofReal.aemeasurable)
    ((hX.const_mul y).exp.ennreal_ofReal.aemeasurable) ha hb hab using 1
  congr 1
  funext ω
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

private lemma powers_holder {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j, 0 ≤ C i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h : ∀ i j, C i j ≤ (A i j) ^ a * (B i j) ^ b) :
    ∀ (k : ℕ) i j, (C ^ k) i j ≤ ((A ^ k) i j) ^ a * ((B ^ k) i j) ^ b := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp [Real.zero_rpow ha.ne', Real.zero_rpow hb.ne']
  | succ k ih =>
    intro i j
    simp only [pow_succ', Matrix.mul_apply]
    calc
      _ ≤ ∑ l, ((A i l) ^ a * (B i l) ^ b) *
          (((A ^ k) l j) ^ a * ((B ^ k) l j) ^ b) :=
        Finset.sum_le_sum fun l _ => mul_le_mul (h i l) (ih l j)
          (Matrix.pow_apply_nonneg hC k l j)
          (mul_nonneg (Real.rpow_nonneg (hA i l) _) (Real.rpow_nonneg (hB i l) _))
      _ = ∑ l, (A i l * (A ^ k) l j) ^ a * (B i l * (B ^ k) l j) ^ b := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Real.mul_rpow (hA i l) (Matrix.pow_apply_nonneg hA k l j),
          Real.mul_rpow (hB i l) (Matrix.pow_apply_nonneg hB k l j)]
        ring
      _ ≤ _ := sum_holder _ _ _
        (fun l _ => mul_nonneg (hA i l) (Matrix.pow_apply_nonneg hA k l j))
        (fun l _ => mul_nonneg (hB i l) (Matrix.pow_apply_nonneg hB k l j)) ha hb hab

private lemma row_le_norm {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (hM : ∀ i j, 0 ≤ M i j) (i : n) :
    ∑ j, M i j ≤ ‖M.map (algebraMap ℝ ℂ)‖ := by
  rw [Matrix.linfty_opNorm_def]
  calc
    _ = ((∑ j, ‖(M.map (algebraMap ℝ ℂ)) i j‖₊ : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sum]
      apply Finset.sum_congr rfl
      intro j _
      change M i j = ‖(M i j : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (hM i j)]
    _ ≤ _ := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun i : n => ∑ j, ‖(M.map (algebraMap ℝ ℂ)) i j‖₊) (Finset.mem_univ i))

private lemma norm_holder {n : Type*} [Fintype n]
    (A B C : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j, 0 ≤ C i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h : ∀ i j, C i j ≤ (A i j) ^ a * (B i j) ^ b) :
    ‖C.map (algebraMap ℝ ℂ)‖ ≤
      ‖A.map (algebraMap ℝ ℂ)‖ ^ a * ‖B.map (algebraMap ℝ ℂ)‖ ^ b := by
  rw [Matrix.linfty_opNorm_def]
  let r : ℝ≥0 := ⟨‖A.map (algebraMap ℝ ℂ)‖ ^ a * ‖B.map (algebraMap ℝ ℂ)‖ ^ b,
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)⟩
  change ((Finset.univ.sup fun i : n => ∑ j, ‖(C.map (algebraMap ℝ ℂ)) i j‖₊ : ℝ≥0) : ℝ)
    ≤ (r : ℝ)
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum, coe_nnNorm]
  change ∑ j, ‖(C i j : ℂ)‖ ≤
    ‖A.map (algebraMap ℝ ℂ)‖ ^ a * ‖B.map (algebraMap ℝ ℂ)‖ ^ b
  simp_rw [Complex.norm_real]
  have hn j : ‖C i j‖ = C i j := Real.norm_of_nonneg (hC i j)
  simp_rw [hn]
  calc
    _ ≤ ∑ j, (A i j) ^ a * (B i j) ^ b := Finset.sum_le_sum fun j _ => h i j
    _ ≤ (∑ j, A i j) ^ a * (∑ j, B i j) ^ b :=
      sum_holder _ _ _ (fun j _ => hA i j) (fun j _ => hB i j) ha hb hab
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hA i j) (row_le_norm A hA i) ha.le)
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hB i j) (row_le_norm B hB i) hb.le)
      (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => hB i j) _)
      (Real.rpow_nonneg (norm_nonneg _) _)

private lemma spectral_holder {n : Type*} [Fintype n]
    (A B C : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j, 0 ≤ C i j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h : ∀ i j, C i j ≤ (A i j) ^ a * (B i j) ^ b) :
    (spectralRadius ℂ (C.map (algebraMap ℝ ℂ))).toReal ≤
      (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal ^ a *
      (spectralRadius ℂ (B.map (algebraMap ℝ ℂ))).toReal ^ b := by
  classical
  let f := (algebraMap ℝ ℂ).mapMatrix (m := n)
  have ht (M : Matrix n n ℝ) :
      Tendsto (fun k : ℕ => ‖f M ^ k‖ ^ (1 / k : ℝ)) atTop
        (𝓝 (spectralRadius ℂ (f M)).toReal) := by
    have hfinite : spectralRadius ℂ (f M) ≠ ⊤ :=
      ((spectralRadius_le_nnNorm (f M)).trans_lt ENNReal.coe_lt_top).ne
    have ht := (ENNReal.tendsto_toReal hfinite).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (f M))
    simpa only [Function.comp_def, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (norm_nonneg _) _)] using ht
  apply le_of_tendsto_of_tendsto' (ht C)
    (((ht A).rpow_const (Or.inr ha.le)).mul ((ht B).rpow_const (Or.inr hb.le)))
  intro k
  have hn := norm_holder (A ^ k) (B ^ k) (C ^ k)
    (Matrix.pow_apply_nonneg hA k) (Matrix.pow_apply_nonneg hB k)
    (Matrix.pow_apply_nonneg hC k) ha hb hab (powers_holder A B C hA hB hC ha hb hab h k)
  have hr := Real.rpow_le_rpow (norm_nonneg _) hn
    (one_div_nonneg.mpr (Nat.cast_nonneg k))
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)] at hr
  have hcomm (x : ℝ) (hx : 0 ≤ x) (r s : ℝ) : (x ^ r) ^ s = (x ^ s) ^ r := by
    rw [← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]
  rw [← map_pow, ← map_pow, ← map_pow]
  change ‖(C ^ k).map (algebraMap ℝ ℂ)‖ ^ (1 / k : ℝ) ≤
    (‖(A ^ k).map (algebraMap ℝ ℂ)‖ ^ (1 / k : ℝ)) ^ a *
    (‖(B ^ k).map (algebraMap ℝ ℂ)‖ ^ (1 / k : ℝ)) ^ b
  simpa only [hcomm _ (norm_nonneg _) a, hcomm _ (norm_nonneg _) b] using hr

set_option linter.unusedDecidableInType false in
/-- The common domain of finite moment-generating functions contains zero and is convex,
and the spectral radius of a matrix of their nonnegative multiples is convex on that domain.
The random variables are measurable on a probability space. Finiteness of an MGF is expressed
by integrability of its exponential. The spectral radius is that of the complexified matrix,
which is finite for finite matrices, expressed as a real number using `ENNReal.toReal`.

Source: B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models
driven by Markov multiplicative processes", Econometrica 90(4):1811–1833, 2022,
Section 4, p. 1816, (9), and Appendix A, p. 1823, proof of Proposition 1
(DOI: 10.3982/ECTA17984). Their proof invokes J. F. C. Kingman, "A convexity property of
positive matrices", The Quarterly Journal of Mathematics 12(1):283–284, 1961
(DOI: 10.1093/qmath/12.1.283), cited here through Beare and Toda. -/
public theorem convexOn_spectralRadius_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {n : Type*} [Fintype n] [DecidableEq n]
    (X : n → n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (c : Matrix n n ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    let I : Set ℝ := {z | ∀ i j, z ∈ ProbabilityTheory.integrableExpSet (X i j) μ}
    let A : ℝ → Matrix n n ℝ :=
      fun z i j => c i j * ProbabilityTheory.mgf (X i j) μ z
    0 ∈ I ∧ ConvexOn ℝ I
      (fun z => (spectralRadius ℂ ((A z).map (algebraMap ℝ ℂ))).toReal)
    := by
  let I : Set ℝ := {z | ∀ i j, z ∈ integrableExpSet (X i j) μ}
  let A : ℝ → Matrix n n ℝ := fun z i j => c i j * mgf (X i j) μ z
  change 0 ∈ I ∧ ConvexOn ℝ I
    (fun z => (spectralRadius ℂ ((A z).map (algebraMap ℝ ℂ))).toReal)
  have hI : Convex ℝ I := by
    intro x hx y hy a b ha hb hab i j
    exact convex_integrableExpSet (hx i j) (hy i j) ha hb hab
  have hA (z : ℝ) (i j : n) : 0 ≤ A z i j := mul_nonneg (hc i j) mgf_nonneg
  refine ⟨?_, hI, ?_⟩
  · intro i j
    change Integrable (fun ω => Real.exp (0 * X i j ω)) μ
    simp
  · intro x hx y hy a b ha hb hab
    change (spectralRadius ℂ ((A (a * x + b * y)).map (algebraMap ℝ ℂ))).toReal ≤
      a * (spectralRadius ℂ ((A x).map (algebraMap ℝ ℂ))).toReal +
      b * (spectralRadius ℂ ((A y).map (algebraMap ℝ ℂ))).toReal
    rcases ha.eq_or_lt with rfl | ha
    · have hb : b = 1 := by linarith
      subst b
      simp
    rcases hb.eq_or_lt with rfl | hb
    · have ha : a = 1 := by linarith
      subst a
      simp
    have he (i j : n) :
        A (a * x + b * y) i j ≤ (A x i j) ^ a * (A y i j) ^ b := by
      calc
        _ ≤ c i j * ((mgf (X i j) μ x) ^ a * (mgf (X i j) μ y) ^ b) :=
          mul_le_mul_of_nonneg_left
            (mgf_holder μ (X i j) (hX i j) (hx i j) (hy i j) ha.le hb.le hab) (hc i j)
        _ = _ := by
          dsimp only [A]
          rcases (hc i j).eq_or_lt with hc0 | hc0
          · simp [← hc0, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne']
          · rw [Real.mul_rpow (hc i j) mgf_nonneg, Real.mul_rpow (hc i j) mgf_nonneg,
              mul_mul_mul_comm, ← Real.rpow_add hc0, hab, Real.rpow_one]
    exact (spectral_holder (A x) (A y) (A (a * x + b * y))
      (hA x) (hA y) (hA _) ha hb hab he).trans
      (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab)

end MathlibExt.LinearAlgebra.SpectralRadiusMGFConvex
