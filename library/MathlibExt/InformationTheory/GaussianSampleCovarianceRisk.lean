/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import MathlibExt.Probability.BrownianMotion.BrownianMomentBound
import MathlibExt.Probability.MonteCarloRate
import Mathlib.Algebra.BigOperators.Field

/-!
# Frobenius risk of the Gaussian sample second moment
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace InformationTheory

private abbrev CovVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev covRowLaw {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Measure (CovVec d) :=
  multivariateGaussian (0 : CovVec d) S

private def outerEntry {d : ℕ} (i j : Fin d) (x : CovVec d) : ℝ :=
  x i * x j

private lemma outerEntry_measurable {d : ℕ} (i j : Fin d) :
    Measurable (outerEntry i j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.mul
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma projection_mean_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (L : CovVec d →L[ℝ] ℝ) :
    (∫ x, L x ∂covRowLaw S) = 0 := by
  rw [L.integral_comp_id_comm IsGaussian.integrable_id]
  simp [covRowLaw, integral_id_multivariateGaussian]

-- Transfer the scalar fourth-moment integral from its actual Gaussian law.
private lemma projection_fourth {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (L : CovVec d →L[ℝ] ℝ) :
    Integrable (fun x => (L x) ^ 4) (covRowLaw S) ∧
      (∫ x, (L x) ^ 4 ∂covRowLaw S) =
        3 * (variance (fun x => L x) (covRowLaw S)) ^ 2 := by
  let P := covRowLaw S
  let v : ℝ≥0 := (variance (fun x => L x) P).toNNReal
  have hg : HasGaussianLaw (fun x => L x) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  have hlaw : HasLaw (fun x => L x) (gaussianReal 0 v) P := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal, projection_mean_zero S L]
  have hi : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 v) :=
    integrable_pow_of_mem_interior_integrableExpSet
      (X := id) (by simp [integrableExpSet_id_gaussianReal]) 4
  refine ⟨hlaw.integrable_comp (f := fun y : ℝ => y ^ 4) hi, ?_⟩
  calc
    (∫ x, (L x) ^ 4 ∂P) = ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 v :=
      hlaw.integral_comp (f := fun y : ℝ => y ^ 4) (by fun_prop)
    _ = 3 * (v : ℝ) ^ 2 := StatMech.SLE.integral_pow_four_gaussianReal v
    _ = _ := by rw [show (v : ℝ) = variance (fun x => L x) P from
      Real.coe_toNNReal _ (variance_nonneg _ _)]

-- This is a one-row computation. In particular, i and j need not be distinct.
private lemma outerEntry_moments {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (i j : Fin d) :
    MemLp (outerEntry i j) 2 (covRowLaw S) ∧
      (∫ x, outerEntry i j x ∂covRowLaw S) = S i j ∧
      variance (outerEntry i j) (covRowLaw S) =
        S i j ^ 2 + S i i * S j j := by
  let P := covRowLaw S
  let U : CovVec d →L[ℝ] ℝ := EuclideanSpace.proj i
  let V : CovVec d →L[ℝ] ℝ := EuclideanSpace.proj j
  have lp (L : CovVec d →L[ℝ] ℝ) : MemLp (fun x => L x) 2 P :=
    IsGaussian.memLp_dual P L 2 (by simp)
  have cv : covariance (fun x => U x) (fun x => V x) P = S i j :=
    covariance_eval_multivariateGaussian hS i j
  have vu : variance (fun x => U x) P = S i i := by
    rw [← covariance_self (lp U).aestronglyMeasurable.aemeasurable]
    exact covariance_eval_multivariateGaussian hS i i
  have vv : variance (fun x => V x) P = S j j := by
    rw [← covariance_self (lp V).aestronglyMeasurable.aemeasurable]
    exact covariance_eval_multivariateGaussian hS j j
  have mp : (∫ x, outerEntry i j x ∂P) = S i j := by
    have h := covariance_eq_sub (lp U) (lp V)
    change covariance (fun x => U x) (fun x => V x) P =
      (∫ x, outerEntry i j x ∂P) - (∫ x, U x ∂P) * (∫ x, V x ∂P) at h
    rw [cv, projection_mean_zero S U, projection_mean_zero S V] at h
    simpa using h.symm
  have vp : variance (fun x => (U + V) x) P = S i i + S j j + 2 * S i j := by
    change variance (fun x => U x + V x) P = _
    rw [variance_fun_add (lp U) (lp V), vu, vv, cv]; ring
  have vm : variance (fun x => (U - V) x) P = S i i + S j j - 2 * S i j := by
    change variance (fun x => U x - V x) P = _
    rw [variance_fun_sub (lp U) (lp V), vu, vv, cv]; ring
  obtain ⟨iu, eu⟩ := projection_fourth S U
  obtain ⟨iv, ev⟩ := projection_fourth S V
  obtain ⟨ip, ep⟩ := projection_fourth S (U + V)
  obtain ⟨im, em⟩ := projection_fourth S (U - V)
  have polar :
      (fun x => (outerEntry i j x) ^ 2) =
        fun x => (((U + V) x) ^ 4 + ((U - V) x) ^ 4 -
          2 * ((U x) ^ 4 + (V x) ^ 4)) / 12 := by
    funext x
    change (x i * x j) ^ 2 =
      ((x i + x j) ^ 4 + (x i - x j) ^ 4 - 2 * (x i ^ 4 + x j ^ 4)) / 12
    ring
  have iq : Integrable (fun x => (outerEntry i j x) ^ 2) P := by
    rw [polar]
    exact (((ip.add im).sub ((iu.add iv).const_mul 2)).div_const 12)
  have lpEntry : MemLp (outerEntry i j) 2 P :=
    (memLp_two_iff_integrable_sq (outerEntry_measurable i j).aestronglyMeasurable).2 iq
  refine ⟨lpEntry, mp, ?_⟩
  rw [variance_eq_sub lpEntry]
  change (∫ x, (outerEntry i j x) ^ 2 ∂P) - (∫ x, outerEntry i j x ∂P) ^ 2 = _
  rw [mp, polar, integral_div]
  erw [
    integral_sub (ip.add im) ((iu.add iv).const_mul 2),
    integral_add ip im, integral_const_mul, integral_add iu iv,
    ep, em, eu, ev, vp, vm, vu, vv]
  ring

/-- **Exact Frobenius risk of the Gaussian sample second moment.**
Let $n>0$ and let $X_1,\ldots,X_n$ be independent real Gaussian vectors of
dimension $d$, each with mean zero and the same positive semidefinite covariance
matrix $S$. For $\widehat S_{ij}=n^{-1}\sum_r X_{ri}X_{rj}$, the expected sum
of the squared entrywise errors equals
$(\sum_{i,j}S_{ij}^2+(\operatorname{tr}S)^2)/n$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.16(b), p. 667, asks to prove the displayed risk
formula and deduce a minimax upper bound. The estimator identity, including singular
covariances, is proved here; the minimax conclusion is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem gaussian_sample_covariance_risk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} (hn : 0 < n) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (hind : iIndepFun X P)
    (hlaw : ∀ r, HasLaw (X r)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) P) :
    (∫ ω, ∑ i : Fin d, ∑ j : Fin d,
      ((∑ r : Fin n, X r ω i * X r ω j) / (n : ℝ) - S i j) ^ 2 ∂P) =
      ((∑ i : Fin d, ∑ j : Fin d, S i j ^ 2) + S.trace ^ 2) / (n : ℝ) := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A (i j : Fin d) (ω : Ω) : ℝ :=
    (∑ r : Fin n, X r ω i * X r ω j) / (n : ℝ)
  have entry (i j : Fin d) :
      Integrable (fun ω => (A i j ω - S i j) ^ 2) P ∧
      (∫ ω, (A i j ω - S i j) ^ 2 ∂P) =
        (S i j ^ 2 + S i i * S j j) / (n : ℝ) := by
    let f := outerEntry i j
    let Y (r : Fin n) (ω : Ω) := f (X r ω)
    have fm : Measurable f := outerEntry_measurable i j
    have fl : HasLaw f ((covRowLaw S).map f) (covRowLaw S) :=
      hasLaw_map fm.aemeasurable
    have hid (r : Fin n) : IdentDistrib (Y r) f P (covRowLaw S) :=
      (fl.comp (hlaw r)).identDistrib fl
    obtain ⟨lp, eh, vh⟩ := outerEntry_moments S hS i j
    have ly (r : Fin n) : MemLp (Y r) 2 P := (hid r).memLp_iff.mpr lp
    have ey (r : Fin n) : (∫ ω, Y r ω ∂P) = S i j := (hid r).integral_eq.trans eh
    have vy (r : Fin n) : variance (Y r) P = S i j ^ 2 + S i i * S j j :=
      (hid r).variance_eq.trans vh
    have hyInd : iIndepFun Y P := hind.comp (fun _ => f) (fun _ => fm)
    have ea : (∫ ω, A i j ω ∂P) = S i j := by
      change (∫ ω, (∑ r, Y r ω) / (n : ℝ) ∂P) = S i j
      simpa only [Fintype.card_fin] using
        (MathlibExt.Probability.integral_sample_mean (X := Y)
          (fun r => (ly r).integrable one_le_two) ey)
    have va : variance (A i j) P = (S i j ^ 2 + S i i * S j j) / (n : ℝ) := by
      change variance (fun ω => (∑ r, Y r ω) / (n : ℝ)) P = _
      simpa only [Fintype.card_fin] using
        (MathlibExt.Probability.variance_sample_mean (X := Y) ly hyInd vy)
    have la : MemLp (A i j) 2 P := by
      change MemLp (fun ω => (∑ r : Fin n, Y r ω) / (n : ℝ)) 2 P
      simp only [div_eq_inv_mul]
      exact (memLp_finsetSum Finset.univ (fun r _ => ly r)).const_mul _
    refine ⟨(la.sub (memLp_const (S i j))).integrable_sq, ?_⟩
    rw [variance_eq_integral la.aestronglyMeasurable.aemeasurable, ea] at va
    exact va
  change (∫ ω, ∑ i, ∑ j, (A i j ω - S i j) ^ 2 ∂P) = _
  calc
    _ = ∑ i, ∑ j, ∫ ω, (A i j ω - S i j) ^ 2 ∂P := by
      rw [integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => (entry i j).1]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ fun j _ => (entry i j).1
    _ = ∑ i, ∑ j, (S i j ^ 2 + S i i * S j j) / (n : ℝ) :=
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => (entry i j).2
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Matrix.trace, Matrix.diag, pow_two]

end InformationTheory
