/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.TransEthnicFineMapping

/-!
# Tests for trans-ethnic fine-mapping

A two-population model with population- and SNP-dependent effects, correlated LD at its two-SNP
locus, and annotation-dependent configuration weights exercises all seven model conclusions.
Further tests compute LD mixing into a noncausal SNP and distinguish the annotation prior masses.

Source: G. Kichaev and B. Pasaniuc, "Leveraging Functional-Annotation Data in Trans-ethnic
Fine-Mapping Studies", American Journal of Human Genetics 97 (2015), 260–271, Material and
Methods, Equations 1–11, https://doi.org/10.1016/j.ajhg.2015.06.007.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.TransEthnicFineMapping

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.FineMapping
open scoped NNReal ENNReal

private def snpCount : Fin 2 → ℕ := ![1, 2]

private noncomputable def ld (l : Fin 2) (_p : Fin 2) :
    Matrix (Fin (snpCount l)) (Fin (snpCount l)) ℝ :=
  match l with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => !![1, 1 / 2; 1 / 2, 1]

private def effect (l : Fin 2) (p : Fin 2) (j : Fin (snpCount l)) : ℝ :=
  (if p = 0 then 1 else 2) * (j.val + 1)

private def genotypeVariance (l : Fin 2) (_p : Fin 2) (_j : Fin (snpCount l)) : ℝ≥0 := 1

private def sampleSize : Fin 2 → ℕ := ![1, 4]

private def annotation (l : Fin 2) (j : Fin (snpCount l)) (_d : Fin 1) : ℝ :=
  if j.val = 0 then 1 else -1

private def coefficient : Fin 1 → ℝ := fun _ => 1

private noncomputable def modelNcp (l : Fin 2) (p : Fin 2)
    (j : Fin (snpCount l)) : ℝ :=
  ![1 / 2, 2] p * (j.val + 1)

private noncomputable def modelPi (l : Fin 2) (j : Fin (snpCount l)) : ℝ :=
  Real.sigmoid (if j.val = 0 then 1 else -1)

private theorem ncp_eq (l : Fin 2) (p : Fin 2) (j : Fin (snpCount l)) :
    effect l p j * Real.sqrt (genotypeVariance l p j * (sampleSize p : ℝ)) / 2 =
      modelNcp l p j := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  fin_cases p <;> norm_num [effect, genotypeVariance, sampleSize, modelNcp, hs]; ring

private theorem prior_eq (l : Fin 2) (j : Fin (snpCount l)) :
    Real.sigmoid (coefficient ⬝ᵥ annotation l j) = modelPi l j := by
  simp [coefficient, annotation, dotProduct, modelPi]

private theorem ld_posDef (l : Fin 2) (p : Fin 2) : (ld l p).PosDef := by
  fin_cases l
  · exact Matrix.PosDef.one
  · change (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
    · intro (x : Fin 2 → ℝ) hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        have h : ¬ ∀ i, x i = 0 := fun h => hx (funext h)
        obtain ⟨i, hi⟩ := not_forall.mp h
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
        rcases hne with h | h <;>
          nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1)]
      norm_num [dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1)]

private theorem ld_diagonal (l : Fin 2) (p : Fin 2) (j : Fin (snpCount l)) :
    ld l p j j = 1 := by
  fin_cases l
  · simp [ld]
  · change (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) j j = 1
    fin_cases j <;> rfl

private theorem model :
    ∃ (w : (l : Fin 2) → PriorWeights (Fin (snpCount l) → Bool))
      (μ : (l : Fin 2) → ProbabilityMeasure
        ((Fin (snpCount l) → Bool) × (Fin 2 → EuclideanSpace ℝ (Fin (snpCount l))))),
      (∀ l c, w l c =
        ∏ j, (modelPi l j) ^ (c j).toNat * (1 - modelPi l j) ^ (1 - (c j).toNat)) ∧
      (∀ l, (μ l).toMeasure =
        ∑ c, ENNReal.ofReal (w l c) •
          (Measure.dirac c).prod (Measure.pi fun p =>
            multivariateGaussian
              (transEthnicMean (snpCount l) (ld l p) (modelNcp l p) c) (ld l p))) ∧
      (∀ l c p, condDistrib (fun x => x.2 p) Prod.fst (μ l).toMeasure c =
        multivariateGaussian
          (transEthnicMean (snpCount l) (ld l p) (modelNcp l p) c) (ld l p)) ∧
      (∀ l, (μ l).toMeasure.map Prod.fst =
        Measure.pi fun j =>
          bernoulliMeasure true false (unitInterval.sigmoid (if j.val = 0 then 1 else -1))) ∧
      (Measure.pi (fun l => (μ l).toMeasure.map Prod.snd) =
        Measure.withDensity (Measure.pi fun l =>
          Measure.pi fun _ : Fin 2 => (volume : Measure (EuclideanSpace ℝ (Fin (snpCount l)))))
          (fun z => ENNReal.ofReal
            (∏ l, ∑ c,
              transEthnicEvidence (snpCount l) 2 (ld l) (modelNcp l) (z l) c * w l c))) ∧
      (∀ l z, 0 < ∑ c,
        w l c * transEthnicEvidence (snpCount l) 2 (ld l) (modelNcp l) z c) ∧
      (∀ l, ∀ᵐ z ∂(μ l).toMeasure.map Prod.snd,
        (∀ c, (condDistrib Prod.fst Prod.snd (μ l).toMeasure z {c}).toReal =
          pip (w l) (transEthnicEvidence (snpCount l) 2 (ld l) (modelNcp l) z) c) ∧
        (∀ j, (condDistrib Prod.fst Prod.snd (μ l).toMeasure z {c | c j = true}).toReal =
          ∑ c ∈ Finset.univ.filter (fun c => c j = true),
            pip (w l) (transEthnicEvidence (snpCount l) 2 (ld l) (modelNcp l) z) c))
    := by
  simpa only [ncp_eq, prior_eq, coefficient, annotation, dotProduct, Fin.sum_univ_one, one_mul,
    modelPi]
    using transEthnicFineMapping 2 2 1 snpCount ld
      ld_posDef ld_diagonal
      effect genotypeVariance sampleSize 2 (by norm_num) annotation coefficient

example :
    ofLp (transEthnicMean 2 (ld 1 0) (modelNcp 1 0) ![true, false]) =
      ![1 / 2, 1 / 4] ∧
    ofLp (transEthnicMean 2 (ld 1 1) (modelNcp 1 1) ![true, false]) =
      ![2, 1] := by
  classical
  constructor <;> ext j <;> fin_cases j <;>
    norm_num [transEthnicMean, ld, modelNcp, snpCount, mulVec, dotProduct, Fin.sum_univ_two]

example (p : Fin 2) :
    ofLp (transEthnicMean 2 (ld 1 p) (modelNcp 1 p) ![true, false]) 1 =
      1 / 2 * modelNcp 1 p (0 : Fin 2) ∧
    ofLp (transEthnicMean 2 (ld 1 p) (modelNcp 1 p) ![true, false]) 1 ≠ 0 := by
  classical
  fin_cases p <;>
    norm_num [transEthnicMean, ld, modelNcp, snpCount, mulVec, dotProduct, Fin.sum_univ_two]

example : ∃ w : PriorWeights (Fin 1 → Bool),
    w (fun _ => true) = Real.sigmoid 1 ∧
    w (fun _ => false) = 1 - Real.sigmoid 1 ∧
    w (fun _ => false) < w (fun _ => true) := by
  obtain ⟨w, _, hprior, _⟩ := model
  let v : PriorWeights (Fin 1 → Bool) := w 0
  have ht := hprior 0 (fun _ => true)
  have hf := hprior 0 (fun _ => false)
  change v (fun _ => true) = ∏ j : Fin 1,
    Real.sigmoid (if j.val = 0 then 1 else -1) ^ 1 *
      (1 - Real.sigmoid (if j.val = 0 then 1 else -1)) ^ 0 at ht
  change v (fun _ => false) = ∏ j : Fin 1,
    Real.sigmoid (if j.val = 0 then 1 else -1) ^ 0 *
      (1 - Real.sigmoid (if j.val = 0 then 1 else -1)) ^ 1 at hf
  simp only [Fin.prod_univ_one, Fin.val_zero, ite_true, pow_one, pow_zero, mul_one] at ht
  simp only [Fin.prod_univ_one, Fin.val_zero, ite_true, pow_one, pow_zero, one_mul] at hf
  refine ⟨v, ht, hf, ?_⟩
  rw [ht, hf]
  simpa only [Real.sigmoid_neg] using Real.sigmoid_strictMono (show (-1 : ℝ) < 1 by norm_num)

end DomainsTest.Biology.TransEthnicFineMapping
