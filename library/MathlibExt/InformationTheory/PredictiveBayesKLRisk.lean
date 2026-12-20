/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalMutualInformation

/-!
# Bayes risk for predicting a fresh finite observation

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
prepublication version of August 16, 2024, §32.1.1, Lemma 32.2 and (32.12), pp. 605–606,
identify the Bayes KL risk
and its attaining posterior prediction for conditionally i.i.d. samples. This file proves the
finite version in bits for any parameter–history law with a conditionally independent fresh
draw. The prediction chosen here at a zero-mass history does not affect this risk.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

@[expose] public section

namespace InformationTheory.PredictiveBayes

open PMF MeasureTheory Real
open scoped ENNReal

variable {Θ H Y : Type*} [Fintype Θ] [Fintype H] [Fintype Y]

private theorem mass_one {A : Type*} [Fintype A] (p : PMF A) : ∑ a, p a = 1 := by
  simpa only [tsum_fintype] using p.tsum_coe

/-- **Fresh-observation joint law.** Extend the observed parameter–history law $p$ by a new draw
from $W(\theta)$, conditionally independent of the observed history. The coordinates are parameter,
fresh observation, history, in the order required by conditional mutual information.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.2, pp. 605–606, for sampling
conditionally on a latent parameter; here the finite history need not be i.i.d. -/
noncomputable def freshJoint (p : PMF (Θ × H)) (W : Θ → PMF Y) : PMF (Θ × Y × H) :=
  PMF.ofFintype (fun t ↦ p (t.1, t.2.2) * W t.1 t.2.1) (by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type_right, ← Finset.mul_sum, mass_one, mul_one]
    exact (Fintype.sum_prod_type p).symm.trans (mass_one p))

variable (p : PMF (Θ × H)) (W : Θ → PMF Y)

private theorem marginal_kh : (freshJoint p W).map (fun t ↦ (t.1, t.2.2)) = p := by
  classical
  refine PMF.ext fun ⟨k,h⟩ ↦ ?_
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single k]
  · simp [freshJoint, ← Finset.mul_sum, mass_one]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem marginal_h : (freshJoint p W).map (fun t ↦ t.2.2) = p.map Prod.snd := by
  change (freshJoint p W).map (Prod.snd ∘ fun t ↦ (t.1, t.2.2)) = _
  rw [← PMF.map_comp, marginal_kh]

private noncomputable abbrev yh := (freshJoint p W).map Prod.snd

private theorem yh_apply (h : H) (y : Y) : yh p W (y,h) = ∑ k, p (k,h) * W k y := by
  rw [yh, PMF.map_snd_apply]
  rfl

private theorem yh_sum (h : H) : ∑ y, yh p W (y,h) = p.map Prod.snd h := by
  rw [← PMF.map_snd_apply, yh, PMF.map_comp]
  exact congrArg (fun r : PMF H ↦ r h) (marginal_h p W)

/-- **Posterior predictive law.** For $p(h)>0$ the mass at $y$ is the joint mass of $(y,h)$
divided by $p(h)$, equivalently the posterior mixture of the rows $W(\theta)$. On a null history
use the unconditional law of the fresh observation.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.2 and (32.12), pp. 605–606, for
the predictive mixture. The finite history law here is general. -/
noncomputable def posteriorPredictive (h : H) : PMF Y := by
  classical
  let r := (freshJoint p W).map Prod.snd
  exact if hz : (p.map Prod.snd) h = 0 then r.map Prod.fst else
    PMF.ofFintype (fun y ↦ r (y,h) / (p.map Prod.snd) h) (by
      rw [← ENNReal.sum_div, yh_sum, ENNReal.div_self hz ((p.map Prod.snd).apply_ne_top h)])

private theorem factor_predictive (h : H) (y : Y) :
    p.map Prod.snd h * posteriorPredictive p W h y = yh p W (y,h) := by
  classical
  by_cases hz : p.map Prod.snd h = 0
  · rw [hz, zero_mul, eq_comm, ← le_zero_iff]
    exact (Finset.single_le_sum (f := fun z ↦ yh p W (z, h))
      (fun _ _ ↦ bot_le) (Finset.mem_univ y)).trans
      ((yh_sum p W h).trans hz).le
  · simp only [posteriorPredictive, hz, ↓reduceDIte, PMF.ofFintype_apply,
      ENNReal.mul_div_cancel hz ((p.map Prod.snd).apply_ne_top h), yh]

/-- **Mass of a posterior prediction.** Multiplying a predictive atom by the history probability
recovers $\sum_\theta p(\theta,h)W(\theta)(y)$. This identity also holds on null histories.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.2 and (32.12), pp. 605–606, for
the predictive mixture. The finite history law here is general. -/
theorem history_mul_posteriorPredictive (h : H) (y : Y) :
    p.map Prod.snd h * posteriorPredictive p W h y = ∑ k, p (k,h) * W k y :=
  (factor_predictive p W h y).trans (yh_apply p W h y)

private theorem entropy_split {A B S : Type*} [Fintype A] [Fintype B] [Fintype S]
    (u : PMF S) (e : A × B ≃ S) (w : PMF A) (r : A → PMF B)
    (he : ∀ a b, u (e (a, b)) = w a * r a b) :
    shannonEntropy u = shannonEntropy w + ∑ a, (w a).toReal * shannonEntropy (r a) := by
  have hsum (a : A) : ∑ b, (r a b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ (r a).apply_ne_top b), mass_one, ENNReal.toReal_one]
  unfold shannonEntropy
  conv_lhs => rw [← e.sum_comp (fun s ↦ negMulLog (u s).toReal), Fintype.sum_prod_type]
  simp_rw [he, ENNReal.toReal_mul, negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul]
  simp only [add_div, Finset.sum_div, mul_div_assoc]

private noncomputable abbrev baseEntropy := ∑ t : Θ × H, (p t).toReal * shannonEntropy (W t.1)
private noncomputable abbrev predEntropy := ∑ h, ((p.map Prod.snd) h).toReal *
  shannonEntropy (posteriorPredictive p W h)

private theorem entropy_balance :
    baseEntropy p W + finiteConditionalMutualInformation (freshJoint p W) =
    predEntropy p W := by
  let e := (Equiv.prodAssoc Θ H Y).trans ((Equiv.refl Θ).prodCongr (Equiv.prodComm H Y))
  have h₁ := entropy_split (freshJoint p W) e p (fun t ↦ W t.1) (fun _ _ ↦ rfl)
  have h₂ := entropy_split (yh p W) (Equiv.prodComm H Y) (p.map Prod.snd)
    (posteriorPredictive p W) (fun h y ↦ (factor_predictive p W h y).symm)
  rw [finiteConditionalMutualInformation_eq, marginal_kh, marginal_h]
  change _ + (_ + shannonEntropy (yh p W) - _ - _) = _
  rw [h₁, h₂]
  unfold baseEntropy predEntropy
  ring

private theorem ofReal_avgEntropy {A B : Type*} [Fintype A] [Fintype B] (w : PMF A)
    (r : A → PMF B) :
    ENNReal.ofReal (∑ a, (w a).toReal * shannonEntropy (r a)) =
      ∑ a, w a * ENNReal.ofReal (shannonEntropy (r a)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (shannonEntropy_nonneg _))]
  simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Predictive KL risk in bits.** Average the extended KL loss $D(W(\theta)\Vert Q(h))/\log 2$
with respect to the actual law of $(\theta,h)$. Thus an impossible prediction may incur infinite
loss, whereas a null parameter–history pair contributes zero.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.2, pp. 605–606, for the i.i.d.
predictive objective. This definition uses a general finite history law. -/
noncomputable def risk (Q : H → PMF Y) : ℝ≥0∞ :=
  ∑ t : Θ × H, p t * (klDiv (W t.1).toMeasure (Q t.2).toMeasure / ENNReal.ofReal (log 2))

private theorem risk_balance (Q : H → PMF Y) :
    ENNReal.ofReal (baseEntropy p W) + risk p W Q =
      ∑ h, p.map Prod.snd h * crossEntropy (posteriorPredictive p W h) (Q h) := by
  rw [baseEntropy, ofReal_avgEntropy p (fun t ↦ W t.1), risk, ← Finset.sum_add_distrib]
  simp_rw [← mul_add, ← crossEntropy_eq_shannonEntropy_add_klDiv, crossEntropy, Finset.mul_sum]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← mul_assoc, ← Finset.sum_mul, factor_predictive, yh_apply]

/-- **Attained Bayes risk.** Let the parameter, history and observation sets be finite. Under
conditional independence of the fresh draw and the observed history given the parameter, the
infimum over all predictive PMFs is $I(\theta;Y\mid H)$ in bits. It is attained by the posterior
predictive law, without any common-support assumption.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.2, pp. 605–606, for
conditionally i.i.d. data. This finite form permits any parameter–history law and a
conditionally independent fresh draw. -/
theorem bayesRisk_eq_conditionalMutualInformation :
    (⨅ Q : H → PMF Y, risk p W Q) =
        ENNReal.ofReal (finiteConditionalMutualInformation (freshJoint p W)) ∧
    risk p W (posteriorPredictive p W) =
        ENNReal.ofReal (finiteConditionalMutualInformation (freshJoint p W)) := by
  let c := ENNReal.ofReal (finiteConditionalMutualInformation (freshJoint p W))
  have hB : 0 ≤ baseEntropy p W := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (shannonEntropy_nonneg _)
  have h : ENNReal.ofReal (baseEntropy p W) + c =
      ∑ h, p.map Prod.snd h * ENNReal.ofReal (shannonEntropy (posteriorPredictive p W h)) := by
    rw [← ofReal_avgEntropy]
    change _ = ENNReal.ofReal (predEntropy p W)
    rw [← entropy_balance, ENNReal.ofReal_add hB (finiteConditionalMutualInformation_nonneg _)]
  have opt : risk p W (posteriorPredictive p W) = c := by
    apply (ENNReal.add_right_inj (a := ENNReal.ofReal (baseEntropy p W)) ENNReal.ofReal_ne_top).mp
    rw [risk_balance, h]
    simp [crossEntropy_eq_shannonEntropy_add_klDiv]
  refine ⟨le_antisymm ((iInf_le _ (posteriorPredictive p W)).trans opt.le)
    (le_iInf fun Q ↦ ?_), opt⟩
  apply ENNReal.le_of_add_le_add_left (a := ENNReal.ofReal (baseEntropy p W)) ENNReal.ofReal_ne_top
  change _ + c ≤ _
  rw [h, risk_balance]
  exact Finset.sum_le_sum fun hist _ ↦
    mul_le_mul_of_nonneg_left (shannonEntropy_le_crossEntropy _ _) bot_le

end InformationTheory.PredictiveBayes
