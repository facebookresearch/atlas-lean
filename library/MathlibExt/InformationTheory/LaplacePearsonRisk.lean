/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Finset


/-- **Add-one smoothing controls forward Pearson estimation risk.**
On a probability space let $N_i$ be the counts for $n$ draws on $k>0$ categories with law
$p$. It suffices that the counts sum to $n$ almost surely and each has its binomial marginal
with success probability $p_i$. Set $q_i=(N_i+1)/(n+k)$. The expected forward Pearson loss
$E\sum_i(p_i-q_i)^2/q_i$ is at most $(k-1)/(n+1)$. Its exact value falls short of this bound
by $((n:ℝ)+k)/(n+1)$ times $\sum_i p_i(1-p_i)^{n+1}$. Zero source probabilities are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.10(b), displayed Pearson bound and reciprocal-count
identity, p. 665. The exercise asks for an upper bound with add-one smoothing under independent
sampling and gives a reciprocal-moment hint. The exact correction to the risk, including zero
probabilities and the weaker binomial-marginal hypotheses, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem laplace_pearson_risk {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (p : I → unitInterval)
    (pn : ∑ i, (p i : ℝ) = 1) (N : I → Ω → ℕ)
    (laws : ∀ i, HasLaw (N i) (binomial n (p i)) μ) (tot : ∀ᵐ z ∂μ, ∑ i, N i z = n) :
    let k : ℝ := Fintype.card I
    let q := fun i z => (N i z + 1 : ℝ) / (n + k)
    let risk := ∫ z, ∑ i, ((p i : ℝ) - q i z) ^ 2 / q i z ∂μ
    risk = (k - 1) / (n + 1) - ((n : ℝ) + k) / (n + 1) *
      ∑ i, (p i : ℝ) * (1 - p i) ^ (n + 1) ∧ risk ≤ (k - 1) / (n + 1) := by
  classical
  intro k q risk
  have kp : 0<k := Nat.cast_pos.mpr Fintype.card_pos
  have den : 0<(n:ℝ)+k := by positivity
  let g := fun (j : ℕ) => 1/((j:ℝ)+1)
  have moment i : (p i:ℝ)* (∫ z, g (N i z) ∂μ) = (1-(1-p i)^(n+1))/(n+1) := by
    change (p i:ℝ)*(∫ z, (g ∘ N i) z ∂μ)=_
    rw [(laws i).integral_comp (integrable_binomial g).aestronglyMeasurable,integral_binomial,
      ← Nat.range_succ_eq_Iic]
    simp only [smul_eq_mul]; apply (eq_div_iff (by positivity : (n:ℝ)+1≠0)).mpr
    let B := fun j : ℕ => ((n+1).choose j:ℝ)*(p i:ℝ)^j*(1-p i)^(n+1-j)
    have bin := add_pow (p i:ℝ) (1-p i) (n+1)
    have whole : ∑ j ∈ range (n+1+1), B j=1 := by
      have h0 : ((p i:ℝ)+(1-p i))=1 := by ring
      rw [h0,one_pow] at bin; rw [bin]; apply sum_congr rfl; intro j _; dsimp only [B]; ring
    rw [sum_range_succ'] at whole
    calc _ = ∑ j ∈ range (n+1), B (j+1) := by
               rw [mul_sum,sum_mul]; apply sum_congr rfl; intro j _
               have ch : ((n+1).choose (j+1):ℝ)*((j:ℝ)+1)=(n.choose j:ℝ)*((n:ℝ)+1) := by
                 exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm.trans (Nat.mul_comm _ _)
               dsimp [g,B]
               rw [Nat.add_sub_add_right,pow_succ]
               field_simp
               nlinarith only [congrArg
                 (fun v : ℝ => v*(p i:ℝ)^j*(1-p i)^(n-j)*(p i:ℝ)) ch]
         _ = _ := by have h0 : B 0=(1-(p i:ℝ))^(n+1) := by simp [B]
                     rw [h0] at whole; linarith
  let term := fun i z => ((p i:ℝ)^2*((n:ℝ)+k))*g (N i z)
  have norm : ∀ᵐ z ∂μ, ∑ i,q i z=1 := tot.mono fun z hz => by
    have h : ∑ i,(N i z:ℝ)=n := by exact_mod_cast hz
    dsimp only [q]; rw [← sum_div,sum_add_distrib,h]; simp [k,den.ne']
  have point : ∀ᵐ z ∂μ, (∑ i, ((p i:ℝ)-q i z)^2/q i z)=(∑ i, term i z)-1 := norm.mono fun z hz => by
    have e i : ((p i:ℝ)-q i z)^2/q i z=term i z-2*(p i:ℝ)+q i z := by
      dsimp [q,term,g]
      field_simp
      ring
    simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,pn,hz]; ring
  have ig i : Integrable (fun z => g (N i z)) μ := (laws i).integrable_comp (integrable_binomial g)
  have it i : Integrable (term i) μ := (ig i).const_mul _
  have val i : (∫ z, term i z ∂μ) = ((n:ℝ)+k)/(n+1)*((p i:ℝ)-(p i:ℝ)*(1-p i)^(n+1)) := by
    dsimp only [term]
    rw [integral_const_mul]
    have h := moment i
    field_simp at h ⊢
    nlinarith [congrArg (fun v : ℝ => v*(p i:ℝ)*((n:ℝ)+k)) h]
  have eq : risk = _ := calc
    risk = (∫ z, ∑ i, term i z ∂μ)-1 := by
      dsimp only [risk]
      rw [integral_congr_ae point,integral_sub (integrable_finsetSum _ fun i _ => it i)
        (integrable_const _)]; simp
    _ = (k-1)/(n+1)-((n:ℝ)+k)/(n+1)*∑ i, (p i:ℝ)*(1-p i)^(n+1) := by
      rw [integral_finsetSum _ fun i _ => it i]
      simp_rw [val,← mul_sum,sum_sub_distrib,pn]
      field_simp
      ring
  refine ⟨eq,?_⟩; rw [eq]; exact sub_le_self _ (mul_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg (p i).2.1 (pow_nonneg (sub_nonneg.mpr (p i).2.2) _)))

end InformationTheory
