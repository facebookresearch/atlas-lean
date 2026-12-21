/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

private lemma secondMoment {d : ℕ} (α : Fin (d + 1) → ℝ) (ha : ∀ j, 0 < α j) (i : Fin (d + 1)) :
    (∫ θ, (θ i) ^ 2 ∂dirichletMeasure α) =
      (α i * (α i + 1)) / ((∑ j, α j) * ((∑ j, α j) + 1)) := by
  classical
  let b := fun j : Fin (d+1) => if j=i then 1 else 0
  let u := fun j => (0 : ℕ)+b j
  let k := fun j => u j+b j
  have one : dirichletMarginal α u = α i / ∑ j,α j := by
    simpa [u,b,dirichletMarginal_zero ha] using dirichletMarginal_add_indicator ha (fun _ => 0) i
  have two : dirichletMarginal α k = (α i*(α i+1))/((∑ j,α j)*((∑ j,α j)+1)) := by
    have hh := dirichletMarginal_add_indicator ha u i
    change dirichletMarginal α k = _ at hh; rw [one] at hh
    have su : (∑ j,(u j:ℝ)) = 1 := by simp [u,b,apply_ite]
    rw [hh,su]; simp only [u,b,ite_true,zero_add,Nat.cast_one,mul_div_mul_comm]
  have eq (θ : Fin (d+1) → ℝ) : (∏ j, ENNReal.ofReal (θ j)^k j) = (ENNReal.ofReal (θ i))^2 := by
    rw [prod_eq_single i (fun j _ h => by simp [k,u,b,h]) (by simp)]; simp [k,u,b]
  have hh := lintegral_prod_pow_dirichletMeasure ha k
  simp_rw [eq,two] at hh
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun θ : Fin (d+1) → ℝ => (θ i)^2)
    (ae_of_all _ (fun θ => sq_nonneg (θ i)))
    (((measurable_pi_apply i).pow_const (2:ℕ)).aestronglyMeasurable)]
  have same : (fun θ => ENNReal.ofReal ((θ i)^2)) =ᵐ[dirichletMeasure α]
      fun θ => (ENNReal.ofReal (θ i))^2 := (ae_dirichletMeasure α).mono fun θ h => by
    simp only [ENNReal.ofReal_pow (h.1 i).le]
  have Apos : 0 < ∑ j,α j := sum_pos (fun j _ => ha j) univ_nonempty
  have ipos := ha i
  rw [lintegral_congr_ae same,hh,ENNReal.toReal_ofReal (by positivity)]

/-- **The Bayes predictor for forward Pearson loss uses Dirichlet second moments.**
After observing categorical counts $c_i$ with positive Dirichlet prior parameters $a_i$,
let $b_i=a_i+c_i$ be the posterior shapes, $B=\sum_i b_i$, and $h_i=\sqrt{b_i(b_i+1)}$.
The posterior mean of the forward Pearson loss $\sum_i(\theta_i-q_i)^2/q_i$ over positive
probability predictions $q$ has the unique minimizer $q_i=h_i/\sum_j h_j$. The attained risk
is $(\sum_j h_j)^2/[B(B+1)]-1$. There are finitely many categories and at least one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.6(d,g), (VI.7), (VI.8), (VI.11), p. 662, asks for
posterior Pearson risk and the predictor for a symmetric Dirichlet prior. The exact integral,
minimum and uniqueness for arbitrary positive prior shapes and count data are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dirichlet_pearson_predictor (d : ℕ) (a : Fin (d + 1) → ℝ)
    (c : Fin (d + 1) → ℕ) (ha : ∀ i, 0 < a i) :
    let b := fun i => a i + c i
    let B := ∑ i, b i
    let h := fun i => √(b i * (b i + 1))
    let S := ∑ i, h i
    let opt := fun i => h i / S
    let risk := fun (q : Fin (d + 1) → ℝ) => ∫ θ, ∑ i, (θ i - q i) ^ 2 / q i ∂dirichletMeasure b
    let valid := fun (q : Fin (d + 1) → ℝ) => (∀ i, 0 < q i) ∧ (∑ i, q i) = 1
    valid opt ∧ risk opt = S ^ 2 / (B * (B + 1)) - 1 ∧
      ∀ q, valid q → risk opt ≤ risk q ∧ (risk q = risk opt ↔ q = opt) := by
  intro b B h S opt risk valid
  have bp i : 0<b i := add_pos_of_pos_of_nonneg (ha _) (Nat.cast_nonneg _)
  have Bp : 0<B := sum_pos (fun i _ => bp i) univ_nonempty
  have den : 0<B*(B+1) := by positivity
  have sqh i : h i^2=b i*(b i+1) := sq_sqrt (by have := bp i; positivity)
  have hp i : 0<h i := sqrt_pos.mpr (by have := bp i; positivity)
  have Sp : 0<S := sum_pos (fun i _ => hp i) univ_nonempty
  have ov : valid opt := ⟨fun i => div_pos (hp i) Sp,by
    dsimp only [opt]; rw [← sum_div]; exact div_self Sp.ne'⟩
  let μ := dirichletMeasure b
  have : IsProbabilityMeasure μ := isProbabilityMeasure_dirichletMeasure bp
  have ix i : Integrable (fun θ => (θ i)^2) μ :=
    Integrable.mono' (integrable_const 1)
      (((measurable_pi_apply i).pow_const (2:ℕ)).aestronglyMeasurable)
      ((ae_dirichletMeasure b).mono (fun θ h => by
      have le := (single_le_sum (fun j _ => (h.1 j).le) (mem_univ i)).trans_eq h.2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_nonneg (h.1 i).le (sub_nonneg.mpr le)]))
  have form (q) (hq : valid q) : risk q = (∑ i,h i^2/q i)/(B*(B+1))-1 := by
    have eq : (fun θ => ∑ i,(θ i-q i)^2/q i) =ᵐ[μ] fun θ => (∑ i,(θ i)^2/q i)-1 :=
      (ae_dirichletMeasure b).mono fun θ he => by
        have row i : (θ i-q i)^2/q i=(θ i)^2/q i-2*θ i+q i := by field_simp [(hq.1 i).ne']; ring
        simp only [row,sum_add_distrib,sum_sub_distrib,← mul_sum,he.2,hq.2]; ring
    dsimp only [risk]; rw [integral_congr_ae eq,integral_sub (integrable_finsetSum univ
      (fun i _ => (ix i).div_const (q i))) (integrable_const 1),integral_const,
      integral_finsetSum univ (fun i _ => (ix i).div_const (q i))]
    simp only [probReal_univ,one_smul]
    have ex i : (∫ θ,(θ i)^2 ∂μ)=h i^2/(B*(B+1)) := by rw [sqh]; exact secondMoment b bp i
    simp_rw [integral_div,ex]; rw [sum_div]; congr 1
    apply sum_congr rfl; intro i _; ring
  have value : risk opt=S^2/(B*(B+1))-1 := by
    rw [form _ ov]; have row i : h i^2/opt i=h i*S := by dsimp [opt]; field_simp [(hp i).ne',Sp.ne']
    simp_rw [row,← sum_mul]; dsimp only [S]; ring
  refine ⟨ov,value,?_⟩; intro q hq
  let g := fun i => (h i-S*q i)^2/q i
  have nn i : 0≤g i := div_nonneg (sq_nonneg _) (hq.1 i).le
  have sum : (∑ i,g i)=(∑ i,h i^2/q i)-S^2 := by
    have row i : g i=h i^2/q i-2*S*h i+S^2*q i := by dsimp [g]; field_simp [(hq.1 i).ne']; ring
    simp_rw [row,sum_add_distrib,sum_sub_distrib,← mul_sum,hq.2,mul_one]; dsimp only [S]; ring
  have lb := sum_nonneg (s := univ) fun i _ => nn i
  have diff : risk q-risk opt=(∑ i,g i)/(B*(B+1)) := by rw [form _ hq,value,sum]; ring
  refine ⟨by linarith [div_nonneg lb den.le],?_⟩; constructor
  · intro e; rw [e,sub_self,eq_comm,div_eq_zero_iff] at diff
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp (diff.resolve_right den.ne')
    funext i; have eq := z i (mem_univ _); dsimp only [g] at eq
    have hz := (div_eq_zero_iff.mp eq).resolve_right (hq.1 i).ne'
    apply (eq_div_iff Sp.ne').mpr; nlinarith [sq_nonneg (h i-S*q i)]
  · rintro rfl; rfl

end InformationTheory
