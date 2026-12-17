/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory Finset

/-- **Pearson cost of hiding a Gaussian shift on one coordinate.**
Under the null, finitely many coordinates are independent standard normals. Select exactly
one coordinate $j$ with probabilities $w_j$, and shift its mean by $t_j$ without changing
any variance. For the resulting Gaussian mixture $P$ and null product $Q$, the Pearson
divergence is $\sum_j w_j^2(\exp(t_j^2)-1)$. Thus a common shift $t$ hidden uniformly
among $d>0$ coordinates costs $(\exp(t^2)-1)/d$. The shift signs and zero weights are
unrestricted. Here the Pearson divergence is $\int(dP/dQ-1)^2\,dQ$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.14(b), p. 667, asks for the Pearson divergence of
the uniform mixture of equal single-coordinate shifts. The product-density calculation with
nonuniform weights and different real shifts, and its uniform specialization, are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem orthogonal_spike_pearson {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (t w : J → ℝ) (wt : ∀ j, 0 ≤ w j) (wn : ∑ j, w j = 1) :
    let μ := Measure.pi (fun _ : J => gaussianReal 0 1)
    let L := fun j (z : J → ℝ) => (∏ i, gaussianPDFReal (if i = j then t j else 0) 1 (z i)) /
      (∏ i, gaussianPDFReal 0 1 (z i))
    let mix := fun (a : J → ℝ) z => ∑ j, a j * L j z
    let k := (Fintype.card J : ℝ)
    (∀ z, 0 ≤ mix w z) ∧ (∫ z, mix w z ∂μ) = 1 ∧
      (∫ z, (mix w z - 1) ^ 2 ∂μ) = ∑ j, w j ^ 2 * (exp ((t j) ^ 2) - 1) ∧
      ∀ r : ℝ, (∀ i, t i = r) → (∫ z, (mix (fun _ => 1 / k) z - 1) ^ 2 ∂μ) =
        (exp (r ^ 2) - 1) / k := by
  intro μ L mix k
  let G := gaussianReal 0 1
  let f := fun u x : ℝ => exp (x*u-u^2/2)
  have lr u x : gaussianPDFReal u 1 x/gaussianPDFReal 0 1 x = f u x := by
    simp only [gaussianPDFReal_def,sub_zero,NNReal.coe_one,mul_one]
    rw [mul_div_mul_left _ _ (by positivity : (√(2*π))⁻¹ ≠ 0),← exp_sub]
    dsimp [f]; congr 1; ring
  have ff u x : f u x=exp (-u^2/2)*exp (u*x) := by dsimp [f]; rw [← exp_add]; congr 1; ring
  have intF u : Integrable (f u) G :=
    ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u).const_mul _).congr
    (ae_of_all _ fun x => (ff u x).symm)
  have one u : (∫ x,f u x ∂G)=1 := by
    simp_rw [ff]; rw [integral_const_mul]; change exp _ * mgf id G u=1
    rw [mgf_id_gaussianReal]
    simp only [zero_mul,zero_add,NNReal.coe_one,one_mul,← exp_add]
    convert exp_zero using 1; ring
  let v := fun (j i : J) => if i=j then t j else 0
  have row j z : L j z = ∏ i,f (v j i) (z i) := by
    dsimp only [L,v]; rw [← prod_div_distrib]; simp_rw [lr]
  have intL j : Integrable (L j) μ := (Integrable.fintype_prod_dep (fun i => intF (v j i))).congr
    (ae_of_all _ fun z => (row j z).symm)
  have mom j : (∫ z,L j z ∂μ)=1 := by
    dsimp only [μ]; simp_rw [row,integral_fintype_prod_eq_prod]; change (∏ i,∫ x,f (v j i) x ∂G)=1
    simp_rw [one]; simp
  let c := fun j l : J => exp (if j=l then t j^2 else 0)
  have dot j l : (∑ i,v j i*v l i) = if j=l then t j^2 else 0 := by
    by_cases e : j=l
    · subst l; simp [v,ite_mul,mul_ite,pow_two]
    · simp [v,ite_mul,mul_ite,e,Ne.symm e]
  have pair j l z : L j z*L l z=c j l*∏ i,f (v j i+v l i) (z i) := by
    rw [row,row,← prod_mul_distrib]; have h i : f (v j i) (z i)*f (v l i) (z i)=
        exp (v j i*v l i)*f (v j i+v l i) (z i) := by
      dsimp [f]; rw [← exp_add,← exp_add]; congr 1; ring
    simp_rw [h,prod_mul_distrib,← exp_sum,dot,c]
  have int2 j l : Integrable (fun z => L j z*L l z) μ :=
    ((Integrable.fintype_prod_dep (fun i => intF (v j i+v l i))).const_mul (c j l)).congr
      (ae_of_all _ fun z => (pair _ _ z).symm)
  have e2 j l : (∫ z,L j z*L l z ∂μ)=c j l := by
    dsimp only [μ]; simp_rw [pair,integral_const_mul,integral_fintype_prod_eq_prod]
    change c j l*(∏ i,∫ x,f (v j i+v l i) x ∂G)=c j l; simp_rw [one]; simp
  have calcRisk (a : J → ℝ) (an : ∑ i,a i=1) :
      (∫ z,(mix a z-1)^2 ∂μ)=∑ i,a i^2*(exp (t i^2)-1) := by
    have sq z : (mix a z-1)^2=(∑ i,∑ j,(a i*a j)*(L i z*L j z)) - 2*mix a z+1 := by
      dsimp [mix]; ring_nf; simp_rw [sq,sum_mul,mul_sum]; ring
    have im : Integrable (mix a) μ := integrable_finsetSum _ fun i _ => (intL i).const_mul _
    have ip i j := (int2 i j).const_mul (a i*a j)
    have inner i := integrable_finsetSum univ fun j _ => ip i j
    have it : Integrable (fun z => (∑ i,∑ j,(a i*a j)*(L i z*L j z))-2*mix a z) μ :=
      (integrable_finsetSum univ (fun i _ => inner i)).sub (im.const_mul 2)
    simp_rw [sq]; rw [integral_add it
      (integrable_const _),integral_sub (integrable_finsetSum univ (fun i _ => inner i))
        (im.const_mul 2),
      integral_const_mul,integral_finsetSum _ (fun i _ => inner i)]
    simp_rw [integral_finsetSum _ (fun j _ => ip _ j),integral_const_mul,e2]
    have mixOne : (∫ z,mix a z ∂μ)=1 := by
      dsimp only [mix]; rw [integral_finsetSum _ (fun i _ => (intL i).const_mul _)]
      simp_rw [integral_const_mul,mom,mul_one,an]
    rw [mixOne,integral_const]; simp only [probReal_univ,one_smul]
    have rr i j : (a i*a j)*c i j = a i*a j+(if i=j then a i^2*(exp (t i^2)-1) else 0) := by
      by_cases h : i=j <;> simp [c,h]; ring
    simp_rw [rr,sum_add_distrib,← mul_sum,an,mul_one,sum_ite_eq,mem_univ,ite_true]; linarith
  refine ⟨fun z => sum_nonneg fun j _ => mul_nonneg (wt _) (by
    rw [row]; exact prod_nonneg fun _ _ => (exp_pos _).le),?_,calcRisk w wn,?_⟩
  · dsimp only [mix]; rw [integral_finsetSum _ (fun i _ => (intL i).const_mul _)]
    simp_rw [integral_const_mul,mom,mul_one,wn]
  · intro r e; have kp : 0<k := Nat.cast_pos.mpr Fintype.card_pos
    rw [calcRisk _ (by simp [k,Fintype.card_ne_zero])]; simp [e,k]; field_simp

end InformationTheory
