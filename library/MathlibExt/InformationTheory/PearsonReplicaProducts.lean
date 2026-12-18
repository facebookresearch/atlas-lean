/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open MeasureTheory Finset

/-- **Independent replicas compute Pearson divergence for a product mixture.**
Let $Q$ be a probability measure, and let finitely many probability rows have nonnegative,
square-integrable density ratios $L_i$ relative to $Q$. Choose a row once with probabilities
$w_i$, then take $n$ independent draws from that row. The Pearson divergence of this mixture
from $Q^{\otimes n}$ equals $\sum_{i,j}w_iw_j(\int L_i L_j\,dQ)^n-1$. Thus the overlap is
raised to the sample size before averaging over the two independent row choices. This holds
also at $n=0$ and allows zero mixture weights.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.48(a), displayed Ingster–Suslina formula, p. 185. The
exercise asks for a second-moment identity for a dominated mixture against one reference. The
formula with the overlap raised to an arbitrary sample size for repeated observations sharing
one latent row is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pearson_replica_products {X I : Type*} [MeasurableSpace X] [Fintype I]
    (Q : Measure X) [IsProbabilityMeasure Q] (w : I → ℝ) (L : I → X → ℝ) (n : ℕ)
    (wp : ∀ i, 0 ≤ w i) (wn : ∑ i, w i = 1) (pos : ∀ i x, 0 ≤ L i x)
    (lp : ∀ i, MemLp (L i) 2 Q) (norm : ∀ i, ∫ x, L i x ∂Q = 1) :
    let μ := Measure.pi (fun _ : Fin n => Q)
    let row := fun i (x : Fin n → X) => ∏ j, L i (x j)
    let mix := fun x => ∑ i, w i * row i x
    (∀ x, 0 ≤ mix x) ∧ (∫ x, mix x ∂μ) = 1 ∧
      (∫ x, (mix x - 1) ^ 2 ∂μ) = (∑ i, ∑ j, w i * w j * (∫ x, L i x * L j x ∂Q) ^ n) - 1 := by
  classical
  intro μ row mix
  have ri i : Integrable (row i) μ :=
    Integrable.fintype_prod fun _ => (lp i).integrable (by norm_num)
  have mean i : ∫ x, row i x ∂μ=1 := by
    rw [show (∫ x, row i x ∂μ)=(∫ x, L i x ∂Q)^(Fintype.card (Fin n)) from
      integral_fintype_prod_eq_pow _,norm,one_pow]
  have mi : Integrable mix μ := integrable_finsetSum _ fun i _ => (ri i).const_mul _
  have m1 : ∫ x, mix x ∂μ=1 := by
    dsimp only [mix]
    rw [integral_finsetSum _ fun i _ => (ri i).const_mul _]
    simp_rw [integral_const_mul,mean,mul_one,wn]
  let G := fun i j x => L i x*L j x
  have intG i j : Integrable (G i j) Q := (lp i).integrable_mul (lp j)
  have split i j (x : Fin n → X) : row i x*row j x=∏ k,G i j (x k) := (prod_mul_distrib).symm
  have pair i j : Integrable (fun x => row i x*row j x) μ := by
    simp_rw [split]; exact Integrable.fintype_prod fun _ => intG i j
  have fub i j : (∫ x, row i x*row j x ∂μ)=(∫ x,G i j x ∂Q)^n := by
    simp_rw [split]; simpa using integral_fintype_prod_eq_pow (μ := Q) (ι := Fin n) (G i j)
  let term := fun i j x => (w i*w j)*(row i x*row j x)
  have ti i j : Integrable (term i j) μ := (pair i j).const_mul _
  have quadratic x : (mix x)^2=∑ i,∑ j, term i j x := by
    dsimp only [mix,term]
    rw [sq,sum_mul]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have i2 : Integrable (fun x => (mix x)^2) μ := by
    simp_rw [quadratic]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => ti i j
  have second : (∫ x,(mix x)^2 ∂μ) = ∑ i,∑ j,(w i*w j)*(∫ x,G i j x ∂Q)^n := by
    simp_rw [quadratic]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ti i j]
    simp_rw [integral_finsetSum _ fun j _ => ti _ j]
    dsimp only [term]
    simp_rw [integral_const_mul,fub]
  refine ⟨fun x => sum_nonneg fun i _ => mul_nonneg (wp _) (prod_nonneg fun j _ => pos _ _),m1,?_⟩
  simp_rw [show ∀ x, (mix x-1)^2=(mix x)^2-2*mix x+1 by intro; ring]
  have lin : Integrable (fun x => 2*mix x) μ := mi.const_mul 2
  have diff : Integrable (fun x => (mix x)^2-2*mix x) μ := i2.sub lin
  rw [integral_add diff (integrable_const _),integral_sub i2 lin,
    integral_const_mul,m1,second,integral_const]; simp; ring

end InformationTheory
