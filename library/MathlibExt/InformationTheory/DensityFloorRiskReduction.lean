/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Real

/-- **Adding a density floor costs at most four in squared estimation risk.**
Fix a nonempty finite alphabet, a reference probability vector $u$, and a sample size $n$.
A clean sample has independent law $p$. Replace each observation independently, with chance
one half, by a new draw from $u$. The modified sample has independent law $q=(p+u)/2$.
For any real-vector estimator $g$ on modified samples, there is a single deterministic
estimator on clean samples, independent of $p$, whose expected sum of squared errors at $p$
is at most four times the risk of $g$ at $q$. Uniform $u$ gives every modified cell a floor
of half the uniform mass. Estimated vectors need not be probability laws.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.4, Lemma 32.18 and its proof, p. 622, use half-uniform replacement to
compare minimax squared risks by a factor of four. This formalization proves the
finite-alphabet, pointwise risk bound for any reference law by averaging out the replacement
randomness.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem density_floor_risk_reduction {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ)
    (u : X → ℝ) (u0 : ∀ i, 0 ≤ u i) (un : ∑ i, u i = 1) (g : (Fin n → X) → X → ℝ) :
    let K := fun (v w : Fin n → X) => ∏ i, ((if v i = w i then 1 else 0) + u (w i)) / 2
    let iid := fun (p : X → ℝ) (v : Fin n → X) => ∏ i, p (v i)
    let risk := fun p (f : (Fin n → X) → X → ℝ) => ∑ v, iid p v * ∑ i, (f v i - p i) ^ 2
    ∃ f, ∀ p, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      let q := fun i => (p i + u i) / 2
      (∀ w, ∑ v, iid p v * K v w = iid q w) ∧ risk p f ≤ 4 * risk q g := by
  classical
  intro K iid risk
  let decode := fun w i => 2*g w i-u i
  let f := fun v i => ∑ w, K v w*decode w i
  have nn v w : 0 ≤ K v w := prod_nonneg fun i _ => by split <;> positivity [u0 (w i)]
  have norm v : ∑ w, K v w=1 := by
    dsimp only [K]; rw [← Fintype.prod_sum (fun i y => ((if v i=y then 1 else 0)+u y)/2)]
    simp only [← sum_div,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,un]; norm_num
  refine ⟨f,?_⟩; intro p hp pn q
  have law w : ∑ v, iid p v*K v w = iid q w := by
    dsimp only [iid,K]; simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => p x*(((if x=w i then 1 else 0)+u (w i))/2))]
    simp only [mul_div_assoc',mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
      ← sum_div,← sum_mul,pn,one_mul,sum_ite_eq',mem_univ,ite_true,q]
  refine ⟨law,?_⟩
  have sqb v i : (f v i-p i)^2 ≤ ∑ w, K v w*(decode w i-p i)^2 := by
    have e : ∑ w, K v w*(decode w i-f v i)^2 = (∑ w, K v w*(decode w i-p i)^2)-(f v i-p i)^2 := by
      have row w : K v w*(decode w i-f v i)^2 = K v w*(decode w i-p i)^2 -
          2*(f v i-p i)*(K v w*decode w i)+K v w*((f v i)^2-(p i)^2) := by ring
      simp_rw [row,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,norm,one_mul]
      change _ - _*f v i+_ = _; ring
    have h := sum_nonneg (s := univ) fun w _ => mul_nonneg (nn v w) (sq_nonneg (decode w i-f v i))
    rw [e] at h; linarith
  dsimp only [risk]; calc
    _ ≤ ∑ v, iid p v*∑ i, ∑ w, K v w*(decode w i-p i)^2 := sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sqb v i) (prod_nonneg fun i _ => hp _)
    _ = ∑ w, iid q w*∑ i, (decode w i-p i)^2 := by
      let loss := fun w => ∑ i, (decode w i-p i)^2
      have a v : iid p v*(∑ i, ∑ w, K v w*(decode w i-p i)^2) = ∑ w, iid p v*K v w*loss w := by
        rw [sum_comm,mul_sum]; apply sum_congr rfl; intro w _; rw [← mul_sum,mul_assoc]
      simp_rw [a]; rw [sum_comm]; simp_rw [← sum_mul,law]; rfl
    _ = _ := by
      have e w i : (decode w i-p i)^2 = 4*(g w i-q i)^2 := by dsimp [decode,q]; ring
      simp_rw [e,← mul_sum,mul_left_comm (iid q _) 4,← mul_sum]

end InformationTheory
