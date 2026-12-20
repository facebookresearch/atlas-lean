/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

private lemma product_mean {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    (K : I → Y → ℝ) (kn : ∀ j, ∑ b, K j b = 1) (i : I) (f : Y → ℝ) :
    (∑ y : I → Y, (∏ j, K j (y j))*f (y i)) = ∑ b, K i b*f b := by
  classical
  let A := fun j b => K j b*(if j=i then f b else 1)
  have e (y : I → Y) : (∏ j, A j (y j)) = (∏ j, K j (y j))*f (y i) := by
    dsimp only [A]; rw [prod_mul_distrib]; simp
  rw [← sum_congr rfl (fun y _ => e y),← Fintype.prod_sum]; dsimp only [A]
  simp_rw [mul_ite,mul_one,sum_ite_irrel,kn]; simp

/-- **Information lost to dependence between channel outputs.** A finite family of memoryless
channel uses on finite input and output alphabets has positive transition rows $W_i$.
Feed them an arbitrary joint input law $p$,
possibly correlated across uses. The sum of the individual input-output mutual informations
minus the mutual information of the whole block equals $D(Q\Vert\prod_i Q_i)$ in nats, where
$Q$ is the joint output law and $Q_i$ its single-coordinate marginals. In particular the gap is
nonnegative and vanishes exactly when the output coordinates are independent.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §6.1, Theorem 6.1(a), (6.1) and its proof, pp. 106–107. The explicit KL
gap gives the stated equality criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem memoryless_information_defect {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype Y] (W : I → X → Y → ℝ) (hw : ∀ i x y, 0 < W i x y) (wn : ∀ i x, ∑ y, W i x y = 1)
    (p : (I → X) → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) :
    let K := fun (x : I → X) (y : I → Y) => ∏ i, W i (x i) (y i)
    let Q := fun y => ∑ x, p x*K x y
    let m := fun i b => ∑ x : I → X, p x*W i (x i) b
    let R := fun y : I → Y => ∏ i, m i (y i)
    let J := ∑ x, p x*∑ y, K x y*log (K x y/Q y)
    let A := fun i => ∑ x : I → X, p x*∑ b, W i (x i) b*log (W i (x i) b/m i b)
    let gap := (∑ i, A i)-J
    gap = (∑ y, Q y*log (Q y/R y)) ∧ 0 ≤ gap ∧ (gap=0 ↔ Q=R) := by
  classical
  intro K Q m R J A gap
  have ex : ∃ x, 0 < p x := by by_contra! h; have := sum_nonpos (s := univ) fun x _ => h x; linarith
  obtain ⟨x₀,hx⟩ := ex
  have kpos x y : 0 < K x y := prod_pos fun i _ => hw _ _ _
  have qp y : 0 < Q y := sum_pos' (fun x _ => mul_nonneg (hp _) (kpos x y).le)
    ⟨x₀,mem_univ _,mul_pos hx (kpos _ _)⟩
  have mp i b : 0 < m i b := sum_pos' (fun x _ => mul_nonneg (hp _) (hw i (x i) b).le)
    ⟨x₀,mem_univ _,mul_pos hx (hw _ _ _)⟩
  have rp y : 0 < R y := prod_pos fun i _ => mp _ _
  have mn i : ∑ b, m i b = 1 := by
    dsimp only [m]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,pn]
  have rn : ∑ y, R y = 1 := by dsimp [R]; rw [← Fintype.prod_sum]; simp [mn]
  have kn x : ∑ y, K x y = 1 := by dsimp [K]; rw [← Fintype.prod_sum]; simp [wn]
  have qn : ∑ y, Q y = 1 := by dsimp [Q]; rw [sum_comm]; simp only [← mul_sum,kn,mul_one,pn]
  let L := fun (x : I → X) (y : I → Y) i => log (W i (x i) (y i)/m i (y i))
  have row i x : (∑ b, W i (x i) b*log (W i (x i) b/m i b)) = ∑ y, K x y*L x y i :=
    (product_mean (fun i => W i (x i)) (fun i => wn i (x i)) i _).symm
  have logs x y : ∑ i, L x y i = log (K x y/R y) := by
    dsimp [L,K,R]
    rw [← prod_div_distrib,log_prod fun i _ => div_ne_zero (hw _ _ _).ne' (mp _ _).ne']
  have comp : ∑ i, A i = ∑ x, p x*∑ y, K x y*log (K x y/R y) := by
    dsimp only [A]; simp_rw [row]; rw [sum_comm]; apply sum_congr rfl; intro x _
    rw [← mul_sum,sum_comm]; simp_rw [← mul_sum,logs]
  have geq : gap = ∑ y, Q y*log (Q y/R y) := by
    dsimp only [gap,J]; rw [comp,← sum_sub_distrib]; simp_rw [← mul_sub,← sum_sub_distrib,← mul_sub]
    have e x y : log (K x y/R y)-log (K x y/Q y) = log (Q y/R y) := by
      rw [log_div (kpos _ _).ne' (rp _).ne',log_div (kpos _ _).ne' (qp _).ne',
        log_div (qp _).ne' (rp _).ne']; ring
    simp_rw [e,mul_sum,← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul]; rfl
  have kl : gap = ∑ y, R y*klFun (Q y/R y) := by
    have e y : R y*klFun (Q y/R y) = Q y*log (Q y/R y)+R y-Q y := by
      dsimp [klFun]; field_simp [(rp y).ne']
    simp_rw [e,sum_sub_distrib,sum_add_distrib,rn,qn]; linarith
  have term y : 0 ≤ R y*klFun (Q y/R y) :=
    mul_nonneg (rp _).le (klFun_nonneg (div_pos (qp _) (rp _)).le)
  refine ⟨geq,kl ▸ sum_nonneg (fun y _ => term y),?_⟩
  rw [kl,sum_eq_zero_iff_of_nonneg (fun y _ => term y),funext_iff]
  simp [(rp _).ne',klFun_eq_zero_iff (div_pos (qp _) (rp _)).le,div_eq_one_iff_eq]

end InformationTheory
