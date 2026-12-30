/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

/-- **Zero-truncated binomial panels allow no nonconstant unbiased polynomial target.**
Fix finitely many independent panels with possibly unequal positive numbers of tosses,
all at the same interior success probability $p$. Each panel reports the success count
conditional on it being positive. If a real statistic of the reports has expectation
$P(p)$ for every interior $p$, for some real polynomial $P$, then $P$ is constant.
In particular no number of such fixed panels permits an unbiased estimate of $p$.
Nevertheless for a panel of size at least two, the ratio of its probabilities of two
and one successes determines $p$ uniquely. The obstruction is not nonidentifiability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about independent bits at a common bias
and two other sampling rules. The finite unbiased-estimation obstruction after discarding empty
panels is proved here. -/
theorem truncated_count_unbiased_obstruction {I : Type*} [Fintype I] [DecidableEq I]
    (n : I → ℕ) (stat : ((i : I) → Fin (n i + 1)) → ℝ) (P : ℝ[X]) :
    let atom := fun (m j : ℕ) (x : ℝ) => ((m+1).choose (j+1):ℝ)*x^(j+1)*(1-x)^(m-j)
    let keep := fun (m : ℕ) (x : ℝ) => 1-(1-x)^(m+1)
    let E := fun x => ∑ y,stat y*∏ i,(atom (n i) (y i).val x/keep (n i) x)
    ((∀ x∈Set.Ioo (0:ℝ) 1,E x=P.eval x) → P=C (P.coeff 0)) ∧
      ∀ m : ℕ,0<m → ∀ x∈Set.Ioo (0:ℝ) 1,∀ y∈Set.Ioo (0:ℝ) 1,
        (atom m 1 x/keep m x)/(atom m 0 x/keep m x)=
          (atom m 1 y/keep m y)/(atom m 0 y/keep m y) ↔ x=y := by
  classical
  intro atom keep E
  have kp m x (hx : x∈Set.Ioo (0:ℝ) 1) : 0<keep m x := sub_pos.mpr
    (pow_lt_one₀ (sub_pos.mpr hx.2).le (by linarith only [hx.1]) (by omega))
  constructor
  · intro target
    let V : ℝ[X] := 1-X
    let K := fun m : ℕ => 1-V^(m+1)
    let Z := ∏ i,K (n i)
    let F := fun (i : I) (j : Fin (n i+1)) => C (((n i+1).choose (j.val+1)):ℝ)*
      X^(j.val+1)*V^(n i-j.val)
    let H : ℝ[X] := ∑ y,C (stat y)*∏ i,F i (y i)
    have dv : V.natDegree=1 := by rw [show V= -(X-C 1) by simp [V],natDegree_neg,natDegree_X_sub_C]
    have dz m : (K m).natDegree=m+1 := by
      dsimp only [K]; rw [natDegree_sub_eq_right_of_natDegree_lt
        (by simp [natDegree_pow,dv]),natDegree_pow,dv]; simp
    have nz m : K m≠0 := by intro e; have h := dz m; rw [e,natDegree_zero] at h; omega
    have nd : Z≠0 := prod_ne_zero_iff.mpr fun i _ => nz (n i)
    have degreeZ : Z.natDegree=∑ i,(n i+1) := by
      dsimp only [Z]; rw [natDegree_prod _ _ (fun i _ => nz _)]; simp_rw [dz]
    have bound i j : (F i j).natDegree≤n i+1 := by
      apply (natDegree_mul_le ..).trans; rw [natDegree_pow,dv,mul_one]
      have h := natDegree_C_mul_X_pow_le (R := ℝ) (((n i+1).choose (j.val+1)):ℝ) (j.val+1)
      have := j.isLt; omega
    have hd : H.natDegree≤Z.natDegree := by
      rw [degreeZ]; apply natDegree_sum_le_of_forall_le; intro y _
      apply (natDegree_C_mul_le ..).trans
      exact (natDegree_prod_le ..).trans (sum_le_sum (fun i _ => bound i _))
    have eq : H=P*Z := by
      apply Polynomial.eq_of_infinite_eval_eq; apply (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).mono
      intro x hx; change H.eval x=(P*Z).eval x
      have z := target x hx; dsimp only [E] at z
      simp_rw [prod_div_distrib,←mul_div_assoc,←sum_div] at z
      have z' := (div_eq_iff (prod_pos (fun i _ => kp (n i) x hx)).ne').mp z
      simpa [H,Z,F,K,V,atom,keep,eval_finsetSum,eval_prod] using z'
    by_cases zero : P=0
    · simp [zero]
    · rw [eq,natDegree_mul zero nd] at hd; exact eq_C_of_natDegree_eq_zero (by omega)
  · intro m hm x hx y hy
    have coef : (0:ℝ)<(m+1).choose 2 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have form t (ht : t∈Set.Ioo (0:ℝ) 1) : (atom m 1 t/keep m t)/(atom m 0 t/keep m t)=
        (((m+1).choose 2:ℝ)/(m+1:ℝ))*(t/(1-t)) := by
      dsimp only [atom]; simp only [zero_add,Nat.sub_zero,Nat.choose_one_right,pow_one]; push_cast
      have q := sub_pos.mpr ht.2
      rw [show (1-t)^m=(1-t)^(m-1)*(1-t) by rw [←pow_succ]; congr 1; omega]
      field_simp [(kp _ t ht).ne',ht.1.ne',q.ne']
    rw [form x hx,form y hy,mul_right_inj' (div_pos coef (by positivity)).ne']
    rw [div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne']
    constructor <;> intro h <;> nlinarith

end MathlibExt.Probability
