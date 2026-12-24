/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **Joint types control information density at fixed input composition.**
Take paired words of positive length on two finite alphabets. Let $p$ be a positive design
input law, $W$ a positive stochastic channel, $v=pW$ and $T$ the joint empirical law.
The normalized log likelihood ratio of the actual output word given the input word against
the product reference $v$ is $\sum_{x,y}T_{xy}\log(W_{xy}/v_y)$. If $T_X=p$, this is at most
the empirical mutual information. More precisely the difference is the joint KL divergence
from $T$ to $pW$ (the joint table) minus the output KL from $T_Y$ to $v$. Logs are natural;
unobserved empirical cells contribute zero. The hypotheses that $p$ sums to $1$ and that each
row of $W$ sums to $1$ are the source's normalizations; the identities and the inequality do not
use them.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.9(a–b) and its hint, pp. 462–463. The gap identity is
the hint's identity at matching composition, with the conditional divergence written as the joint
divergence; the source leaves the proofs as an exercise, and they are given here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem type_information_defect {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (n : ℕ) (hn : 0 < n) (a : Fin n → X) (b : Fin n → Y)
    (p : X → ℝ) (W : X → Y → ℝ) (pp : ∀ x, 0 < p x) (_pn : ∑ x, p x = 1)
    (wp : ∀ x y, 0 < W x y) (_wn : ∀ x, ∑ y, W x y = 1) :
    let v := fun y => ∑ x, p x * W x y
    let T := fun x y => (∑ i, if a i = x ∧ b i = y then (1 : ℝ) else 0) / n
    let u := fun x => ∑ y, T x y
    let s := fun y => ∑ x, T x y
    let L := log ((∏ i, W (a i) (b i)) / ∏ i, v (b i)) / n
    let I := ∑ y, ∑ x, T x y * log (T x y / (u x * s y))
    L = ∑ x, ∑ y, T x y * log (W x y / v y) ∧
      (u = p → I - L = (∑ y, ∑ x, T x y * log (T x y / (p x * W x y))) -
        (∑ y, s y * log (s y / v y)) ∧ L ≤ I) := by
  classical
  intro v T u s L I
  let _ : Nonempty X := ⟨a ⟨0,hn⟩⟩
  have vp y : 0<v y := sum_pos (fun x _ => mul_pos (pp x) (wp x y)) univ_nonempty
  have tn x y : 0≤T x y :=
    div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (Nat.cast_nonneg _)
  have group (f : X → Y → ℝ) : (∑ x, ∑ y,T x y*f x y)=(∑ i,f (a i) (b i))/n := by
    let h := fun (i : Fin n) x y => if a i=x ∧ b i=y then f x y else 0
    have cell x y : T x y*f x y=(∑ i,h i x y)/n := by
      dsimp only [T]; rw [div_mul_eq_mul_div,sum_mul]; congr 1
      apply sum_congr rfl; intro i _; dsimp [h]; split <;> ring
    have row x : (∑ y,∑ i,h i x y)=∑ i,if a i=x then f x (b i) else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro i _; by_cases eq : a i=x <;> simp [h,eq]
    simp_rw [cell,← sum_div,row]; rw [sum_comm]; simp
  have ll : L = ∑ x,∑ y,T x y*log (W x y/v y) := by
    rw [group]; dsimp only [L]
    rw [← prod_div_distrib,log_prod (fun i _ => (div_pos (wp _ _) (vp _)).ne')]
  refine ⟨ll,?_⟩
  · intro matching
    have atom x y : T x y*log (T x y/(u x*s y))-T x y*log (W x y/v y) =
        T x y*log (T x y/(p x*W x y))-T x y*log (s y/v y) := by
      rw [matching]; by_cases z : T x y=0
      · simp [z]
      · have sp : 0<s y := (lt_of_le_of_ne (tn x y) (Ne.symm z)).trans_le
          (single_le_sum (fun j _ => tn j y) (mem_univ x))
        rw [log_div z (mul_pos (pp _) sp).ne',log_mul (pp _).ne' sp.ne',
          log_div (wp _ _).ne' (vp _).ne',log_div z (mul_pos (pp _) (wp _ _)).ne',
          log_mul (pp _).ne' (wp _ _).ne',log_div sp.ne' (vp _).ne']; ring
    have e : I-L = (∑ y,∑ x,T x y*log (T x y/(p x*W x y)))-∑ y,s y*log (s y/v y) := by
      rw [ll,sum_comm (f := fun x y => T x y*log (W x y/v y))]; dsimp only [I]
      have z y := sum_congr (s₁ := univ) rfl fun x _ => atom x y
      simp only [sum_sub_distrib,← sum_mul] at z
      have all := sum_congr (s₁ := univ) rfl fun y _ => z y
      simpa only [sum_sub_distrib] using all
    have le := sum_le_sum (s := univ) fun y _ => sum_mul_log_sum_div_sum_le_sum_mul_log_div
      univ (fun x => T x y) (fun x => p x*W x y) (fun x _ => tn _ _)
      (fun x _ => mul_pos (pp _) (wp _ _))
    refine ⟨e,?_⟩; dsimp only [s,v] at e; linarith

end InformationTheory
