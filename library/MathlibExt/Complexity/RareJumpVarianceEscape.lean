/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset ProbabilityTheory Real

private def avg {k : ℕ} (p : Fin 3 → ℝ) (f : (Fin k → Fin 3) → ℝ) :=
  ∑ x, (∏ i,p (x i))*f x

private lemma moments (p X : Fin 3 → ℝ) (norm : ∑ z, p z = 1) (center : ∑ z, p z * X z = 0)
    (k : ℕ) (b : ℝ) :
    (avg p (fun x : Fin k → Fin 3 => b+∑ i,X (x i)))=b ∧
    avg p (fun x : Fin k → Fin 3 => (b+∑ i,X (x i))^2)=b^2+k*(∑ z,p z*(X z)^2) := by
  have split {m : ℕ} (h : (Fin (m+1) → Fin 3) → ℝ) : avg p h=
      ∑ z,p z*avg p (fun x => h (Fin.cons z x)) := by
    dsimp [avg]; rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      mul_sum,mul_assoc]
  induction k generalizing b with
  | zero => simp [avg]
  | succ k ih =>
    rw [split,split]; have e (z : Fin 3) (x : Fin k → Fin 3) :
        b+∑ i,X (Fin.cons (α := fun _ : Fin (k+1) => Fin 3) z x i)=(b+X z)+∑ i,X (x i) := by
          rw [Fin.sum_univ_succ]; simp [add_assoc]
    simp_rw [e,fun t => (ih t).1,fun t => (ih t).2]
    let v := ∑ z,p z*(X z)^2
    have t z : p z*((b+X z)^2+k*v)=(b^2+k*v)*p z+(2*b)*(p z*X z)+p z*(X z)^2 := by ring
    change (∑ z,p z*(b+X z))=_ ∧ (∑ z,p z*((b+X z)^2+k*v))=_
    simp_rw [t,mul_add,sum_add_distrib,← mul_sum,← sum_mul,center,norm]
    dsimp [v]; push_cast; ring_nf; simp

/-- **Rare signed jumps of size $\sqrt n$: mean zero, unit second moment, zero atom at least
$1-1/n$.**
For $n\ge1$, each of $n$ independent draws gives either sign of $\sqrt n$ with probability
$1/(2n^2)$ each, and otherwise zero. The sum has mean zero and second moment one. Its
mass at zero is at least $1-1/n$. At threshold zero its distribution function exceeds
the standard normal one by at least $1/2-1/n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Remark 11.56, p. 351, which gives this family as an example in the
setting of the Berry–Esseen Theorem (independent summands with mean zero and variances summing to
one) and states that the sum is zero except with probability at most $1/n$, so that it is far
from Gaussian. The remark does not state the explicit lower bound $1/2-1/n$ on the
distribution-function gap at zero. -/
theorem rare_jump_variance_escape (n : ℕ) (hn : 0 < n) :
    let p : Fin 3 → ℝ := ![1-1/(n:ℝ)^2,1/(2*(n:ℝ)^2),1/(2*(n:ℝ)^2)]
    let X : Fin 3 → ℝ := ![0,sqrt n,-sqrt n]
    let W := fun x : Fin n → Fin 3 => ∏ i,p (x i)
    let S := fun x : Fin n → Fin 3 => ∑ i,X (x i)
    (∑ x,W x)=1 ∧ (∑ x,W x*S x)=0 ∧ (∑ x,W x*(S x)^2)=1 ∧
      1-1/(n:ℝ) ≤ ∑ x with S x=0,W x ∧
      (1/2:ℝ)-1/n ≤ (∑ x with S x≤0,W x)-cdf (gaussianReal 0 1) 0 := by
  classical
  intro p X W S; have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have base : 0 ≤ 1-1/(n:ℝ)^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
    (by nlinarith [sq_nonneg ((n:ℝ)-1)]))
  have pp z : 0≤p z := by fin_cases z <;> dsimp [p] <;> first | exact base | positivity
  have norm : ∑ z,p z=1 := by dsimp [p]; rw [Fin.sum_univ_three]; dsimp; field_simp; ring
  have center : ∑ z,p z*X z=0 := by rw [Fin.sum_univ_three]; dsimp [p,X]; ring
  have var : ∑ z,p z*(X z)^2=1/n := by
    rw [Fin.sum_univ_three]; dsimp [p,X]; rw [neg_sq,sq_sqrt np.le]; field_simp; ring
  have h := moments p X norm center n 0
  have Wpos x : 0≤W x := prod_nonneg fun i _ => pp (x i)
  let zero : Fin n → Fin 3 := fun _ => 0
  have Sz : S zero=0 := by simp [S,X,zero]
  have mass := single_le_sum (s := univ.filter (fun x => S x=0)) (fun x _ => Wpos x)
    (mem_filter.mpr ⟨mem_univ zero,Sz⟩)
  have atom : 1-1/(n:ℝ) ≤ ∑ x with S x=0,W x := by
    apply le_trans _ mass; change _≤∏ _ : Fin n, p 0
    simp only [prod_const,card_univ,Fintype.card_fin]
    have nz : 0≤1-1/(n:ℝ)^2 := pp 0
    have bern := one_add_mul_self_le_rpow_one_add (s := -(1/(n:ℝ)^2)) (p := (n:ℝ))
      (by linarith only [nz]) h1
    rw [rpow_natCast] at bern; change _ ≤ (1-1/(n:ℝ)^2)^n
    convert bern using 1; field_simp; ring
  refine ⟨?_,?_,?_,atom,?_⟩
  · dsimp [W]; rw [← Fintype.prod_sum (fun (_ : Fin n) z => p z)]; simp [norm]
  · simpa [avg,W,S] using h.1
  · simpa [avg,W,S,var,np.ne'] using h.2
  · have le := sum_le_sum_of_subset_of_nonneg (s := univ.filter (fun x => S x=0))
        (t := univ.filter (fun x => S x≤0))
        (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.le⟩)
        (fun x _ _ => Wpos x)
    rw [cdf_gaussianReal_zero]; linarith only [le,atom]

end MathlibExt.Complexity
