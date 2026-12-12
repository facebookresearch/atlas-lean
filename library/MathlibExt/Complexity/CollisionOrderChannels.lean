/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Collision-risk rankings and equidistant equal-norm rows.**
Consider a finite channel with at least two input labels. On input probability vectors
compare the chances that two independent labels agree. After the channel the same
comparisons, including ties, hold for all input laws
if and only if the row squared norms are constant and every distinct pair of rows has
a common, strictly smaller inner product. Then output collision is affine in input
collision. The algebra compares squared norms for arbitrary real matrices; their outputs
are probability vectors for all input laws only when the rows are stochastic.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks for the chance that independent draws
from a cube density coincide. The classification of finite label channels with at least
two input labels that preserve the ordering of collision probabilities is proved here. -/
theorem collision_order_channels {I J : Type*} [Fintype I] [Fintype J]
    (a b : I) (ab : a ≠ b) (K : I → J → ℝ) :
    let G := fun i j => ∑ y,K i y*K j y
    let Q := fun (p : I → ℝ) => ∑ i,(p i)^2
    let R := fun (p : I → ℝ) => ∑ y,(∑ i,p i*K i y)^2
    let law := fun p : I → ℝ => (∀ i,0≤p i) ∧ (∑ i,p i)=1
    ((∀ p q,law p → law q → (R p≤R q ↔ Q p≤Q q)) ↔ (∀ i,G i i=G a a) ∧
      (∀ i j,i≠j → G i j=G a b) ∧ G a b<G a a) ∧
      ((∀ i,G i i=G a a) → (∀ i j,i≠j → G i j=G a b) → ∀ p,law p →
        R p=G a b+(G a a-G a b)*Q p) := by
  classical
  intro G Q R law
  let point := fun (i j : I) => if j=i then (1:ℝ) else 0
  let mid := fun i j k => (point i k+point j k)/2
  have lp i : law (point i) :=
    ⟨fun j => by dsimp only [point]; split_ifs <;> norm_num,by simp [point]⟩
  have lm i j : law (mid i j) := by
    refine ⟨fun k => div_nonneg (add_nonneg ((lp i).1 k) ((lp j).1 k)) (by norm_num),?_⟩
    dsimp only [mid]; rw [←sum_div,sum_add_distrib,(lp i).2,(lp j).2]; norm_num
  have qp i : Q (point i)=1 := by simp [Q,point,ite_pow]
  have rp i : R (point i)=G i i := by simp [R,G,point,ite_mul,pow_two]
  have qm i j (ne : i≠j) : Q (mid i j)=1/2 := by
    have each k : (mid i j k)^2=(point i k+point j k)/4 := by
      dsimp only [mid,point]; split_ifs <;> norm_num at *; simp_all
    dsimp only [Q]; simp_rw [each]; rw [←sum_div,sum_add_distrib,(lp i).2,(lp j).2]; norm_num
  have rm i j : 4*R (mid i j)=G i i+2*G i j+G j j := by
    have inner y : (∑ k,mid i j k*K k y)=(K i y+K j y)/2 := by
      dsimp only [mid,point]; simp_rw [div_mul_eq_mul_div,add_mul,ite_mul,one_mul,zero_mul,←sum_div,
        sum_add_distrib]; simp
    dsimp only [R,G]; simp_rw [inner,mul_sum,←sum_add_distrib]; apply sum_congr rfl
    intro y _; ring
  have affine (diag : ∀ i,G i i=G a a) (off : ∀ i j,i≠j → G i j=G a b) p (unit : law p) :
      R p=G a b+(G a a-G a b)*Q p := by
    have gram i j : G i j=G a b+if j=i then G a a-G a b else 0 := by
      by_cases e : j=i; · subst j; rw [diag]; simp
      rw [off _ _ (Ne.symm e)]; simp [e]
    have expand : R p=∑ i,∑ j,p i*p j*G i j := by
      dsimp only [R,G]; simp_rw [pow_two,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl
      intro i _; rw [sum_comm]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro y _; ring
    have row i : (∑ j,p i*p j*G i j)=p i*G a b+(p i)^2*(G a a-G a b) := by
      have term j : p i*p j*G i j=(p i*G a b)*p j+
          (if j=i then (p i)^2*(G a a-G a b) else 0) := by
        rw [gram i j]; by_cases eq : j=i
        · subst j; simp only [ite_true]; ring
        · simp only [ite_eq_right eq,add_zero]; ring
      simp_rw [term,sum_add_distrib,←mul_sum,unit.2]; simp
    rw [expand]; simp_rw [row,sum_add_distrib,←sum_mul,unit.2]; dsimp only [Q]; ring
  refine ⟨⟨?_,?_⟩,affine⟩
  · intro ranks
    have equal p q (lp : law p) (lq : law q) (eq : Q p=Q q) : R p=R q := le_antisymm
      ((ranks p q lp lq).mpr eq.le) ((ranks q p lq lp).mpr eq.ge)
    have diag i : G i i=G a a := by
      rw [←rp,←rp]; exact equal _ _ (lp i) (lp a) ((qp i).trans (qp a).symm)
    have z i j (ne : i≠j) := equal _ _ (lm i j) (lm a b) ((qm i j ne).trans (qm a b ab).symm)
    refine ⟨diag,fun i j ne => ?_,?_⟩
    · linarith only [rm i j,rm a b,diag i,diag j,diag b,z i j ne]
    · have less : R (mid a b)<R (point a) := lt_of_not_ge (fun bad => by
        have v := (ranks _ _ (lp a) (lm a b)).mp bad; rw [qp,qm _ _ ab] at v; norm_num at v)
      rw [rp] at less; linarith only [rm a b,diag b,less]
  · rintro ⟨diag,off,lt⟩ p q hp hq
    rw [affine diag off p hp,affine diag off q hq,add_le_add_iff_left,
      mul_le_mul_iff_right₀ (sub_pos.mpr lt)]

end MathlibExt.Probability
