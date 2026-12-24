/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem powerGap (x y : ℝ) (px : 0 ≤ x) (py : 0 ≤ y) (mass : x + y = 1) (n : ℕ) :
    (1/2:ℝ)^n*(x^2+y^2)≤x^(n+2)+y^(n+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s : 0≤(x-y)*(x^(n+2)-y^(n+2)) := by
      rcases le_total x y with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ px h _))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ py h _))
    change (1/2:ℝ)^(n+1)*_≤x^(n+2+1)+y^(n+2+1)
    rw [pow_succ (1/2:ℝ) n,pow_succ x (n+2),pow_succ y (n+2)]
    nlinarith only [s,ih,show (x+y)*(x^(n+2)+y^(n+2))=x^(n+2)+y^(n+2) by rw [mass,one_mul]]

/-- **Nearly maximal dependence on the last reported name forces a nearly balanced pair.**
Draw independently from a nonnegative law of unit mass on a finite alphabet. After name
$i$ has been reported, draw until a different name appears, or until the fixed budget of
$n+2$ draws is exhausted; in the latter case keep the old name. Compare two distinct
starting names with masses $x\ge y$. Their next-report laws are at most $1-2(1/2)^{n+2}$
apart in total variation. The shortfall from this sharp bound is at least
$2(1/2)^n(x-1/2)^2+x(1-x-y)$. Equality with the sharp bound holds precisely when both
starting names have mass one half. Thus near equality controls both imbalance and the
mass outside the two names, even when there are many other possible reports.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent draws. The sharp memory
bound and the quantitative localization of near equality are proved here. -/
theorem bounded_repeat_memory_deficit {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (nn : ∀ i, 0 ≤ p i) (pm : ∑ i, p i = 1) (n : ℕ) (i j : I) (ne : i ≠ j) (order : p j ≤ p i) :
    let m := n+2; let G := fun x : ℝ => ∑ k∈range m,x^k
    let row := fun a b => if a=b then (p a)^m else p b*G (p a)
    let TV := (∑ b,|row i b-row j b|)/2; let C := 1-2*(1/2:ℝ)^m
    TV=p i*G (p j)-(p i)^m ∧
      2*(1/2:ℝ)^n*(p i-1/2)^2+p i*(1-p i-p j)≤C-TV ∧
      (TV=C ↔ p i=1/2 ∧ p j=1/2) := by
  intro m G row TV C
  have one a : p a≤1 := pm ▸ single_le_sum (fun b (_ : b∈Finset.univ) => nn b) (mem_univ a)
  have two : p i+p j≤1 := by
    rw [←pm,←sum_pair ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => nn b)
  have gpos x (h : 0≤x) : 1≤G x := by
    have q := single_le_sum (s:=range m) (f:=fun k => x^k)
      (fun k _ => pow_nonneg h k) (show 0∈range m by dsimp only [m]; simp)
    simpa only [pow_zero] using q
  have gm (x y : ℝ) (px : 0≤x) (le : x≤y) : G x≤G y :=
    sum_le_sum (fun k _ => pow_le_pow_left₀ px le k)
  have diag a : (p a)^m≤p a := by
    change (p a)^(n+1+1)≤_; rw [pow_succ]
    exact mul_le_of_le_one_left (nn a) (pow_le_one₀ (nn a) (one a))
  have rs a : (∑ b,row a b)=1 := by
    have equal b : row a b=p b*G (p a)+(if a=b then (p a)^m-p a*G (p a) else 0) := by
      by_cases h : a=b <;> simp [row,h]
    simp_rw [equal]; rw [sum_add_distrib,←sum_mul,pm,one_mul]
    simp only [sum_ite_eq,mem_univ,ite_true]
    have g := geom_sum_mul (p a) m; dsimp only [G]; linarith only [g]
  have neg : row i i≤row j i := by
    simp only [row,ite_true,ite_eq_right ne.symm]
    exact (diag i).trans (le_mul_of_one_le_right (nn i) (gpos _ (nn j)))
  have pos b (h : b≠i) : row j b≤row i b := by
    by_cases e : b=j
    · subst b; simp only [row,ite_true,ite_eq_right ne]
      exact (diag j).trans (le_mul_of_one_le_right (nn j) (gpos _ (nn i)))
    · simp only [row,ite_eq_right (Ne.symm e),ite_eq_right h.symm]
      exact mul_le_mul_of_nonneg_left (gm _ _ (nn j) order) (nn b)
  have absrow b : |row i b-row j b|=(row i b-row j b)+
      (if i=b then 2*(row j i-row i i) else 0) := by
    by_cases h : i=b
    · subst b; rw [abs_of_nonpos (sub_nonpos.mpr neg)]; simp; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (pos b (Ne.symm h)))]; simp [h]
  have tv : TV=p i*G (p j)-(p i)^m := by
    dsimp only [TV]; simp_rw [absrow]; rw [sum_add_distrib,sum_sub_distrib,rs,rs];
    simp [row,ne.symm]
  let x := p i; let y := p j; let q := 1-x
  have pq : 0≤q := sub_nonneg.mpr (one i)
  have yq : y≤q := by dsimp only [y,q,x]; linarith only [two]
  have ss : ∑ k∈range m,((q^k)-(y^k))=G q-G y := sum_sub_distrib _ _
  have inc : q-y≤G q-G y := by
    have h := single_le_sum (s:=range m) (f:=fun k => q^k-y^k)
      (fun k _ => sub_nonneg.mpr (pow_le_pow_left₀ (nn j) yq k))
      (show 1∈range m by dsimp only [m]; simp)
    simpa only [pow_one,ss] using h
  have g : x*G q=1-q^m := by
    have h := geom_sum_mul q m; dsimp only [q] at h ⊢; dsimp only [G]; linear_combination -h
  have curve := powerGap x q (nn i) pq (by dsimp only [q]; ring) n
  have gap : 2*(1/2:ℝ)^n*(x-1/2)^2+x*(1-x-y)≤C-TV := by
    have e : (1/2:ℝ)^n*(x^2+q^2)=2*(1/2:ℝ)^m+2*(1/2:ℝ)^n*(x-1/2)^2 := by
      dsimp only [q,m]; rw [pow_add]; ring
    change _≤x^m+q^m at curve; change TV=x*G y-x^m at tv
    have h := mul_nonneg (nn i) (sub_nonneg.mpr inc)
    dsimp only [C]; dsimp only [q] at h g curve; dsimp only [q] at e
    linarith only [g,tv,curve,e,h]
  refine ⟨tv,gap,?_⟩; constructor
  · intro same; have z : 0≤x*(1-x-y) := mul_nonneg (nn i) (by dsimp only [x,y]; linarith only [two])
    have a : x=1/2 := by
      by_contra bad; nlinarith only [gap,same,z,mul_pos (show 0<2*(1/2:ℝ)^n by positivity)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))]
    exact ⟨a,by change y=1/2; rw [a] at gap z; nlinarith only [gap,z,same]⟩
  · rintro ⟨a,b⟩; have eq : q=p j := by dsimp only [q,x]; rw [a,b]; ring
    rw [eq] at g; dsimp only [x] at g; rw [tv]; dsimp only [C]; rw [g,b,a]; ring

end MathlibExt.Probability
