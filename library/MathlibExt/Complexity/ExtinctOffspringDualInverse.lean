/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Exactly two offspring laws can have a given subcritical histogram after extinction.**
The observed probabilities $h_i$ on counts $0,\ldots,N$ sum to one, have mean below one,
and put positive mass on at least one count of three or more. For a parent histogram $p$ and
extinction probability $q>0$, independent child lines give $h_i=p_iq^i/q$. There are
exactly two compatible normalized parents. One is $h$, with $q=1$; the other has mean
above one and $q=1/r$, where $r$ is the unique fixed point above one of the observed
generating function. In each case $q$ is the least nonnegative parent fixed point.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. The two-parent inverse for a subcritical finite offspring histogram after
conditioning on extinction is proved here. -/
theorem extinct_offspring_dual_inverse (N : ℕ) (h : Fin (N + 1) → ℝ) (hn : ∀ i, 0 ≤ h i)
    (unit : ∑ i, h i = 1) (subc : (∑ i, h i * (i : ℕ)) < 1) (j : Fin (N + 1))
    (big : 3 ≤ (j : ℕ)) (hj : 0 < h j) :
    let pg := fun (p : Fin (N + 1) → ℝ) (x : ℝ) => ∑ i,p i*x^(i:ℕ)
    let ext := fun p q => IsLeast {x : ℝ | 0≤x ∧ pg p x=x} q
    ∃ r>1, (∀ t>1, pg h t=t ↔ t=r) ∧
      let H := fun i : Fin (N + 1) => h i*r^(i:ℕ)/r
      (∑ i,H i)=1 ∧ 1<(∑ i,H i*(i:ℕ)) ∧
      ∀ p q,q∈Set.Ioc (0:ℝ) 1 → ((∑ i,p i)=1 ∧ (∀ i,h i=p i*q^(i:ℕ)/q) ∧ ext p q ↔
        (p=h ∧ q=1) ∨ (p=H ∧ q=1/r)) := by
  classical
  intro pg ext
  let K := fun (x : ℝ) => ∑ i,h i*(∑ k∈range (i:ℕ),x^k)
  have id x : pg h x-x=(x-1)*(K x-1) := by
    have localId i : h i*x^(i:ℕ)-h i=(x-1)*(h i*(∑ k∈range (i:ℕ),x^k)) := by
      linear_combination -h i*(geom_sum_mul x (i:ℕ))
    have s := sum_congr (s₁ := univ) rfl (fun i _ => localId i)
    simp only [sum_sub_distrib,←mul_sum,unit] at s; dsimp only [pg,K]; linarith only [s]
  have v1 : K 1<1 := by simpa [K] using subc
  have inc : StrictMonoOn K (Ici 0) := by
    intro x hx y hy xy
    have m (i : Fin (N + 1)) : (∑ k∈range (i:ℕ),x^k)≤∑ k∈range (i:ℕ),y^k :=
      sum_le_sum (fun k _ => pow_le_pow_left₀ hx xy.le k)
    apply sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (m i) (hn i))
    refine ⟨j,mem_univ _,mul_lt_mul_of_pos_left ?_ hj⟩
    exact sum_lt_sum (fun k _ => pow_le_pow_left₀ hx xy.le k) ⟨1,mem_range.mpr (by omega),by simpa⟩
  let T := 1+1/h j; have large : 1<T := by dsimp only [T]; linarith only [one_div_pos.mpr hj]
  have top : 1≤K T := by
    have ht : 0≤T := zero_le_one.trans large.le
    have v := single_le_sum (s := range (j:ℕ)) (fun k _ => pow_nonneg ht k)
      (show 1∈range (j:ℕ) from mem_range.mpr (by omega))
    have w : h j*(∑ k∈range (j:ℕ),T^k)≤K T :=
      single_le_sum (s := univ) (fun i _ => mul_nonneg (hn i)
      (sum_nonneg (s := range (i:ℕ)) (fun k _ => pow_nonneg ht k))) (mem_univ j)
    rw [pow_one] at v
    apply le_trans _ ((mul_le_mul_of_nonneg_left v hj.le).trans w)
    dsimp only [T]; field_simp [hj.ne']; nlinarith only [hj]
  obtain ⟨r,hr,root⟩ := intermediate_value_Icc large.le (f := K) (by dsimp only [K]; fun_prop)
    ⟨v1.le,top⟩
  have pr : 1<r := hr.1.lt_of_ne (by rintro rfl; linarith only [root,v1])
  have rp : 0<r := zero_lt_one.trans pr
  have fixed x (hx : 0≤x) : pg h x=x ↔ x=1 ∨ x=r := by
    rw [←sub_eq_zero,id,mul_eq_zero,sub_eq_zero,sub_eq_zero]; exact or_congr_right
      ⟨fun e => inc.injOn hx rp.le (e.trans root.symm),fun e => e ▸ root⟩
  refine ⟨r,pr,fun t pt => ?_,?_⟩
  · rw [fixed _ (zero_le_one.trans pt.le),or_iff_right pt.ne']
  · intro H
    have trans x : pg H x=pg h (r*x)/r := by
      dsimp only [pg,H]; rw [sum_div]; apply sum_congr rfl; intro i _; rw [mul_pow]; ring
    have fixH x (hx : 0≤x) : pg H x=x ↔ x=1/r ∨ x=1 := by
      rw [trans,div_eq_iff rp.ne',mul_comm x r,fixed _ (mul_nonneg rp.le hx)]
      constructor <;> rintro (e|e)
      · left; apply (eq_div_iff rp.ne').mpr; linarith only [e]
      · right; exact mul_left_cancel₀ rp.ne' (by simpa using e)
      · left; rw [e]; field_simp
      · right; simp [e]
    have qi : 1/r≤1 := (div_le_one rp).mpr pr.le
    have norm : (∑ i,H i)=1 := by simpa [pg] using (fixH 1 zero_le_one).mpr (Or.inr rfl)
    have pc : K r<(∑ i,H i*(i:ℕ)) := by
      have term i k (lt : k<(i:ℕ)) : r^k ≤ r^(i:ℕ)/r := by
        apply (le_div_iff₀ rp).mpr; rw [←pow_succ]; exact pow_le_pow_right₀ pr.le (by omega)
      have m (i : Fin (N + 1)) : (∑ k∈range (i:ℕ),r^k)≤(i:ℕ)*(r^(i:ℕ)/r) := by
        simpa using sum_le_sum (s := range (i:ℕ)) (fun k hk => term i k (mem_range.mp hk))
      have rewriteH i : H i*(i:ℕ)=h i*((i:ℕ)*(r^(i:ℕ)/r)) := by dsimp only [H]; ring
      apply sum_lt_sum (fun i _ =>
        (mul_le_mul_of_nonneg_left (m i) (hn i)).trans_eq (rewriteH i).symm)
      have strict : (∑ k∈range (j:ℕ),r^k)<(j:ℕ)*(r^(j:ℕ)/r) := by
        have v : (r^0:ℝ)<r^(j:ℕ)/r := (lt_div_iff₀ rp).mpr (by
          simpa using pow_lt_pow_right₀ pr (show 1<(j:ℕ) by omega))
        simpa using sum_lt_sum (s := range (j:ℕ)) (fun k hk => term j k (mem_range.mp hk))
          ⟨0,mem_range.mpr (by omega),v⟩
      exact ⟨j,mem_univ _,(mul_lt_mul_of_pos_left strict hj).trans_eq (rewriteH j).symm⟩
    have subFit : ext h 1 := by
      refine ⟨⟨zero_le_one,(fixed 1 zero_le_one).mpr (.inl rfl)⟩,?_⟩
      intro x hx; rcases (fixed x hx.1).mp hx.2 with e|e <;> rw [e]; exact pr.le
    have superFit : ext H (1/r) := by
      refine ⟨⟨(one_div_pos.mpr rp).le,(fixH _ (one_div_pos.mpr rp).le).mpr (.inl rfl)⟩,?_⟩
      intro x hx; rcases (fixH x hx.1).mp hx.2 with e|e <;> rw [e]; exact qi
    refine ⟨norm,root ▸ pc,?_⟩
    · intro p q hq; have qp := hq.1; constructor
      · rintro ⟨p1,data,_⟩
        have cell i : h i*(1/q)^(i:ℕ)=p i/q := by rw [data i,div_pow,one_pow]; field_simp
        have id : pg h (1/q)=1/q := by dsimp only [pg]; simp_rw [cell,←sum_div,p1]
        rcases (fixed _ (one_div_pos.mpr qp).le).mp id with e|e
        · have q1 : q=1 := by field_simp at e; linarith only [e]
          left; exact ⟨funext fun i => by simpa [q1] using (data i).symm,q1⟩
        · have qr : q=1/r := (eq_div_iff rp.ne').mpr (by field_simp at e; linarith only [e])
          right; refine ⟨funext fun i => ?_,qr⟩; have c := cell i
          rw [e,qr] at c; dsimp only [H]; field_simp [rp.ne'] at c ⊢; linarith only [c]
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact ⟨unit,by simp,subFit⟩
        · refine ⟨norm,fun i => ?_,superFit⟩; dsimp only [H]; rw [div_pow,one_pow]; field_simp

end MathlibExt.Probability
