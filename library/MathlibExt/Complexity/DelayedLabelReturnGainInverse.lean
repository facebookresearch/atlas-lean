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
open Finset Set
open scoped BigOperators

/-- **Delayed anonymous returns reveal an unobserved refresh probability and recorder gain.**
Each tick independently refreshes a stationary label with probability $0<s\le1$, redrawing
independently from the stationary law with each label of hazard $z$ having mass $z/s$; otherwise
the label is retained. Discard immediate returns to the initial label, then record the
unnormalized first-return masses at times $k+2$, multiplied by one positive common gain, without
naming the initial label. On a finite grid of distinct hit hazards in $(0,1)$, with alphabet
size $N>1$, the first grid-size many delayed-return bins suffice to recover the refresh
probability, the gain and all multiplicities when the alphabet size is known. Without that size
even two strictly positive hazard levels can hide different populations at *every* delay. The
algebraic fit below is wider than this probability model: its multiplicities are nonnegative
reals and it allows $s>1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent redraws of a finite label.
The calibration from the delayed return spectrum is proved here. -/
theorem delayed_label_return_gain_inverse {I : Type*} [Fintype I] (z : I → ℝ)
    (hz : ∀ i, z i ∈ Ioo (0 : ℝ) 1) (sep : Function.Injective z) (N : ℝ) (two : 1 < N) :
    let fit := fun (m : I → ℝ) s => (∀ i,0≤m i) ∧ (∑ i,m i)=N ∧ (∑ i,m i*z i)=s ∧
      0<s ∧ ∀ i,0<m i → z i<s
    let amp := fun m s g i => g*m i*(z i)^2*(1-z i/s)
    let R := fun m s g (k : ℕ) => ∑ i,amp m s g i*(1-z i)^k
    ∀ m M s S g G,fit m s → fit M S → 0<g → 0<G →
      ((∀ k<Fintype.card I,R m s g k=R M S G k) ↔ m=M ∧ s=S ∧ g=G) := by
  classical
  intro fit amp R m M s S g G ok OK pg pG; constructor
  · intro eq; let d := fun i => amp m s g i-amp M S G i
    let b := fun i => 1-z i
    have moment k (le : k<Fintype.card I) : (∑ i,d i*(b i)^k)=0 := by
      dsimp only [d,b]; simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr (eq k le)
    have iso (J : Finset I) k (le : k+J.card<Fintype.card I) :
        (∑ i,d i*(b i)^k*(∏ j∈J,(b i-b j)))=0 := by
      induction J using Finset.induction_on generalizing k with
      | empty => simpa using moment _ (by simpa using le)
      | insert x J nx ih =>
        rw [card_insert_of_notMem nx] at le; simp_rw [prod_insert nx]
        have id i : d i*(b i)^k*((b i-b x)*∏ j∈J,(b i-b j))=
            d i*(b i)^(k+1)*(∏ j∈J,(b i-b j))-b x*(d i*(b i)^k*(∏ j∈J,(b i-b j))) := by
          rw [pow_succ]; ring
        simp_rw [id]; rw [sum_sub_distrib,←mul_sum,ih _ (by omega),ih _ (by omega)]; ring
    have same i : g*m i*(1-z i/s)=G*M i*(1-z i/S) := by
      let J := (univ : Finset I).erase i; have c : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      have h := iso J 0 (by simp [J]; omega)
      rw [sum_eq_single i (fun j _ ne => by
        rw [prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩) (sub_self _),mul_zero]) (by simp),
          pow_zero,mul_one] at h
      have nj : (∏ j∈J,(b i-b j))≠0 := prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (by
        intro e; apply (mem_erase.mp hj).1; apply sep; dsimp only [b] at e; linarith only [e])
      have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right nj); dsimp only [amp] at e
      apply mul_right_cancel₀ (sq_pos_of_pos (hz i).1).ne'; linear_combination e
    have total v t g (ok : fit v t) : (∑ i,g*v i*(1-z i/t))=g*(N-1) := by
      have id i : g*v i*(1-z i/t)=g*v i-g*(v i*z i)/t := by ring
      simp_rw [id,sum_sub_distrib,←sum_div,←mul_sum,ok.2.1,ok.2.2.1]; field_simp [ok.2.2.2.1.ne']
    have geq := mul_right_cancel₀ (sub_pos.mpr two).ne' (show g*(N-1)=G*(N-1) by
      rw [←total m s g ok,←total M S G OK]; exact sum_congr rfl fun i _ => same i)
    subst G; have rel i : m i*(1-z i/s)=M i*(1-z i/S) := by
      apply mul_left_cancel₀ pg.ne'; linear_combination same i
    have le (v V : I → ℝ) a A (h : fit v a) (H : fit V A)
        (eq : ∀ i,v i*(1-z i/a)=V i*(1-z i/A)) : A≤a := by
      by_contra! lt; have comp i (pos : 0<v i) : V i<v i := by
        have live := h.2.2.2.2 i pos; have zpos := (hz i).1
        have diff := div_lt_div_of_pos_left zpos h.2.2.2.1 lt
        have den : 0<1-z i/A := sub_pos.mpr ((div_lt_one H.2.2.2.1).mpr (live.trans lt))
        apply (mul_lt_mul_iff_left₀ den).mp; rw [←eq]
        exact mul_lt_mul_of_pos_left (by linarith only [diff]) pos
      have weak i : V i≤v i := by
        by_cases z0 : v i=0
        · rw [z0]; by_contra! pos; have e := eq i; rw [z0,zero_mul] at e
          exact (mul_pos pos (sub_pos.mpr ((div_lt_one H.2.2.2.1).mpr
            (H.2.2.2.2 i pos)))).ne' e.symm
        · exact (comp _ (lt_of_le_of_ne (h.1 _) (Ne.symm z0))).le
      have live : ∃ i,0<v i := by
        by_contra! all; have z := sum_eq_zero (s := univ) fun i _ => le_antisymm (all i) (h.1 i)
        rw [h.2.1] at z; linarith only [z,two]
      obtain ⟨i,hi⟩ := live
      have e := sum_lt_sum (s := univ) (fun i _ => weak i) ⟨i,mem_univ _,comp i hi⟩
      rw [h.2.1,H.2.1] at e; exact e.false
    have eqS := le_antisymm (le M m S s OK ok (fun i => (rel i).symm)) (le m M s S ok OK rel)
    subst S; refine ⟨?_,rfl,rfl⟩; funext i
    by_cases h : m i=0 ∧ M i=0
    · rw [h.1,h.2]
    have pred : z i<s := by by_cases z0 : m i=0
                            · exact OK.2.2.2.2 i (lt_of_le_of_ne (OK.1 _) (fun e => h ⟨z0,e.symm⟩))
                            · exact ok.2.2.2.2 i (lt_of_le_of_ne (ok.1 _) (Ne.symm z0))
    exact mul_right_cancel₀ (sub_pos.mpr ((div_lt_one ok.2.2.2.1).mpr pred)).ne' (rel i)
  · rintro ⟨rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.Probability
