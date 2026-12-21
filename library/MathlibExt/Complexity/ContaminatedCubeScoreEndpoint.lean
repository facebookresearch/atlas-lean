/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The sharp upper clean-score bound under contamination is attained by trimming at a tie.**
Let $p$ be observed masses on a finite cube, of total one, and let $0<h\le1$ be the retained
mass. A clean submass $q$ satisfies $0\le q\le p$ and sums to $h$. For any real score $s$
the largest retained score sum is the minimum over $t$ of $ht+\sum_x p_x(s_x-t)_+$.
There is a minimizing threshold $t$ such that a feasible $q$ maximizes the score sum if and
only if $q_x=p_x$ whenever $s_x>t$ and $q_x=0$ whenever $s_x<t$. On the ties $s_x=t$, any
allocation respecting the bounds and the remaining mass is optimal. Divide by $h$ for the
clean mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20 and Fact 1.21, p. 29, explain cube densities and
expectations of real tests. The exact upper endpoint of a clean expected score at prescribed
mixture contamination, its attained finite threshold form and the complete tie conditions are
proved here. -/
theorem contaminated_cube_score_endpoint {n : ℕ} (p s : BoolCube n → ℝ) (hp : ∀ x, 0 ≤ p x)
    (unit : (∑ x, p x) = 1) (h : ℝ) (pos : 0 < h) (cap : h ≤ 1) :
    let fits := fun q : BoolCube n → ℝ => (∀ x,0≤q x ∧ q x≤p x) ∧ (∑ x,q x)=h
    let val := fun q : BoolCube n → ℝ => ∑ x,q x*s x
    let D := fun t => h*t+∑ x,p x*max 0 (s x-t)
    ∃ t : ℝ,IsLeast (Set.range D) (D t) ∧ IsGreatest {v | ∃ q,fits q ∧ val q=v} (D t) ∧
      ∀ q,fits q → (val q=D t ↔ ∀ x,(t<s x → q x=p x) ∧ (s x<t → q x=0)) := by
  classical
  intro fits val D
  let G := fun t => ∑ x : BoolCube n with t<s x,p x
  let H := fun t => ∑ x : BoolCube n with t≤s x,p x
  let candidates := univ.filter fun x => h≤H (s x)
  obtain ⟨lo,_,bot⟩ := exists_min_image univ s univ_nonempty
  have enough : h≤H (s lo) := by
    have all : univ.filter (fun x => s lo≤s x)=univ := filter_eq_self.mpr bot
    simpa only [H,all,unit] using cap
  obtain ⟨y,hy,maxy⟩ := exists_max_image candidates s ⟨lo,mem_filter.mpr ⟨mem_univ _,enough⟩⟩
  let t := s y
  have upper : G t≤h := by
    let U := univ.filter fun x => t<s x
    by_cases ne : U.Nonempty
    · obtain ⟨z,hz,minz⟩ := exists_min_image U s ne
      have eq : U=univ.filter (fun x => s z≤s x) := by
        ext x; constructor
        · exact fun hx => mem_filter.mpr ⟨mem_univ _,minz x hx⟩
        · exact fun hx =>
            mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.trans_le (mem_filter.mp hx).2⟩
      change (∑ x∈U,p x)≤h; rw [eq]; by_contra! lt
      exact (mem_filter.mp hz).2.not_ge (maxy z (mem_filter.mpr ⟨mem_univ _,lt.le⟩))
    · change (∑ x∈U,p x)≤h; rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]; exact pos.le
  let M := ∑ x : BoolCube n with s x=t,p x
  have decomp : H t=G t+M := by
    dsimp only [H,G,M]; simp_rw [sum_filter]; rw [←sum_add_distrib]; apply sum_congr rfl
    intro x _; rcases lt_trichotomy (s x) t with l|e|g
    · simp [l.not_ge,l.not_gt,l.ne]
    · simp [e]
    · simp [g,g.le,g.ne']
  have room : h-G t≤M := by linarith only [decomp,(mem_filter.mp hy).2]
  have mpos : 0≤M := sum_nonneg fun x _ => hp x
  let α := (h-G t)/M
  have apos : 0≤α := div_nonneg (sub_nonneg.mpr upper) mpos
  have ale : α≤1 := by
    by_cases zero : M=0
    · simp [α,zero]
    · exact (div_le_one (lt_of_le_of_ne mpos (Ne.symm zero))).mpr room
  have fill : α*M=h-G t := by
    by_cases z : M=0
    · rw [z,mul_zero]; linarith only [upper,room,z]
    · exact div_mul_cancel₀ _ z
  let q := fun x => (if t<s x then p x else 0)+(if s x=t then α*p x else 0)
  have qfit : fits q := by
    constructor
    · intro x; rcases lt_trichotomy (s x) t with l|e|g
      · simp [q,l.ne,not_lt_of_gt l,hp]
      · simpa [q,e] using ⟨mul_nonneg apos (hp x),mul_le_of_le_one_left (hp x) ale⟩
      · simp [q,g,g.ne',hp]
    · dsimp only [q]; rw [sum_add_distrib,←sum_filter,←sum_filter,←mul_sum]
      change G t+α*M=h; rw [fill]; ring
  let slack := fun u (v : BoolCube n → ℝ) x => p x*max 0 (s x-u)-v x*(s x-u)
  have gap u v (hv : fits v) : D u-val v=∑ x,slack u v x := by
    dsimp only [D,val,slack]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hv.2]; ring
  have cell u v (hv : fits v) x : 0≤slack u v x := by
    dsimp only [slack]; by_cases le : u≤s x
    · rw [max_eq_right (sub_nonneg.mpr le)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hv.1 x).2) (sub_nonneg.mpr le)]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge le)),mul_zero,zero_sub]
      exact neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (hv.1 x).1 (sub_nonpos.mpr (le_of_not_ge le)))
  have equal v (hv : fits v) : val v=D t ↔ ∀ x,(t<s x → v x=p x) ∧ (s x<t → v x=0) := by
    rw [eq_comm,←sub_eq_zero,gap t v hv,sum_eq_zero_iff_of_nonneg (fun x _ => cell t v hv x)]
    simp only [mem_univ,true_implies]
    apply forall_congr'; intro x; dsimp only [slack]; rcases lt_trichotomy (s x) t with l|e|g
    · simp [l,not_lt_of_gt l,max_eq_left (sub_nonpos.mpr l.le),sub_ne_zero.mpr l.ne]
    · simp [e]
    · rw [max_eq_right (sub_nonneg.mpr g.le),←sub_mul]
      simp [g,not_lt_of_gt g,sub_ne_zero.mpr g.ne',sub_eq_zero,eq_comm]
  have att : val q=D t := (equal q qfit).mpr fun x =>
    ⟨fun g => by simp [q,g,g.ne'],fun l => by simp [q,l.ne,not_lt_of_gt l]⟩
  have weak u v (hv : fits v) : val v≤D u :=
    sub_nonneg.mp (gap u v hv ▸ sum_nonneg fun x _ => cell u v hv x)
  exact ⟨t,⟨⟨t,rfl⟩,fun _ ⟨u,e⟩ => e ▸ att ▸ weak u q qfit⟩,
    ⟨⟨q,qfit,att⟩,fun _ ⟨v,hv,e⟩ => e ▸ weak t v hv⟩,equal⟩

end BooleanCube
