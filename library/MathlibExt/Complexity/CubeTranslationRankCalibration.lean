/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Randomizing inside tied translation ranks calibrates every requested rejection level.**
For a uniformly chosen cube site compare its score with the scores of all its translates,
counting shifts with multiplicity. Write $b,e$ for the fractions strictly better and tied.
At level $0\le a\le1$, rejecting with probability $\min(1,\max(0,(a-b)/e))$ has mean exactly
$a$. In contrast, rejecting only when the inclusive upper rank $b+e$ is at most $a$ has
mean at most $a$. The equal-score mass is always positive, including on a constant table.

Source: J. Hemerik and J. Goeman, *Exact testing with random permutations*, TEST 27 (2018),
§2.1, Theorem 1 and the randomized test after Proposition 1, which the paper credits to
Hoeffding (1952) (not read; unverified), for a finite group acting on data with invariant law;
here the group is the translations of the cube acting on a uniform site. -/
theorem cube_translation_rank_calibration {n : ℕ} (f : BoolCube n → ℝ) (a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    let B := fun x => 𝔼 z : BoolCube n,if f x<f (cubeMul z x) then (1:ℝ) else 0
    let E := fun x => 𝔼 z : BoolCube n,if f x=f (cubeMul z x) then (1:ℝ) else 0
    let test := fun x => min 1 (max 0 ((a-B x)/E x))
    (∀ x,0<E x) ∧ (𝔼 x,test x)=a ∧ (𝔼 x,if B x+E x≤a then (1:ℝ) else 0)≤a := by
  classical
  intro B E test
  let mass := fun (S : Finset (BoolCube n)) => (S.card:ℝ)/Fintype.card (BoolCube n)
  let high := fun x => univ.filter fun z => f x<f z
  let tie := fun x => univ.filter fun z => f x=f z
  let ge := fun x => univ.filter fun z => f x≤f z
  have frac (S : Finset (BoolCube n)) : (𝔼 z : BoolCube n,if z∈S then (1:ℝ) else 0)=mass S := by
    rw [expect_eq_sum_div_card]; simp [mass]
  have mono (S T : Finset (BoolCube n)) (h : S⊆T) : mass S≤mass T := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); exact_mod_cast card_le_card h
  have be x : B x=mass (high x) := by
    dsimp only [B]; rw [←frac]; simpa only [high,mem_filter,mem_univ,true_and] using
      expect_comp_cubeMul (fun z => if f x<f z then (1:ℝ) else 0) x
  have ee x : E x=mass (tie x) := by
    dsimp only [E]; rw [←frac]; simpa only [tie,mem_filter,mem_univ,true_and] using
      expect_comp_cubeMul (fun z => if f x=f z then (1:ℝ) else 0) x
  have tot x : B x+E x=mass (ge x) := by
    rw [be,ee,←frac,←frac,←frac,←expect_add_distrib]; apply expect_congr rfl; intro z _
    simp only [high,ge,tie,mem_filter,mem_univ,true_and]
    rcases lt_trichotomy (f x) (f z) with l|e|g
    · simp [l,l.ne,l.le]
    · simp [e]
    · simp [g.not_gt,g.ne.symm,g.not_ge]
  have positive x : 0<E x := by
    rw [ee]; apply div_pos _ (by exact_mod_cast Fintype.card_pos)
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,by simp [tie]⟩)
  let S := univ.filter fun x => a≤mass (ge x)
  have haveS : S.Nonempty := by
    obtain ⟨x,_,least⟩ := exists_min_image univ f univ_nonempty
    have all : ge x=univ := by ext k; simp [ge,least k (mem_univ _)]
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [all]; simpa [mass] using ha.2⟩⟩
  obtain ⟨u,hu,top⟩ := exists_max_image S f haveS
  have above : a≤B u+E u := (tot u).symm ▸ (mem_filter.mp hu).2
  have below : B u≤a := by
    by_contra! greater
    have existsH : (high u).Nonempty := by
      by_contra! h; rw [be,h] at greater; simp [mass] at greater
      linarith only [greater,ha.1]
    obtain ⟨j,hj,mj⟩ := exists_min_image (high u) f existsH
    have gt := (mem_filter.mp hj).2
    have eq : ge j=high u := by
      ext y; simp only [ge,high,mem_filter,mem_univ,true_and]
      exact ⟨gt.trans_le,fun e => mj y (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
    rw [be,←eq] at greater; exact gt.not_ge (top j (mem_filter.mpr ⟨mem_univ _,greater.le⟩))
  let γ := (a-B u)/E u
  have pn : 0≤γ := div_nonneg (sub_nonneg.mpr below) (positive u).le
  have one : γ≤1 := (div_le_one (positive u)).mpr (by linarith only [above])
  have score x : test x=(if f u<f x then (1:ℝ) else 0)+γ*(if f u=f x then 1 else 0) := by
    dsimp only [test]; rcases lt_trichotomy (f u) (f x) with gt|eq|lt
    · have h : ge x⊆high u := fun y hy =>
        mem_filter.mpr ⟨mem_univ _,gt.trans_le (mem_filter.mp hy).2⟩
      have le := mono _ _ h; rw [←tot,←be] at le
      have pass : 1≤(a-B x)/E x := (one_le_div (positive x)).mpr (by linarith only [le,below])
      simp [gt,gt.ne,max_eq_right (zero_le_one.trans pass),min_eq_left pass]
    · have b : B x=B u := by simp only [be,high,←eq]
      have e : E x=E u := by simp only [ee,tie,←eq]
      simp only [eq,lt_self_iff_false,ite_false,ite_true,zero_add,mul_one,b,e]
      change min 1 (max 0 γ)=γ; rw [max_eq_right pn,min_eq_right one]
    · have h : ge u⊆high x := fun y hy =>
        mem_filter.mpr ⟨mem_univ _,lt.trans_le (mem_filter.mp hy).2⟩
      have le := mono _ _ h; rw [←tot,←be] at le
      have fail : (a-B x)/E x≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [above,le])
        (positive x).le
      simp [lt.not_gt,lt.ne.symm,max_eq_left fail]
  have size : (𝔼 x,test x)=a := by
    simp_rw [score,expect_add_distrib,←mul_expect]
    have g : (𝔼 x,if f u<f x then (1:ℝ) else 0)=B u := by rw [be,←frac]; simp [high]
    have e : (𝔼 x,if f u=f x then (1:ℝ) else 0)=E u := by rw [ee,←frac]; simp [tie]
    rw [g,e]; dsimp only [γ]; field_simp [(positive u).ne']; ring
  refine ⟨positive,size,?_⟩; apply le_trans _ size.le; apply expect_le_expect; intro x _
  dsimp only [test]; split_ifs with yes
  · have h : 1≤(a-B x)/E x := (one_le_div (positive x)).mpr (by linarith only [yes])
    exact le_min le_rfl (h.trans (le_max_right ..))
  · exact le_min zero_le_one (le_max_left ..)

end BooleanCube
