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

/-- **Two adjacent-bin ratios from short switch counts identify a stationary binary Markov chain.**
For windows of two and three consecutive edges, divide the exact probability of one fewer change
than the maximum by the probability of the maximum. Renormalizing the retained probabilities or
excluding all no-change cases does not affect these ratios. The two directional switch
probabilities, both strictly between zero and one, are identified up to exchange, without observing
either label by name.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.26, p. 214, describes independent coordinate refreshes on a
product alphabet. Identification from two short retained histograms of adjacent changes in a
stationary binary Markov chain is proved here. -/
theorem truncated_switch_count_inverse (a b A B : ℝ) (pa : a ∈ Set.Ioo (0 : ℝ) 1)
    (pb : b ∈ Set.Ioo (0 : ℝ) 1) (pA : A ∈ Set.Ioo (0 : ℝ) 1) (pB : B ∈ Set.Ioo (0 : ℝ) 1) :
    let rate := fun (a b : ℝ) (i : Bool) => if i then b else a
    let K := fun a b i j => if i=j then 1-rate a b i else rate a b i
    let π := fun (a b : ℝ) (i : Bool) => rate a b (!i)/(a+b)
    let d := fun (i j : Bool) => if i=j then 0 else (1:ℕ)
    let T := fun a b k => ∑ i,∑ j,∑ l,if d i j+d j l=k then π a b i*K a b i j*K a b j l else 0
    let U := fun a b k => ∑ i,∑ j,∑ l,∑ h,if d i j+d j l+d l h=k then
      π a b i*K a b i j*K a b j l*K a b l h else 0
    let R := fun a b => (T a b 1/T a b 2,U a b 2/U a b 3)
    R a b=R A B ↔ (a=A ∧ b=B) ∨ (a=B ∧ b=A) := by
  intro rate K π d T U R
  have form (x y : ℝ) (px : 0<x) (py : 0<y) :
      R x y=(4/(x+y)-2,(3-(x+y))*(x+y)/(2*x*y)-1) := by
    have nz := (add_pos px py).ne'
    have t1 : T x y 1=(x*y*(4-2*(x+y)))/(x+y) := by
      norm_num [T,d,π,K,rate,Fintype.sum_bool]; field_simp [nz]; ring
    have t2 : T x y 2=x*y := by norm_num [T,d,π,K,rate,Fintype.sum_bool]; field_simp [nz]
    have u2 : U x y 2=x*y*((3-(x+y))*(x+y)-2*x*y)/(x+y) := by
      norm_num [U,d,π,K,rate,Fintype.sum_bool]; field_simp [nz]; ring
    have u3 : U x y 3=2*x^2*y^2/(x+y) := by
      norm_num [U,d,π,K,rate,Fintype.sum_bool]; field_simp [nz]; ring
    dsimp only [R]; rw [t1,t2,u2,u3]; apply Prod.ext <;> dsimp <;> field_simp [nz,px.ne',py.ne']
  rw [form a b pa.1 pb.1,form A B pA.1 pB.1]; constructor
  · rintro eq; obtain ⟨u,v⟩ := Prod.mk.inj eq
    have z := (div_eq_div_iff (add_pos pa.1 pb.1).ne' (add_pos pA.1 pB.1).ne').mp
      (sub_left_inj.mp u)
    have s : a+b=A+B := by linarith only [z]
    have w := sub_left_inj.mp v; rw [←s] at w
    have c : 0<(3-(a+b))*(a+b) := mul_pos (by linarith only [pa.2,pb.2]) (add_pos pa.1 pb.1)
    have prod := (div_eq_div_iff (by have := pa.1; have := pb.1; positivity : 2*a*b≠0)
      (by have := pA.1; have := pB.1; positivity : 2*A*B≠0)).mp w
    have m := (mul_left_cancel₀ c.ne' prod).symm; have f : (a-A)*(a-B)=0 := by
      linear_combination a*s-m/2
    rcases mul_eq_zero.mp f with e|e
    · exact Or.inl ⟨sub_eq_zero.mp e,by linarith only [e,s]⟩
    · exact Or.inr ⟨sub_eq_zero.mp e,by linarith only [e,s]⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); · rfl
    congr 1 <;> ring_nf

end MathlibExt.Probability
