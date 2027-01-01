/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

/-- **A repeated distance tie calibrates an unknown preference between two endpoints.**
Let $J$ reverse distance bins about the length of a known segment. Choose a common
landmark for two independent probes: use the left endpoint with probability $1/2<t<1$,
otherwise the right. The single-probe distance histogram is a mixture of $p$ and its
reversal. Only one more number is needed: the probability that the distances agree.
For a nonsymmetric $p$ these readings recover both $t$ and every source mass. The
result applies to any finite involution of bins, not just a line segment.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks about the squared-density expression for a
pair collision. The inversion of unknown endpoint orientation from a distance marginal and
repeated-probe collision is proved here. -/
theorem endpoint_landmark_repeat {I : Type*} [Fintype I] (J : Equiv.Perm I)
    (inv : ∀ i, J (J i) = i) (p : I → ℝ) (t : ℝ) (left : t ∈ Ioo (1 / 2 : ℝ) 1)
    (a : I) (asym : p a ≠ p (J a)) :
    let read := fun (p : I → ℝ) t i => t*p i+(1-t)*p (J i)
    let tie := fun (p : I → ℝ) t => ∑ i,(t*(p i)^2+(1-t)*(p (J i))^2)
    let h := read p t; let s := fun i => (h i+h (J i))/2; let d := fun i => (h i-h (J i))/2
    let Z := tie p t-(∑ i,(s i)^2); let k := sqrt ((∑ i,(d i)^2)/Z)
    0<Z ∧ k∈Ioo (0:ℝ) 1 ∧ (1+k)/2=t ∧ ∀ i,s i+d i/k=p i := by
  classical
  intro read tie h s d Z k
  let S := fun i => (p i+p (J i))/2; let D := fun i => (p i-p (J i))/2
  let g := 2*t-1; have pg : 0<g := by dsimp [g]; linarith only [left.1]
  have one i : s i=S i := by dsimp only [s,h,read,S]; rw [inv]; ring
  have two i : d i=g*D i := by dsimp only [d,h,read,g,D]; rw [inv]; ring
  have v : ∑ i,(p (J i))^2=∑ i,(p i)^2 := Equiv.sum_comp J (fun i => (p i)^2)
  have f : tie p t=∑ i,(p i)^2 := by
    dsimp only [tie]; rw [sum_add_distrib,←mul_sum,←mul_sum,v]; ring
  have point i : S i^2+D i^2=((p i)^2+(p (J i))^2)/2 := by dsimp only [S,D]; ring
  have e := sum_congr (s₁ := univ) rfl (fun i _ => point i)
  rw [sum_add_distrib,←sum_div,sum_add_distrib,v] at e
  have z : Z=∑ i,(D i)^2 := by dsimp only [Z]; simp_rw [one]; rw [f]; linarith only [e]
  have nz : D a≠0 := div_ne_zero (sub_ne_zero.mpr asym) (by norm_num)
  have pos : 0<Z := by
    rw [z]; exact sum_pos' (fun _ _ => sq_nonneg _) ⟨a,mem_univ _,sq_pos_of_ne_zero nz⟩
  have kk : k=g := by
    dsimp only [k]; simp_rw [two,mul_pow]
    rw [←mul_sum,←z,mul_div_cancel_right₀ _ pos.ne',sqrt_sq pg.le]
  rw [kk]; refine ⟨pos,⟨pg,by dsimp only [g]; linarith only [left.2]⟩,?_,?_⟩
  · dsimp only [g]; ring
  · intro i; rw [one,two]; field_simp [pg.ne']; dsimp only [S,D]; ring

end MathlibExt.Probability
