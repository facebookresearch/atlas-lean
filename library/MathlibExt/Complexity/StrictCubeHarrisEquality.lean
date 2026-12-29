/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Probability.CorrelationInequalities.FKG
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Increasing cube scores have zero covariance exactly when their active bits are disjoint.**
Call a bit active if changing only that bit can change the score at some site. Means and the
covariance are taken under the uniform distribution on the cube. For any bit, the covariance of two
increasing real scores is at least one quarter of the product of their mean increases from fixing
the bit low to fixing it high. A shared active bit makes the covariance nonzero; the two scores need
not change at the same site.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.8, p. 45, gives the coordinatewise monotonicity convention.
The shared-coordinate covariance lower bound and exact zero criterion are proved here. -/
theorem strict_cube_harris_equality {n : ℕ} (f g : BoolCube n → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    let fix := fun (h : BoolCube n → ℝ) i (v : Bool) x => h (Function.update x i v)
    let Δ := fun h i => (𝔼 x,fix h i true x)-(𝔼 x,fix h i false x)
    let active := fun (h : BoolCube n → ℝ) i => ∃ x,h (flipCoord x i)≠h x
    let cov := (𝔼 x,f x*g x)-(𝔼 x,f x)*(𝔼 x,g x)
    (∀ i,Δ f i*Δ g i/4≤cov) ∧ (cov=0 ↔ ∀ i,¬(active f i ∧ active g i)) := by
  classical
  intro fix Δ active cov
  have split (h : BoolCube n → ℝ) i : 2*(𝔼 x,h x)=(𝔼 x,fix h i true x)+(𝔼 x,fix h i false x) := by
    have pt x : h x+h (flipCoord x i)=fix h i true x+fix h i false x := by
      have eq : Function.update x i (x i)=x := Function.update_eq_self ..
      cases e : x i <;> simp only [fix,flipCoord,e,Bool.not_true,Bool.not_false] at * <;>
        rw [eq]; ring
    have eq := expect_congr (s := univ) rfl (fun x _ => pt x)
    rw [expect_add_distrib,expect_add_distrib,expect_comp_flipCoord] at eq; linarith only [eq]
  have assoc (u v : BoolCube n → ℝ) (mu : Monotone u) (mv : Monotone v) :
      (𝔼 x,u x)*(𝔼 x,v x)≤𝔼 x,u x*v x := by
    let w := fun _ : BoolCube n => ((Fintype.card (BoolCube n):ℝ))⁻¹
    have eq (h : BoolCube n → ℝ) : (∑ x,w x*h x)=𝔼 x,h x := by
      rw [Fintype.expect_eq_sum_div_card]; simp [w,←mul_sum,div_eq_inv_mul]
    have h := StatMech.fkg_inequality (π := w) (fun _ => by dsimp [w]; positivity)
      (by simp [w]) (fun _ _ => le_rfl) mu mv
    simpa only [eq] using h
  have mono (h : BoolCube n → ℝ) (incr : Monotone h) i b : Monotone (fix h i b) := by
    intro x y xy; apply incr; intro j; by_cases e : j=i <;> simp [Function.update,e,xy j]
  have bound i : Δ f i*Δ g i/4≤cov := by
    have a := assoc _ _ (mono f hf i false) (mono g hg i false)
    have b := assoc _ _ (mono f hf i true) (mono g hg i true)
    have c := split (fun x => f x*g x) i
    change 2*(𝔼 x,f x*g x)=(𝔼 x,fix f i true x*fix g i true x)
      +(𝔼 x,fix f i false x*fix g i false x) at c
    dsimp only [Δ,cov]
    rw [show (𝔼 x,f x)=((𝔼 x,fix f i true x)+(𝔼 x,fix f i false x))/2 by
        linarith only [split f i],
      show (𝔼 x,g x)=((𝔼 x,fix g i true x)+(𝔼 x,fix g i false x))/2 by
        linarith only [split g i]]
    linarith only [a,b,c]
  have nonzero (h : BoolCube n → ℝ) (incr : Monotone h) i (act : active h i) : 0<Δ h i := by
    have xy x : fix h i false x≤fix h i true x := by
      apply incr; intro j; by_cases e : j=i <;> simp [e,Function.update]
    obtain ⟨x,ne⟩ := act
    have neq : fix h i false x≠fix h i true x := by
      intro eq; apply ne; have self : Function.update x i (x i)=x := Function.update_eq_self ..
      dsimp only [fix] at eq
      cases e : x i <;> simp only [flipCoord,e,Bool.not_true,Bool.not_false] at * <;> grind
    dsimp only [Δ]; rw [←expect_sub_distrib]; apply expect_pos'
    · exact fun x _ => sub_nonneg.mpr (xy x)
    exact ⟨x,mem_univ _,sub_pos.mpr ((xy x).lt_of_ne neq)⟩
  refine ⟨bound,⟨?_,?_⟩⟩
  · intro z i ⟨a,b⟩; have h := bound i; rw [z] at h
    linarith only [mul_pos (nonzero f hf i a) (nonzero g hg i b),h]
  · intro separate
    have zero h i (off : ¬active h i) S (ins : i∈S) : boolFourierCoeff n h S=0 := by
      have eq : (fun x => h (flipCoord x i))=h := funext fun x => not_ne_iff.mp (fun e => off ⟨x,e⟩)
      have spec := boolFourierCoeff_comp_flipCoord h i S; rw [eq,ite_eq_left ins] at spec; linarith
    dsimp only [cov]; rw [expect_mul_eq_sum_boolFourierCoeff_mul,sum_eq_single ∅]
    · rw [←expect_eq_boolFourierCoeff_empty,←expect_eq_boolFourierCoeff_empty,sub_self]
    · intro S _ ne; obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
      by_cases af : active f i
      · rw [zero g i (fun ag => separate i ⟨af,ag⟩) S hi,mul_zero]
      · rw [zero f i af S hi,zero_mul]
    · simp

end BooleanCube
