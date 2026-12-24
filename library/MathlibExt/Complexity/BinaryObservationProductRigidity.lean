/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **For strictly positive product weights, only constants and signed coordinates preserve
product structure after a binary observation.**
Give each input bit two strictly positive weights and multiply them to weight input strings.
For a deterministic Boolean observation, restrict this table to either observed value by
setting its other cells to zero. Both restricted tables are products of nonnegative bit
factors up to an overall nonnegative scalar exactly when the observation is constant, a bit,
or its negation. For normalized input this is independence of the bits conditional on each
positive-probability observation; the scalar also allows an empty fiber.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product probability spaces. The
one-bit observation rigidity characterization is proved here. -/
theorem binary_observation_product_rigidity {n : ℕ} (f : BoolCube n → Bool)
    (w : Fin n → Bool → ℝ) (pos : ∀ i b, 0 < w i b) :
    let m := fun x : BoolCube n => ∏ i,w i (x i)
    let split := fun b => ∃ (s : ℝ) (g : Fin n → Bool → ℝ),0≤s ∧ (∀ i v,0≤g i v) ∧
      ∀ x,(if f x=b then m x else 0)=s*∏ i,g i (x i)
    (∀ b,split b) ↔ (∃ b,∀ x,f x=b) ∨ (∃ i v,∀ x,f x=decide (x i=v)) := by
  classical
  intro m split; constructor
  · intro law; by_cases const : ∃ b,∀ x,f x=b
    · exact Or.inl const
    right
    have bnot (a b : Bool) (h : a≠b) : a= !b := by cases a <;> cases b <;> simp_all
    have hit b : ∃ x,f x=b := by
      by_contra! h; apply const; refine ⟨!b,fun x => ?_⟩; exact bnot _ _ (h x)
    have rect b x (each : ∀ i,∃ y,f y=b ∧ y i=x i) : f x=b := by
      obtain ⟨s,g,ns,pg,eq⟩ := law b
      have positive y (fy : f y=b) : 0<s*∏ i,g i (y i) := by
        rw [←eq,ite_eq_left fy]; exact prod_pos fun i _ => pos i _
      obtain ⟨y,hy⟩ := hit b
      have ps : 0<s := lt_of_le_of_ne ns (fun e => by
        have z := positive y hy; rw [←e,zero_mul] at z; exact z.false)
      have all i : g i (x i)≠0 := by
        obtain ⟨v,hv,iv⟩ := each i; rw [←iv]; intro zero
        have z := positive v hv; rw [prod_eq_zero (mem_univ i) zero,mul_zero] at z; exact z.false
      by_contra ne; have z := eq x; rw [ite_eq_right ne] at z
      exact (mul_ne_zero ps.ne' (prod_ne_zero_iff.mpr (fun i _ => all i))) z.symm
    have dis : ∃ i : Fin n,¬∃ v : Bool,(∃ x,f x=false ∧ x i=v) ∧ (∃ x,f x=true ∧ x i=v) := by
      by_contra notEx
      have h (i : Fin n) : ∃ v : Bool,(∃ x,f x=false ∧ x i=v) ∧ (∃ x,f x=true ∧ x i=v) :=
        Classical.byContradiction (fun bad => notEx ⟨i,bad⟩)
      choose x hx using h; have a := rect false x (fun i => (hx i).1)
      have b := rect true x (fun i => (hx i).2); exact Bool.noConfusion (a.symm.trans b)
    obtain ⟨i,separate⟩ := dis; obtain ⟨x,hx⟩ := hit true
    obtain ⟨y,hy⟩ := hit false; have ne : y i≠x i := fun e => separate ⟨_,⟨y,hy,e⟩,x,hx,rfl⟩
    refine ⟨i,x i,?_⟩; intro z; cases h : f z with
    | false => simp [show z i≠x i from fun e => separate ⟨_,⟨z,h,e⟩,x,hx,rfl⟩]
    | true => have d : z i≠y i := fun e => separate ⟨_,⟨y,hy,rfl⟩,z,h,e⟩
              have eq := (bnot _ _ d).trans (bnot _ _ ne.symm).symm
              simp [eq]
  · rintro (⟨v,c⟩|⟨j,v,c⟩) b
    · refine ⟨if v=b then 1 else 0,w,by split <;> norm_num,fun i t => (pos i t).le,?_⟩
      intro x; rw [c]; by_cases eq : v=b <;> simp [eq,m]
    · let g := fun i u => if i=j ∧ decide (u=v)≠b then 0 else w i u
      refine ⟨1,g,zero_le_one,fun i t => by
        dsimp only [g]; split <;> first | exact le_rfl | exact (pos ..).le,?_⟩
      intro x; rw [c,one_mul]; by_cases eq : decide (x j=v)=b
      · rw [ite_eq_left eq]; apply prod_congr rfl; intro i _; by_cases h : i=j <;> simp [g,h,eq]
      · rw [ite_eq_right eq]; exact (prod_eq_zero (mem_univ j) (by simp [g,eq])).symm

end BooleanCube
