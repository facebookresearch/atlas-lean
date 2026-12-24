/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Orbit averaging is the relative-entropy projection onto positive invariant densities.**
On a nonempty finite set with uniform reference, average a positive normalized density
under a finite group action. For every invariant competitor, its forward relative entropy
splits into the divergence to the average and the divergence from the average to the
competitor. The average is the unique minimizer, and the optimum equals the entropy gain.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.30, p. 39, introduces actions of coordinate permutations on
cube tables. The relative-entropy projection onto densities invariant under a finite group
action, with entropy excess and uniqueness for positive densities, is proved here; coordinate
relabeling on the cube is one instance. -/
theorem orbit_density_information_projection {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (p : X → ℝ) (pos : ∀ x, 0 < p x) (mass : (𝔼 x, p x) = 1) :
    let m := fun x => 𝔼 g : G,p (g • x)
    let ok := fun q : X → ℝ => (∀ x,0<q x) ∧ (𝔼 x,q x)=1 ∧ ∀ (g : G) x,q (g • x)=q x
    let D := fun (u v : X → ℝ) => 𝔼 x,u x*(log (u x)-log (v x))
    let H := fun u : X → ℝ => -(𝔼 x,u x*log (u x))
    ok m ∧ D p m=H m-H p ∧ ∀ q,ok q → D p q=D p m+D m q ∧ D p m≤D p q ∧ (D p q=D p m ↔ q=m) := by
  intro m ok D H
  have inv (g : G) x : m (g • x)=m x := by
    dsimp only [m]; simp_rw [←mul_smul]
    exact Fintype.expect_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  have dot (k : X → ℝ) (hk : ∀ (g : G) x,k (g • x)=k x) : (𝔼 x,m x*k x)=𝔼 x,p x*k x := by
    dsimp only [m]; simp_rw [expect_mul]; rw [expect_comm]
    have e (g : G) : (𝔼 x,p (g • x)*k x)=𝔼 x,p x*k x := by
      exact Fintype.expect_equiv (MulAction.toPerm g) _ _ (fun x => by simp [hk])
    simp_rw [e,Fintype.expect_const]
  have mp x : 0<m x := expect_pos (fun g _ => pos (g • x)) univ_nonempty
  have mm : (𝔼 x,m x)=1 := by have e := dot (fun _ => 1) (fun _ _ => rfl); simpa [mass] using e
  have logm := dot (fun x => log (m x)) (fun g x => by rw [inv])
  refine ⟨⟨mp,mm,inv⟩,?_,?_⟩
  · dsimp only [D,H]; simp_rw [mul_sub,expect_sub_distrib,←logm]; ring
  · intro q hq; obtain ⟨qp,qm,qi⟩ := hq
    have logq := dot (fun x => log (q x)) (fun g x => by rw [qi])
    have gap : D p q=D p m+D m q := by
      dsimp only [D]; simp_rw [mul_sub,expect_sub_distrib,logm,logq]; ring
    let b := fun x => m x*(log (m x)-log (q x))-m x+q x
    have sign x : 0≤b x ∧ (b x=0 ↔ q x=m x) := by
      by_cases eq : q x=m x
      · simp [b,eq]
      · have rat : q x/m x≠1 := by intro z; apply eq; exact (div_eq_one_iff_eq (mp x).ne').mp z
        have l := log_lt_sub_one_of_pos (div_pos (qp x) (mp x)) rat
        rw [log_div (qp x).ne' (mp x).ne'] at l
        have v := mul_lt_mul_of_pos_right l (mp x)
        rw [sub_mul,sub_mul,div_mul_cancel₀ _ (mp x).ne',one_mul] at v
        have pb : 0<b x := by dsimp only [b]; linarith only [v]
        simp [pb.le,pb.ne',eq]
    have id : (𝔼 x,b x)=D m q := by
      dsimp only [b,D]; rw [expect_add_distrib,expect_sub_distrib,mm,qm]; ring
    have nonneg : 0≤ D m q := id ▸ expect_nonneg (fun x _ => (sign x).1)
    refine ⟨gap,by linarith only [gap,nonneg],⟨?_,fun e => by rw [e]⟩⟩
    intro hit; have z : (𝔼 x,b x)=0 := by linarith only [gap,hit,id]
    funext x
    exact (sign x).2.mp ((expect_eq_zero_iff_of_nonneg (fun i _ => (sign i).1)).mp z x (mem_univ _))

end BooleanCube
