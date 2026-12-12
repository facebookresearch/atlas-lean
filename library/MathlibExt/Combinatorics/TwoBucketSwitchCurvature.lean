/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.Combinatorics.SimpleGraph.SymmetricEdgePolytope
import Mathlib.Tactic

/-!
# Curvature of two-choice directory switches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash buckets and collisions, pp. 66–67; §3.6, second frequency moment, pp. 75–76. Vadhan
studies bucket collisions and the second frequency moment. The switch curvature, orientation
criterion and star obstruction are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.TwoBucketSwitchCurvature
open Finset
open SimpleGraph.SymmetricEdgePolytope (edgeVector)
variable {B : Type*} [DecidableEq B]

/-- **Distinct switch sources and destinations characterize diminishing returns.**
For positive weighted keys assume each old and alternate address differ. At arbitrary
background loads, the mixed change in squared load from switching two keys is independent
of the background. All these mixed changes are nonpositive iff the sources are pairwise
distinct and the destinations are pairwise distinct. Even reversing individual moves
cannot achieve this on a three-edge star.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash buckets and collisions, pp. 66–67; §3.6, second frequency moment, pp. 75–76. Vadhan
studies bucket equality and squared frequency totals. The two-switch criterion and obstruction
under arbitrary orientations are proved here. -/
theorem criterion [Fintype B] {I : Type*} (s d : I → B) (w : I → ℝ) (pos : ∀ i, 0 < w i)
    (move : ∀ i, s i ≠ d i) :
    let E := fun (l : B → ℝ) ↦ ∑ k,(l k)^2
    let u := fun i k ↦ w i*edgeVector (d i) (s i) k
    let mixed := fun (l : B → ℝ) i j ↦ E (fun k ↦ l k+u i k+u j k)-E (fun k ↦ l k+u i k)-
      E (fun k ↦ l k+u j k)+E l
    (∀ l i j,mixed l i j=2*w i*w j*(edgeVector (d j) (s j) (d i)-edgeVector (d j) (s j) (s i))) ∧
      ((∀ l i j,i≠j → mixed l i j ≤ 0) ↔ Function.Injective s ∧ Function.Injective d) ∧
      (∀ flip : Fin 3 → Bool,let src := fun i ↦ if flip i then (i.val+1) else 0
                            let dst := fun i ↦ if flip i then 0 else (i.val+1)
                            ¬(Function.Injective src ∧ Function.Injective dst)) := by
  classical
  intro E u mixed
  have dot (f : B → ℝ) a b : (∑ k,edgeVector b a k*f k)=f b-f a := by
    simp [edgeVector,Pi.single_apply,sub_mul,ite_mul,sum_sub_distrib]
  have value l i j : mixed l i j=2*w i*w j*
      (edgeVector (d j) (s j) (d i)-edgeVector (d j) (s j) (s i)) := by
    dsimp only [mixed,E]; rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← dot]
    rw [mul_sum]; apply sum_congr rfl; intro k _; dsimp [u]; ring
  have sign l i j : mixed l i j ≤ 0 ↔ s i≠s j ∧ d i≠d j := by
    rw [value]; have pp : 0 < 2*w i*w j := by have a := pos i; have b := pos j; positivity
    rw [show ∀ z : ℝ,2*w i*w j*z ≤ 0 ↔ z ≤ 0 from fun z ↦ by
      simpa using (mul_le_mul_iff_right₀ pp : 2*w i*w j*z ≤ 2*w i*w j*0 ↔ z ≤ 0)]
    simp only [edgeVector, Pi.sub_apply, Pi.single_apply]
    have h := move i; have k := move j; split_ifs <;> norm_num <;> grind
  refine ⟨value,⟨?_,?_⟩,?_⟩
  · intro h; constructor
    · intro i j eq; by_contra ne; exact ((sign (fun _ ↦ 0) i j).mp (h _ i j ne)).1 eq
    · intro i j eq; by_contra ne; exact ((sign (fun _ ↦ 0) i j).mp (h _ i j ne)).2 eq
  · rintro ⟨a,b⟩ l i j ne; exact (sign l i j).mpr ⟨fun e ↦ ne (a e),fun e ↦ ne (b e)⟩
  · intro flip src dst both
    have bit (i j : Fin 3) (eq : flip i=flip j) : i=j := by
      cases h : flip j
      · apply both.1; simp [src,eq,h]
      · apply both.2; simp [dst,eq,h]
    have h₁ : flip 0≠flip 1 := fun e ↦ (by decide : (0:Fin 3)≠1) (bit 0 1 e)
    have h₂ : flip 1≠flip 2 := fun e ↦ (by decide : (1:Fin 3)≠2) (bit 1 2 e)
    have h₃ : flip 0≠flip 2 := fun e ↦ (by decide : (0:Fin 3)≠2) (bit 0 2 e)
    cases x : flip 0 <;> cases y : flip 1 <;> cases z : flip 2 <;> simp_all

end MathlibExt.Combinatorics.TwoBucketSwitchCurvature
