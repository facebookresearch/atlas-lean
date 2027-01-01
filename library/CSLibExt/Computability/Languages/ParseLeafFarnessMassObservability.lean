/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Leaf potentials on a fixed weighted parse -/

@[expose] public section
namespace LeafFarness
open Finset

/-- **A branch charges its length when exactly one of the two leaves lies below it.**
With nonnegative lengths and strictly positive pendant lengths, taking one descendant
set at each non-root parse node gives the path-length metric on leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
binary parses. The weighted branch distance is local. Defined here. -/
def distance {I E : Type*} [DecidableEq I] [Fintype E] (below : E → Finset I) (w : E → ℚ)
    (i j : I) := ∑ e,if (i ∈ below e) = (j ∈ below e) then 0 else w e

/-- **Leaf-distance potentials distinguish terminal masses of known total on a fixed parse.**
Include each pendant branch with strictly positive length; other lengths may be
zero. The potential at a leaf sums its distances to all leaves against their masses.
The quadratic discrepancy from two equal-total mass tables equals minus twice the
sum of squared mass differences below branches, weighted by their lengths. Thus
even measurements taken only at leaves determine the masses. The formula also
applies when the supplied separating cuts are not nested.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the parse shape. The leaf-potential criterion is local. Proved here. -/
theorem observe {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] (D : E → Finset I)
    (w : E → ℚ) (pos : ∀ e, 0 ≤ w e) (tips : ∀ i, ∃ e, D e = {i} ∧ 0 < w e)
    (x y : I → ℚ) (mass : ∑ i, x i = ∑ i, y i) :
    let z := fun i => x i-y i
    let phi := fun (f : I → ℚ) i => ∑ j,distance D w i j*f j
    (∑ i,z i*(phi x i-phi y i)) = -2*∑ e,w e*(∑ i ∈ D e,z i)^2 ∧
      ((∀ i,phi x i=phi y i) ↔ x=y) := by
  classical
  intro z phi; have zero : ∑ i,z i=0 := by simpa [z,sum_sub_distrib] using sub_eq_zero.mpr mass
  let bit := fun e i => if i ∈ D e then (1 : ℚ) else 0
  have dist i j : distance D w i j=∑ e,w e*(bit e i+bit e j-2*bit e i*bit e j) := by
    apply sum_congr rfl; intro e _
    by_cases h : i ∈ D e <;> by_cases f : j ∈ D e <;> norm_num [bit,h,f]
  have submass e : (∑ i,bit e i*z i)=∑ i ∈ D e,z i := by
    simp [bit,ite_mul]
  have expand i : phi x i-phi y i=∑ e,w e*(1-2*bit e i)*(∑ j ∈ D e,z j) := by
    dsimp only [phi]; rw [←sum_sub_distrib]; simp_rw [←mul_sub,dist,sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro e _; change (∑ j,w e*(_+_-_*_*_)*z j)=_
    calc _ = ∑ j,((w e*bit e i)*z j+(w e*(1-2*bit e i))*(bit e j*z j)) := by
               apply sum_congr rfl; intro j _; ring
         _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum,zero,submass]; ring
  have form : (∑ i,z i*(phi x i-phi y i))= -2*∑ e,w e*(∑ i ∈ D e,z i)^2 := by
    let M := fun e => ∑ i ∈ D e,z i
    change (∑ i,z i*(phi x i-phi y i))= -2*∑ e,w e*(M e)^2
    change ∀ i,phi x i-phi y i=∑ e,w e*(1-2*bit e i)*M e at expand
    simp_rw [expand,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro e _
    let T := ∑ i ∈ D e,z i
    calc _ = ∑ i,((w e*T)*z i+(-2*w e*T)*(bit e i*z i)) := by
               apply sum_congr rfl; intro i _; dsimp [T]; ring
         _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum,zero,submass]; dsimp [T]; ring
  refine ⟨form,⟨?_,fun h i => by rw [h]⟩⟩
  intro eq; simp only [eq,sub_self,mul_zero,sum_const_zero] at form
  have nil : (∑ e,w e*(∑ i ∈ D e,z i)^2)=0 := by linarith
  have each := (sum_eq_zero_iff_of_nonneg (fun e _ => mul_nonneg (pos e) (sq_nonneg _))).mp nil
  funext i; obtain ⟨e,tip,pe⟩ := tips i; have h := each e (mem_univ _)
  rw [tip,sum_singleton] at h; have e := (mul_eq_zero.mp h).resolve_left pe.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)

end LeafFarness
