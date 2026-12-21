/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductLowDegree
import Mathlib.Algebra.Ring.Int.Units
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# The prefix action in the integral sign cup

The group of integer units is the two-element group, with nonidentity element `s = -1`.
Its natural action on the integers is the sign representation. The one-cocycle `x` has
`x(1) = 0` and `x(s) = 1`. The actual graded cup at `(s,s)` has coordinate `-1`, whereas
omitting the prefix action gives `1`.

The degree-(1,1) bridge identifies the public cup class with this signed cocycle class.
That class is nonzero: a boundary vanishing at `(1,1)` has an even coordinate at `(s,s)`.
The coefficient ring is the integers throughout; no nonzero class or detector value is assumed.
-/

open CategoryTheory MonoidalCategory groupCohomology
open scoped TensorProduct

noncomputable section

namespace CupProductSignActionTests

private abbrev G := ℤˣ
private abbrev A : Rep ℤ G := Rep.of (Representation.ofDistribMulAction ℤ G ℤ)
private abbrev T : Rep ℤ G := A ⊗ A

private lemma minus_one_ne_one : (-1 : G) ≠ 1 := by
  intro h
  have hv := congrArg Units.val h
  norm_num at hv

private lemma action_apply (g : G) (n : ℤ) : A.ρ g n = (g : ℤ) * n := by
  change (Representation.ofDistribMulAction ℤ G ℤ) g n = (g : ℤ) * n
  rw [Representation.ofDistribMulAction_apply_apply]
  rfl

private def x : cocycles₁ A :=
  ⟨fun g => if g = 1 then (0 : ℤ) else (1 : ℤ),
    (mem_cocycles₁_iff _).2 (fun g h => by
      change (if g * h = 1 then (0 : ℤ) else (1 : ℤ)) =
        A.ρ g (if h = 1 then (0 : ℤ) else (1 : ℤ)) +
          (if g = 1 then (0 : ℤ) else (1 : ℤ))
      rw [action_apply]
      rcases Int.units_eq_one_or g with rfl | rfl <;>
        rcases Int.units_eq_one_or h with rfl | rfl <;>
          norm_num [minus_one_ne_one])⟩

private lemma x_one : x 1 = (0 : ℤ) := by
  change (if (1 : G) = 1 then (0 : ℤ) else (1 : ℤ)) = (0 : ℤ)
  rw [if_pos rfl]

private lemma x_generator : x (-1) = (1 : ℤ) := by
  change (if (-1 : G) = 1 then (0 : ℤ) else (1 : ℤ)) = (1 : ℤ)
  rw [if_neg minus_one_ne_one]

private def tensorCoordinate : T →ₗ[ℤ] ℤ := (TensorProduct.lid ℤ ℤ).toLinearMap
private def cross : cocycles₂ T := cupCocycleOneOne A A x x

private lemma cross_one : tensorCoordinate (cross (1, 1)) = 0 := by
  have h := congrArg tensorCoordinate (cupCocycleOneOne_apply A A x x 1 1)
  exact h.trans (by simp [x_one])

private lemma cross_generator : tensorCoordinate (cross (-1, -1)) = -1 := by
  have h := congrArg tensorCoordinate (cupCocycleOneOne_apply A A x x (-1) (-1))
  simp only [x_generator] at h
  rw [action_apply] at h
  exact h.trans (by
    change (TensorProduct.lid ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (-1 : ℤ)) = -1
    simp [smul_eq_mul])

private lemma tensor_action (g : G) (z : T) : T.ρ g z = z := by
  change TensorProduct.map (A.ρ g) (A.ρ g) z = z
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a b =>
      rw [TensorProduct.map_tmul, action_apply, action_apply]
      rcases Int.units_eq_one_or g with rfl | rfl <;>
        simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  | add z w hz hw => simp only [map_add, hz, hw]

private def xCochain : (inhomogeneousCochains A).X 1 := fun g => x (g 0)
private def generatorPair : Fin 2 → G := fun _ => -1

private abbrev gradedValue : ℤ :=
  tensorCoordinate
    ((((inhomogeneousCupPairing G ℤ A A).pair 1 1).hom
      (xCochain ⊗ₜ[ℤ] xCochain)) generatorPair)

private abbrev untwistedValue : ℤ := tensorCoordinate (x (-1) ⊗ₜ[ℤ] x (-1))

private lemma graded_value : gradedValue = -1 := by
  have h := inhomogeneousCupPairing_apply G ℤ A A 1 1 xCochain xCochain generatorPair
  have hc := congrArg tensorCoordinate h
  have hx : xCochain (fun i => generatorPair (Fin.castAdd 1 i)) = (1 : ℤ) := x_generator
  have hy : xCochain (fun i => generatorPair (Fin.natAdd 1 i)) = (1 : ℤ) := x_generator
  have hp : Fin.partialProd generatorPair (Fin.natAdd 1 (0 : Fin 2)) = (-1 : G) := by
    change Fin.partialProd generatorPair (0 : Fin 2).succ = (-1 : G)
    rw [Fin.partialProd_succ]
    change Fin.partialProd generatorPair 0 * (-1 : G) = (-1 : G)
    rw [Fin.partialProd_zero, one_mul]
  rw [hx, hy, hp, action_apply] at hc
  exact hc.trans (by
    change (TensorProduct.lid ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (-1 : ℤ)) = -1
    simp [smul_eq_mul])

private lemma untwisted_value : untwistedValue = 1 := by
  change tensorCoordinate (x (-1) ⊗ₜ[ℤ] x (-1)) = 1
  simp only [x_generator]
  change (TensorProduct.lid ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = 1
  simp [smul_eq_mul]

/-- The public cochain formula detects the sign action and rejects the untwisted value. -/
example : gradedValue = -1 ∧ untwistedValue = 1 ∧ gradedValue ≠ untwistedValue := by
  refine ⟨graded_value, untwisted_value, ?_⟩
  rw [graded_value, untwisted_value]
  norm_num

/-- The existing degree-(1,1) bridge applies to the integral sign representation. -/
example : (cup G ℤ A A 1 1).hom (H1π A x ⊗ₜ[ℤ] H1π A x) = H2π T cross :=
  cup_one_one_H1π A A x x

private lemma cross_class_nonzero : H2π T cross ≠ 0 := by
  intro hz
  obtain ⟨f, hf⟩ := (H2π_eq_zero_iff cross).1 hz
  have h_one : tensorCoordinate (f 1) = 0 := by
    have h := congrArg tensorCoordinate (congrFun hf (1, 1))
    change tensorCoordinate (T.ρ 1 (f 1) - f (1 * 1) + f 1) =
      tensorCoordinate (cross (1, 1)) at h
    rw [tensor_action, one_mul, map_add, map_sub, cross_one] at h
    simpa only [sub_self, zero_add] using h
  have h := congrArg tensorCoordinate (congrFun hf (-1, -1))
  change tensorCoordinate (T.ρ (-1) (f (-1)) - f ((-1) * (-1)) + f (-1)) =
    tensorCoordinate (cross (-1, -1)) at h
  rw [tensor_action, neg_mul_neg, one_mul, map_add, map_sub, cross_generator, h_one] at h
  omega

/-- The public graded cup of the sign one-cocycle with itself is a nonzero H² class. -/
example : (cup G ℤ A A 1 1).hom (H1π A x ⊗ₜ[ℤ] H1π A x) ≠ 0 := by
  rw [cup_one_one_H1π]
  exact cross_class_nonzero

end CupProductSignActionTests
