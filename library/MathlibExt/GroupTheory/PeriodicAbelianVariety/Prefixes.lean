/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Torsion

/-! # Passing from arbitrarily long prefixes of tests to their simultaneous solution -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

variable {G H : Type} [Group G] [Group H]

/-- Substitute the given pair for the ordered basis of a free group of rank two. -/
@[expose] public def pairMap (x y : G) : FreeGroup (Fin 2) →* G :=
  FreeGroup.lift (Fin.cases x (fun _ => y))

/-- The first input is the image of the first generator. -/
public theorem pairMap_first (x y : G) : pairMap x y (.of 0) = x := by
  rw [pairMap, FreeGroup.lift_apply_of]; rfl

/-- The second input is the image of the second generator. -/
public theorem pairMap_second (x y : G) : pairMap x y (.of 1) = y := by
  rw [pairMap, FreeGroup.lift_apply_of]; rfl

/-- Postcomposing a substitution applies the homomorphism to its two inputs. -/
public theorem pairMap_after (f : G →* H) (x y : G) :
    f.comp (pairMap x y) = pairMap (f x) (f y) := by
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply, pairMap, pairMap, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

section Sequences

variable (A : ℕ → Type) [∀ n, Group (A n)]

private def endsAtOne : Subgroup (∀ n, A n) where
  carrier := {a | ∃ cutoff : ℕ, ∀ n ≥ cutoff, a n = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨i, ha⟩ ⟨j, hb⟩
    refine ⟨i + j, fun n hn => ?_⟩
    rw [Pi.mul_apply, ha n (by omega), hb n (by omega), mul_one]
  inv_mem' := by
    rintro a ⟨i, ha⟩
    exact ⟨i, fun n hn => by rw [Pi.inv_apply, ha n hn, inv_one]⟩

private instance normalEndsAtOne : (endsAtOne A).Normal where
  conj_mem := by
    rintro a ⟨i, ha⟩ u
    refine ⟨i, fun n hn => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, ha n hn, mul_one, mul_inv_cancel]

private def atIndex (j : ℕ) : (∀ n, A n) →* A j where
  toFun a := a j
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem survive (a b : ∀ n, A n) (hne : ∀ n, a n * b n ≠ b n * a n) :
    ∃ x y : (∀ n, A n) ⧸ endsAtOne A, x * y ≠ y * x := by
  let q := QuotientGroup.mk' (endsAtOne A)
  refine ⟨q a, q b, fun h => ?_⟩
  have eq : q ((a * b) * (b * a)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, h, mul_inv_cancel]
  have htail : (a * b) * (b * a)⁻¹ ∈ endsAtOne A := (QuotientGroup.eq_one_iff _).mp eq
  obtain ⟨n, hn⟩ := htail
  exact hne n (mul_inv_eq_one.mp (hn n le_rfl))

private theorem passed (w : FreeGroup (Fin 2)) (i : ℕ)
    (h : ∀ n ≥ i, ∀ x y : A n, pairMap x y w = 1)
    (x y : (∀ n, A n) ⧸ endsAtOne A) : pairMap x y w = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (endsAtOne A) x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (endsAtOne A) y
  rw [← pairMap_after, MonoidHom.comp_apply]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨i, fun n hn => ?_⟩
  change atIndex A n (pairMap a b w) = 1
  rw [← MonoidHom.comp_apply, pairMap_after]
  exact h n hn _ _

end Sequences

/-- Nonabelian models of all finite prefixes give a nonabelian model of all the tests. -/
public theorem model_of_prefixes (test : ℕ → Bool → FreeGroup (Fin 2))
    (models : ∀ n : ℕ, ∃ (A : Type) (_ : Group A),
      (∀ i ≤ n, ∀ s, ∀ x y : A, pairMap x y (test i s) = 1) ∧ ∃ x y : A, x * y ≠ y * x) :
    ∃ (A : Type) (_ : Group A), (∀ i s, ∀ x y : A, pairMap x y (test i s) = 1) ∧
      ∃ x y : A, x * y ≠ y * x := by
  choose A inst h using models
  choose a b hne using fun n => (h n).2
  refine ⟨(∀ n, A n) ⧸ endsAtOne A, inferInstance, ?_, survive A a b hne⟩
  exact fun i s => passed A (test i s) i fun n hn => (h n).1 i hn s

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
