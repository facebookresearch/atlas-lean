/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.GradedIsomorphism

/-!
# Lifting homogeneous maps and finding primitives in the kernel

Surjectivity in each degree and exactness of the kernel allow a lift of a cocycle to be
corrected to a closed lift. Both properties are invariant under homogeneous isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
namespace MathlibExt.DGPerfectExtension
universe u v
variable {k : Type u} [CommRing k] {E : Type v} [DGCategory k E]

/-- Postcompose a homogeneous map with a degree-zero map. -/
abbrev post {X Y Z : E} {n : ℤ} (a : DGHom k n X Y) (b : DGHom k 0 Y Z) :=
  dgComp k a b (add_zero n)
/-- Precompose a homogeneous map with a degree-zero map. -/
abbrev pre {X Y Z : E} {n : ℤ} (a : DGHom k 0 X Y) (b : DGHom k n Y Z) :=
  dgComp k a b (zero_add n)

/-- Maps out of this object lift degreewise, and every cocycle in the kernel bounds there. -/
structure LiftsAt (X : E) {A B : E} (f : DGHom k 0 A B) : Prop where
  /-- Each homogeneous map to the codomain lifts in its own degree. -/
  onto : ∀ n (b : DGHom k n X B), ∃ a : DGHom k n X A, post a f = b
  /-- A closed homogeneous map in the kernel has a primitive also in the kernel. -/
  primitive : ∀ i j : ℤ, i + 1 = j → ∀ b : DGHom k j X A, post b f = 0 →
    dgDifferential k j b = 0 → ∃ a : DGHom k i X A, post a f = 0 ∧ (dgHomComplex k X A).d i j a = b

namespace LiftsAt
variable {A B X Y : E} {p q : ℤ} {f : DGHom k 0 A B}

/-- The graded lifting criterion is invariant under closed homogeneous isomorphisms. -/
theorem ofGrIso (e : GrIso (k := k) X Y p q) (h : LiftsAt X f) : LiftsAt Y f := by
  have hpq := e.degree
  constructor
  · intro n b
    obtain ⟨a, ha⟩ := h.onto _ (dgComp k e.hom b rfl)
    refine ⟨dgComp k e.inv a (show q + (p + n) = n by omega), ?_⟩
    exact (dgComp_assoc k e.inv a f (by omega) (add_zero _) (by omega)).trans
      ((congrArg (fun t : DGHom k (p + n) X B => dgComp k e.inv t (by omega)) ha).trans
        (e.symm.cancel b rfl))
  · intro i j hij b hb hd
    let u := dgComp k e.hom b rfl
    have hu : post u f = 0 := by
      unfold u post
      rw [dgComp_assoc k e.hom b f rfl (add_zero j) (add_zero _), show dgComp k b f
        (add_zero j) = 0 from hb, dgComp_zero]
    have du : dgDifferential k (p + j) u = 0 := by
      unfold u
      rw [dgDifferential_dgComp, e.closed_hom, hd, zero_dgComp, dgComp_zero, smul_zero, add_zero]
    obtain ⟨v, hv, dv⟩ := h.primitive (p + i) (p + j) (by omega) u hu du
    refine ⟨q.negOnePow • dgComp k e.inv v (show q + (p + i) = i by omega), ?_, ?_⟩
    · unfold post at hv ⊢
      rw [units_smul_dgComp, dgComp_assoc k e.inv v f (by omega) (add_zero _) (by omega), hv,
        dgComp_zero, smul_zero]
    · change ((dgHomComplex k Y A).d i j).hom _ = b
      rw [map_zsmul_unit, dgHomComplex_d_dgComp k rfl (show p + i + 1 = p + j by omega) hij e.inv v
        (by omega)]
      change q.negOnePow • (dgComp k (dgDifferential k q e.inv) v _ + q.negOnePow • dgComp k e.inv
        _ _) = b
      rw [e.closed_inv, zero_dgComp, zero_add, smul_smul, Int.units_mul_self, one_smul, dv]
      exact e.symm.cancel b rfl

end LiftsAt

end MathlibExt.DGPerfectExtension
