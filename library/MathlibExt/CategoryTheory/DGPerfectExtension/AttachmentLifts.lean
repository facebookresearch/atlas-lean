/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.Attachment

/-!
# Lifting across a triangular cell attachment

If postcomposition with a closed degree-zero map is degreewise surjective with acyclic kernel on
maps out of each summand, it has the same properties on maps out of their triangular attachment.
-/

public noncomputable section

open CategoryTheory MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
namespace MathlibExt.DGPerfectExtension
universe u v
variable {k : Type u} [CommRing k] {E : Type v} [DGCategory k E]
variable {A B V U T : E}

/-- Precomposition and postcomposition by degree-zero maps commute. -/
theorem pre_post {n : ℤ} (a : DGHom k 0 U V) (b : DGHom k n V A) (f : DGHom k 0 A B) :
    post (pre a b) f = pre a (post b f) := dgComp_assoc k a b f (zero_add n) (add_zero n) (by omega)

/-- Precomposition with a closed degree-zero map commutes with the differential. -/
theorem d_pre {n : ℤ} (a : DGHom k 0 U V) (ha : dgDifferential k 0 a = 0) (b : DGHom k n V A) :
    dgDifferential k n (pre a b) = pre a (dgDifferential k n b) := by
  rw [pre, dgDifferential_dgComp, ha, zero_dgComp, Int.negOnePow_zero, one_smul, zero_add]

/-- Postcomposition with a closed degree-zero map commutes with the differential. -/
theorem d_post {n : ℤ} (b : DGHom k n V A) (f : DGHom k 0 A B) (hf : dgDifferential k 0 f = 0) :
    dgDifferential k n (post b f) = post (dgDifferential k n b) f := by
  rw [post, dgDifferential_dgComp, hf, dgComp_zero, smul_zero, add_zero]

/-- Precomposition preserves differences of homogeneous maps. -/
theorem pre_sub {n : ℤ} (a : DGHom k 0 U V) (b c : DGHom k n V A) : pre a
    (b - c) = pre a b - pre a c := by
  simp only [pre, sub_eq_add_neg, dgComp_add, dgComp_neg]

/-- Postcomposition preserves differences of homogeneous maps. -/
theorem sub_post {n : ℤ} (b c : DGHom k n V A) (f : DGHom k 0 A B) : post
    (b - c) f = post b f - post c f := by
  simp only [post, sub_eq_add_neg, add_dgComp, neg_dgComp]

namespace Attachment
variable (s : Attachment (k := k) U V T)

/-- Postcomposition acts separately on the two components of an assembled map. -/
theorem post_assemble {n : ℤ} (x : DGHom k n U A) (y : DGHom k n V A) (f : DGHom k 0 A B) :
    post (s.assemble x y) f = s.assemble (post x f) (post y f) :=
  (add_dgComp k _ _ _ _).trans (congrArg₂ (· + ·) (pre_post ..) (pre_post ..))

/-- A map vanishing on the first summand factors through the second projection. -/
theorem of_left_zero {n : ℤ} (a : DGHom k n T A) (ha : pre s.i a = 0) :
    pre s.q (pre s.j a) = a := by
  have e := s.split a
  unfold assemble at e
  rw [ha, pre, dgComp_zero, zero_add] at e
  exact e

/-- The graded section of the second projection makes precomposition injective. -/
theorem pre_q_injective {n : ℤ} : Function.Injective (pre s.q : DGHom k n V A → _) := by
  intro a b h
  have e := congrArg (pre s.j) h
  rw [source_comp, source_comp, s.jq] at e
  exact (dgId_dgComp k a).symm.trans (e.trans (dgId_dgComp k b))

include s in
/-- Graded surjectivity and exactness of the kernel pass from the two summands to the attachment.
-/
theorem lifts {f : DGHom k 0 A B} (hf : dgDifferential k 0 f = 0)
    (hu : LiftsAt U f) (hv : LiftsAt V f) : LiftsAt T f := by
  constructor
  · intro n b
    obtain ⟨x, hx⟩ := hu.onto n (pre s.i b)
    obtain ⟨y, hy⟩ := hv.onto n (pre s.j b)
    exact ⟨s.assemble x y, (s.post_assemble ..).trans ((congrArg₂ s.assemble hx hy).trans
        (s.split b))⟩
  · rintro n _ rfl b hb db
    obtain ⟨x, hx, dx⟩ := hu.primitive n (n + 1) rfl (pre s.i b)
      ((pre_post ..).trans ((congrArg (pre s.i) hb).trans (dgComp_zero ..)))
      ((d_pre s.i s.di b).trans ((congrArg (pre s.i) db).trans (dgComp_zero ..)))
    let z := s.assemble x (0 : DGHom k n V A)
    have pz : post z f = 0 := by
      unfold z
      rw [post_assemble, hx, post, zero_dgComp]
      simp only [assemble, pre, dgComp_zero, add_zero]
    let err := b - dgDifferential k n z
    have pe : post err f = 0 := by
      unfold err
      rw [sub_post, hb, ← d_post z f hf, pz, map_zero, sub_zero]
    have de : dgDifferential k (n + 1) err = 0 := by
      unfold err
      rw [map_sub, db, dgDifferential_dgDifferential, sub_zero]
    have ie : pre s.i err = 0 := by
      unfold err
      rw [pre_sub, ← d_pre s.i s.di, show pre s.i z = x from s.left x 0]
      exact sub_eq_zero.mpr dx.symm
    let y := pre s.j err
    have qy : pre s.q y = err := s.of_left_zero err ie
    have dy : dgDifferential k (n + 1) y = 0 := by
      apply s.pre_q_injective
      rw [← d_pre s.q s.dq, qy, de, pre, dgComp_zero]
    have py : post y f = 0 := (pre_post ..).trans ((congrArg (pre s.j) pe).trans (dgComp_zero ..))
    obtain ⟨w, hw, dw⟩ := hv.primitive n (n + 1) rfl y py dy
    refine ⟨z + pre s.q w, ?_, ?_⟩
    · exact (add_dgComp k _ _ _ _).trans <| by
        rw [show dgComp k z f _ = 0 from pz, zero_add]
        exact (pre_post ..).trans ((congrArg (pre s.q) hw).trans (dgComp_zero ..))
    · change dgDifferential k n _ = b
      rw [map_add, d_pre s.q s.dq, show dgDifferential k n w = y from dw, qy]
      exact add_sub_cancel _ _

end Attachment

end MathlibExt.DGPerfectExtension
