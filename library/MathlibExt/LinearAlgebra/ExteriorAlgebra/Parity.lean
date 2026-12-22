/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import MathlibExt.LinearAlgebra.ExteriorPower.Projection

/-!
# Exterior parity and its eigenspaces

The parity map is the native Clifford grade involution on `ExteriorAlgebra R M`.
The native even/odd grading is an explicit splitting over every commutative
scalar ring. Its pieces agree with parity eigenspaces when two can be cancelled
in the algebra. This distinction retains the genuine grading in characteristic
two, where the two parity eigenvalues coincide.

A basis of an arbitrary module indexed by a linearly ordered type gives the
native finite-subset exterior basis. Parity acts on its vector indexed by `s`
with sign `(-1)^s.card`; no finite-dimensional or field hypothesis is used.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CliffordAlgebra

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

/-- If two can be cancelled in a Clifford algebra, its native even/odd pieces
are exactly the `+1`/`-1` eigenspaces of its grade involution. The quadratic form
is arbitrary and an inverse of two is not required. -/
theorem evenOdd_eq_parityPiece
    (cancel_two : ∀ x : CliffordAlgebra Q, (2 : R) • x = 0 → x = 0) (i : ZMod 2) :
    evenOdd Q i = (involute : CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q).parityPiece i := by
  ext x
  let e := GradedAlgebra.proj (evenOdd Q) 0 x
  let o := GradedAlgebra.proj (evenOdd Q) 1 x
  have hd : e + o = x := GradedAlgebra.proj_zero_add_proj_one (evenOdd Q) x
  have he : involute e = e :=
    involute_eq_of_mem_even (DirectSum.decompose (evenOdd Q) x 0).property
  have ho : involute o = -o :=
    involute_eq_of_mem_odd (DirectSum.decompose (evenOdd Q) x 1).property
  have hp : involute x = e - o := by
    calc
      involute x = involute (e + o) := congrArg involute hd.symm
      _ = e - o := by rw [map_add, he, ho, sub_eq_add_neg]
  rcases ZMod.eq_zero_or_one i with rfl | rfl
  · rw [AlgHom.mem_parityPiece_zero]
    refine ⟨involute_eq_of_mem_even, fun hx ↦ ?_⟩
    have hx' : x = e - o := hx.symm.trans hp
    have ho0 : o = 0 := cancel_two o (by
      rw [two_smul R]
      have h : e + o = e + -o := by simpa only [sub_eq_add_neg] using hd.trans hx'
      exact eq_neg_iff_add_eq_zero.mp (add_left_cancel h))
    have hxe : x = e := by simpa only [ho0, sub_zero] using hx'
    rw [hxe]
    exact (DirectSum.decompose (evenOdd Q) x 0).property
  · rw [AlgHom.mem_parityPiece_one]
    refine ⟨involute_eq_of_mem_odd, fun hx ↦ ?_⟩
    have hx' : -x = e - o := hx.symm.trans hp
    have hx'' : x = -e + o := by
      simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg hx'
    have he0 : e = 0 := cancel_two e (by
      rw [two_smul R]
      exact eq_neg_iff_add_eq_zero.mp (add_right_cancel (hd.trans hx'')))
    have hxo : x = o := by simpa only [he0, zero_add] using hd.symm
    rw [hxo]
    exact (DirectSum.decompose (evenOdd Q) x 1).property

/-- For any quadratic form over a commutative ring, the grade involution of
Mathlib's native `evenOdd` grading is exactly `CliffordAlgebra.involute`.
No cancellation of two, inverse of two or eigenspace identification is used. -/
theorem gradeInvolution_evenOdd :
    GradedAlgebra.gradeInvolution (evenOdd Q) =
      (involute : CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q) := by
  apply AlgHom.ext
  intro x
  induction x using DirectSum.Decomposition.inductionOn (evenOdd Q) with
  | zero => simp
  | homogeneous a =>
      rename_i i
      rw [GradedAlgebra.gradeInvolution_of_mem (evenOdd Q) a.property]
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · simpa only [uzpow_zero, one_smul] using (involute_eq_of_mem_even a.property).symm
      · simpa only [uzpow_one, Units.neg_smul, one_smul] using
          (involute_eq_of_mem_odd a.property).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end CliffordAlgebra

namespace ExteriorAlgebra

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The genuine native `evenOdd` grading of an exterior algebra satisfies the
Koszul sign law over every commutative ring, including characteristic two.
The grade family is not replaced by parity eigenspaces. -/
theorem evenOdd_isSupercommutative :
    GradedAlgebra.IsSupercommutative (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) := by
  intro i j x y hx hy
  simpa [mul_comm i j] using CliffordAlgebra.map_mul_map_of_isOrtho_of_mem_evenOdd
    (QuadraticMap.Isometry.id (0 : QuadraticForm R M))
    (QuadraticMap.Isometry.id (0 : QuadraticForm R M))
    (fun _ _ ↦ QuadraticMap.IsOrtho.all _ _) x y hx hy

/-- For any linearly indexed `R`-basis `b` over a commutative scalar ring,
the native finite-subset exterior basis diagonalizes grade involution with
entry `(-1 : R)^s.card`. -/
theorem involute_basis {I : Type w} [LinearOrder I] (b : Module.Basis I R M)
    (s : Finset I) :
    CliffordAlgebra.involute (b.ExteriorAlgebra s) =
      (-1 : R) ^ s.card • b.ExteriorAlgebra s := by
  rw [basis_apply]
  exact exteriorPower.involute_ιMulti R M s.card _

/-- The native grade involution eigenspaces form a direct-sum grading of the
exterior algebra when two is invertible in the commutative scalar ring. -/
instance parityGrading [Invertible (2 : R)] :
    GradedAlgebra (CliffordAlgebra.involute :
      ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M).parityPiece :=
  AlgHom.parityPieceGrading _ CliffordAlgebra.involute_involutive

local notation "G" => CliffordAlgebra.evenOdd (0 : QuadraticForm R M)
local notation "P" => (CliffordAlgebra.involute :
  ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M)

private theorem mul_evenOdd_right (x : ExteriorAlgebra R M) {j : ZMod 2} (y : G j) :
    x * (y : ExteriorAlgebra R M) =
      (y : ExteriorAlgebra R M) * (if j = 0 then x else P x) := by
  induction x using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | homogeneous a =>
      rename_i i
      have h : (a : ExteriorAlgebra R M) * (y : ExteriorAlgebra R M) =
          (-1 : ℤˣ) ^ (j * i) • ((y : ExteriorAlgebra R M) * (a : ExteriorAlgebra R M)) := by
        simpa using CliffordAlgebra.map_mul_map_of_isOrtho_of_mem_evenOdd
          (QuadraticMap.Isometry.id (0 : QuadraticForm R M))
          (QuadraticMap.Isometry.id (0 : QuadraticForm R M))
          (fun _ _ ↦ QuadraticMap.IsOrtho.all _ _) a y a.property y.property
      rcases ZMod.eq_zero_or_one i with rfl | rfl <;>
        rcases ZMod.eq_zero_or_one j with rfl | rfl
      · simpa using h
      · simpa [CliffordAlgebra.involute_eq_of_mem_even a.property] using h
      · simpa using h
      · simpa [CliffordAlgebra.involute_eq_of_mem_odd a.property] using h
  | add x z hx hz =>
      split_ifs at hx hz ⊢ <;> simp only [add_mul, mul_add, map_add, hx, hz]

private theorem mul_eq_evenOdd_twist (x y : ExteriorAlgebra R M) :
    x * y = GradedAlgebra.proj G 0 y * x + GradedAlgebra.proj G 1 y * P x := by
  conv_lhs => rw [← GradedAlgebra.proj_zero_add_proj_one G y, mul_add]
  exact congrArg₂ (· + ·)
    (mul_evenOdd_right x (DirectSum.decompose G y 0))
    (mul_evenOdd_right x (DirectSum.decompose G y 1))

private theorem involute_eq_evenOdd_proj_sub (y : ExteriorAlgebra R M) :
    P y = GradedAlgebra.proj G 0 y - GradedAlgebra.proj G 1 y := by
  conv_lhs => rw [← GradedAlgebra.proj_zero_add_proj_one G y, map_add]
  simp only [GradedAlgebra.proj_apply]
  rw [CliffordAlgebra.involute_eq_of_mem_even (DirectSum.decompose G y 0).property,
    CliffordAlgebra.involute_eq_of_mem_odd (DirectSum.decompose G y 1).property]
  simp only [sub_eq_add_neg]

/-- Supercommutative algebra data on the native exterior algebra of any module over a
commutative ring `R`, using the native grade involution. Its fixed elements are
central and its negated elements anticommute; no cancellation of two, inverse
of two, field or basis is required, including in characteristic two. -/
def paritySuperCommAlgebra : SuperCommAlgebra R (ExteriorAlgebra R M) where
  parity := CliffordAlgebra.involute
  involutive := CliffordAlgebra.involute_involutive
  even_central x hx y := by
    rw [mul_eq_evenOdd_twist, hx, ← add_mul, GradedAlgebra.proj_zero_add_proj_one]
  odd_anticomm x y hx hy := by
    rw [mul_eq_evenOdd_twist, hx, mul_neg, ← sub_eq_add_neg, ← sub_mul,
      ← involute_eq_evenOdd_proj_sub, hy, neg_mul]

end ExteriorAlgebra
