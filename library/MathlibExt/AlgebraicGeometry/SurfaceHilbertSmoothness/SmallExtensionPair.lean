/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TraceCentralizer
public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SmallExtension
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TraceOfLiftError

/-!
# Lifting a commuting pair across a small extension

Write the commutator of arbitrary lifts in the chosen basis of the kernel.
The trace identities put its negative in the range of the linearized equation.
Adding a solution in the kernel then gives a commuting lift.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open Matrix

universe u

variable {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] {n : ℕ} {q : R →ₐ[k] S} {p : R →ₐ[k] k}

namespace SmallExtension

variable (s : SmallExtension q p)

local notation "KMat" => Matrix (Fin n) (Fin n) k
local notation "RMat" => Matrix (Fin n) (Fin n) R

/-- Multiply each entry by the generator of the kernel, using
`LinearMap.mapMatrix`. -/
private abbrev kernelMatrix : KMat →ₗ[k] RMat :=
  (LinearMap.toSpanSingleton k R s.ε).mapMatrix

/-- Left multiplication on a kernel matrix only sees the residue matrix,
by `SmallExtension.act`. -/
private lemma mul_kernelMatrix (X : RMat) (A : KMat) :
    X * s.kernelMatrix A = s.kernelMatrix (p.toRingHom.mapMatrix X * A) := by
  ext i j
  change (X * s.kernelMatrix A) i j = (p.toRingHom.mapMatrix X * A) i j • s.ε
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change X i l * (A l j • s.ε) = (p (X i l) * A l j) • s.ε
  rw [mul_smul_comm, s.act, smul_comm, mul_smul]

/-- Right multiplication on a kernel matrix only sees the residue matrix,
by `SmallExtension.act`. -/
private lemma kernelMatrix_mul (A : KMat) (X : RMat) :
    s.kernelMatrix A * X = s.kernelMatrix (A * p.toRingHom.mapMatrix X) := by
  ext i j
  change (s.kernelMatrix A * X) i j = (A * p.toRingHom.mapMatrix X) i j • s.ε
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change (A i l • s.ε) * X l j = (A i l * p (X l j)) • s.ε
  rw [smul_mul_assoc, mul_comm, s.act, mul_smul]

/-- Kernel matrices vanish under the quotient map. -/
private lemma map_kernelMatrix (A : KMat) : q.toRingHom.mapMatrix (s.kernelMatrix A) = 0 := by
  ext i j
  change q (A i j • s.ε) = 0
  rw [map_smul, s.zero, smul_zero]

/-- Kernel matrices vanish at the scalar point. -/
private lemma residue_kernelMatrix (A : KMat) : p.toRingHom.mapMatrix (s.kernelMatrix A) = 0 := by
  ext i j
  change p (A i j • s.ε) = 0
  rw [map_smul, s.vanish, smul_zero]

/-- Infinitesimal changes alter the commutator exactly by its first variation.
The product of two kernel matrices is zero. -/
private lemma change_commutator (t : MatrixTriple k n) (X Y : RMat)
    (hx : p.toRingHom.mapMatrix X = t.X) (hy : p.toRingHom.mapMatrix Y = t.Y)
    (A B : KMat) :
    (X + s.kernelMatrix A) * (Y + s.kernelMatrix B) -
      (Y + s.kernelMatrix B) * (X + s.kernelMatrix A) =
      X * Y - Y * X + s.kernelMatrix (t.variation (A, B)) := by
  change _ = _ + s.kernelMatrix ((A * t.Y - t.Y * A) + (t.X * B - B * t.X))
  rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add,
    s.mul_kernelMatrix X, s.kernelMatrix_mul A Y, s.mul_kernelMatrix Y, s.kernelMatrix_mul B X,
    s.mul_kernelMatrix, s.mul_kernelMatrix, s.residue_kernelMatrix, s.residue_kernelMatrix,
    zero_mul, zero_mul, map_zero, add_zero, add_zero, hx, hy, map_add, map_sub, map_sub]
  abel

/-- The coefficient of a commutator in the kernel annihilates all ordered
monomials under trace. In characteristic zero the natural multiplier from
`MatrixTriple.trace_error_nsmul` acts injectively on the scalar field. -/
private lemma trace_error [CharZero k] (X Y : RMat) (C : KMat)
    (hC : X * Y - Y * X = s.kernelMatrix C) (a b : ℕ) :
    trace (p.toRingHom.mapMatrix X ^ a * p.toRingHom.mapMatrix Y ^ b * C) = 0 := by
  have small (W : RMat) : (X * Y - Y * X) * W * (X * Y - Y * X) = 0 := by
    rw [hC, s.kernelMatrix_mul, s.mul_kernelMatrix, s.residue_kernelMatrix, zero_mul, map_zero]
  have h := MatrixTriple.trace_error_nsmul X Y small a b
  rw [hC, s.mul_kernelMatrix, map_mul p.toRingHom.mapMatrix,
    map_pow p.toRingHom.mapMatrix, map_pow p.toRingHom.mapMatrix] at h
  let d := LinearMap.toSpanSingleton k R s.ε
  have hd (T : KMat) : trace (s.kernelMatrix T) = trace T • s.ε :=
    (AddMonoidHom.map_trace d T).symm
  rw [hd] at h
  apply_fun s.coeff at h
  rw [map_nsmul, map_zero, map_smul, s.one, smul_eq_mul, mul_one, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero b)

/-- Over a field of characteristic zero, a commuting triple lifts to a
commuting triple through a small extension when its reduction at the
rational point defining the kernel action is cyclic. -/
theorem exists_commuting_lift [CharZero k] (e : S →ₐ[k] k) (s : SmallExtension q (e.comp q))
    (t : MatrixTriple S n) (ht : Commute t.X t.Y) (hc : (t.map e.toRingHom).Cyclic) :
    ∃ w : MatrixTriple R n, w.map q.toRingHom = t ∧ Commute w.X w.Y := by
  choose lift h using s.surj
  let X := t.X.map lift
  let Y := t.Y.map lift
  have hX : q.toRingHom.mapMatrix X = t.X := Matrix.ext fun i j ↦ h _
  have hY : q.toRingHom.mapMatrix Y = t.Y := Matrix.ext fun i j ↦ h _
  let p := e.comp q
  let t₀ := t.map e.toRingHom
  have hx : p.toRingHom.mapMatrix X = t₀.X := congrArg e.toRingHom.mapMatrix hX
  have hy : p.toRingHom.mapMatrix Y = t₀.Y := congrArg e.toRingHom.mapMatrix hY
  have h₀ : Commute t₀.X t₀.Y := ht.map e.toRingHom.mapMatrix
  let C := s.coeff.mapMatrix (X * Y - Y * X)
  have hC : X * Y - Y * X = s.kernelMatrix C := by
    have hz : q.toRingHom.mapMatrix (X * Y - Y * X) = 0 := by
      rw [map_sub, map_mul, map_mul, hX, hY, ht.eq, sub_self]
    ext i j
    exact (s.recover _ (congrArg (fun A ↦ A i j) hz)).symm
  have herr (a b : ℕ) : trace (t₀.X ^ a * t₀.Y ^ b * -C) = 0 := by
    rw [mul_neg, trace_neg, ← hx, ← hy, s.trace_error X Y C hC, neg_zero]
  obtain ⟨⟨A, B⟩, hab⟩ := t₀.mem_range_variation hc h₀ (-C) herr
  refine ⟨⟨X + s.kernelMatrix A, Y + s.kernelMatrix B, lift ∘ t.v⟩, ?_, ?_⟩
  · refine MatrixTriple.ext ?_ ?_ (funext fun i ↦ h _)
    · exact (map_add q.toRingHom.mapMatrix _ _).trans
        (by rw [hX, s.map_kernelMatrix, add_zero])
    · exact (map_add q.toRingHom.mapMatrix _ _).trans
        (by rw [hY, s.map_kernelMatrix, add_zero])
  · apply sub_eq_zero.mp
    change (X + s.kernelMatrix A) * (Y + s.kernelMatrix B) -
      (Y + s.kernelMatrix B) * (X + s.kernelMatrix A) = 0
    rw [s.change_commutator t₀ X Y hx hy, hab, hC, map_neg, add_neg_cancel]

end SmallExtension

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
