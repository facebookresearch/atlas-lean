/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace cancellation on an integral direct summand

A sign change for an operator need not preserve a given summand. Compress it to
that summand and extend by the identity on the complement. The compressed map
still detects vanishing of the trace if the sign change reduces to the identity.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem trace_zero_of_anticommute {R n : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Fintype n] [DecidableEq n] {S A : Matrix n n R} (hS : S.det ≠ 0)
    (h : S * A = -(A * S)) : A.trace = 0 := by
  have hh : S.det * A.trace = -(S.det * A.trace) := calc
    S.det * A.trace = (S.adjugate * S * A).trace := by simp [Matrix.adjugate_mul]
    _ = (S.adjugate * (S * A)).trace := by rw [mul_assoc]
    _ = -((S.adjugate * A * S).trace) := by rw [h, mul_neg, ← mul_assoc, Matrix.trace_neg]
    _ = -(S.det * A.trace) := by rw [Matrix.trace_mul_cycle, Matrix.mul_adjugate]; simp
  have hz : (2 : R) * (S.det * A.trace) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).resolve_left hS

private theorem trace_zero_of_compression {R n : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Fintype n] [DecidableEq n] (E T D : Matrix n n R) (hE : E * E = E) (hT : T * E = E * T)
    (hD : D * T = -(T * D)) (hd : (E * D * E + (1 - E)).det ≠ 0) : (E * T).trace = 0 := by
  let S := E * D * E + (1 - E)
  apply trace_zero_of_anticommute (S := S) hd
  have h1 : S * E = E * D * E := by
    simp only [S, add_mul, sub_mul, one_mul, sub_self, add_zero, mul_assoc, hE]
  have h2 : E * S = E * D * E := by
    simp only [S, mul_add, mul_sub, mul_one, sub_self, add_zero, ← mul_assoc, hE]
  calc S * (E * T) = E * D * E * T := by rw [← mul_assoc, h1]
       _ = E * (D * T) * E := by rw [mul_assoc (E * D) E T, ← hT, ← mul_assoc, mul_assoc E D T]
       _ = -(T * (E * D * E)) := by rw [hD, mul_neg, neg_mul, ← mul_assoc E T D, ← hT];
                                     simp only [mul_assoc]
       _ = -(E * T * S) := by rw [← h2, ← mul_assoc, hT]

/-- **Trace cancellation with a missing fixed part.** Let $E$ be an idempotent over a domain of
characteristic zero, commuting with $T$, and suppose $DT=-TD$. Reduce entries by a unital map to
a nonzero commutative ring. If $\bar D=1-F$ and $F\bar E F=0$, then $\operatorname{tr}(ET)=0$.
There is no idempotence requirement on $F$. The compressed sign differs from the identity by a
square-zero matrix after reduction, so its determinant cannot vanish in the domain.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, relative trace in the proof of Theorem 13.11)][dade1971simple]. -/
public theorem trace_zero_of_missing_part {R k n : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing k] [Nontrivial k] [Fintype n] [DecidableEq n] (r : R →+* k) (E T D : Matrix n n R)
    (F : Matrix n n k) (hE : E * E = E) (hT : T * E = E * T) (hD : D * T = -(T * D))
    (hr : r.mapMatrix D = 1 - F) (hF : F * r.mapMatrix E * F = 0) : (E * T).trace = 0 := by
  apply trace_zero_of_compression E T D hE hT hD
  let U := r.mapMatrix E
  let V := U * F * U
  have huu : U * U = U := (map_mul r.mapMatrix E E).symm.trans (congrArg r.mapMatrix hE)
  have hvv : V * V = 0 := calc
    V * V = U * F * (U * U) * F * U := by simp only [V, mul_assoc]
    _ = U * (F * U * F) * U := by rw [huu]; simp only [mul_assoc]
    _ = 0 := by rw [show F * U * F = 0 from hF, mul_zero, zero_mul]
  have hs : r.mapMatrix (E * D * E + (1 - E)) = 1 - V := by
    simp only [map_add, map_mul, map_sub, map_one, hr, mul_sub, mul_one, sub_mul]
    change U * U - V + (1 - U) = _
    rw [huu]
    abel
  have hi : (1 - V) * (1 + V) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hvv, add_zero, add_sub_cancel_right]
  intro hz
  have he := congrArg Matrix.det hi
  rw [Matrix.det_mul, ← hs, ← RingHom.map_det, hz, map_zero, zero_mul, Matrix.det_one] at he
  exact zero_ne_one he

/-- **Trace cancellation on a summand.** Let $E,T,D$ be square matrices of the same finite size
over an integral domain $R$ of characteristic zero. Suppose $E^2=E$, $TE=ET$, $DT=-TD$, and a
unital homomorphism from $R$ to a nonzero commutative ring sends $D$ entrywise to the identity.
Then $\operatorname{tr}(ET)=0$, including in dimension zero. This linear-algebra step is derived
here for use with an integral block projection; it does not assume block orthogonality.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2, reduction setup)][breuerCTBlocks]. -/
public theorem trace_zero_of_signed_projector {R k n : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing k] [Nontrivial k] [Fintype n] [DecidableEq n] (r : R →+* k) (E T D : Matrix n n R)
    (hE : E * E = E) (hT : T * E = E * T) (hD : D * T = -(T * D)) (hr : r.mapMatrix D = 1) :
    (E * T).trace = 0 :=
  trace_zero_of_missing_part r E T D 0 hE hT hD (by simpa using hr) (by simp)

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
