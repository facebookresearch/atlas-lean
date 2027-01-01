/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SignedTrace
public import Mathlib.LinearAlgebra.Matrix.Permutation
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.EvenOrbits

/-!
# Integral trace cancellation when the fixed part vanishes

An alternating sign off an invariant set is sufficient if the projector has zero restricted
matrix there modulo the prime. This gives an exact characteristic-zero trace, not a congruence.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open Matrix

/-- **Trace cancellation off even cycles.** Let $E$ be an idempotent on a finite set of indices
over a characteristic-zero domain with reduction to a nonzero ring of characteristic two. Let
a permutation $T$ commute with $E$ and preserve $S$ in both directions. Suppose every return
time on the complement of $S$ is even and every entry of $E$ with both indices in $S$ reduces
to zero. Then $\operatorname{tr}(ET)=0$. No assumption that $E$ preserves $S$ is needed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, relative trace in the proof of Theorem 13.11)][dade1971simple]. -/
public theorem trace_zero_off_even_cycles {R K X : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing K] [Nontrivial K] [CharP K 2] [Fintype X] [DecidableEq X] (r : R →+* K)
    (E : Matrix X X R) (T : Equiv.Perm X) (S : Set X) (hE : E * E = E)
    (hT : Commute (T.permMatrix R) E) (hs : ∀ x, T x ∈ S ↔ x ∈ S)
    (hp : ∀ x ∉ S, ∀ n : ℕ, (T ^ n) x = x → Even n) (he : ∀ x ∈ S, ∀ y ∈ S, r (E x y) = 0) :
    (E * T.permMatrix R).trace = 0 := by
  classical
  obtain ⟨c, hc⟩ := alternating_colour_off T S hs hp
  let a (x : X) : R := if x ∈ S then 0 else if c x then 1 else -1
  let f (x : X) : K := if x ∈ S then 1 else 0
  have hneg : (-1 : K) = 1 := neg_eq_iff_add_eq_zero.mpr (by
    rw [one_add_one_eq_two]; exact CharP.cast_eq_zero K 2)
  have hflip (x : X) : a (T x) = -a x := by
    by_cases hx : x ∈ S
    · simp [a, hx, hs]
    · simp only [a, hs, ite_eq_right hx, hc x hx]
      cases c x <;> simp
  apply trace_zero_of_missing_part r E _ (diagonal a) (diagonal f) hE hT.eq
  · ext x y
    rw [diagonal_mul, Matrix.neg_apply, mul_diagonal]
    by_cases h : y = T x
    · subst y
      simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hflip]
    · simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Ne.symm h]
  · ext x y
    by_cases h : x = y
    · subst y
      by_cases hx : x ∈ S <;> cases hc' : c x <;>
        simp [RingHom.mapMatrix_apply, Matrix.map_apply, a, f, hx, hc', hneg]
    · simp [RingHom.mapMatrix_apply, Matrix.map_apply, h]
  · ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      simp [f, hx, hy, he, RingHom.mapMatrix_apply, Matrix.map_apply]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
