/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.EvenOrbits
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SignedTrace

/-!
# Integral summands of the left-right permutation representation

For $h$ of odd order and $g$ of even order, the permutation matrix of $x\mapsto hxg$ has
zero trace after multiplication by any commuting integral idempotent over a characteristic-zero
domain admitting reduction to a nonzero ring of characteristic two.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

/-- **Odd-even trace on integral summands.** Let $G$ be a finite group and let $R$ be a domain
of characteristic zero admitting a homomorphism to a nonzero commutative ring of characteristic
two. Let $T$ be the permutation matrix of $x\mapsto hxg$, where $h$ has odd order and $g$ has
even order. If a matrix $E$ over $R$ indexed by $G$ is idempotent and commutes with $T$, then
$\operatorname{tr}(ET)=0$. This is a matrix statement, without an assumed correspondence between
idempotents and particular sets of ordinary characters.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2, modular setup)][breuerCTBlocks]. -/
public theorem trace_zero_of_odd_even {G R k : Type*} [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] [IsDomain R] [CharZero R] [CommRing k] [Nontrivial k] [CharP k 2]
    (r : R →+* k) (E : Matrix G G R) {h g : G} (hh : Odd (orderOf h)) (hg : Even (orderOf g))
    (hE : E * E = E) :
    let σ : Equiv.Perm G := (Equiv.mulLeft h).trans (Equiv.mulRight g)
    Commute (σ.permMatrix R) E → (E * σ.permMatrix R).trace = 0 := by
  intro σ hc
  obtain ⟨c, hcol⟩ := alternating_colour_of_odd_even hh hg
  let a (x : G) : R := if c x then 1 else -1
  have hflip (x : G) : a (σ x) = -a x := by
    change (if c (h * x * g) then (1 : R) else -1) = _
    rw [hcol]
    cases hx : c x <;> simp [a, hx]
  apply trace_zero_of_signed_projector r E (σ.permMatrix R) (Matrix.diagonal a) hE hc.eq
  · ext i j
    rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
    by_cases hj : j = σ i
    · subst j
      simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hflip]
    · simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Ne.symm hj]
  · have hneg : (-1 : k) = 1 := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [one_add_one_eq_two]
      exact CharP.cast_eq_zero k 2
    ext i j
    by_cases he : i = j
    · subst j
      cases hi : c i <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply, a, hi, hneg]
    · simp [RingHom.mapMatrix_apply, Matrix.map_apply, he]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
