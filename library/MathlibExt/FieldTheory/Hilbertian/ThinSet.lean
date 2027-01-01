/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.Rational
public import MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008

/-!
# Hilbert irreducibility over the rationals in the thin-set formulation

A specialization that remains irreducible and retains degree at least two cannot have a
rational root. Simultaneous specialization therefore avoids a finite family of covers and
any prescribed finite set of parameters.
-/

open Polynomial
open MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted (IsHilbertian)

namespace MathlibExt

/-- For every finite family of irreducible polynomials in `ℚ[t][X]` of `X`-degree at least two
and every finite set of excluded rational numbers, there is a rational parameter outside that
set at which none of the polynomials has a rational root. -/
public theorem isHilbertian_rat : IsHilbertian ℚ := by
  intro S hS E
  have h := infinite_irreducible_specializations_rat S fun P hP ↦
    ⟨(hS P hP).1, lt_of_lt_of_le (by decide) (hS P hP).2⟩
  have hE : ((Nat.cast : ℕ → ℚ) ⁻¹' (E : Set ℚ)).Finite :=
    E.finite_toSet.preimage Nat.cast_injective.injOn
  obtain ⟨n, hn, he⟩ := (h.sdiff hE).nonempty
  refine ⟨n, he, fun P hp x ↦ ?_⟩
  obtain ⟨hi, hd⟩ := hn P hp
  exact hi.not_isRoot_of_natDegree_ne_one (by
    rw [hd]; exact ne_of_gt (show 1 < P.natDegree from (hS P hp).2))

end MathlibExt
