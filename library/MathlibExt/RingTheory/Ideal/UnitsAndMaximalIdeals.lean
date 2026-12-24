/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Nonunits

/-!
# Detecting units by maximal ideals

The criterion follows from `Ideal.eq_top_of_isUnit_mem` and `exists_max_ideal_of_mem_nonunits`.
-/

public section

/-- In a commutative ring with identity, an element $x$ is invertible if and only if
$x$ belongs to none of the ring's maximal ideals.

Source: [A. Altman and S. Kleiman, *A Term of Commutative Algebra*
(Corollary (2.31), p. 10)][altmanKleiman2013term] (not read; unverified). -/
theorem isUnit_iff_forall_notMem_maximal {R : Type*} [CommRing R] {x : R} :
    IsUnit x ↔ ∀ m : Ideal R, m.IsMaximal → x ∉ m where
  mp hx m hm hxm := hm.ne_top (m.eq_top_of_isUnit_mem hxm hx)
  mpr h := by
    by_contra hx
    obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hx)
    exact h m hm hxm
