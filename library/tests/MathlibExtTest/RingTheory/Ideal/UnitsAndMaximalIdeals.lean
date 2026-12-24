/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.UnitsAndMaximalIdeals

/-! # The maximal-ideal criterion at zero -/

-- Any maximal ideal witnesses that zero is not a unit.
example {R : Type*} [CommRing R] (m : Ideal R) (hm : m.IsMaximal) : ¬IsUnit (0 : R) :=
  fun h => isUnit_iff_forall_notMem_maximal.mp h m hm m.zero_mem

-- In the zero ring there are no maximal ideals, so the converse applies vacuously.
example {R : Type*} [CommRing R] [Subsingleton R] : IsUnit (0 : R) := by
  apply isUnit_iff_forall_notMem_maximal.mpr
  intro m hm
  exact (hm.ne_top (Subsingleton.elim m ⊤)).elim
