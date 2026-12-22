/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.EmpiricalDependencies
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-! # Uniform counts of two-attribute relations -/

namespace Cslib.Databases.EmpiricalDependenciesTests

open EmpiricalDependencies

private def row (a b : Bool) : Tuple (Fin 2) Bool :=
  fun i => some (if i = 0 then a else b)

private def diagonal : Finset (Tuple (Fin 2) Bool) := {row false false, row true true}

private def box : Finset (Tuple (Fin 2) Bool) :=
  {row false false, row false true, row true false, row true true}

private theorem diagonal_over : IsOver Finset.univ diagonal := by
  unfold IsOver Tuple.IsOver
  decide

private theorem box_over : IsOver Finset.univ box := by
  unfold IsOver Tuple.IsOver
  decide

example : (⟨{0}, {1}⟩ : FD (Fin 2)).HoldsIn (diagonal : Set (Tuple (Fin 2) Bool)) := by
  apply (fd_iff_uniformFD diagonal (by decide) {0} {1}).mpr
  intro x y z hy hz
  obtain ⟨t, ht, hty⟩ := Finset.mem_image.mp hy
  obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp hz
  obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
  obtain ⟨hu, hux⟩ := Finset.mem_filter.mp hu
  have hleft := htx.trans hux.symm
  simp only [diagonal, Finset.mem_insert, Finset.mem_singleton] at ht hu
  have heq : t = u := by
    rcases ht with rfl | rfl
    · rcases hu with rfl | rfl
      · rfl
      · exact False.elim ((by decide : Tuple.restrict {0} (row false false) ≠
          Tuple.restrict {0} (row true true)) hleft)
    · rcases hu with rfl | rfl
      · exact False.elim ((by decide : Tuple.restrict {0} (row true true) ≠
          Tuple.restrict {0} (row false false)) hleft)
      · rfl
  subst u
  exact hty.symm.trans huz

example : FullExchange box ∅ {0} {1} := by
  apply (fullExchange_iff_uniformCounts box (by decide) Finset.univ ∅ {0} {1}
    box_over (by decide)).mpr
  unfold ProductCounts
  decide

example : ¬ FullExchange diagonal ∅ Finset.univ Finset.univ := by
  intro h
  have hc := (fullExchange_iff_uniformCounts diagonal (by decide) Finset.univ ∅
    Finset.univ Finset.univ diagonal_over (by decide)).mp h (fun _ => none)
  have hs : (diagonal.filter fun t => t.restrict (∅ : Finset (Fin 2)) = fun _ => none) =
      diagonal := by decide
  rw [hs] at hc
  have hfail : ¬ ProductCounts diagonal (Tuple.restrict Finset.univ)
      (Tuple.restrict Finset.univ) := by
    unfold ProductCounts
    decide
  exact hfail hc

end Cslib.Databases.EmpiricalDependenciesTests
