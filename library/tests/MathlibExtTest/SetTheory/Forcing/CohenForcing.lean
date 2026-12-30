/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Forcing.CohenForcing
import MathlibExt.SetTheory.Forcing.ForcingAxioms.MartinAxiom
import MathlibExt.SetTheory.Forcing.GenericFilter

/-! # Tests for Cohen forcing $\mathrm{Fn}(I, 2, \aleph_0)$ -/

namespace MathlibExtTest.SetTheory.Forcing.CohenForcing

open MetaMathlibExt MetaMathlibExt.CohenForcing

-- The conditions `{0 ↦ 1}`, `{0 ↦ 0}`, `{1 ↦ 0}` and `{0 ↦ 1, 1 ↦ 0}` of `Fn(ℕ, 2, ℵ₀)`.
def zeroTrue : MetaMathlibExt.CohenForcing ℕ := ⟨Finmap.singleton 0 true⟩

def zeroFalse : MetaMathlibExt.CohenForcing ℕ := ⟨Finmap.singleton 0 false⟩

def oneFalse : MetaMathlibExt.CohenForcing ℕ := ⟨Finmap.singleton 1 false⟩

def zeroTrueOneFalse : MetaMathlibExt.CohenForcing ℕ :=
  ⟨(Finmap.singleton 0 true).insert 1 false⟩

-- The largest condition is the empty function.
example : (⊤ : MetaMathlibExt.CohenForcing ℕ).map = ∅ := map_top

-- A condition defined somewhere lies strictly below the empty function.
example : zeroTrue < ⊤ := by
  refine lt_of_le_of_ne le_top fun h => ?_
  have := congrArg (fun p : MetaMathlibExt.CohenForcing ℕ => p.map.lookup 0) h
  simp [zeroTrue, map_top] at this

-- Extending a condition is reverse inclusion: `{0 ↦ 1, 1 ↦ 0}` extends `{0 ↦ 1}`.
example : zeroTrueOneFalse ≤ zeroTrue := by
  rw [le_iff_lookup]
  intro i b h
  obtain rfl : i = 0 := (Finmap.mem_singleton _ _ _).mp (Finmap.mem_of_lookup_eq_some h)
  simpa [zeroTrue, zeroTrueOneFalse, Finmap.lookup_insert_of_ne] using h

-- Two conditions that disagree at `0` are incompatible.
example : ¬ ∃ r, r ≤ zeroTrue ∧ r ≤ zeroFalse := by
  rw [compatible_iff]
  intro h
  have := h 0 true false (by simp [zeroTrue]) (by simp [zeroFalse])
  simp at this

-- Two conditions with disjoint domains are compatible.
example : ∃ r, r ≤ zeroTrue ∧ r ≤ oneFalse := by
  rw [compatible_iff]
  intro i b c hb hc
  have h0 : i = 0 := (Finmap.mem_singleton _ _ _).mp (Finmap.mem_of_lookup_eq_some hb)
  have h1 : i = 1 := (Finmap.mem_singleton _ _ _).mp (Finmap.mem_of_lookup_eq_some hc)
  omega

-- With this order and top element, `Fn(ℕ, 2, ℵ₀)` is a forcing notion for main's generic filters
-- and for the countable chain condition.
example (P M : ZFSet) (e : MetaMathlibExt.CohenForcing ℕ ≃ P)
    (G : Order.PFilter (MetaMathlibExt.CohenForcing ℕ)) : Prop :=
  ZFSet.IsGenericForcingFilter P M e G

example : Prop := IsCCC (MetaMathlibExt.CohenForcing ℕ)

end MathlibExtTest.SetTheory.Forcing.CohenForcing
