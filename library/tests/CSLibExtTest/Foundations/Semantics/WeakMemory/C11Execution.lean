/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.WeakMemory.C11Execution

open Cslib.Semantics.WeakMemory.C11

-- A plain read cannot be release, nor a plain write acquire.
example : ¬ (Label.read (some .rel) () 0 : Label Unit ℕ).Legal := fun h => h.1 rfl
example : ¬ (Label.write (some .acq) () 0 : Label Unit ℕ).Legal := fun h => h.1 rfl

-- A read-modify-write is a single event that both reads and writes, and may be acquire-release.
example : (Label.rmw .acqRel () 0 1 : Label Unit ℕ).IsRead ∧
    (Label.rmw .acqRel () 0 1 : Label Unit ℕ).IsWrite ∧
    (Label.rmw .acqRel () 0 1 : Label Unit ℕ).Legal := ⟨trivial, trivial, trivial⟩

-- A non-atomic write carries no memory order.
example : (Label.write none () 0 : Label Unit ℕ).order = none := rfl

/-- One atomic location, its initial write `0` and one thread with a single acquire-release
read-modify-write `1`. -/
def oneRMW : Execution ℕ Unit ℕ Set.univ 0 where
  events := {0, 1}
  lbl e := if e = 0 then .write none () 0 else .rmw .acqRel () 0 1
  legal e _ := by by_cases h : e = 0 <;> simp [h, Label.Legal]
  init _ := 0
  init_mem _ := by simp
  init_lbl _ := rfl
  thd := {(1, 1)}
  thd_subset := by
    rintro ⟨a, b⟩ h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  thd_equiv := by
    have hsub (a : ↥(({0, 1} : Set ℕ) \ Set.range fun _ : Unit => (0 : ℕ))) : a.1 = 1 := by
      obtain ⟨a, ha, hn⟩ := a
      rcases ha with rfl | rfl
      · exact absurd ⟨(), rfl⟩ hn
      · rfl
    exact { refl := fun a => by simp [hsub a]
            symm := fun a b _ => by simp [hsub a, hsub b]
            trans := fun a b c _ _ => by simp [hsub a, hsub c] }
  sb := ∅
  sb_subset := Set.empty_subset _
  sb_irrefl := ⟨fun _ h => h⟩
  sb_trans := ⟨fun _ _ _ h => h.elim⟩

-- Its read-modify-write is both a read and a write, atomic and acquire-release; the initial write
-- is not atomic.
example : 1 ∈ oneRMW.reads ∧ 1 ∈ oneRMW.writes ∧ 1 ∈ oneRMW.withOrder .acqRel ∧
    0 ∉ oneRMW.atomics := by
  refine ⟨⟨by simp [oneRMW], trivial⟩, ⟨by simp [oneRMW], trivial⟩, ⟨by simp [oneRMW], rfl⟩, ?_⟩
  rintro ⟨-, h⟩
  simp [oneRMW, Label.order] at h
