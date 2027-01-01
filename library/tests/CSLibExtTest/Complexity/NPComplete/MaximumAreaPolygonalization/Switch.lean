/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Switch

/-!
# Two switches connected by two binary disks

The first bit selects the switch. The second bit selects the disk.
Both choices of which switch turns allow a single cycle, while equal
decisions never do. The two private disk orientations both occur.
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Switch
open Diagram Equiv.Perm

private def flipBit : Equiv.Perm Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def d : Diagram (Bool × Bool) where
  s := (Equiv.refl _).prodCongr flipBit
  t := flipBit.prodCongr (Equiv.refl _)
  binary _ := True
  rev := Prod.snd

private theorem regular : d.Regular where
  period := by rintro ⟨x, y⟩ _; simp [d, flipBit]
  lens := by
    intro e _
    refine ⟨e, d.face e, d.t e, rfl, ?_, ?_, ?_, SameCycle.refl _ _, ?_⟩
    · obtain ⟨x, y⟩ := e
      simp [d, face, flipBit]
    · obtain ⟨x, y⟩ := e
      simp [d, flipBit]
    · obtain ⟨x, y⟩ := e
      simp [d, face, flipBit]
    · change d.s.SameCycle (d.t e) (d.s (d.t e))
      simp [SameCycle.refl]
  unique _ _ h := False.elim (h trivial)
  connected := by
    intro c hs ht
    have h (x y : Bool) : c (x, y) = c (false, false) := by
      cases x <;> cases y
      · rfl
      · exact hs (false, false)
      · exact ht (false, false)
      · exact (ht (false, true)).trans (hs (false, false))
    exact fun ⟨x, y⟩ ⟨u, v⟩ => (h x y).trans (h u v).symm

example (b : Bool → Bool) (hu : d.Uniform (fun p => b p.1) := fun _ => rfl) :
    (∃ o, Single (walk hu o)) ↔ b false ≠ b true := by
  rw [single_iff regular]
  constructor
  · intro hv he
    obtain ⟨⟨x, _⟩, _, hx⟩ := hv.1 (false, false)
    have h : b false = true := by cases x; exact hx; exact he.trans hx
    exact Bool.false_ne_true ((hv.2 (false, false) trivial h).symm.trans (he.symm.trans h))
  · intro h
    constructor
    · rintro ⟨x, y⟩
      by_cases hx : b x = true
      · exact ⟨_, .refl _ _, hx⟩
      · refine ⟨d.t (x, y), by simp [SameCycle.refl], ?_⟩
        change b (!x) = true
        cases x <;> simp_all
    · rintro ⟨x, y⟩ _ hx
      change b x = true at hx
      change b (!x) = false
      cases x <;> simp_all
