/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellMacroRel
import CSLibExt.Complexity.NPComplete.FreeCellNormal
import CSLibExt.Complexity.NPComplete.FreeCellProfileBridge
import CSLibExt.Complexity.NPComplete.FreeCellCertifiedExchange

/-!
# The geometry of reversible FreeCell play

In a well-formed task, start from a state reached up to order and another reached from it by
reversible moves. Short macro paths from both reach representatives of one normal form whose
twin-forgetting images agree up to order. The step counts are polynomially bounded in the suit
length, and the sizes of transfer records with twin names forgotten in the input length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation MetaMathlibExt BitstringEncoding

private theorem physical_path {i : FreeCellInstance} {s y : State} (hw : WellFormed i)
    (hs : ReachEq i s) (h : ReflTransGen (Rev i) s y) :
    ReachEq i y ∧ ReflTransGen (PhysStep i) (profile s) (profile y) := by
  induction h with
  | refl => exact ⟨hs, .refl⟩
  | tail _ he ih => exact ⟨reachEq_rev_step ih.1 he, ih.2.trans (rev_phys hw ih.1 he)⟩

/- **Common normal form.** For a well-formed task, a state `s` reached from the start up to order
and a state `y` reached from `s` by moves that keep the potential, both reach, within `D(n)` macro
steps whose records (twin names forgotten) have encodings of length at most `B(|enc i|)`, states
whose twin-forgetting images agree up to order. -/
theorem geom_main : ∃ D B : Polynomial ℕ, ∀ i : FreeCellInstance, WellFormed i →
    ∀ s y, ReachEq i s → ReflTransGen (Rev i) s y →
      ∃ t₁ t₂, RWithin (MacroRel i (B.eval (bitEncode i).length)) (D.eval i.1) s t₁ ∧
        RWithin (MacroRel i (B.eval (bitEncode i).length)) (D.eval i.1) y t₂ ∧
        Equiv (geomState t₁) (geomState t₂) := by
  obtain ⟨D, B, hN⟩ := normal_sim
  obtain ⟨E, C, hS⟩ := same_sim exchange_sim
  refine ⟨D + E, B + C, ?_⟩
  intro i hw s y hs h
  obtain ⟨hy, pp⟩ := physical_path hw hs h
  obtain ⟨U, hu⟩ := normal_exists (profile_physical hw hs)
  obtain ⟨V, hv⟩ := normal_exists (profile_physical hw hy)
  have eq := normal_reach pp hu hv
  have su := hN i hw _ _ ⟨profile s, U, hu, rfl, rfl⟩
  have yv := hN i hw _ _ ⟨profile y, V, hv, rfl, rfl⟩
  have vu := hS i hw _ _ ⟨V, U, ⟨hv.good, hu.good, eq.symm⟩, rfl, rfl⟩
  let b := B.eval (bitEncode i).length
  let c := C.eval (bitEncode i).length
  have su' := su.mono (Nat.le_add_right b c) (Nat.le_add_right _ (E.eval i.1))
  have yu := (yv.mono (Nat.le_add_right b c) le_rfl).trans (vu.mono (Nat.le_add_left c b) le_rfl)
  obtain ⟨x, hx, ex, px⟩ := su' s hs (live_profile (reachEq_profile_bounds hw hs).1).symm
  obtain ⟨z, hz, ez, pz⟩ := yu y hy (live_profile (reachEq_profile_bounds hw hy).1).symm
  obtain ⟨nx, sx⟩ := reachEq_profile_bounds hw hx
  obtain ⟨nz, sz⟩ := reachEq_profile_bounds hw hz
  simp only [Polynomial.eval_add]
  exact ⟨x, z, px, pz, geom_of_profile nx nz sx sz (ex.trans ez.symm)⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
