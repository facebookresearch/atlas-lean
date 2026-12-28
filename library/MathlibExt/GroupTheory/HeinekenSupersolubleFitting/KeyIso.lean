/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeySection

/-!
# Transport of the full-preimage factor decomposition
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
variable {A B : Type*} [Group A] [Group B] (e : A ≃* B)

/-- An isomorphism carries the derived center onto the derived center. -/
theorem map_J : (J A).map e.toMonoidHom = J B := by
  change (innerCenter (_root_.commutator A)).map e.toMonoidHom = innerCenter (_root_.commutator B)
  rw [map_inside _ e.injective, map_commutator_of_surjective (f := e.toMonoidHom) e.surjective]

private theorem map_line (D : Subgroup A) :
    (lineOf D).map e.toMonoidHom = lineOf (D.map e.toMonoidHom) := by
  change e.mapSubgroup (⁅D, D⁆ ⊓ J A) = _
  rw [e.mapSubgroup.map_inf]
  change (⁅D, D⁆).map e.toMonoidHom ⊓ (J A).map e.toMonoidHom = _
  rw [Subgroup.map_commutator, map_J]

/-- Transport a full-preimage decomposition and its central summands under a group isomorphism. -/
theorem Factors.transport {Y C : Subgroup A} (h : Factors A Y C) :
    Factors B (Y.map e.toMonoidHom) (C.map e.toMonoidHom) := by
  induction h with
  | start => rw [map_J, show (center A).map e.toMonoidHom =
      center B from Subgroup.map_center_eq e]; exact Factors.start
  | @append Y C D W U _ hn hJD hDR hw hUJ hsup hdis hint hcom hline ih =>
    rw [Subgroup.map_sup, Subgroup.map_sup, map_line]
    apply Factors.append (D := D.map e.toMonoidHom) (W := W.map e.toMonoidHom)
      (U := U.map e.toMonoidHom) ih (hn.map _ e.surjective)
    · rw [← map_J e]; exact map_mono hJD
    · rw [R, ← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective]
      exact map_mono hDR
    · exact ⟨(e.subgroupMap W).symm.trans hw.some⟩
    · rw [← map_J e]; exact map_mono hUJ
    · rw [hsup, Subgroup.map_sup]
    · exact disjoint_map e.injective hdis
    · change (e.mapSubgroup D ⊓ e.mapSubgroup Y) = _
      rw [← e.mapSubgroup.map_inf, hint]; exact map_J e
    · rw [← Subgroup.map_commutator, ← map_J e]; exact map_mono hcom
    · rw [← map_line]; exact disjoint_map e.injective hline

include e in
/-- Key-group membership is preserved by group isomorphisms. -/
theorem member_iso (h : Member A) : Member B := by
  have instFiniteA := h.finite
  have instFiniteB := Finite.of_surjective e e.surjective
  have hf := fifth_image e.toMonoidHom e.surjective h.fifth
  refine ⟨instFiniteB, perfect_of_fifth hf, ?_, ?_, hf, ?_⟩
  · intro K hn hp
    have hb := h.noFive (K.comap e) (hn.comap _) (hp.comap_of_injective e.toMonoidHom e.injective)
    rw [← map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective K]
    change K.comap e.toMonoidHom = ⊥ at hb
    rw [hb, Subgroup.map_bot]
  · rw [R, ← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective]
    exact h.derived.map _
  · simpa only [map_J, R, map_commutator_of_surjective (f := e.toMonoidHom) e.surjective] using
      Factors.transport e h.factors

end HeinekenWitness.Key
