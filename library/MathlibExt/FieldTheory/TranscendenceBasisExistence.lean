/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

public section

open Cardinal

universe u v w w'

/-- Every field extension `E/F` has a transcendence basis. Any two such bases have the
same cardinality, with no finiteness assumption and with index types in possibly different
universes.

Source: [*The Stacks Project* (Section 9.26, Lemma 9.26.3, Tag 030F)][stacks-project]
(not read; unverified). -/
theorem Field.exists_transcendenceBasis_and_cardinalMk_eq
    (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] :
    (∃ (ι : Type v) (x : ι → E), IsTranscendenceBasis F x) ∧
      ∀ {ι : Type w} {κ : Type w'} {x : ι → E} {y : κ → E},
        IsTranscendenceBasis F x → IsTranscendenceBasis F y → lift.{w'} #ι = lift.{w} #κ := by
  refine ⟨?_, fun hx hy => hx.lift_cardinalMk_eq hy⟩
  have hGen : Algebra.IsAlgebraic (Algebra.adjoin F (Set.univ : Set E)) E := by
    rw [Algebra.adjoin_univ]
    have := Algebra.isIntegral_of_surjective (R := (⊤ : Subalgebra F E)) (B := E)
      fun x => ⟨⟨x, by simp⟩, rfl⟩
    infer_instance
  have hEmpty : AlgebraicIndepOn F id (∅ : Set E) :=
    (algebraicIndependent_empty_iff F E).2 (FaithfulSMul.algebraMap_injective F E)
  obtain ⟨s, _, _, hs⟩ :=
    exists_isTranscendenceBasis_between ∅ Set.univ (Set.empty_subset _) hEmpty
  exact ⟨s, Subtype.val, hs⟩
