/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# Embeddings of countable fields

Over a countable base field a transcendence basis of an uncountable
extension is uncountable. This provides enough independent elements
to embed any countable extension in an uncountable algebraically
closed extension of the same base. For a countable field of characteristic
zero, we also send a given transcendental element to a complex number
outside the closed unit disk.
-/

open Cardinal IntermediateField

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {K E F : Type} [Field K] [Field E] [Field F]

/-- An algebraic extension of a countable field is countable, by
`Algebraic.countable` applied to the entire extension. -/
public theorem countable_algebraic (K E : Type) [Field K] [Field E] [Algebra K E]
    [Countable K] [Algebra.IsAlgebraic K E] : Countable E := by
  have h : (Set.univ : Set E).Countable := (Algebraic.countable K E).mono
    (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)
  exact Set.countable_univ_iff.mp h

/-- By `IntermediateField.cardinalMk_adjoin_le`, adjoining countably many
elements to a countable field gives a countable field. -/
public theorem countable_adjoin (K : Type) [Field K] [Algebra K E] [Countable K]
    {s : Set E} (hs : s.Countable) : Countable (adjoin K s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le K s).trans
    (max_le (max_le mk_le_aleph0 hs.le_aleph0) le_rfl))

/-- Extend a chosen embedding of a countable base to a countable
extension when the target is uncountable and algebraically closed. -/
public theorem extend_embedding (E : Type) [Field E] [Algebra K E] [Countable K]
    [Countable E] [IsAlgClosed F] (hf : Uncountable F) (σ : K →+* F) :
    ∃ τ : E →+* F, ∀ x, τ (algebraMap K E x) = σ x := by
  let := σ.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K F
  have ht' : ℵ₀ < #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 aleph0_lt_mk]
    exact aleph0_lt_mk
  obtain ⟨i⟩ : Nonempty (s ↪ t) := (mk_le_aleph0 (α := s)).trans ht'.le
  let e := hs.1.aevalEquivField.symm.trans (ht.1.comp i i.injective).aevalEquivField
  have := hs.isAlgebraic_field
  obtain ⟨τ, _⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((IntermediateField.val _).comp e.toAlgHom)
  exact ⟨τ.toRingHom, τ.commutes⟩

private theorem exists_large : ∃ z : ℂ, 1 < ‖z‖ ∧ Transcendental ℚ z := by
  by_contra! h
  have hs : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hne : Set.Nonempty {z : ℂ | 1 < ‖z‖} := ⟨2, by simp⟩
  have hf : Set.Countable {z : ℂ | 1 < ‖z‖} := (Algebraic.countable ℚ ℂ).mono (by
    intro z hz
    exact not_not.mp (h z hz))
  exact not_le_of_gt aleph0_lt_continuum
    ((continuum_le_cardinal_of_isOpen ℂ hs hne).trans hf.le_aleph0)

/-- A countable field of characteristic zero embeds in the complex
numbers so that a given transcendental element has norm greater than one. -/
public theorem transcendental_embedding [Countable K] [CharZero K] {x : K}
    (hx : Transcendental ℚ x) : ∃ σ : K →+* ℂ, 1 < ‖σ x‖ := by
  obtain ⟨z, hz, ht⟩ := exists_large
  let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans
    (RatFunc.algEquivOfTranscendental z ht)
  let σ := (ℚ⟮z⟯.val.comp e.toAlgHom).toRingHom
  have : Countable ℚ⟮x⟯ := countable_adjoin ℚ (Set.countable_singleton x)
  have hc : Uncountable ℂ := aleph0_lt_mk_iff.mp (mk_complex.symm ▸ aleph0_lt_continuum)
  obtain ⟨τ, hτ⟩ := extend_embedding K hc σ
  refine ⟨τ, ?_⟩
  have he := hτ (RatFunc.algEquivOfTranscendental x hx RatFunc.X)
  change τ ↑(RatFunc.algEquivOfTranscendental x hx RatFunc.X) =
    ↑(RatFunc.algEquivOfTranscendental z ht
      ((RatFunc.algEquivOfTranscendental x hx).symm
        (RatFunc.algEquivOfTranscendental x hx RatFunc.X))) at he
  rw [AlgEquiv.symm_apply_apply, RatFunc.algEquivOfTranscendental_X,
    RatFunc.algEquivOfTranscendental_X] at he
  rwa [he]

end MathlibExt.GroupTheory.LinearGroupFreePair
