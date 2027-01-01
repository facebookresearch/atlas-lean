/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Data.Rat.Encodable
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Cardinality

/-!
# A countable field of infinite transcendence degree

The algebraic closure of the rational function field over `ℚ` in countably infinitely many
variables is countable. For every finitely generated subfield `E`, it contains an element
transcendental over `E`.
-/

@[expose] public section

open Cardinal IntermediateField

namespace MathlibExt.NumberTheory.Arboreal

/-- An algebraically closed ambient field with countably many independent parameters. -/
abbrev Ambient := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℚ))

/-- The ambient field is countable. -/
theorem ambient_countable : Countable Ambient := by
  let K := FractionRing (MvPolynomial ℕ ℚ)
  have hc : Countable K := Cardinal.mk_le_aleph0_iff.mp (by simp [K, Cardinal.mk_fractionRing])
  have ha := Algebraic.countable K Ambient
  have hu : {x : Ambient | IsAlgebraic K x} = Set.univ :=
    Set.eq_univ_of_forall (Algebra.IsAlgebraic.isAlgebraic (R := K))
  exact Set.countable_univ_iff.mp (hu ▸ ha)

/-- Every finitely generated subfield omits a transcendental parameter. -/
theorem ambient_fresh (E : IntermediateField ℚ Ambient) (hE : E.FG) :
    ∃ t : Ambient, Transcendental E t := by
  obtain ⟨s, rfl⟩ := hE
  by_contra! hall
  have hi : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (s : Set Ambient)) Ambient :=
    ⟨fun x ↦ by simpa [Transcendental] using hall x⟩
  have ha : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set Ambient)) Ambient :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hi
  have hf := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (s : Set Ambient)
  let R := MvPolynomial ℕ ℚ
  let F := FractionRing R
  let i := (algebraMap R F).toRatAlgHom
  let j := (algebraMap F Ambient).toRatAlgHom
  have hbig := trdeg_le_of_injective (j.comp i)
    ((algebraMap F Ambient).injective.comp (IsFractionRing.injective R F))
  have h0 : ℵ₀ ≤ Algebra.trdeg ℚ Ambient := by simpa [R] using hbig
  exact (Cardinal.lt_aleph0_of_finite (↥s)).not_ge (h0.trans hf)

end MathlibExt.NumberTheory.Arboreal
