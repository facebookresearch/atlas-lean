/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# A real-valued extension of the dyadic norm to the abstract real field

The algebraic closure of the dyadic field and the usual complex field are uncountable
algebraically closed fields of the same cardinality and characteristic. Pull the spectral
norm back along a field isomorphism and restrict to the real subfield. This is a statement
about the underlying field, not its usual topology.
-/

namespace MathlibExt.NumberTheory
open Cardinal
open scoped Cardinal

private lemma padic_size (p : ℕ) [Fact p.Prime] : #ℚ_[p] = 𝔠 := by
  apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
  calc #ℚ_[p] ≤ #(PadicSeq p) := mk_quotient_le
       _ ≤ #(ℕ → ℚ) := mk_subtype_le _
       _ = 𝔠 := by simp [aleph0_power_aleph0]

/-- **The normalized two-adic absolute value on the rationals extends to the real field.**
No continuity for the usual real topology is asserted. The extension agrees on every
rational number, not merely on a choice of uniformizer. The extension is non-Archimedean.

Source: Pete L. Clark, *Algebraic Number Theory II: Valuations, Local Fields and Adeles*,
Example 1.42, pp. 38–39 (not read; unverified). The proof follows the abstract field isomorphism
between ℂ and ℂ_p in Chapter 2, §11.5 (p. 81) (not read; unverified), of the same source, using the
algebraic closure of ℚ₂ in place of its completion: its norm is pulled back along the isomorphism
and restricted to ℝ. -/
public theorem real_field_absolute_value_extends_two_adic :
    ∃ v : AbsoluteValue ℝ ℝ, IsNonarchimedean v ∧ ∀ q : ℚ, v (q:ℝ) = padicNorm 2 q := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := PadicAlgCl 2
  have sz : #L = 𝔠 := by
    refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] L).trans ?_) ?_
    · rw [padic_size,max_eq_left Cardinal.aleph0_le_continuum]
    · rw [← padic_size 2]; exact mk_le_of_injective (algebraMap ℚ_[2] L).injective
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := L)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.mp (by rw [sz,Cardinal.mk_complex]))
  let f := e.toRingHom.comp Complex.ofRealHom
  let v : AbsoluteValue ℝ ℝ := {
    toFun := fun x ↦ ‖f x‖
    map_mul' := fun x y ↦ by rw [map_mul,norm_mul]
    nonneg' := fun _ ↦ norm_nonneg _
    eq_zero' := fun _ ↦ norm_eq_zero.trans ((map_eq_zero f).trans Iff.rfl)
    add_le' := fun x y ↦ by rw [map_add]; exact norm_add_le .. }
  refine ⟨v,fun x y ↦ ?_,fun q ↦ ?_⟩
  · change ‖f (x+y)‖ ≤ _; rw [map_add]; exact PadicAlgCl.isNonarchimedean 2 ..
  · change ‖f (q:ℝ)‖ = _
    rw [map_ratCast,← map_ratCast (algebraMap ℚ_[2] L),PadicAlgCl.norm_extends]
    exact Padic.eq_padicNorm q

end MathlibExt.NumberTheory
