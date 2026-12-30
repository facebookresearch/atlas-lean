/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.NumberTheory.FunctionField.Multiplicity

import MathlibExt.NumberTheory.PolynomialCharacterGaussSeries

/-!
# Character sums on monic polynomials

Transport the polynomial character cutoff from the quotient by the minimal polynomial
along the evaluation map onto a simple extension.
-/

open Finset Polynomial

namespace MetaMathlibExt.FiniteFieldLine

variable {K L : Type} [Field K] [Fintype K] [DecidableEq K] [Field L] [Algebra K L]

/-- The value of a multiplicative character on the evaluation of a polynomial at `θ`. -/
@[expose] public noncomputable def weight (K : Type) [Field K] [Algebra K L]
    (θ : L) (χ : MulChar L ℂ) : K[X] →* ℂ :=
  χ.toMonoidHom.comp (aeval θ).toMonoidHom

/-- Sum of a multiplicative weight over the monic polynomials of degree `j` over `K`. -/
@[expose] public noncomputable def sliceSum (w : K[X] →* ℂ) (j : ℕ) : ℂ :=
  ∑ f ∈ fixedDegreeMonic K j, w f

/-- By `MetaMathlibExt.fixedDegreeMonic_zero`, the degree-zero sum of a multiplicative
weight over a finite field is one. -/
public theorem sliceSum_zero (w : K[X] →* ℂ) : sliceSum w 0 = 1 := by
  simp [sliceSum, fixedDegreeMonic_zero]

/-- The degree-one sum of the evaluation weight is the character sum along `θ + K`. -/
public theorem sliceSum_one (θ : L) (χ : MulChar L ℂ) :
    sliceSum (weight K θ χ) 1 = ∑ a : K, χ (θ + algebraMap K L a) := by
  symm
  refine sum_bij (fun a _ => X + C a) ?_ ?_ ?_ ?_
  · intro a _
    exact mem_fixedDegreeMonic.mpr ⟨monic_X_add_C _, natDegree_X_add_C _⟩
  · exact fun _ _ _ _ he => C_injective (add_left_cancel he)
  · intro p hp
    obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hp
    exact ⟨_, mem_univ _, (hm.eq_X_add_C hd).symm⟩
  · intro a _
    change _ = χ (aeval θ (X + C a))
    simp

variable [Finite L]

/-- For a generator `θ` of a finite field extension and a nonprincipal character, all
monic sums from the extension degree onwards vanish by
`MathlibExt.NumberTheory.polynomial_character_cutoff`. -/
public theorem sliceSum_eq_zero {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤)
    {χ : MulChar L ℂ} (hχ : χ ≠ 1) {j : ℕ} (hj : Module.finrank K L ≤ j) :
    sliceSum (weight K θ χ) j = 0 := by
  classical
  have hi : IsIntegral K θ := IsIntegral.of_finite K θ
  let M := minpoly K θ
  let : Fact (Irreducible M) := ⟨minpoly.irreducible hi⟩
  let φ := AdjoinRoot.lift (algebraMap K L) θ (show eval₂ _ θ M = 0 from minpoly.aeval K θ)
  have ev (p : K[X]) : φ (AdjoinRoot.mk M p) = aeval θ p := AdjoinRoot.lift_mk _ _
  let η : MulChar (AdjoinRoot M) ℂ := ⟨χ.toMonoidHom.comp φ.toMonoidHom, by
    intro a ha
    change χ (φ a) = 0
    rw [not_iff_not.mpr isUnit_iff_ne_zero, not_not] at ha
    rw [ha, map_zero, MulChar.map_zero]⟩
  have hη : η ≠ 1 := by
    obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
    have hr := IntermediateField.adjoin_eq_top_iff.mp hθ
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨p, hp⟩ : ∃ p : K[X], aeval θ p = a := (aeval θ).mem_range.mp (by rw [hr]; trivial)
    have he := (ev p).trans hp
    have hu : IsUnit (AdjoinRoot.mk M p) := isUnit_iff_ne_zero.mpr fun h =>
      a.ne_zero (by rw [← he, h, map_zero])
    intro h
    apply ha
    rw [← he]
    exact (DFunLike.congr_fun h _).trans (MulChar.one_apply hu)
  have hd : M.natDegree ≤ j := by
    change (minpoly K θ).natDegree ≤ j
    rw [← IntermediateField.adjoin.finrank hi, hθ, IntermediateField.finrank_top']
    exact hj
  let inst : Fintype {p : K[X] // p.Monic ∧ p.natDegree = j} :=
    Fintype.subtype (fixedDegreeMonic K j) (fun _ => mem_fixedDegreeMonic)
  refine (sum_subtype (F := inst) (fixedDegreeMonic K j) (fun _ => mem_fixedDegreeMonic)
    (fun f => weight K θ χ f)).trans ?_
  refine Eq.trans ?_ (MathlibExt.NumberTheory.polynomial_character_cutoff M
    (minpoly.monic hi) η hη j hd)
  refine sum_congr rfl fun p _ => ?_
  change χ (aeval θ p.val) = χ (φ (AdjoinRoot.mk M p.val))
  rw [ev]

end MetaMathlibExt.FiniteFieldLine
