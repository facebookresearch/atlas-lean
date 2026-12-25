/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SBISequence.ExactPeriodicity
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exactness and coefficient loss in SBI diagrams

Preservation of homology carries all three exact SBI pairs through coefficients.
Faithful coefficients reflect these exactness statements. In contrast, killing a
monic connecting map while retaining a nonzero cyclic object gives a concrete
obstruction to exactness of the coefficient diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace CategoryTheory.NatSBIDiagram

open CategoryTheory.Limits

section ExactCoefficients

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  (X : NatSBIDiagram (A := C))

/-- Homology-preserving coefficients retain each of the three original exact SBI pairs. -/
lemma mapCoefficientObj_exact (hX : X.Exact) : (mapCoefficientObj F X).Exact where
  exact_SB n := by
    change ((ShortComplex.mk (X.S n) (X.B n) (X.S_comp_B n)).map F).Exact
    exact (hX.exact_SB n).map F
  exact_BI n := by
    change ((ShortComplex.mk (X.B n) (X.I (n + 1)) (X.B_comp_I n)).map F).Exact
    exact (hX.exact_BI n).map F
  exact_IS n := by
    change ((ShortComplex.mk (X.I (n + 2)) (X.S n) (X.I_comp_S n)).map F).Exact
    exact (hX.exact_IS n).map F

/-- Faithful homology-preserving coefficients reflect every original SBI exactness statement. -/
lemma exact_iff_mapCoefficientObj_exact [F.Faithful] :
    (mapCoefficientObj F X).Exact ↔ X.Exact := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro n
      let S := ShortComplex.mk (X.S n) (X.B n) (X.S_comp_B n)
      have hS : (S.map F).Exact := h.exact_SB n
      exact (S.exact_map_iff_of_faithful F).mp hS
    · intro n
      let S := ShortComplex.mk (X.B n) (X.I (n + 1)) (X.B_comp_I n)
      have hS : (S.map F).Exact := h.exact_BI n
      exact (S.exact_map_iff_of_faithful F).mp hS
    · intro n
      let S := ShortComplex.mk (X.I (n + 2)) (X.S n) (X.I_comp_S n)
      have hS : (S.map F).Exact := h.exact_IS n
      exact (S.exact_map_iff_of_faithful F).mp hS
  · exact mapCoefficientObj_exact F X

end ExactCoefficients

section FiniteExactCoefficients

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] (X : NatSBIDiagram (A := C))

/-- Finite-limit and finite-colimit preserving coefficients retain the original SBI exactness. -/
lemma mapCoefficientObj_exact_of_preservesFinite (hX : X.Exact) :
    (mapCoefficientObj F X).Exact := mapCoefficientObj_exact F X hX

end FiniteExactCoefficients

section ZeroCoefficients

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (X : NatSBIDiagram (A := C)) (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- A monic connecting arrow forces its original periodicity predecessor to be zero. -/
lemma S_eq_zero_of_mono_B (n : ℕ) [Mono (X.B n)] : X.S n = 0 := by
  apply (cancel_mono (X.B n)).mp
  simp only [X.S_comp_B, zero_comp]

/-- Exactness of the coefficient S-B pair cannot survive two zero maps at a nonzero middle term. -/
lemma not_mapCoefficientObj_exact_of_zero_pair (n : ℕ)
    (hS : F.map (X.S n) = 0) (hB : F.map (X.B n) = 0)
    (hId : (𝟙 (F.obj (X.HC n)) : F.obj (X.HC n) ⟶ F.obj (X.HC n)) ≠ 0) :
    ¬ (mapCoefficientObj F X).Exact := by
  intro h
  let Y := mapCoefficientObj F X
  have hYS : Y.S n = 0 := hS
  have hYB : Y.B n = 0 := hB
  letI : Epi (Y.S n) := (h.exact_SB n).epi_f_iff.mpr hYB
  have hz : Y.S n ≫ 𝟙 (Y.HC n) = Y.S n ≫ 0 := by rw [hYS]; simp
  exact hId ((cancel_epi (Y.S n)).mp hz)

/-- Killing a monic original connecting arrow obstructs coefficient exactness at a nonzero term. -/
lemma not_mapCoefficientObj_exact_of_mono_B (n : ℕ) [Mono (X.B n)]
    (hB : F.map (X.B n) = 0)
    (hId : (𝟙 (F.obj (X.HC n)) : F.obj (X.HC n) ⟶ F.obj (X.HC n)) ≠ 0) :
    ¬ (mapCoefficientObj F X).Exact := by
  apply X.not_mapCoefficientObj_exact_of_zero_pair F n _ hB hId
  rw [X.S_eq_zero_of_mono_B, F.map_zero]

end ZeroCoefficients

section FaithfulCoefficients

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.Faithful]

/-- Faithful coefficients cannot kill a nonzero original SBI morphism. -/
lemma mapCoefficientHom_ne_zero {X Y : NatSBIDiagram (A := C)} (f : X ⟶ Y) (hf : f ≠ 0) :
    mapCoefficientHom F f ≠ 0 := by
  intro h
  apply hf
  apply hom_ext
  · intro n
    apply F.map_injective
    have hn := congrArg
      (fun g : mapCoefficientObj F X ⟶ mapCoefficientObj F Y => g.hMap n) h
    change F.map (f.hMap n) = (0 : F.obj (X.H n) ⟶ F.obj (Y.H n)) at hn
    change F.map (f.hMap n) = F.map (0 : X.H n ⟶ Y.H n)
    exact hn.trans (F.map_zero (X.H n) (Y.H n)).symm
  · intro n
    apply F.map_injective
    have hn := congrArg
      (fun g : mapCoefficientObj F X ⟶ mapCoefficientObj F Y => g.hcMap n) h
    change F.map (f.hcMap n) = (0 : F.obj (X.HC n) ⟶ F.obj (Y.HC n)) at hn
    change F.map (f.hcMap n) = F.map (0 : X.HC n ⟶ Y.HC n)
    exact hn.trans (F.map_zero (X.HC n) (Y.HC n)).symm

end FaithfulCoefficients
end CategoryTheory.NatSBIDiagram
