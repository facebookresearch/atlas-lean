/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarProductDefectFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exact torsion and coinvariant layers of scalar products

The native six-term scalar-product sequence has exact left and right rows.
When the first scalar is epic, the three torsion terms form a short exact row.
When the second scalar is monic, the three coinvariant terms form a short exact
row. These are actual divisibility and torsion-free conditions on the original
object; no comparison invertibility or splitting is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (M : C) (n m : ℤ)
local notation "K₁" => scalarProductKernelFirst M n m
local notation "K₂" => scalarProductKernelSecond M n m
local notation "Q₁" => scalarProductCokernelFirst M n m
local notation "Q₂" => scalarProductCokernelSecond M n m
local notation "δ" => scalarProductConnecting M n m

/-- The three original scalar-torsion objects form their exact native kernel row. -/
def scalarProductKernelRow : ShortComplex C :=
  (scalarProductDefectSequence_exact M n m).sc' 0 1 2

/-- The three original scalar-coinvariant objects form their exact native cokernel row. -/
def scalarProductCokernelRow : ShortComplex C :=
  (scalarProductDefectSequence_exact M n m).sc' 3 4 5

/-- Exactness at the middle scalar-torsion object is part of the native product sequence. -/
theorem scalarProductKernelRow_exact : (scalarProductKernelRow M n m).Exact :=
  (scalarProductDefectSequence_exact M n m).exact' 0 1 2

/-- Exactness at the middle scalar-coinvariant object is part of the native product sequence. -/
theorem scalarProductCokernelRow_exact : (scalarProductCokernelRow M n m).Exact :=
  (scalarProductDefectSequence_exact M n m).exact' 3 4 5

/-- The first scalar-torsion map is always monic. -/
instance scalarProductKernelFirst_mono : Mono K₁ := by
  dsimp [scalarProductKernelFirst, kernel.map]
  infer_instance

/-- The last scalar-coinvariant map is always epic. -/
instance scalarProductCokernelSecond_epi : Epi Q₂ := by
  dsimp [scalarProductCokernelSecond]
  infer_instance

/-- The last scalar-torsion map is epic exactly when its connecting obstruction vanishes. -/
theorem scalarProductKernelSecond_epi_iff_connecting_zero : Epi K₂ ↔ δ = 0 := by
  constructor
  · intro h
    letI := h
    apply (cancel_epi K₂).1
    simpa only [Limits.comp_zero] using
      (scalarProductDefectSequence_exact M n m).zero 1 (by decide)
  · intro h
    let S := (scalarProductDefectSequence_exact M n m).sc' 1 2 3
    have hS : S.Exact := (scalarProductDefectSequence_exact M n m).exact' 1 2 3
    exact (S.exact_iff_epi h).1 hS

/-- The first scalar-coinvariant map is monic exactly when its connecting obstruction vanishes. -/
theorem scalarProductCokernelFirst_mono_iff_connecting_zero : Mono Q₁ ↔ δ = 0 := by
  constructor
  · intro h
    letI := h
    apply (cancel_mono Q₁).1
    simpa only [Limits.zero_comp] using
      (scalarProductDefectSequence_exact M n m).zero 2 (by decide)
  · intro h
    let S := (scalarProductDefectSequence_exact M n m).sc' 2 3 4
    have hS : S.Exact := (scalarProductDefectSequence_exact M n m).exact' 2 3 4
    exact (S.exact_iff_mono h).1 hS

/-- Divisibility by the first original scalar kills the connecting obstruction. -/
theorem scalarProductConnecting_zero_of_first_epi [Epi (n • 𝟙 M)] : δ = 0 :=
  (isZero_cokernel_of_epi (n • 𝟙 M)).eq_of_tgt _ _

/-- Torsion-freeness for the second original scalar kills the connecting obstruction. -/
theorem scalarProductConnecting_zero_of_second_mono [Mono (m • 𝟙 M)] : δ = 0 :=
  (isZero_kernel_of_mono (m • 𝟙 M)).eq_of_src _ _

/-- An epic first scalar gives a short exact sequence of the three actual torsion terms. -/
theorem scalarProductKernelRow_shortExact [Epi (n • 𝟙 M)] :
    (scalarProductKernelRow M n m).ShortExact where
  exact := scalarProductKernelRow_exact M n m
  mono_f := inferInstanceAs (Mono K₁)
  epi_g := (scalarProductKernelSecond_epi_iff_connecting_zero M n m).2
    (scalarProductConnecting_zero_of_first_epi M n m)

/-- A monic second scalar gives a short exact sequence of the three actual quotient terms. -/
theorem scalarProductCokernelRow_shortExact [Mono (m • 𝟙 M)] :
    (scalarProductCokernelRow M n m).ShortExact where
  exact := scalarProductCokernelRow_exact M n m
  mono_f := (scalarProductCokernelFirst_mono_iff_connecting_zero M n m).2
    (scalarProductConnecting_zero_of_second_mono M n m)
  epi_g := inferInstanceAs (Epi Q₂)

end CategoryTheory.ShortComplex
