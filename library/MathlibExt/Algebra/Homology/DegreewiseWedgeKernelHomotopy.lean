/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DegreewiseWedgeSequenceNaturality
public import Mathlib.Algebra.Homology.Linear

/-!
# The chain-level two-homotopy and natural splitting of the wedge sequence

Natural symmetrization and unshuffle prolong to chain maps in every
homological shape. They give the full short-complex homotopy from
twice the identity to zero, with square-zero adjacent components. If two
is a unit, scaling these chain maps by its inverse gives a splitting
natural in every chain map. No basis or flatness assumption is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uI

namespace exteriorPower

open CategoryTheory Limits

variable (R : Type uR) [CommRing R]
  {I : Type uI} (c : ComplexShape I)

local notation "F₁" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₁
local notation "F₂" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₂

/-- Symmetrization is the natural two-retraction from the tensor functor to the kernel functor.

\(\sigma:F_2\to F_1\).

Source: derived here. -/
def degreewiseWedgeTwoRetractionNat : F₂ ⟶ F₁ where
  app M := (twoTensorKernelHomotopy R M).h₁
  naturality M N f := kernelComplexMap_symmetrization R f.hom

/-- Its prolongation is a chain map from the tensor complex to the kernel complex.

\(\sigma_K:T(K)\to D(K)\).

Source: derived here. -/
def degreewiseWedgeTwoRetraction (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    (degreewiseWedgeKernelSequence R c K).X₂ ⟶
      (degreewiseWedgeKernelSequence R c K).X₁ :=
  (NatTrans.mapHomologicalComplex (degreewiseWedgeTwoRetractionNat R) c).app K

/-- The two chain maps give a homotopy from twice the sequence identity to zero.

\(2\,\mathrm{id}_{S(K)}\simeq0,\quad(h_0,h_1,h_2,h_3)=(0,\sigma_K,\chi_K,0)\).

Source: derived here. -/
def degreewiseWedgeKernelHomotopy (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    ShortComplex.Homotopy ((2 : ℕ) • (𝟙 (degreewiseWedgeKernelSequence R c K))) 0 where
  h₀ := 0
  h₀_f := by simp only [zero_comp]
  h₁ := degreewiseWedgeTwoRetraction R c K
  h₂ := degreewiseWedgeTwoSection R c K
  h₃ := 0
  g_h₃ := by simp only [comp_zero]
  comm₁ := by
    rw [two_nsmul]
    ext i : 1
    change 𝟙 (twoTensorKernelComplex R (K.X i)).X₁ +
        𝟙 (twoTensorKernelComplex R (K.X i)).X₁ =
      (twoTensorKernelComplex R (K.X i)).f ≫ (twoTensorKernelHomotopy R (K.X i)).h₁ + 0 + 0
    simpa only [two_nsmul, ShortComplex.add_τ₁, ShortComplex.id_τ₁,
      ShortComplex.zero_τ₁] using (twoTensorKernelHomotopy R (K.X i)).comm₁
  comm₂ := by
    rw [two_nsmul]
    ext i : 1
    change 𝟙 (twoTensorKernelComplex R (K.X i)).X₂ +
        𝟙 (twoTensorKernelComplex R (K.X i)).X₂ =
      (twoTensorKernelComplex R (K.X i)).g ≫ (twoTensorKernelHomotopy R (K.X i)).h₂ +
        (twoTensorKernelHomotopy R (K.X i)).h₁ ≫ (twoTensorKernelComplex R (K.X i)).f + 0
    simpa only [two_nsmul, ShortComplex.add_τ₂, ShortComplex.id_τ₂,
      ShortComplex.zero_τ₂] using (twoTensorKernelHomotopy R (K.X i)).comm₂
  comm₃ := by
    rw [two_nsmul]
    ext i : 1
    change 𝟙 (twoTensorKernelComplex R (K.X i)).X₃ +
        𝟙 (twoTensorKernelComplex R (K.X i)).X₃ =
      0 + (twoTensorKernelHomotopy R (K.X i)).h₂ ≫ (twoTensorKernelComplex R (K.X i)).g + 0
    simpa only [two_nsmul, ShortComplex.add_τ₃, ShortComplex.id_τ₃,
      ShortComplex.zero_τ₃] using (twoTensorKernelHomotopy R (K.X i)).comm₃

/-- The first sequence map followed by symmetrization is twice the kernel identity.

\(\sigma_K\circ i_K=2\,\mathrm{id}_{D(K)}\).

Source: derived here. -/
theorem degreewiseWedgeTwoRetraction_comp (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    (degreewiseWedgeKernelSequence R c K).f ≫ degreewiseWedgeTwoRetraction R c K =
      (2 : ℕ) • (𝟙 (degreewiseWedgeKernelSequence R c K).X₁) := by
  have h := (degreewiseWedgeKernelHomotopy R c K).comm₁
  simpa only [two_nsmul, ShortComplex.add_τ₁, ShortComplex.id_τ₁,
    ShortComplex.zero_τ₁, add_zero] using h.symm

/-- The middle homotopy equation is the sum of the two chain-level components.

\(i_K\circ\sigma_K+\chi_K\circ\mu_K=2\,\mathrm{id}_{T(K)}\).

Source: derived here. -/
theorem degreewiseWedge_middle_two (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    degreewiseWedgeTwoRetraction R c K ≫ (degreewiseWedgeKernelSequence R c K).f +
      (degreewiseWedgeKernelSequence R c K).g ≫ degreewiseWedgeTwoSection R c K =
        (2 : ℕ) • (𝟙 (degreewiseWedgeKernelSequence R c K).X₂) := by
  have h := (degreewiseWedgeKernelHomotopy R c K).comm₂
  simpa only [two_nsmul, ShortComplex.add_τ₂, ShortComplex.id_τ₂,
    ShortComplex.zero_τ₂, add_zero, add_comm] using h.symm

/-- The adjacent chain homotopy components have square-zero composite.

\(\sigma_K\circ\chi_K=0\).

Source: derived here. -/
theorem degreewiseWedge_adjacent_square_zero (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    degreewiseWedgeTwoSection R c K ≫ degreewiseWedgeTwoRetraction R c K = 0 := by
  ext i : 1
  change (twoTensorKernelHomotopy R (K.X i)).h₂ ≫
    (twoTensorKernelHomotopy R (K.X i)).h₁ = 0
  exact twoTensorKernelHomotopy_square_zero R (K.X i)

/-- Symmetrization commutes with every chain map of the wedge sequence.

\(\sigma_L\circ T(f)=D(f)\circ\sigma_K\).

Source: derived here. -/
theorem degreewiseWedgeTwoRetraction_naturality
    {K L : HomologicalComplex (ModuleCat.{uM} R) c} (f : K ⟶ L) :
    (degreewiseWedgeKernelSequenceMap R c f).τ₂ ≫ degreewiseWedgeTwoRetraction R c L =
      degreewiseWedgeTwoRetraction R c K ≫ (degreewiseWedgeKernelSequenceMap R c f).τ₁ :=
  (NatTrans.mapHomologicalComplex (degreewiseWedgeTwoRetractionNat R) c).naturality f

private theorem inverse_two_id
    (X : HomologicalComplex (ModuleCat.{max uR uM} R) c) (u : Rˣ) (hu : (u : R) = 2) :
    (↑u⁻¹ : R) • ((2 : ℕ) • (𝟙 X)) = 𝟙 X := by
  have h₂ : (2 : ℕ) • (𝟙 X) = (2 : R) • (𝟙 X) := by
    simp only [two_nsmul, two_smul]
  rw [h₂, smul_smul, ← hu]
  simp

/-- When two is a unit the scaled two-homotopy gives a splitting of complexes.

\(r=u^{-1}\sigma_K,\quad s=u^{-1}\chi_K,\quad u=2\in R^\times\).

Source: derived here. -/
def degreewiseWedgeKernelSplitting (K : HomologicalComplex (ModuleCat.{uM} R) c)
    (u : Rˣ) (hu : (u : R) = 2) : (degreewiseWedgeKernelSequence R c K).Splitting where
  r := (↑u⁻¹ : R) • degreewiseWedgeTwoRetraction R c K
  s := (↑u⁻¹ : R) • degreewiseWedgeTwoSection R c K
  f_r := by
    rw [Linear.comp_smul, degreewiseWedgeTwoRetraction_comp]
    exact inverse_two_id R c _ u hu
  s_g := by
    rw [Linear.smul_comp, degreewiseWedgeTwoSection_comp]
    exact inverse_two_id R c _ u hu
  id := by
    rw [Linear.smul_comp, Linear.comp_smul, ← smul_add, degreewiseWedge_middle_two]
    exact inverse_two_id R c _ u hu

/-- The scaled kernel retraction is natural in arbitrary chain maps.

\(r_L\circ T(f)=D(f)\circ r_K\).

Source: derived here. -/
theorem degreewiseWedgeKernelSplitting_r_naturality
    {K L : HomologicalComplex (ModuleCat.{uM} R) c} (f : K ⟶ L)
    (u : Rˣ) (hu : (u : R) = 2) :
    (degreewiseWedgeKernelSequenceMap R c f).τ₂ ≫ (degreewiseWedgeKernelSplitting R c L u hu).r =
      (degreewiseWedgeKernelSplitting R c K u hu).r ≫
        (degreewiseWedgeKernelSequenceMap R c f).τ₁ := by
  change (degreewiseWedgeKernelSequenceMap R c f).τ₂ ≫
      (↑u⁻¹ : R) • degreewiseWedgeTwoRetraction R c L =
    ((↑u⁻¹ : R) • degreewiseWedgeTwoRetraction R c K) ≫
      (degreewiseWedgeKernelSequenceMap R c f).τ₁
  rw [Linear.comp_smul, Linear.smul_comp, degreewiseWedgeTwoRetraction_naturality]

/-- The scaled exterior section is natural in arbitrary chain maps.

\(s_L\circ\Lambda^2(f)=T(f)\circ s_K\).

Source: derived here. -/
theorem degreewiseWedgeKernelSplitting_s_naturality
    {K L : HomologicalComplex (ModuleCat.{uM} R) c} (f : K ⟶ L)
    (u : Rˣ) (hu : (u : R) = 2) :
    (degreewiseWedgeKernelSequenceMap R c f).τ₃ ≫ (degreewiseWedgeKernelSplitting R c L u hu).s =
      (degreewiseWedgeKernelSplitting R c K u hu).s ≫
        (degreewiseWedgeKernelSequenceMap R c f).τ₂ := by
  change (degreewiseWedgeKernelSequenceMap R c f).τ₃ ≫
      (↑u⁻¹ : R) • degreewiseWedgeTwoSection R c L =
    ((↑u⁻¹ : R) • degreewiseWedgeTwoSection R c K) ≫
      (degreewiseWedgeKernelSequenceMap R c f).τ₂
  rw [Linear.comp_smul, Linear.smul_comp, degreewiseWedgeTwoSection_naturality]

end exteriorPower
