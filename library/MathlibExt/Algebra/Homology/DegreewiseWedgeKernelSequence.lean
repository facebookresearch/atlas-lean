/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorKernelFunctor
public import MathlibExt.Algebra.Homology.HomologySequenceTwoSection
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The degreewise wedge-kernel homology sequence

The zero-preserving degree-two kernel functor gives a short exact
sequence of homological complexes in every shape. The natural unshuffle
components form a chain two-section. The homology-sequence boundary
is therefore killed by two. The construction uses short-complex
projection functors and their complex prolongations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uI

namespace exteriorPower

open CategoryTheory

variable (R : Type uR) [CommRing R]
  {I : Type uI} (c : ComplexShape I)

local notation "F₁" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₁
local notation "F₂" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₂
local notation "F₃" => twoTensorKernelFunctor.{uR, uM} R ⋙ ShortComplex.π₃

/-- Natural unshuffle gives the two-section between the third and second degreewise functors.

\(\chi:F_3\to F_2,\quad\chi_M=\delta_M\).

Source: derived here. -/
def degreewiseWedgeTwoSectionNat : F₃ ⟶ F₂ where
  app M := (twoTensorKernelHomotopy R M).h₂
  naturality M N f := kernelComplexMap_unshuffle R f.hom

/-- A homological complex has the degreewise wedge-kernel sequence.

\(0\to\ker\mu_{K^\bullet}\to K^\bullet\otimes_{\mathrm{diag}}K^\bullet
\to\wedge^2_{\mathrm{diag}}K^\bullet\to0\).

Source: derived here. -/
def degreewiseWedgeKernelSequence (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    ShortComplex (HomologicalComplex (ModuleCat.{max uR uM} R) c) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex
      (Functor.whiskerLeft (twoTensorKernelFunctor R) ShortComplex.π₁Toπ₂) c).app K)
    ((NatTrans.mapHomologicalComplex
      (Functor.whiskerLeft (twoTensorKernelFunctor R) ShortComplex.π₂Toπ₃) c).app K)
    (by
      ext i : 1
      change (twoTensorKernelComplex R (K.X i)).f ≫
        (twoTensorKernelComplex R (K.X i)).g = 0
      exact (twoTensorKernelComplex R (K.X i)).zero)

/-- The degreewise sequence is short exact by the kernel sequence at every index.

\(S(K^\bullet)\text{ is short exact}\).

Source: derived here. -/
theorem degreewiseWedgeKernelSequence_shortExact
    (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    (degreewiseWedgeKernelSequence R c K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  change (twoTensorKernelComplex R (K.X i)).ShortExact
  exact twoTensorKernelComplex_shortExact R (K.X i)

/-- The natural unshuffle components form a chain two-section of the last sequence map.

\(\chi_K:\wedge^2_{\mathrm{diag}}K^\bullet\to
K^\bullet\otimes_{\mathrm{diag}}K^\bullet\).

Source: derived here. -/
def degreewiseWedgeTwoSection (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    (degreewiseWedgeKernelSequence R c K).X₃ ⟶
      (degreewiseWedgeKernelSequence R c K).X₂ :=
  (NatTrans.mapHomologicalComplex (degreewiseWedgeTwoSectionNat R) c).app K

/-- Its composite with wedge is twice the identity on the exterior complex.

\(\mu_K\circ\chi_K=2\,\mathrm{id}\).

Source: derived here. -/
theorem degreewiseWedgeTwoSection_comp
    (K : HomologicalComplex (ModuleCat.{uM} R) c) :
    degreewiseWedgeTwoSection R c K ≫ (degreewiseWedgeKernelSequence R c K).g =
      (2 : ℕ) • (𝟙 (degreewiseWedgeKernelSequence R c K).X₃) := by
  rw [two_nsmul]
  ext i : 1
  change (twoTensorKernelHomotopy R (K.X i)).h₂ ≫
      (twoTensorKernelComplex R (K.X i)).g =
    𝟙 (twoTensorKernelComplex R (K.X i)).X₃ + 𝟙 (twoTensorKernelComplex R (K.X i)).X₃
  have h := (twoTensorKernelHomotopy R (K.X i)).comm₃
  simpa only [two_nsmul, ShortComplex.add_τ₃, ShortComplex.id_τ₃,
    ShortComplex.zero_τ₃, zero_add, add_zero] using h.symm

/-- Every connecting morphism of the degreewise wedge sequence is killed by two.

\(2\partial_{i,j}=0\quad(c(i,j))\).

Source: derived here. -/
theorem degreewiseWedgeKernelSequence_boundary_two
    (K : HomologicalComplex (ModuleCat.{uM} R) c) (i j : I) (hij : c.Rel i j) :
    (2 : ℕ) • (degreewiseWedgeKernelSequence_shortExact R c K).δ i j hij = 0 :=
  (degreewiseWedgeKernelSequence_shortExact R c K).δ_two_eq_zero_of_two_section
    (degreewiseWedgeTwoSection R c K) (degreewiseWedgeTwoSection_comp R c K) i j hij

end exteriorPower
