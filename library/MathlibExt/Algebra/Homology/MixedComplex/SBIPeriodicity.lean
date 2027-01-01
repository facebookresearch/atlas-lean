/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesTail
public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor
public import MathlibExt.Algebra.Homology.ConnesSBI.Coefficients

/-!
# Coefficient periodicity of a mixed complex

The original mixed complex supplies its Connes short exact sequence and the SBI
connecting map. Its ordinary homology controls every iterated periodicity interval.
Coefficients retain the original I-B characteristic and preserve the earned
periodicity isomorphisms. A killed monic mixed boundary can obstruct SBI exactness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace MixedComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [Abelian C] (M : MixedComplex C)

/-- Iterate the actual SBI periodicity arrows supplied by the original mixed complex. -/
abbrev connesIteratedS (n k : ℕ) :
    M.connesCyclicData.HC (evenDegree n k) ⟶ M.connesCyclicData.HC n :=
  M.connesSBIPresentation.sbiDiagram.iteratedS n k

/-- The single-step mixed-complex periodicity is the original Connes S arrow. -/
@[simp]
lemma connesIteratedS_one (n : ℕ) : M.connesIteratedS n 1 = M.connesCyclicData.S n :=
  M.connesSBIPresentation.sbiDiagram.iteratedS_one n

/-- The actual ordinary inclusion is killed at every nonempty periodicity interval endpoint. -/
@[reassoc (attr := simp)]
lemma connes_I_comp_iteratedS (n k : ℕ) :
    M.connesCyclicData.I (evenDegree n (k + 1)) ≫ M.connesIteratedS n (k + 1) = 0 :=
  M.connesSBIPresentation.sbiDiagram.I_comp_iteratedS_succ n k

/-- The original connecting map kills every nonempty periodicity interval. -/
@[reassoc (attr := simp)]
lemma connes_iteratedS_comp_B (n k : ℕ) :
    M.connesIteratedS n (k + 1) ≫ M.connesCyclicData.B n = 0 :=
  M.connesSBIPresentation.sbiDiagram.iteratedS_succ_comp_B n k

/-- A vanishing interval of the original b-homology gives the Connes periodicity isomorphism. -/
def connesPeriodicityHomologyIso (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (M.underlying.homology (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (M.underlying.homology (evenDegree n r + 2))) :
    M.connesCyclicData.HC (evenDegree n k) ≅ M.connesCyclicData.HC n :=
  M.connesSBIPresentation.sbiDiagram.periodicityIso
    M.connesSBIPresentation.sbiDiagram_exact n k h₁ h₂

/-- The hom of the earned isomorphism is the actual original Connes periodicity composite. -/
@[simp]
lemma connesPeriodicityHomologyIso_hom (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (M.underlying.homology (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (M.underlying.homology (evenDegree n r + 2))) :
    (M.connesPeriodicityHomologyIso n k h₁ h₂).hom = M.connesIteratedS n k := rfl

/-- Actual presentation morphisms commute with the complete mixed periodicity interval. -/
@[reassoc]
lemma connesIteratedS_naturality {N : MixedComplex C}
    (f : M.connesSBIPresentation ⟶ N.connesSBIPresentation) (n k : ℕ) :
    M.connesIteratedS n k ≫ f.hcMap n =
      f.hcMap (evenDegree n k) ≫ N.connesIteratedS n k :=
  M.connesSBIPresentation.sbiDiagram.iteratedS_naturality f.toSBIHom n k

/-- A monic original mixed homology operator makes the degree-zero connecting arrow monic. -/
lemma connes_mono_B_zero [Mono (M.homologyB 0)] : Mono (M.connesCyclicData.B 0) := by
  letI := M.connesCyclicData.isIso_I_zero
  let e : M.underlying.homology 0 ≅ M.connesCyclicData.HC 0 :=
    asIso (M.connesCyclicData.I 0)
  have h : e.hom ≫ M.connesCyclicData.B 0 = M.homologyB 0 :=
    M.connes_I_comp_B_eq_homologyB 0
  have hb : M.connesCyclicData.B 0 = e.inv ≫ M.homologyB 0 := by
    calc
      _ = (e.inv ≫ e.hom) ≫ M.connesCyclicData.B 0 := by
        rw [e.inv_hom_id, Category.id_comp]
      _ = _ := by rw [Category.assoc, h]
  rw [hb]
  infer_instance

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The coefficient SBI diagram retains the homology of the actual original Connes construction. -/
abbrev connesCoefficientSBI : NatSBIDiagram (A := D) :=
  ConnesSBIPresentation.coefficientDiagram F M.connesSBIPresentation

/-- Coefficients retain the original mixed homology operator through the actual I-B formula. -/
lemma connesCoefficientSBI_I_comp_B (n : ℕ) :
    (M.connesCoefficientSBI F).I n ≫ (M.connesCoefficientSBI F).B n =
      F.map (M.homologyB n) := by
  change F.map (M.connesCyclicData.I n) ≫ F.map (M.connesCyclicData.B n) = _
  rw [← F.map_comp, M.connes_I_comp_B_eq_homologyB]

/-- The coefficient diagram retains the original complete periodicity interval. -/
lemma connesCoefficientSBI_iteratedS (n k : ℕ) :
    (M.connesCoefficientSBI F).iteratedS n k = F.map (M.connesIteratedS n k) :=
  ConnesSBIPresentation.coefficientDiagram_iteratedS F M.connesSBIPresentation n k

/-- Vanishing homology boundary kills the degree-zero coefficient connecting map. -/
lemma connesCoefficientSBI_B_zero (h : F.map (M.homologyB 0) = 0) :
    (M.connesCoefficientSBI F).B 0 = 0 := by
  letI := M.connesCyclicData.isIso_I_zero
  letI : IsIso ((M.connesCoefficientSBI F).I 0) := by
    change IsIso (F.map (M.connesCyclicData.I 0))
    infer_instance
  apply (cancel_epi ((M.connesCoefficientSBI F).I 0)).mp
  simp only [M.connesCoefficientSBI_I_comp_B F 0, h, comp_zero]
  rfl

end MixedComplex

namespace MixedComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (M : MixedComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Homology-preserving coefficients retain the exactness of the original mixed SBI diagram. -/
lemma connesCoefficientSBI_exact [F.PreservesHomology] : (M.connesCoefficientSBI F).Exact :=
  ConnesSBIPresentation.coefficientDiagram_exact F M.connesSBIPresentation

/-- Killing a monic mixed homology boundary at a nonzero cyclic object loses SBI exactness. -/
lemma connesCoefficientSBI_not_exact [Mono (M.homologyB 0)]
    (h : F.map (M.homologyB 0) = 0)
    (hId : (𝟙 (F.obj (M.connesCyclicData.HC 0)) :
      F.obj (M.connesCyclicData.HC 0) ⟶ F.obj (M.connesCyclicData.HC 0)) ≠ 0) :
    ¬ (M.connesCoefficientSBI F).Exact := by
  letI : Mono (M.connesSBIPresentation.sbiDiagram.B 0) := M.connes_mono_B_zero
  exact M.connesSBIPresentation.sbiDiagram.not_mapCoefficientObj_exact_of_mono_B
    F 0 (M.connesCoefficientSBI_B_zero F h) hId

end MixedComplex
