/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Category.ModuleCat.Abelian
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# An incoming boundary of extension by zero

The embedding of nonnegative cochain degrees into integer cochain degrees is
outgoing-closed, but misses the incoming edge from minus one to zero.
Extending the nonnegative homotopy cofiber of a singleton identity therefore
differs from taking the homotopy cofiber after extension. The latter has a
nonzero rational source coordinate in degree minus one, while the former is
zero there. The witness uses the native cofiber inclusion and projection.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomotopyCofiberIncomingBoundaryTests

noncomputable section

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev nonnegativePoint : CochainComplex C ℕ :=
  (HomologicalComplex.single C (ComplexShape.up ℕ) 0).obj Q
private abbrev integerPoint : CochainComplex C ℤ := nonnegativePoint.extend e
private abbrev extendCofiber : CochainComplex C ℤ :=
  (HomologicalComplex.homotopyCofiber (𝟙 nonnegativePoint)).extend e
private abbrev cofiberExtend : CochainComplex C ℤ :=
  HomologicalComplex.homotopyCofiber (𝟙 integerPoint)

private lemma incomingEdge : (ComplexShape.up ℤ).Rel (-1) (e.f 0) := by
  change (-1 : ℤ) + 1 = 0
  norm_num

private lemma embedding_not_incoming_closed : ¬ e.IsTruncLE := by
  intro h
  have := h
  obtain ⟨n, hn⟩ := e.mem_prev incomingEdge
  change (n : ℤ) = -1 at hn
  omega

private lemma extendCofiber_zero_boundary : IsZero (extendCofiber.X (-1)) := by
  exact (HomologicalComplex.homotopyCofiber (𝟙 nonnegativePoint)).isZero_extend_X
    e (-1) (by
      intro n hn
      change (n : ℤ) = -1 at hn
      omega)

private def integerPoint_zero_iso : integerPoint.X 0 ≅ Q :=
  nonnegativePoint.extendXIso e (show e.f 0 = (0 : ℤ) by rfl) ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Q

private lemma integerEdge : (ComplexShape.up ℤ).Rel (-1) 0 := by
  change (-1 : ℤ) + 1 = 0
  norm_num

private def boundaryUnit : Q ⟶ cofiberExtend.X (-1) :=
  integerPoint_zero_iso.inv ≫
    HomologicalComplex.homotopyCofiber.inlX (𝟙 integerPoint) 0 (-1) integerEdge

private def boundaryReader : cofiberExtend.X (-1) ⟶ Q :=
  HomologicalComplex.homotopyCofiber.fstX (𝟙 integerPoint) (-1) 0 integerEdge ≫
    integerPoint_zero_iso.hom

private lemma boundaryUnit_reader : boundaryUnit ≫ boundaryReader = 𝟙 Q := by
  simp only [boundaryUnit, boundaryReader, Category.assoc,
    HomologicalComplex.homotopyCofiber.inlX_fstX_assoc,
    Iso.inv_hom_id]

private lemma boundaryUnit_nonzero : boundaryUnit ≠ 0 := by
  intro h
  have hv := boundaryUnit_reader
  rw [h, zero_comp] at hv
  have h1 := ConcreteCategory.congr_hom hv (1 : ℚ)
  change (0 : ℚ) = 1 at h1
  norm_num at h1

private lemma cofiberExtend_not_zero_boundary : ¬ IsZero (cofiberExtend.X (-1)) := by
  intro h
  exact boundaryUnit_nonzero (h.eq_of_tgt _ _)

private lemma no_cofiber_extension_iso : ¬ Nonempty (extendCofiber ≅ cofiberExtend) := by
  rintro ⟨a⟩
  let b := (HomologicalComplex.eval C (ComplexShape.up ℤ) (-1 : ℤ)).mapIso a
  exact cofiberExtend_not_zero_boundary (extendCofiber_zero_boundary.of_iso b.symm)

example :
    ¬ e.IsTruncLE ∧ IsZero (extendCofiber.X (-1)) ∧
      (boundaryUnit ≫ boundaryReader).hom (1 : ℚ) = 1 ∧
      boundaryUnit ≠ 0 ∧ ¬ Nonempty (extendCofiber ≅ cofiberExtend) := by
  refine ⟨embedding_not_incoming_closed, extendCofiber_zero_boundary,
    ?_, boundaryUnit_nonzero, no_cofiber_extension_iso⟩
  rw [boundaryUnit_reader]
  rfl

end

end HomotopyCofiberIncomingBoundaryTests
