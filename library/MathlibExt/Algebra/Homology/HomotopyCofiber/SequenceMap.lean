/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.KernelCokernel
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Maps of cofiber sequences and shifted homology

A commuting square of chain maps induces the target map, the cofiber map,
and the negative source-shift map. These form a morphism of the actual
cofiber short exact sequences. The constructed shift-homology chart is
natural, including the minus sign in the shifted differential.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y X' Y' : ChainComplex C ℤ}

/-- A source chain map acts on the preceding components of the negative shift.

For \(u:X\to X'\), the component in degree \(n\) is \(u_{n-1}\), and
both differentials are the negatives of the corresponding original differentials. -/
def cofiberShiftMap (u : X ⟶ X') : cofiberShift X ⟶ cofiberShift X' where
  f n := u.f (n - 1)
  comm' n m _ := by
    change u.f (n - 1) ≫ (-X'.d (n - 1) (m - 1)) =
      (-X.d (n - 1) (m - 1)) ≫ u.f (m - 1)
    simpa only [Preadditive.neg_comp, Preadditive.comp_neg] using
      congrArg Neg.neg (u.comm (n - 1) (m - 1))

@[simp]
lemma cofiberShiftMap_f (u : X ⟶ X') (n : ℤ) :
    (cofiberShiftMap u).f n = u.f (n - 1) := rfl

/-- The negative-shift map preserves identity chain maps. -/
@[simp]
lemma cofiberShiftMap_id : cofiberShiftMap (𝟙 X) = 𝟙 (cofiberShift X) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [cofiberShiftMap_f, HomologicalComplex.id_f]

/-- The negative-shift map preserves the order of chain-map composition. -/
@[simp]
lemma cofiberShiftMap_comp {X'' : ChainComplex C ℤ} (u : X ⟶ X') (v : X' ⟶ X'') :
    cofiberShiftMap (u ≫ v) = cofiberShiftMap u ≫ cofiberShiftMap v := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [cofiberShiftMap_f, HomologicalComplex.comp_f]

/-- The cycle chart of the negative shift is natural under source chain maps. -/
@[reassoc]
lemma cofiberShiftCycleMap_naturality (u : X ⟶ X') (n : ℤ) :
    cyclesMap (cofiberShiftMap u) n ≫ cofiberShiftCycleMap X' n =
      cofiberShiftCycleMap X n ≫ cyclesMap u (n - 1) := by
  apply (cancel_mono (X'.iCycles (n - 1))).1
  simp only [Category.assoc, cofiberShiftCycleMap_i,
    cofiberShiftCycleMap_i_assoc, cyclesMap_i, cyclesMap_i_assoc, cofiberShiftMap_f]

/-- The negative-shift homology chart sends the shifted class map to original classes. -/
@[reassoc]
lemma cofiberShiftHomologyIso_homologyπ (n : ℤ) :
    (cofiberShift X).homologyπ n ≫ (cofiberShiftHomologyIso X n).hom =
      cofiberShiftCycleMap X n ≫ X.homologyπ (n - 1) := by
  change ((cofiberShift X).sc n).homologyπ ≫
      ShortComplex.homologyMap (cofiberShiftShortComplexIso X n).hom =
        ShortComplex.cyclesMap (cofiberShiftShortComplexIso X n).hom ≫
          (X.sc (n - 1)).homologyπ
  exact ShortComplex.homologyπ_naturality (cofiberShiftShortComplexIso X n).hom

/-- The constructed negative-shift homology isomorphism is natural in source maps.

For \(u:X\to X'\), the square compares \(H_n(u[1])\) with \(H_{n-1}(u)\). -/
@[reassoc]
lemma cofiberShiftHomologyIso_naturality (u : X ⟶ X') (n : ℤ) :
    homologyMap (cofiberShiftMap u) n ≫ (cofiberShiftHomologyIso X' n).hom =
      (cofiberShiftHomologyIso X n).hom ≫ homologyMap u (n - 1) := by
  apply (cancel_epi ((cofiberShift X).homologyπ n)).1
  simp only [← Category.assoc, homologyπ_naturality_assoc,
    cofiberShiftHomologyIso_homologyπ_assoc, Category.assoc]
  rw [cofiberShiftHomologyIso_homologyπ, cofiberShiftCycleMap_naturality_assoc,
    homologyπ_naturality]

private lemma cofiberArrow_predecessors :
    ∀ j : ℤ, ∃ i : ℤ, (ComplexShape.down ℤ).Rel i j := by
  intro j
  exact ⟨j + 1, by simp only [ComplexShape.down_Rel]⟩

variable (φ : X ⟶ Y) (ψ : X' ⟶ Y')

private lemma cofiberArrowMap_inr (α : Arrow.mk φ ⟶ Arrow.mk ψ) :
    cofiberInr φ ≫ homotopyCofiber.mapArrowHom φ ψ
        (by exact cofiberArrow_predecessors) α = α.right ≫ cofiberInr ψ := by
  simp only [cofiberInr, homotopyCofiber.mapArrowHom, homotopyCofiber.inr_desc]

private lemma cofiberArrowMap_inlX (α : Arrow.mk φ ⟶ Arrow.mk ψ)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX φ i j hij ≫
        (homotopyCofiber.mapArrowHom φ ψ
          (by exact cofiberArrow_predecessors) α).f j =
      α.left.f i ≫ homotopyCofiber.inlX ψ i j hij := by
  simp only [homotopyCofiber.mapArrowHom, homotopyCofiber.inlX_desc_f,
    Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.compLeft_hom,
    homotopyCofiber.inrCompHomotopy_hom, zero_add, add_zero]

private lemma cofiberArrowMap_inrX (α : Arrow.mk φ ⟶ Arrow.mk ψ) (i : ℤ) :
    homotopyCofiber.inrX φ i ≫
        (homotopyCofiber.mapArrowHom φ ψ
          (by exact cofiberArrow_predecessors) α).f i =
      α.right.f i ≫ homotopyCofiber.inrX ψ i := by
  simp only [homotopyCofiber.mapArrowHom, homotopyCofiber.inrX_desc_f,
    HomologicalComplex.comp_f]

private lemma cofiberArrowMap_projection (α : Arrow.mk φ ⟶ Arrow.mk ψ) :
    homotopyCofiber.mapArrowHom φ ψ
        (by exact cofiberArrow_predecessors) α ≫ cofiberProjection ψ =
      cofiberProjection φ ≫ cofiberShiftMap α.left := by
  apply HomologicalComplex.hom_ext
  intro n
  change (homotopyCofiber.mapArrowHom φ ψ
      (by exact cofiberArrow_predecessors) α).f n ≫
        homotopyCofiber.fstX ψ n (n - 1) (by simp only [ComplexShape.down_Rel]; omega) =
      homotopyCofiber.fstX φ n (n - 1)
        (by simp only [ComplexShape.down_Rel]; omega) ≫ α.left.f (n - 1)
  apply homotopyCofiber.ext_from_X φ n (n - 1)
    (by simp only [ComplexShape.down_Rel]; omega)
  · simp only [← Category.assoc, cofiberArrowMap_inlX,
      Category.assoc, homotopyCofiber.inlX_fstX,
      homotopyCofiber.inlX_fstX_assoc, Category.comp_id, Category.id_comp]
  · simp only [← Category.assoc, cofiberArrowMap_inrX,
      Category.assoc, homotopyCofiber.inrX_fstX, comp_zero, zero_comp]

/-- A commuting arrow square maps all three terms of the cofiber sequence.

The components are its target map, the homotopy-cofiber map, and the
negative shift of its source map. The source and target sequences are short exact. -/
def cofiberSequenceMap (α : Arrow.mk φ ⟶ Arrow.mk ψ) :
    cofiberSequence φ ⟶ cofiberSequence ψ :=
  ShortComplex.homMk α.right
    (homotopyCofiber.mapArrowHom φ ψ (by exact cofiberArrow_predecessors) α)
    (cofiberShiftMap α.left)
    (by exact (cofiberArrowMap_inr φ ψ α).symm)
    (by exact cofiberArrowMap_projection φ ψ α)

@[simp]
lemma cofiberSequenceMap_τ₁ (α : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (cofiberSequenceMap φ ψ α).τ₁ = α.right := rfl

@[simp]
lemma cofiberSequenceMap_τ₂ (α : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (cofiberSequenceMap φ ψ α).τ₂ =
      homotopyCofiber.mapArrowHom φ ψ (by exact cofiberArrow_predecessors) α := rfl

@[simp]
lemma cofiberSequenceMap_τ₃ (α : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (cofiberSequenceMap φ ψ α).τ₃ = cofiberShiftMap α.left := rfl

end HomologicalComplex
