/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import Mathlib.CategoryTheory.Whiskering
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopyCofiber

/-!
# Naturality of integer-chain cofiber homology comparisons

Zero extension from natural chain degrees to integer chain degrees commutes
with homotopy-cofiber homology. The comparison combines the cofiber extension
isomorphism with the homology extension isomorphism. Its naturality applies to
an actual square of chain maps and preserves the down-to-down degree convention.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex.homotopyCofiber

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] [CategoryWithHomology C]

/-- The cofiber-homology comparison for zero extension, natural in the arrow. -/
noncomputable def integerHomologyComparison (n : ℕ) :
    ((ComplexShape.embeddingDownNatToInt.extendFunctor C).mapArrow ⋙
        homotopyCofiberFunctor (C := C) (c := ComplexShape.down ℤ)
          (fun j => ⟨j + 1, rfl⟩)) ⋙
        homologyFunctor C (ComplexShape.down ℤ) (n : ℤ) ≅
      homotopyCofiberFunctor (C := C) (c := ComplexShape.down ℕ)
        (fun j => ⟨j + 1, rfl⟩) ⋙ homologyFunctor C (ComplexShape.down ℕ) n :=
  Functor.isoWhiskerRight
      (extendNatIso ComplexShape.embeddingDownNatToInt
        (fun j => ⟨j + 1, rfl⟩) (fun j => ⟨j + 1, rfl⟩))
      (homologyFunctor C (ComplexShape.down ℤ) (n : ℤ)) ≪≫
    Functor.associator
      (homotopyCofiberFunctor (C := C) (c := ComplexShape.down ℕ) (fun j => ⟨j + 1, rfl⟩))
      (ComplexShape.embeddingDownNatToInt.extendFunctor C)
      (homologyFunctor C (ComplexShape.down ℤ) (n : ℤ)) ≪≫
    Functor.isoWhiskerLeft
      (homotopyCofiberFunctor (C := C) (c := ComplexShape.down ℕ) (fun j => ⟨j + 1, rfl⟩))
      (homologyFunctorExtendDownNatToIntIso (C := C) n)

/-- The component is the actual cofiber map followed by the degree comparison. -/
@[simp]
theorem integerHomologyComparison_hom_app (n : ℕ)
    (φ : Arrow (ChainComplex C ℕ)) :
    (integerHomologyComparison C n).hom.app φ =
      homologyMap (extendIso φ.hom ComplexShape.embeddingDownNatToInt).hom (n : ℤ) ≫
        ((homotopyCofiber φ.hom).extendHomologyIso
          ComplexShape.embeddingDownNatToInt rfl).hom := by
  let e := ComplexShape.embeddingDownNatToInt
  let hNat : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j :=
    fun j => ⟨j + 1, rfl⟩
  let hInt : ∀ j : ℤ, ∃ i, (ComplexShape.down ℤ).Rel i j :=
    fun j => ⟨j + 1, rfl⟩
  let F := homologyFunctor C (ComplexShape.down ℤ) (n : ℤ)
  let K : ChainComplex C ℕ := homotopyCofiber φ.hom
  let θ := extendNatIso (C := C) e hNat hInt
  let γ := extendHomologyFunctorIso (C := C) e n (n : ℤ) rfl
  have hθ : θ.hom.app φ = (extendIso φ.hom e).hom :=
    extendNatIso_hom_app e hNat hInt φ
  have hγ : γ.hom.app K = (K.extendHomologyIso e rfl).hom :=
    extendHomologyFunctorIso_hom_app e n (n : ℤ) rfl K
  have hMap : F.map (θ.hom.app φ) = homologyMap (extendIso φ.hom e).hom (n : ℤ) :=
    (congrArg (fun f => F.map f) hθ).trans (by rfl)
  have hComponent : (integerHomologyComparison C n).hom.app φ =
      F.map (θ.hom.app φ) ≫ γ.hom.app K := by
    simp only [integerHomologyComparison, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, homotopyCofiberFunctor_obj,
      homologyFunctorExtendDownNatToIntIso, F, θ, γ, K, e]
    let H := (e.extendFunctor C ⋙ F).obj K
    let d : H ⟶ K.homology n := γ.hom.app K
    change F.map (θ.hom.app φ) ≫ 𝟙 H ≫ d = F.map (θ.hom.app φ) ≫ d
    exact congrArg (fun f : H ⟶ K.homology n => F.map (θ.hom.app φ) ≫ f) (Category.id_comp d)
  exact hComponent.trans (congrArg₂ (fun f g => f ≫ g) hMap hγ)

/-- A square of chain maps commutes with the integer-chain homology comparison. -/
@[reassoc]
theorem integerHomologyComparison_naturality (n : ℕ)
    {φ ψ : Arrow (ChainComplex C ℕ)} (a : φ ⟶ ψ) :
    homologyMap
        (mapArrowHom
          (extendMap φ.hom ComplexShape.embeddingDownNatToInt)
          (extendMap ψ.hom ComplexShape.embeddingDownNatToInt) (fun j => ⟨j + 1, rfl⟩)
          ((ComplexShape.embeddingDownNatToInt.extendFunctor C).mapArrow.map a)) (n : ℤ) ≫
        (integerHomologyComparison C n).hom.app ψ =
      (integerHomologyComparison C n).hom.app φ ≫
        homologyMap (mapArrowHom φ.hom ψ.hom (fun j => ⟨j + 1, rfl⟩) a) n := by
  let e := ComplexShape.embeddingDownNatToInt
  let natMap : homotopyCofiber φ.hom ⟶ homotopyCofiber ψ.hom :=
    mapArrowHom φ.hom ψ.hom (fun j => ⟨j + 1, rfl⟩) a
  let intMap :
      homotopyCofiber (extendMap φ.hom e) ⟶ homotopyCofiber (extendMap ψ.hom e) :=
    mapArrowHom (extendMap φ.hom e) (extendMap ψ.hom e)
      (fun j => ⟨j + 1, rfl⟩) ((e.extendFunctor C).mapArrow.map a)
  let FNat := homologyFunctor C (ComplexShape.down ℕ) n
  let FInt := homologyFunctor C (ComplexShape.down ℤ) (n : ℤ)
  have hNat : FNat.map natMap = homologyMap natMap n := rfl
  have hInt : FInt.map intMap = homologyMap intMap (n : ℤ) := rfl
  have h := (integerHomologyComparison C n).hom.naturality a
  simp only [Functor.comp_map, homotopyCofiberFunctor_map] at h
  change FInt.map intMap ≫ (integerHomologyComparison C n).hom.app ψ =
    (integerHomologyComparison C n).hom.app φ ≫ FNat.map natMap at h
  have hLeft := congrArg
    (fun f : (homotopyCofiber (extendMap φ.hom e)).homology (n : ℤ) ⟶
        (homotopyCofiber (extendMap ψ.hom e)).homology (n : ℤ) =>
      f ≫ (integerHomologyComparison C n).hom.app ψ) hInt.symm
  have hRight := congrArg
    (fun f : (homotopyCofiber φ.hom).homology n ⟶ (homotopyCofiber ψ.hom).homology n =>
      (integerHomologyComparison C n).hom.app φ ≫ f) hNat
  exact hLeft.trans (h.trans hRight)

/-- The inverse comparison is natural in the same square. -/
@[reassoc]
theorem integerHomologyComparison_inv_naturality (n : ℕ)
    {φ ψ : Arrow (ChainComplex C ℕ)} (a : φ ⟶ ψ) :
    homologyMap (mapArrowHom φ.hom ψ.hom (fun j => ⟨j + 1, rfl⟩) a) n ≫
        (integerHomologyComparison C n).inv.app ψ =
      (integerHomologyComparison C n).inv.app φ ≫
        homologyMap
          (mapArrowHom
            (extendMap φ.hom ComplexShape.embeddingDownNatToInt)
            (extendMap ψ.hom ComplexShape.embeddingDownNatToInt) (fun j => ⟨j + 1, rfl⟩)
            ((ComplexShape.embeddingDownNatToInt.extendFunctor C).mapArrow.map a)) (n : ℤ) := by
  let e := ComplexShape.embeddingDownNatToInt
  let natMap : homotopyCofiber φ.hom ⟶ homotopyCofiber ψ.hom :=
    mapArrowHom φ.hom ψ.hom (fun j => ⟨j + 1, rfl⟩) a
  let intMap :
      homotopyCofiber (extendMap φ.hom e) ⟶ homotopyCofiber (extendMap ψ.hom e) :=
    mapArrowHom (extendMap φ.hom e) (extendMap ψ.hom e)
      (fun j => ⟨j + 1, rfl⟩) ((e.extendFunctor C).mapArrow.map a)
  let FNat := homologyFunctor C (ComplexShape.down ℕ) n
  let FInt := homologyFunctor C (ComplexShape.down ℤ) (n : ℤ)
  have hNat : FNat.map natMap = homologyMap natMap n := rfl
  have hInt : FInt.map intMap = homologyMap intMap (n : ℤ) := rfl
  have h := (integerHomologyComparison C n).inv.naturality a
  simp only [Functor.comp_map, homotopyCofiberFunctor_map] at h
  change FNat.map natMap ≫ (integerHomologyComparison C n).inv.app ψ =
    (integerHomologyComparison C n).inv.app φ ≫ FInt.map intMap at h
  have hLeft := congrArg
    (fun f : (homotopyCofiber φ.hom).homology n ⟶ (homotopyCofiber ψ.hom).homology n =>
      f ≫ (integerHomologyComparison C n).inv.app ψ) hNat.symm
  have hRight := congrArg
    (fun f : (homotopyCofiber (extendMap φ.hom e)).homology (n : ℤ) ⟶
        (homotopyCofiber (extendMap ψ.hom e)).homology (n : ℤ) =>
      (integerHomologyComparison C n).inv.app φ ≫ f) hInt
  exact hLeft.trans (h.trans hRight)

end HomologicalComplex.homotopyCofiber
