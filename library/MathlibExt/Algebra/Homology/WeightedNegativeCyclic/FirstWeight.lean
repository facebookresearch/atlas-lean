/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit
public import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# The first-weight quotient of the actual negative-column tower

Width one is the original weight-p cochain complex. The term isomorphism
uses native product comparison and the product over Fin 1. Its cochain
compatibility is earned from the actual quotient projection and the
existing first-weight cochain map. Thus the first stage retains the same
original projection and coefficient naturality as the weighted model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedClosedFormSpaces
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FirstWeight

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The sole finite column is the original weight-p term in the same cochain degree. -/
def termIso : FiniteColumns.term G p n 1 ≅ (G.weight p).X n :=
  (ModuleCat.piIsoPi (fun i : Fin 1 =>
    (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ)))).symm ≪≫
      productUniqueIso (fun i : Fin 1 =>
        (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ))) ≪≫
      eqToIso (by simp)

/-- The native one-column comparison is the original coefficient evaluation and degree transport. -/
theorem termIso_hom : (termIso G p n).hom =
    ModuleCat.ofHom (LinearMap.proj (0 : Fin 1)) ≫
      eqToHom (by simp : (G.weight (p + (0 : ℤ))).X (n - 2 * (0 : ℤ)) = (G.weight p).X n) := by
  let X (i : Fin 1) : ModuleCat.{u} R := (G.weight (p + (i.val : ℤ))).X (n - 2 * (i.val : ℤ))
  let A : ModuleCat.{u} R := ModuleCat.of R (∀ i : Fin 1, X i)
  let shift (i : Fin 1) : X i ≅ (G.weight p).X n := eqToIso (by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [X])
  let read (i : Fin 1) : A ⟶ (G.weight p).X n :=
    ModuleCat.ofHom (LinearMap.proj i : (∀ j : Fin 1, X j) →ₗ[R] X i) ≫ (shift i).hom
  let a := (ModuleCat.piIsoPi X).inv
  let b := (productUniqueIso X).hom
  have hb : b = Pi.π X (default : Fin 1) := productUniqueIso_hom X
  have hab : a ≫ b =
      ModuleCat.ofHom (LinearMap.proj (default : Fin 1) : (∀ j : Fin 1, X j) →ₗ[R] X default) :=
    Eq.trans (congrArg (fun f : (∏ᶜ X) ⟶ X default => a ≫ f) hb)
      (ModuleCat.piIsoPi_inv_kernel_ι X default)
  change (a ≫ b ≫ (shift default).hom : A ⟶ (G.weight p).X n) = read 0
  have hread : (a ≫ b) ≫ (shift default).hom = read default :=
    congrArg (fun f : A ⟶ X default => f ≫ (shift default).hom) hab
  exact Eq.trans (Category.assoc a b (shift default).hom).symm
    (Eq.trans hread (congrArg read (Subsingleton.elim (default : Fin 1) 0)))

variable {G p} (M : NegativeCyclicModel G p)

/-- The actual width-one projection followed by term comparison is the original first-weight map. -/
@[reassoc]
theorem projection_termIso (n : ℤ) :
    (projection M 1).f n ≫ (termIso G p n).hom =
      (weightProjection M).f n := by
  rw [termIso_hom]
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- Width one is genuinely isomorphic as a cochain complex to the original mixed weight. -/
def complexIso : complex M 1 ≅ G.weight p :=
  HomologicalComplex.Hom.isoOfComponents (C₁ := complex M 1) (C₂ := G.weight p)
    (fun n => termIso G p n) (by
    intro n m hnm
    change n + 1 = m at hnm
    subst m
    let a : (complex M 1).X n ⟶ (G.weight p).X n := (termIso G p n).hom
    let b : (complex M 1).X (n + 1) ⟶ (G.weight p).X (n + 1) := (termIso G p (n + 1)).hom
    let q₀ := (projection M 1).f n
    let q₁ := (projection M 1).f (n + 1)
    let d := (complex M 1).d n (n + 1)
    let δ := M.complex.d n (n + 1)
    let w := (G.weight p).d n (n + 1)
    have h₀ : q₀ ≫ a = (weightProjection M).f n := projection_termIso M n
    have h₁ : q₁ ≫ b = (weightProjection M).f (n + 1) := projection_termIso M (n + 1)
    have hq : q₀ ≫ d = δ ≫ q₁ := (projection M 1).comm n (n + 1)
    have hLeft : q₀ ≫ (a ≫ w) = δ ≫ (weightProjection M).f (n + 1) := by
      rw [← Category.assoc, h₀, (weightProjection M).comm n (n + 1)]
    have hRight : δ ≫ (weightProjection M).f (n + 1) = q₀ ≫ (d ≫ b) := by
      rw [← h₁, ← Category.assoc, ← hq, Category.assoc]
    apply (cancel_epi ((projection M 1).f n)).1
    exact Eq.trans hLeft hRight)

/-- The actual tower's first-stage comparison recovers the original first-weight cochain projection. -/
@[reassoc]
theorem projection_complexIso : projection M 1 ≫ (complexIso M).hom = weightProjection M := by
  apply HomologicalComplex.hom_ext
  intro n
  refine Eq.trans (HomologicalComplex.comp_f (projection M 1) (complexIso M).hom n) ?_
  change (projection M 1).f n ≫ (termIso G p n).hom = (weightProjection M).f n
  exact projection_termIso M n

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

/-- The same first-weight comparison is natural for the original normalized coefficient maps. -/
@[reassoc]
theorem complexIso_naturality :
    ColumnMaps.map f M N g hg 1 ≫ (complexIso N).hom = (complexIso M).hom ≫ f.map p := by
  apply (cancel_epi (projection M 1)).1
  calc
    _ = (g ≫ projection N 1) ≫ (complexIso N).hom := by
      rw [← Category.assoc, ColumnMaps.projection_map]
    _ = g ≫ weightProjection N := by rw [Category.assoc, projection_complexIso]
    _ = weightProjection M ≫ f.map p :=
      MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams.weightProjection_natural
        f p M N g hg
    _ = (projection M 1 ≫ (complexIso M).hom) ≫ f.map p := by rw [projection_complexIso]
    _ = _ := Category.assoc _ _ _

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FirstWeight
