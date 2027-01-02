/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
public import MathlibExt.Algebra.Homology.ProductCoefficientExactness
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.ComposableArrows.Two

/-!
# Actual coefficient products in normalized negative-cyclic models

The degree-n factors are exactly weight p+i in degree n-2i, for i≥0. The
coefficient maps act on every such factor by the original mixed map. Native
exact products in ModuleCat and actual short exactness of those cells earn
short exactness of the product terms. A fixed NegativeCyclicDiagram then
transports this assertion to its actual cochain complexes and maps.

Only product-term coordinates and original maps are used. No derived homology
outcome, arbitrary bimodule Connes operator, periodic completion or unprovided
truncation tower is supplied as a premise or asserted as a completed model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u

namespace MathlibExt.Algebra.Homology.NegativeCyclicCoefficientProducts

variable {R : Type u} [CommRing R]
    {E F G : GradedMixed R} (f : MixedMap E F) (g : MixedMap F G)
    (hfg : ∀ w : ℤ, f.map w ≫ g.map w = 0)

/-- The actual short complex at a weight and cochain degree. -/
def cellSequence (w a : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  (ShortComplex.mk (f.map w) (g.map w) (hfg w)).map
    (HomologicalComplex.eval (ModuleCat R) (.up ℤ) a)

include hfg in
/-- Componentwise mixed coefficient maps have the original zero composite on the full product. -/
theorem termMap_comp_zero (p n : ℤ) : termMap f p n ≫ termMap g p n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  let w : ℤ := p + (i : ℤ)
  let a : ℤ := n - 2 * (i : ℤ)
  have h : (f.map w).f a ≫ (g.map w).f a = 0 := by
    have h' := congrArg (fun m : E.weight w ⟶ G.weight w => m.f a) (hfg w)
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using h'
  change ((f.map w).f a ≫ (g.map w).f a).hom (x i) = 0
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The short coefficient sequence in the actual complete negative-cyclic degree. -/
def termSequence (p n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (termMap f p n) (termMap g p n) (termMap_comp_zero f g hfg p n)

/-- The original mixed coefficient map commutes with each literal product coordinate. -/
@[reassoc]
theorem termMap_projection (p n : ℤ) (i : ℕ) :
    termMap f p n ≫ ModuleCat.ofHom (LinearMap.proj i) =
      ModuleCat.ofHom (LinearMap.proj i) ≫ (f.map (p + (i : ℤ))).f (n - 2 * (i : ℤ)) := by
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- Native product/concrete-product comparison retains the original coefficient maps. -/
theorem piIsoPi_termMap (p n : ℤ) :
    (ModuleCat.piIsoPi (fun i : ℕ => (E.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ)))).hom ≫
        termMap f p n =
      Limits.Pi.map (fun i : ℕ => (f.map (p + (i : ℤ))).f (n - 2 * (i : ℤ))) ≫
        (ModuleCat.piIsoPi (fun i : ℕ => (F.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ)))).hom := by
  let X : ℕ → ModuleCat.{u} R := fun j => (E.weight (p + (j : ℤ))).X (n - 2 * (j : ℤ))
  let Y : ℕ → ModuleCat.{u} R := fun j => (F.weight (p + (j : ℤ))).X (n - 2 * (j : ℤ))
  let q (j : ℕ) : X j ⟶ Y j := (f.map (p + (j : ℤ))).f (n - 2 * (j : ℤ))
  let eX : (∏ᶜ X) ≅ term E p n := ModuleCat.piIsoPi X
  let eY : (∏ᶜ Y) ≅ term F p n := ModuleCat.piIsoPi Y
  change eX.hom ≫ termMap f p n = Limits.Pi.map q ≫ eY.hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  let πX : term E p n ⟶ X i := ModuleCat.ofHom (LinearMap.proj i)
  let πY : term F p n ⟶ Y i := ModuleCat.ofHom (LinearMap.proj i)
  have hMap : termMap f p n ≫ πY = πX ≫ q i := termMap_projection f p n i
  have hX : eX.hom ≫ πX = Limits.Pi.π X i := ModuleCat.piIsoPi_hom_ker_subtype X i
  have hY : eY.hom ≫ πY = Limits.Pi.π Y i := ModuleCat.piIsoPi_hom_ker_subtype Y i
  have h₁ : (eX.hom ≫ termMap f p n) ≫ πY = Limits.Pi.π X i ≫ q i := by
    rw [Category.assoc, hMap, ← Category.assoc, hX]
  have h₂ : (Limits.Pi.map q ≫ eY.hom) ≫ πY = Limits.Pi.π X i ≫ q i := by
    rw [Category.assoc, hY, Limits.Pi.map_π q i]
  exact ConcreteCategory.congr_hom (h₁.trans h₂.symm) x

/-- The categorical product of the actual cells is the prescribed negative-cyclic term sequence. -/
def productTermSequenceIso (p n : ℤ) :
    ShortComplex.coefficientPi (fun i : ℕ => cellSequence f g hfg (p + (i : ℤ))
      (n - 2 * (i : ℤ))) ≅ termSequence f g hfg p n :=
  ShortComplex.isoMk
    (ModuleCat.piIsoPi (fun i : ℕ => (E.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ))))
    (ModuleCat.piIsoPi (fun i : ℕ => (F.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ))))
    (ModuleCat.piIsoPi (fun i : ℕ => (G.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ))))
    (piIsoPi_termMap f p n) (piIsoPi_termMap g p n)

/-- ModuleCat's native AB4Star earns exactness of the full infinite coefficient products. -/
theorem termSequence_shortExact
    (hcells : ∀ w a, (cellSequence f g hfg w a).ShortExact) (p n : ℤ) :
    (termSequence f g hfg p n).ShortExact :=
  ShortComplex.shortExact_of_iso (productTermSequenceIso f g hfg p n)
    (ShortComplex.coefficientPi_shortExact
      (fun i : ℕ => cellSequence f g hfg (p + (i : ℤ)) (n - 2 * (i : ℤ)))
      (fun i => hcells _ _))

/-- Original cell splittings also earn exactness of the same actual product terms. -/
theorem termSequence_shortExact_of_splittings
    (splittings : ∀ w a, (cellSequence f g hfg w a).Splitting) (p n : ℤ) :
    (termSequence f g hfg p n).ShortExact :=
  ShortComplex.shortExact_of_iso (productTermSequenceIso f g hfg p n)
    (ShortComplex.coefficientPi_shortExact_of_splitting
      (fun i : ℕ => cellSequence f g hfg (p + (i : ℤ)) (n - 2 * (i : ℤ)))
      (fun i => splittings _ _))

variable (p : ℤ)
    (D : NegativeCyclicDiagram (CategoryTheory.ComposableArrows.mk₂ f g) p)

include hfg in
/-- The normalized negative-cyclic diagram has the original zero coefficient composite. -/
theorem diagram_map_comp_zero :
    D.complex.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
      D.complex.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) = 0 := by
  let edge01 : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
  let edge12 : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
  change D.complex.map edge01 ≫ D.complex.map edge12 = 0
  apply HomologicalComplex.hom_ext
  intro n
  have hf : (D.complex.map edge01).f n ≫ (D.termIso 1 n).hom =
      (D.termIso 0 n).hom ≫ termMap f p n := D.map_eq 0 1 edge01 n
  have hg : (D.complex.map edge12).f n ≫ (D.termIso 2 n).hom =
      (D.termIso 1 n).hom ≫ termMap g p n := D.map_eq 1 2 edge12 n
  apply (cancel_mono (D.termIso 2 n).hom).1
  change ((D.complex.map edge01).f n ≫ (D.complex.map edge12).f n) ≫
      (D.termIso 2 n).hom = 0 ≫ (D.termIso 2 n).hom
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    termMap_comp_zero f g hfg, comp_zero, zero_comp]

/-- The actual negative-cyclic coefficient short complex of the fixed diagram. -/
def diagramSequence : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk
    (D.complex.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))
    (D.complex.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
    (diagram_map_comp_zero f g hfg p D)

/-- The original degreewise maps are identified with their fixed full-product coefficient maps. -/
def diagramDegreeIso (n : ℤ) :
    (diagramSequence f g hfg p D).map (HomologicalComplex.eval (ModuleCat R) (.up ℤ) n) ≅
      termSequence f g hfg p n :=
  ShortComplex.isoMk (D.termIso 0 n) (D.termIso 1 n) (D.termIso 2 n)
    (D.map_eq 0 1 (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) n).symm
    (D.map_eq 1 2 (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) n).symm

/-- Actual coefficient cell exactness earns the whole negative-cyclic short exact sequence. -/
theorem diagramSequence_shortExact
    (hcells : ∀ w a, (cellSequence f g hfg w a).ShortExact) :
    (diagramSequence f g hfg p D).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  exact ShortComplex.shortExact_of_iso (diagramDegreeIso f g hfg p D n).symm
    (termSequence_shortExact f g hfg hcells p n)

/-- The split-cell alternative uses the same actual model and never assumes a derived exact outcome. -/
theorem diagramSequence_shortExact_of_splittings
    (splittings : ∀ w a, (cellSequence f g hfg w a).Splitting) :
    (diagramSequence f g hfg p D).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  exact ShortComplex.shortExact_of_iso (diagramDegreeIso f g hfg p D n).symm
    (termSequence_shortExact_of_splittings f g hfg splittings p n)

end MathlibExt.Algebra.Homology.NegativeCyclicCoefficientProducts
