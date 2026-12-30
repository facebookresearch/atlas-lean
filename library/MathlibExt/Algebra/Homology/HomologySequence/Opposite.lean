/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyOppositeCharacters
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! The connecting morphism of a short exact homology sequence commutes with opposite duality. -/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex.HomologySequence

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type*} {c : ComplexShape ι}

/-- Homology duality identifies the cycle quotient with the opposite homology inclusion. -/
@[reassoc] lemma homologyOp_homologyπ_character (K : HomologicalComplex C c) (i : ι) :
    K.op.homologyπ i ≫ (K.homologyOp i).hom =
      (K.cyclesOpIso i).hom ≫ (K.homologyι i).op :=
  (K.sc i).homologyOpIso_homologyπ_character

/-- Homology duality identifies the homology inclusion with the opposite cycle quotient. -/
@[reassoc] lemma homologyOp_homologyι_character (K : HomologicalComplex C c) (i : ι) :
    K.op.homologyι i ≫ (K.opcyclesOpIso i).hom =
      (K.homologyOp i).hom ≫ (K.homologyπ i).op :=
  (K.sc i).homologyOpIso_homologyι_character

/-- The cycles comparison carries the opposite opcycles projection to the cycle inclusion. -/
@[reassoc] lemma cyclesOpIso_hom_pOpcycles_op (K : HomologicalComplex C c) (i : ι) :
    (K.cyclesOpIso i).hom ≫ (K.pOpcycles i).op = K.op.iCycles i := by
  change (K.sc i).cyclesOpIso.hom ≫ (K.sc i).pOpcycles.op = (K.sc i).op.iCycles
  rw [← ShortComplex.cyclesOpIso_inv_op_iCycles, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- The morphism induced by a differential commutes with cycle-opcycle duality. -/
@[reassoc] lemma opcyclesToCycles_op_character (K : HomologicalComplex C c) (i j : ι) :
    (K.opcyclesOpIso j).hom ≫ (K.opcyclesToCycles i j).op =
      K.op.opcyclesToCycles j i ≫ (K.cyclesOpIso i).hom := by
  apply (cancel_mono (K.pOpcycles i).op).1
  rw [Category.assoc, ← op_comp, K.pOpcycles_opcyclesToCycles,
    K.opcyclesOpIso_hom_toCycles_op j i,
    Category.assoc, cyclesOpIso_hom_pOpcycles_op, K.op.opcyclesToCycles_iCycles]

/-- Homology of unop maps commutes with the homology duality isomorphisms. -/
@[reassoc] lemma homologyUnop_hom_naturality
    {K L : HomologicalComplex Cᵒᵖ c} (φ : K ⟶ L) (i : ι) :
    homologyMap ((HomologicalComplex.unopFunctor C c).map φ.op) i ≫
        (K.homologyUnop i).hom =
      (L.homologyUnop i).hom ≫ (homologyMap φ i).unop := by
  have h := HomologicalComplex.homologyOp_hom_naturality
    ((HomologicalComplex.unopFunctor C c).map φ.op) i
  simpa only [unop_comp, Quiver.Hom.unop_op] using! (congrArg Quiver.Hom.unop h).symm

/-- The inverse homology duality maps commute with unop maps. -/
@[reassoc] lemma homologyUnop_inv_naturality
    {K L : HomologicalComplex Cᵒᵖ c} (φ : K ⟶ L) (i : ι) :
    (homologyMap φ i).unop ≫ (K.homologyUnop i).inv =
      (L.homologyUnop i).inv ≫ homologyMap ((HomologicalComplex.unopFunctor C c).map φ.op) i := by
  let E := K.homologyUnop i
  let E' := L.homologyUnop i
  let f : L.unop.homology i ⟶ K.unop.homology i :=
    homologyMap ((HomologicalComplex.unopFunctor C c).map φ.op) i
  let g : Opposite.unop (L.homology i) ⟶ Opposite.unop (K.homology i) :=
    (homologyMap φ i).unop
  have hn : f ≫ E.hom = E'.hom ≫ g := homologyUnop_hom_naturality φ i
  have hLeft : E'.hom ≫ (g ≫ E.inv) = f :=
    (Category.assoc E'.hom g E.inv).symm.trans
      ((congrArg (fun z : L.unop.homology i ⟶ Opposite.unop (K.homology i) =>
          z ≫ E.inv) hn.symm).trans
        ((Category.assoc f E.hom E.inv).trans
          ((congrArg (fun z => f ≫ z) E.hom_inv_id).trans (Category.comp_id f))))
  change g ≫ E.inv = E'.inv ≫ f
  exact (cancel_epi E'.hom).1 (hLeft.trans (E'.hom_inv_id_assoc f).symm)

/-- Integer units act compatibly with unop on morphisms. -/
lemma unop_units_smul {X Y : Cᵒᵖ} (u : ℤˣ) (f : X ⟶ Y) :
    (u • f).unop = u • f.unop := by
  change (((u : ℤ) • f).unop) = (u : ℤ) • f.unop
  exact unop_zsmul C (u : ℤ) f

/-- Opposite duality reverses the three terms of a short complex of complexes. -/
def opSequence (S : ShortComplex (HomologicalComplex C c)) :
    ShortComplex (HomologicalComplex Cᵒᵖ c.symm) :=
  S.op.map (HomologicalComplex.opFunctor C c)

lemma opSequence_shortExact (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact) :
    (opSequence S).ShortExact :=
  hS.op.map_of_exact (HomologicalComplex.opFunctor C c)

/-- Four homology duality maps compare the reversed snake inputs. -/
def opSnakeInputMap (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    snakeInput (opSequence_shortExact S hS) j i hij ⟶ (snakeInput hS i j hij).op where
  f₀ :=
    { τ₁ := (S.X₃.homologyOp j).hom
      τ₂ := (S.X₂.homologyOp j).hom
      τ₃ := (S.X₁.homologyOp j).hom
      comm₁₂ := (HomologicalComplex.homologyOp_hom_naturality S.g j).symm
      comm₂₃ := (HomologicalComplex.homologyOp_hom_naturality S.f j).symm }
  f₁ :=
    { τ₁ := (S.X₃.opcyclesOpIso j).hom
      τ₂ := (S.X₂.opcyclesOpIso j).hom
      τ₃ := (S.X₁.opcyclesOpIso j).hom
      comm₁₂ := (HomologicalComplex.opcyclesOpIso_hom_naturality S.g j).symm
      comm₂₃ := (HomologicalComplex.opcyclesOpIso_hom_naturality S.f j).symm }
  f₂ :=
    { τ₁ := (S.X₃.cyclesOpIso i).hom
      τ₂ := (S.X₂.cyclesOpIso i).hom
      τ₃ := (S.X₁.cyclesOpIso i).hom
      comm₁₂ := (HomologicalComplex.cyclesOpIso_hom_naturality S.g i).symm
      comm₂₃ := (HomologicalComplex.cyclesOpIso_hom_naturality S.f i).symm }
  f₃ :=
    { τ₁ := (S.X₃.homologyOp i).hom
      τ₂ := (S.X₂.homologyOp i).hom
      τ₃ := (S.X₁.homologyOp i).hom
      comm₁₂ := (HomologicalComplex.homologyOp_hom_naturality S.g i).symm
      comm₂₃ := (HomologicalComplex.homologyOp_hom_naturality S.f i).symm }
  comm₀₁ := by
    apply ShortComplex.hom_ext
    · change (S.X₃.homologyOp j).hom ≫ (S.X₃.homologyπ j).op =
        S.X₃.op.homologyι j ≫ (S.X₃.opcyclesOpIso j).hom
      exact (homologyOp_homologyι_character S.X₃ j).symm
    · change (S.X₂.homologyOp j).hom ≫ (S.X₂.homologyπ j).op =
        S.X₂.op.homologyι j ≫ (S.X₂.opcyclesOpIso j).hom
      exact (homologyOp_homologyι_character S.X₂ j).symm
    · change (S.X₁.homologyOp j).hom ≫ (S.X₁.homologyπ j).op =
        S.X₁.op.homologyι j ≫ (S.X₁.opcyclesOpIso j).hom
      exact (homologyOp_homologyι_character S.X₁ j).symm
  comm₁₂ := by
    apply ShortComplex.hom_ext
    · change (S.X₃.opcyclesOpIso j).hom ≫ (S.X₃.opcyclesToCycles i j).op =
        S.X₃.op.opcyclesToCycles j i ≫ (S.X₃.cyclesOpIso i).hom
      exact opcyclesToCycles_op_character S.X₃ i j
    · change (S.X₂.opcyclesOpIso j).hom ≫ (S.X₂.opcyclesToCycles i j).op =
        S.X₂.op.opcyclesToCycles j i ≫ (S.X₂.cyclesOpIso i).hom
      exact opcyclesToCycles_op_character S.X₂ i j
    · change (S.X₁.opcyclesOpIso j).hom ≫ (S.X₁.opcyclesToCycles i j).op =
        S.X₁.op.opcyclesToCycles j i ≫ (S.X₁.cyclesOpIso i).hom
      exact opcyclesToCycles_op_character S.X₁ i j
  comm₂₃ := by
    apply ShortComplex.hom_ext
    · change (S.X₃.cyclesOpIso i).hom ≫ (S.X₃.homologyι i).op =
        S.X₃.op.homologyπ i ≫ (S.X₃.homologyOp i).hom
      exact (homologyOp_homologyπ_character S.X₃ i).symm
    · change (S.X₂.cyclesOpIso i).hom ≫ (S.X₂.homologyι i).op =
        S.X₂.op.homologyπ i ≫ (S.X₂.homologyOp i).hom
      exact (homologyOp_homologyπ_character S.X₂ i).symm
    · change (S.X₁.cyclesOpIso i).hom ≫ (S.X₁.homologyι i).op =
        S.X₁.op.homologyπ i ≫ (S.X₁.homologyOp i).hom
      exact (homologyOp_homologyπ_character S.X₁ i).symm

/-- Connecting maps in opposite homology are the opposite connecting maps. -/
@[reassoc] lemma opSequence_delta (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (opSequence_shortExact S hS).δ j i hij ≫ (S.X₃.homologyOp i).hom =
      (S.X₁.homologyOp j).hom ≫ (hS.δ i j hij).op := by
  have h := ShortComplex.SnakeInput.naturality_δ (opSnakeInputMap S hS i j hij)
  simpa only [ShortComplex.SnakeInput.op_δ] using! h

/-- Unop duality reverses the three terms of a short complex in an opposite category. -/
def unopSequence (S : ShortComplex (HomologicalComplex Cᵒᵖ c)) :
    ShortComplex (HomologicalComplex C c.symm) :=
  S.op.map (HomologicalComplex.unopFunctor C c)

lemma unopSequence_shortExact (S : ShortComplex (HomologicalComplex Cᵒᵖ c))
    (hS : S.ShortExact) : (unopSequence S).ShortExact :=
  hS.op.map_of_exact (HomologicalComplex.unopFunctor C c)

/-- The homology duality maps carry the reversed connecting map to the unop connecting map. -/
@[reassoc] lemma unopSequence_delta_hom (S : ShortComplex (HomologicalComplex Cᵒᵖ c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (unopSequence_shortExact S hS).δ j i hij ≫ (S.X₃.homologyUnop i).hom =
      (S.X₁.homologyUnop j).hom ≫ (hS.δ i j hij).unop := by
  have h := opSequence_delta (unopSequence S) (unopSequence_shortExact S hS) j i hij
  simpa only [unop_comp, Quiver.Hom.unop_op] using! (congrArg Quiver.Hom.unop h).symm

/-- The unop homology isomorphisms identify the reversed connecting map. -/
@[reassoc] lemma unopSequence_delta (S : ShortComplex (HomologicalComplex Cᵒᵖ c))
    (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (S.X₁.homologyUnop j).inv ≫ (unopSequence_shortExact S hS).δ j i hij ≫
        (S.X₃.homologyUnop i).hom = (hS.δ i j hij).unop := by
  let U : ShortComplex (HomologicalComplex C c.symm) := unopSequence S
  let E₁ : U.X₃.homology j ≅ Opposite.unop (S.X₁.homology j) := S.X₁.homologyUnop j
  let E₃ : U.X₁.homology i ≅ Opposite.unop (S.X₃.homology i) := S.X₃.homologyUnop i
  have hRel : c.symm.Rel j i := hij
  let d : U.X₃.homology j ⟶ U.X₁.homology i := (unopSequence_shortExact S hS).δ j i hRel
  let δ : Opposite.unop (S.X₁.homology j) ⟶ Opposite.unop (S.X₃.homology i) :=
    (hS.δ i j hij).unop
  have hc : d ≫ E₃.hom = E₁.hom ≫ δ := unopSequence_delta_hom S hS i j hij
  change E₁.inv ≫ (d ≫ E₃.hom) = δ
  exact (congrArg (fun z : U.X₃.homology j ⟶ Opposite.unop (S.X₃.homology i) =>
      E₁.inv ≫ z) hc).trans (E₁.inv_hom_id_assoc δ)

end HomologicalComplex.HomologySequence
