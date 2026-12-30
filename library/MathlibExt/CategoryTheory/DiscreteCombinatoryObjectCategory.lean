/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.Order.Category.Preord
public import MathlibExt.CategoryTheory.DiscreteCombinatoryObject

/-!
# The category of discrete combinatory objects

This file builds on `MathlibExt.CategoryTheory.DiscreteCombinatoryObject`, which defines discrete
combinatory objects (DCOs), their morphisms, the realizer order, the terminal DCO and products of
DCOs. It defines the locally preordered category of DCOs, with its terminal object and binary
products, the family fibration of a DCO, and shallow and cartesian DCOs.

## Main definitions

* `CategoryTheory.DiscreteCombinatoryObject.DCOCat`: the category of DCOs.
* `CategoryTheory.DiscreteCombinatoryObject.isTerminal`, `isLimitProdFan`: its terminal object and
  binary products.
* `CategoryTheory.DiscreteCombinatoryObject.fam`: the family fibration.
* `CategoryTheory.DiscreteCombinatoryObject.IsShallow`, `CartesianStructure`, `IsCartesian`.

## References

* J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
  Algebra 223(5) (2019) 2000–2014 (not read; unverified); read in arXiv:1404.6997v2, whose
  numbering and pages are cited.
-/

public section

namespace CategoryTheory

universe w v u

namespace DiscreteCombinatoryObject

variable {A : Type u}

/-! ### The category of DCOs -/

/-- **The category of DCOs (Frey).** An object of the category of DCOs is a type together with
a DCO structure on it.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3. -/
structure DCOCat where
  /-- The underlying type. -/
  carrier : Type u
  /-- The DCO structure on it. -/
  str : DiscreteCombinatoryObject carrier

/-- **Morphisms in the category of DCOs.** A morphism of bundled DCOs `X ⟶ Y` is a function
between the underlying types that is a DCO morphism, composed as functions.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3. -/
instance DCOCat.instCategory : Category DCOCat.{u} where
  Hom X Y := { f : X.carrier → Y.carrier // IsMorphism X.str Y.str f }
  id X := ⟨id, isMorphism_id X.str⟩
  comp f g := ⟨g.1 ∘ f.1, f.2.comp g.2⟩

/-- **Composition in the category of DCOs.** The underlying function of a composite is the
composite of the underlying functions.

Source: derived here. -/
theorem DCOCat.comp_val {X Y Z : DCOCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = g.1 ∘ f.1 :=
  rfl

/-- **Identities in the category of DCOs.** The underlying function of an identity morphism is
the identity function.

Source: derived here. -/
theorem DCOCat.id_val (X : DCOCat.{u}) : (𝟙 X : X ⟶ X).1 = id :=
  rfl

/-- **The local preorder of the category of DCOs (Frey).** For bundled DCOs `X` and `Y`, the
morphisms `X ⟶ Y` are preordered by the realizer order of `Y` on their underlying functions:
`f ≤ g` when `β ∘ f = g` for some partial function `β` of the DCO `Y`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 2.2, item 3,
and after it, p. 3. -/
instance DCOCat.instPreorderHom (X Y : DCOCat.{u}) : Preorder (X ⟶ Y) where
  le f g := Y.str.FamLE f.1 g.1
  le_refl f := famLE_refl Y.str f.1
  le_trans _ _ _ h₁ h₂ := famLE_trans Y.str h₁ h₂

/-- **Unfolding the local preorder.** For morphisms `f g : X ⟶ Y` of bundled DCOs, `f ≤ g` exactly
when the underlying functions satisfy `f ≤ g` in the realizer order of `Y`.

Source: derived here. -/
theorem DCOCat.le_iff {X Y : DCOCat.{u}} (f g : X ⟶ Y) : f ≤ g ↔ Y.str.FamLE f.1 g.1 :=
  Iff.rfl

/-- **Composition is monotone in the category of DCOs.** For morphisms of bundled DCOs, `f ≤ f'`
and `g ≤ g'` imply `f ≫ g ≤ f' ≫ g'`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
theorem comp_le_comp {X Y Z : DCOCat.{u}} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : f ≤ f')
    (hg : g ≤ g') : f ≫ g ≤ f' ≫ g' :=
  famLE_trans Z.str (FamLE.comp_left g.2 hf) (FamLE.comp_right hg f'.1)

/-- **The terminal object of the category of DCOs (Frey).** The terminal DCO is a terminal object
of the category of DCOs.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
def isTerminal : Limits.IsTerminal (DCOCat.mk PUnit.{u + 1} terminal) :=
  Limits.IsTerminal.ofUniqueHom (fun Y => ⟨fun _ => PUnit.unit, isMorphism_toTerminal Y.str⟩)
    (fun _ _ => Subtype.ext rfl)

/-- **Binary products in the category of DCOs (Frey).** For bundled DCOs `X` and `Y`, the product
DCO on the product of their underlying types, with the two projections, is a product of `X` and
`Y` in the category of DCOs.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
def isLimitProdFan (X Y : DCOCat.{u}) :
    Limits.IsLimit (Limits.BinaryFan.mk
      (P := DCOCat.mk (X.carrier × Y.carrier) (prod X.str Y.str))
      (⟨_root_.Prod.fst, isMorphism_fst X.str Y.str⟩ : DCOCat.mk _ (prod X.str Y.str) ⟶ X)
      (⟨_root_.Prod.snd, isMorphism_snd X.str Y.str⟩ : DCOCat.mk _ (prod X.str Y.str) ⟶ Y)) :=
  Limits.BinaryFan.IsLimit.mk _
    (fun f g => ⟨fun z => (f.1 z, g.1 z), f.2.prodMk g.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m hf hg => Subtype.ext <| funext fun z => by
      subst hf hg
      rfl)

/-! ### The family fibration -/

/-- **Fibers of the family fibration (Frey).** For a DCO `X` on `A` and a type `I`, a wrapper
around the functions `I → A`, preordered by the realizer order of `X`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, the definition of the
family fibration, p. 3. -/
structure FamFiber (_X : DiscreteCombinatoryObject A) (I : Type v) : Type (max v u) where
  /-- The underlying function `I → A`. -/
  toFun : I → A

/-- **The preorder on the fibers of the family fibration.** The realizer preorder of the DCO `X` on
`A` on functions `I → A`: `φ ≤ ψ` when `α ∘ φ = ψ` for some partial function `α` of `X`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, the definition of the
family fibration, p. 3. -/
instance FamFiber.instPreorder (X : DiscreteCombinatoryObject A) (I : Type v) :
    Preorder (FamFiber X I) where
  le φ ψ := X.FamLE φ.toFun ψ.toFun
  le_refl φ := famLE_refl X φ.toFun
  le_trans _ _ _ h₁ h₂ := famLE_trans X h₁ h₂

/-- **Unfolding the fiber preorder.** For elements `φ ψ` of a fiber of the family fibration of `X`,
`φ ≤ ψ` exactly when the underlying functions satisfy `φ ≤ ψ` in the realizer order of `X`.

Source: derived here. -/
theorem FamFiber.le_iff {X : DiscreteCombinatoryObject A} {I : Type v} (φ ψ : FamFiber X I) :
    φ ≤ ψ ↔ X.FamLE φ.toFun ψ.toFun :=
  Iff.rfl

/-- **Family fibration (Frey).** For a DCO `X` on `A`, the functor from the opposite of the
category of types to preorders that sends a type `I` to the functions `I → A` with the realizer
preorder of `X`, and an arrow `u : J → I` to the monotone reindexing map `φ ↦ φ ∘ u`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, the definition of the
family fibration, p. 3, which states its functoriality without proof; the proof is derived
here. -/
abbrev fam (X : DiscreteCombinatoryObject A) : (Type v)ᵒᵖ ⥤ Preord.{max v u} where
  obj I := Preord.of (FamFiber X I.unop)
  map u := Preord.ofHom
    { toFun := fun φ => ⟨φ.toFun ∘ u.unop⟩
      monotone' := fun _ _ h => FamLE.comp_right h _ }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Reindexing in the family fibration.** For an arrow `u : J → I`, the map of the family
fibration of `X` along `u` sends `φ` to `φ ∘ u`.

Source: derived here. -/
theorem fam_map_toFun (X : DiscreteCombinatoryObject A) {I J : (Type v)ᵒᵖ} (u : I ⟶ J)
    (φ : FamFiber X I.unop) : ((fam X).map u φ).toFun = φ.toFun ∘ u.unop :=
  rfl

/-! ### Shallow and cartesian DCOs -/

/-- **Shallow DCO (Frey).** A DCO `X` on `A` is shallow when the fiber of its family fibration
over the one-element type is equivalent to the one-element preorder: that fiber is nonempty and
`φ ≤ ψ` for any two of its elements.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, §2.1, p. 4. -/
def IsShallow (X : DiscreteCombinatoryObject A) : Prop :=
  Nonempty (FamFiber X PUnit.{1}) ∧ ∀ φ ψ : FamFiber X PUnit.{1}, φ ≤ ψ

/-- **Unfolding `IsShallow`.** A DCO `X` is shallow exactly when the fiber of its family fibration
over the one-element type is nonempty and any two of its elements `φ, ψ` satisfy `φ ≤ ψ`.

Source: derived here. -/
theorem isShallow_def (X : DiscreteCombinatoryObject A) :
    X.IsShallow ↔ Nonempty (FamFiber X PUnit.{1}) ∧ ∀ φ ψ : FamFiber X PUnit.{1}, φ ≤ ψ :=
  Iff.rfl

/-- **Shallow DCOs, concretely.** A DCO `X` on `A` is shallow exactly when `A` is nonempty and for
all `a b : A` some partial function `α` of `X` satisfies `α a = b`.

Source: derived here. -/
theorem isShallow_iff (X : DiscreteCombinatoryObject A) :
    X.IsShallow ↔ Nonempty A ∧ ∀ a b : A, ∃ α ∈ X.funs, α a = Part.some b := by
  constructor
  · rintro ⟨⟨φ⟩, h⟩
    refine ⟨⟨φ.toFun PUnit.unit⟩, fun a b => ?_⟩
    obtain ⟨α, hα, hab⟩ := (famLE_iff _ _ _).1 (h ⟨fun _ => a⟩ ⟨fun _ => b⟩)
    refine ⟨α, hα, ?_⟩
    have := congrFun hab PUnit.unit
    rw [PFun.comp_apply, PFun.coe_val, PFun.coe_val] at this
    exact (Part.bind_some a α).symm.trans this
  · rintro ⟨⟨a⟩, h⟩
    refine ⟨⟨⟨fun _ => a⟩⟩, fun φ ψ => ?_⟩
    obtain ⟨α, hα, hab⟩ := h (φ.toFun PUnit.unit) (ψ.toFun PUnit.unit)
    refine (FamFiber.le_iff _ _).2 <| (famLE_iff _ _ _).2 ⟨α, hα, funext fun x => ?_⟩
    rw [PFun.comp_apply, PFun.coe_val, PFun.coe_val]
    exact (Part.bind_some _ α).trans hab

/-- **Cartesian structure on a DCO (Frey).** A cartesian structure on a DCO `X` on `A` is a choice
of right adjoints in the category of DCOs of the morphism `!_A` from `X` to the terminal DCO and
of the diagonal morphism `δ_A` from `X` to the product of `X` with itself: an element `⊤ : A`,
giving the morphism `fun _ => ⊤` from the terminal DCO to `X`, and a morphism `∧` from the
product of `X` with itself to `X`, such that `id_A ≤ ⊤ ∘ !_A`, `!_A ∘ ⊤ ≤ id`, `id_A ≤ ∧ ∘ δ_A`
and `δ_A ∘ ∧ ≤ id`, in the realizer orders. Here a right adjoint of a morphism `f : X → Y` is a
morphism `g : Y → X` with `id_X ≤ g ∘ f` and `f ∘ g ≤ id_Y`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, §2.1, pp. 4–5. -/
structure CartesianStructure (X : DiscreteCombinatoryObject A) where
  /-- The element `⊤`, the value of the right adjoint of `!_A`. -/
  top : A
  /-- The binary meet `∧ : A × A → A`. -/
  meet : A × A → A
  /-- The function `fun _ => ⊤` is a morphism from the terminal DCO to `X`. -/
  isMorphism_top : IsMorphism terminal.{u} X (fun _ => top)
  /-- The meet is a morphism from the product of `X` with itself to `X`. -/
  isMorphism_meet : IsMorphism (prod X X) X meet
  /-- `id_A ≤ ⊤ ∘ !_A`. -/
  le_top : X.FamLE (id : A → A) (fun _ => top)
  /-- `!_A ∘ ⊤ ≤ id`. -/
  top_le : terminal.{u}.FamLE (fun _ : PUnit.{u + 1} => PUnit.unit) id
  /-- `id_A ≤ ∧ ∘ δ_A`. -/
  le_meet : X.FamLE (id : A → A) (fun a => meet (a, a))
  /-- `δ_A ∘ ∧ ≤ id`. -/
  meet_le : (prod X X).FamLE (fun p => (meet p, meet p)) id

/-- **Cartesian DCO (Frey).** A DCO `X` on `A` is cartesian when it has a cartesian structure, that
is, when the morphisms `!_A : A → 1` to the terminal DCO and `δ_A : A → A × A`, the diagonal into
the product of `X` with itself, have right adjoints in the category of DCOs.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, §2.1, pp. 4–5. -/
def IsCartesian (X : DiscreteCombinatoryObject A) : Prop :=
  Nonempty (CartesianStructure X)

/-- **Unfolding `IsCartesian`.** A DCO is cartesian exactly when it has a cartesian structure.

Source: derived here. -/
theorem isCartesian_iff (X : DiscreteCombinatoryObject A) :
    X.IsCartesian ↔ Nonempty (CartesianStructure X) :=
  Iff.rfl

end DiscreteCombinatoryObject

end CategoryTheory
