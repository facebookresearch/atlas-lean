/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PFun

/-!
# Discrete combinatory objects

A DCO, or discrete combinatory object, consists of a set `A` and a set `F_A` of partial functions
`A ⇀ A` that contains the identity and is closed under composition up to extension. Frey uses DCOs
to describe categories of partitioned assemblies. This file defines DCOs, their morphisms, the
realizer order on functions into a DCO, the terminal DCO and the product of two DCOs. The category
of DCOs, with its terminal object and binary products, the family fibration of a DCO, and shallow
and cartesian DCOs are in `MathlibExt.CategoryTheory.DiscreteCombinatoryObjectCategory`.

## Conventions

Partial functions are Mathlib's `A →. B`, compared by the order of `Part`, which is inclusion of
graphs, and composed with `PFun.comp`. A function `f : A → B` is viewed as the total partial
function `(f : A →. B)`.

## Main definitions

* `CategoryTheory.DiscreteCombinatoryObject`: a DCO structure on a type.
* `CategoryTheory.DiscreteCombinatoryObject.IsMorphism`: morphisms of DCOs.
* `CategoryTheory.DiscreteCombinatoryObject.FamLE`: the realizer order on functions into a DCO.
* `CategoryTheory.DiscreteCombinatoryObject.terminal`, `prod`: the terminal DCO and products.

## References

* J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
  Algebra 223(5) (2019) 2000–2014 (not read; unverified); read in arXiv:1404.6997v2, whose
  numbering and pages are cited.
-/

public section

namespace CategoryTheory

universe w v u

/-- **Discrete combinatory object (Frey).** A discrete combinatory object (DCO) structure on a type
`A` is a set `F_A` of partial functions `A ⇀ A` that contains the identity, with the property that
any `α, β ∈ F_A` have some `γ ∈ F_A` extending the composite `β ∘ α`, that is, the graph of
`β ∘ α` is contained in that of `γ`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 2.2, item 1,
p. 3. -/
structure DiscreteCombinatoryObject (A : Type u) where
  /-- The set `F_A` of partial functions of the DCO. -/
  funs : Set (A →. A)
  /-- The identity partial function belongs to `F_A`. -/
  id_mem : PFun.id A ∈ funs
  /-- For all `α, β ∈ F_A` some `γ ∈ F_A` extends `β ∘ α`. -/
  exists_comp_le : ∀ α ∈ funs, ∀ β ∈ funs, ∃ γ ∈ funs, ∀ a, β.comp α a ≤ γ a

namespace DiscreteCombinatoryObject

variable {A : Type u} {B : Type v} {C : Type w}

/-- **Morphism of DCOs (Frey).** A function `f : A → B` is a morphism from a DCO `(A, F_A)` to a
DCO `(B, F_B)` when for every `α ∈ F_A` some `β ∈ F_B` satisfies `f ∘ α ⊆ β ∘ f`, where `f` is
viewed as a total partial function and `⊆` is inclusion of graphs.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 2.2, item 2,
p. 3. -/
def IsMorphism (X : DiscreteCombinatoryObject A) (Y : DiscreteCombinatoryObject B) (f : A → B) :
    Prop :=
  ∀ α ∈ X.funs, ∃ β ∈ Y.funs, ∀ a, (f : A →. B).comp α a ≤ β.comp (f : A →. B) a

/-- **Unfolding `IsMorphism`.** For DCOs `X` on `A` and `Y` on `B`, whose sets of partial functions
are `F_A` and `F_B`, a function `f : A → B` is a morphism from `X` to `Y` exactly when for every
`α ∈ F_A` some `β ∈ F_B` satisfies `f ∘ α ⊆ β ∘ f`, where `⊆` is inclusion of graphs.

Source: derived here. -/
theorem isMorphism_iff (X : DiscreteCombinatoryObject A) (Y : DiscreteCombinatoryObject B)
    (f : A → B) : IsMorphism X Y f ↔
      ∀ α ∈ X.funs, ∃ β ∈ Y.funs, ∀ a, (f : A →. B).comp α a ≤ β.comp (f : A →. B) a :=
  Iff.rfl

/-- **Realizer preorder (Frey).** For a DCO `(A, F_A)`, a type `I` and functions
`φ ψ : I → A`, `φ ≤ ψ` when `α ∘ φ = ψ` for some `α ∈ F_A`, an equality of partial functions;
such an `α` is a realizer of `φ ≤ ψ`. For DCO morphisms `f g : (B, F_B) → (A, F_A)` this is
Frey's order `f ≤ g`, and for a set `I` it is the order of the fiber of the family
fibration over `I`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, Definition 2.2, item 3,
p. 3, and the definition of the family fibration, p. 3. -/
def FamLE (X : DiscreteCombinatoryObject A) {I : Type v} (φ ψ : I → A) : Prop :=
  ∃ α ∈ X.funs, α.comp (φ : I →. A) = (ψ : I →. A)

/-- **Unfolding `FamLE`.** For a DCO `X` on `A`, whose set of partial functions is `F_A`, and
functions `φ ψ : I → A`, `φ ≤ ψ` exactly when `α ∘ φ = ψ` for some `α ∈ F_A`.

Source: derived here. -/
theorem famLE_iff (X : DiscreteCombinatoryObject A) {I : Type v} (φ ψ : I → A) :
    X.FamLE φ ψ ↔ ∃ α ∈ X.funs, α.comp (φ : I →. A) = (ψ : I →. A) :=
  Iff.rfl

/-! ### Partial-function lemmas -/

private lemma mem_coe_comp {I : Type w} {f : A → B} {α : I →. A} {a : I} {b : B} :
    b ∈ ((f : A →. B).comp α) a ↔ ∃ c ∈ α a, f c = b := by
  rw [PFun.comp_apply]
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := Part.mem_bind_iff.mp h
    exact ⟨c, hc, by simpa [PFun.coe_val, eq_comm] using h⟩
  · rintro ⟨c, hc, rfl⟩
    exact Part.mem_bind_iff.mpr ⟨c, hc, by simp [PFun.coe_val]⟩

private lemma mem_comp_coe {I : Type w} {β : A →. B} {f : I → A} {a : I} {b : B} :
    b ∈ (β.comp (f : I →. A)) a ↔ b ∈ β (f a) := by
  rw [PFun.comp_apply]
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := Part.mem_bind_iff.mp h
    rw [PFun.coe_val, Part.mem_some_iff] at hc
    exact hc ▸ h
  · intro h
    exact Part.mem_bind_iff.mpr ⟨f a, by simp [PFun.coe_val], h⟩

private lemma eq_of_coe_le {I : Type v} {f : I → A} {p : I →. A}
    (h : ∀ a, (f : I →. A) a ≤ p a) : p = (f : I →. A) := by
  refine PFun.ext fun a b => ⟨fun hb => ?_, fun hb => h a b hb⟩
  have hfa : f a ∈ p a := h a (f a) (by simp [PFun.coe_val])
  rw [Part.mem_unique hb hfa]
  simp [PFun.coe_val]

private lemma comp_le_comp_left {I : Type w} {f f' : A →. B} (g : I →. A)
    (h : ∀ a, f a ≤ f' a) : ∀ a, f.comp g a ≤ f'.comp g a := by
  intro a b hb
  rw [PFun.comp_apply] at hb ⊢
  obtain ⟨c, hc, hb⟩ := Part.mem_bind_iff.mp hb
  exact Part.mem_bind_iff.mpr ⟨c, hc, h c b hb⟩

private lemma comp_le_comp_right {I : Type w} (f : A →. B) {g g' : I →. A}
    (h : ∀ a, g a ≤ g' a) : ∀ a, f.comp g a ≤ f.comp g' a := by
  intro a b hb
  rw [PFun.comp_apply] at hb ⊢
  obtain ⟨c, hc, hb⟩ := Part.mem_bind_iff.mp hb
  exact Part.mem_bind_iff.mpr ⟨c, h a c hc, hb⟩

/-! ### Morphisms and the realizer preorder -/

/-- **The identity is a DCO morphism.** For every DCO `X`, the identity function is a morphism
from `X` to `X`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
theorem isMorphism_id (X : DiscreteCombinatoryObject A) : IsMorphism X X id := by
  intro α hα
  exact ⟨α, hα, fun a => by rw [PFun.coe_id, PFun.id_comp, PFun.comp_id]⟩

/-- **Composites of DCO morphisms are DCO morphisms.** If `f` is a morphism from `X` to `Y` and
`g` is a morphism from `Y` to `Z`, then `g ∘ f` is a morphism from `X` to `Z`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
theorem IsMorphism.comp {X : DiscreteCombinatoryObject A} {Y : DiscreteCombinatoryObject B}
    {Z : DiscreteCombinatoryObject C} {f : A → B} {g : B → C} (hf : IsMorphism X Y f)
    (hg : IsMorphism Y Z g) : IsMorphism X Z (g ∘ f) := by
  intro α hα
  obtain ⟨β, hβ, hfβ⟩ := hf α hα
  obtain ⟨γ, hγ, hgγ⟩ := hg β hβ
  refine ⟨γ, hγ, fun a => ?_⟩
  rw [PFun.coe_comp, PFun.comp_assoc]
  refine le_trans (comp_le_comp_right _ hfβ a) ?_
  rw [← PFun.comp_assoc, ← PFun.comp_assoc]
  exact comp_le_comp_left _ hgγ a

/-- **The realizer order is reflexive.** For every DCO `X` on `A` and every `φ : I → A`,
`φ ≤ φ`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
theorem famLE_refl (X : DiscreteCombinatoryObject A) {I : Type v} (φ : I → A) :
    X.FamLE φ φ :=
  ⟨PFun.id A, X.id_mem, PFun.id_comp _⟩

/-- **The realizer order is transitive.** For every DCO `X` on `A` and functions
`φ ψ χ : I → A`, if `φ ≤ ψ` and `ψ ≤ χ` then `φ ≤ χ`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
theorem famLE_trans (X : DiscreteCombinatoryObject A) {I : Type v} {φ ψ χ : I → A}
    (h₁ : X.FamLE φ ψ) (h₂ : X.FamLE ψ χ) : X.FamLE φ χ := by
  obtain ⟨α, hα, rfl₁⟩ := h₁
  obtain ⟨β, hβ, h₂⟩ := h₂
  obtain ⟨γ, hγ, hle⟩ := X.exists_comp_le α hα β hβ
  refine ⟨γ, hγ, eq_of_coe_le fun a => ?_⟩
  rw [← h₂, ← rfl₁, ← PFun.comp_assoc]
  exact comp_le_comp_left _ hle a

/-- **Reindexing preserves the realizer order.** For every DCO `X` on `A`, functions
`φ ψ : I → A` with `φ ≤ ψ` and every function `u : J → I`, `φ ∘ u ≤ ψ ∘ u`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
theorem FamLE.comp_right {X : DiscreteCombinatoryObject A} {I : Type v} {J : Type w}
    {φ ψ : I → A} (h : X.FamLE φ ψ) (u : J → I) : X.FamLE (φ ∘ u) (ψ ∘ u) := by
  obtain ⟨α, hα, h⟩ := h
  refine ⟨α, hα, ?_⟩
  rw [PFun.coe_comp, PFun.coe_comp, ← PFun.comp_assoc, h]

/-- **Postcomposition with a DCO morphism preserves the realizer order.** For DCOs `Y` on `B` and
`Z` on `C`, if `g` is a morphism from `Y` to `Z` and `φ ≤ ψ` in the realizer order of `Y` for
functions `φ ψ : I → B`, then `g ∘ φ ≤ g ∘ ψ` in the realizer order of `Z`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3, which states this without proof; the proof is derived here. -/
theorem FamLE.comp_left {Y : DiscreteCombinatoryObject B} {Z : DiscreteCombinatoryObject C}
    {g : B → C} (hg : IsMorphism Y Z g) {I : Type v} {φ ψ : I → B} (h : Y.FamLE φ ψ) :
    Z.FamLE (g ∘ φ) (g ∘ ψ) := by
  obtain ⟨β, hβ, h⟩ := h
  obtain ⟨γ, hγ, hgγ⟩ := hg β hβ
  refine ⟨γ, hγ, eq_of_coe_le fun a => ?_⟩
  rw [PFun.coe_comp, PFun.coe_comp, ← h, ← PFun.comp_assoc, ← PFun.comp_assoc]
  exact comp_le_comp_left _ hgγ a

/-! ### The terminal DCO and products of DCOs -/

/-- **The terminal DCO (Frey).** The DCO structure on the one-element type whose only partial
function is the identity.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3. -/
def terminal : DiscreteCombinatoryObject PUnit.{u + 1} where
  funs := {PFun.id PUnit}
  id_mem := rfl
  exists_comp_le α hα β hβ := ⟨PFun.id PUnit, rfl, by
    rw [Set.mem_singleton_iff] at hα hβ
    subst hα hβ
    exact fun a => by rw [PFun.id_comp]⟩

/-- **The partial functions of the terminal DCO.** A partial function on the one-element type
belongs to the terminal DCO exactly when it is the identity.

Source: derived here. -/
theorem mem_terminal_funs (γ : PUnit.{u + 1} →. PUnit.{u + 1}) :
    γ ∈ terminal.{u}.funs ↔ γ = PFun.id PUnit.{u + 1} :=
  Iff.rfl

/-- **The map to the terminal DCO is a DCO morphism.** For every DCO `X`, the unique function to the
one-element type is a morphism from `X` to the terminal DCO.

Source: derived here. -/
theorem isMorphism_toTerminal (X : DiscreteCombinatoryObject A) :
    IsMorphism X terminal.{u} (fun _ => PUnit.unit) := by
  intro α _
  refine ⟨PFun.id PUnit, rfl, fun a b _ => ?_⟩
  rw [PFun.id_comp, PFun.coe_val]
  exact Part.mem_some_iff.2 (Subsingleton.elim _ _)

/-- **The product of two DCOs (Frey).** For DCOs `X` on `A` and `Y` on `B`, whose sets of partial
functions are `F_A` and `F_B`, the DCO structure on `A × B` whose partial functions are the
products `α × β` with `α ∈ F_A` and `β ∈ F_B`. The product `α × β` is defined at `(a, b)` exactly
when `α a` and `β b` are, with value `(α a, β b)`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl.
Algebra 223(5) (2019) (not read; unverified); read in arXiv:1404.6997v2, after Definition 2.2,
p. 3. -/
def prod (X : DiscreteCombinatoryObject A) (Y : DiscreteCombinatoryObject B) :
    DiscreteCombinatoryObject (A × B) where
  funs := {γ | ∃ α ∈ X.funs, ∃ β ∈ Y.funs, γ = α.prodMap β}
  id_mem := ⟨PFun.id A, X.id_mem, PFun.id B, Y.id_mem, PFun.prodMap_id_id.symm⟩
  exists_comp_le γ hγ δ hδ := by
    obtain ⟨α, hα, β, hβ, rfl⟩ := hγ
    obtain ⟨α', hα', β', hβ', rfl⟩ := hδ
    obtain ⟨α'', hα'', hle₁⟩ := X.exists_comp_le α hα α' hα'
    obtain ⟨β'', hβ'', hle₂⟩ := Y.exists_comp_le β hβ β' hβ'
    refine ⟨α''.prodMap β'', ⟨α'', hα'', β'', hβ'', rfl⟩, ?_⟩
    rw [← PFun.prodMap_comp_comp]
    intro x y hy
    rw [PFun.mem_prodMap] at hy ⊢
    exact ⟨hle₁ _ _ hy.1, hle₂ _ _ hy.2⟩

/-- **The partial functions of a product DCO.** For DCOs `X` on `A` and `Y` on `B`, a partial
function on `A × B` belongs to their product exactly when it is `α × β` for some partial function
`α` of `X` and some partial function `β` of `Y`, where `α × β` is defined at `(a, b)` exactly when
`α a` and `β b` are, with value `(α a, β b)`.

Source: derived here. -/
theorem mem_prod_funs (X : DiscreteCombinatoryObject A) (Y : DiscreteCombinatoryObject B)
    (γ : A × B →. A × B) :
    γ ∈ (prod X Y).funs ↔ ∃ α ∈ X.funs, ∃ β ∈ Y.funs, γ = α.prodMap β :=
  Iff.rfl

/-- **The first projection is a DCO morphism.** The first projection `A × B → A` is a morphism
from the product of `X` and `Y` to `X`.

Source: derived here. -/
theorem isMorphism_fst (X : DiscreteCombinatoryObject A) (Y : DiscreteCombinatoryObject B) :
    IsMorphism (prod X Y) X _root_.Prod.fst := by
  rintro γ ⟨α, hα, β, -, rfl⟩
  refine ⟨α, hα, fun x a ha => ?_⟩
  rw [mem_coe_comp] at ha
  rw [mem_comp_coe]
  obtain ⟨y, hy, rfl⟩ := ha
  exact ((PFun.mem_prodMap).1 hy).1

/-- **The second projection is a DCO morphism.** The second projection `A × B → B` is a morphism
from the product of `X` and `Y` to `Y`.

Source: derived here. -/
theorem isMorphism_snd (X : DiscreteCombinatoryObject A) (Y : DiscreteCombinatoryObject B) :
    IsMorphism (prod X Y) Y _root_.Prod.snd := by
  rintro γ ⟨α, -, β, hβ, rfl⟩
  refine ⟨β, hβ, fun x b hb => ?_⟩
  rw [mem_coe_comp] at hb
  rw [mem_comp_coe]
  obtain ⟨y, hy, rfl⟩ := hb
  exact ((PFun.mem_prodMap).1 hy).2

/-- **Pairings of DCO morphisms are DCO morphisms.** If `f` is a morphism from `Z` to `X` and `g`
is a morphism from `Z` to `Y`, then `fun z => (f z, g z)` is a morphism from `Z` to the product
of `X` and `Y`.

Source: derived here. -/
theorem IsMorphism.prodMk {X : DiscreteCombinatoryObject A} {Y : DiscreteCombinatoryObject B}
    {Z : DiscreteCombinatoryObject C} {f : C → A} {g : C → B} (hf : IsMorphism Z X f)
    (hg : IsMorphism Z Y g) : IsMorphism Z (prod X Y) (fun z => (f z, g z)) := by
  intro γ hγ
  obtain ⟨α, hα, hfα⟩ := hf γ hγ
  obtain ⟨β, hβ, hgβ⟩ := hg γ hγ
  refine ⟨α.prodMap β, ⟨α, hα, β, hβ, rfl⟩, fun z p hp => ?_⟩
  rw [mem_coe_comp] at hp
  rw [mem_comp_coe]
  obtain ⟨c, hc, rfl⟩ := hp
  refine (PFun.mem_prodMap).2 ⟨?_, ?_⟩
  · have := hfα z (f c) (mem_coe_comp.2 ⟨c, hc, rfl⟩)
    exact mem_comp_coe.1 this
  · have := hgβ z (g c) (mem_coe_comp.2 ⟨c, hc, rfl⟩)
    exact mem_comp_coe.1 this

/-- **The diagonal is a DCO morphism.** For every DCO `X`, the diagonal `fun a => (a, a)` is a
morphism from `X` to the product of `X` with itself.

Source: derived here. -/
theorem isMorphism_diag (X : DiscreteCombinatoryObject A) :
    IsMorphism X (prod X X) (fun a => (a, a)) :=
  (isMorphism_id X).prodMk (isMorphism_id X)

end DiscreteCombinatoryObject

end CategoryTheory
