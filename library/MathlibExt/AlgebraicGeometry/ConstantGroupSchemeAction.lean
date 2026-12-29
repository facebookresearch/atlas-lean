/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstantGroupScheme
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Preconnected groups act trivially on constant group schemes

* `AlgebraicGeometry.Scheme.eq_snd_of_connectedSpace`: let `E` be a scheme over `S` with a section
  `e` (for instance the unit of a monoid object) whose underlying scheme is preconnected (for
  instance connected), and `a : E ⊗ ∐_γ S ⟶ ∐_γ S` a morphism over `S` on which `e` acts as the
  identity. Then `a` is the second projection;
* `AlgebraicGeometry.Scheme.smul_eq_snd_of_connectedSpace`: so every action (`ModObj`) of a monoid
  object `E` with preconnected underlying scheme on a constant scheme is trivial.

For each `γ`, the component index of the orbit map `E ⟶ ∐_γ S` of the point `γ`
(`AlgebraicGeometry.Scheme.constantPoint`) is a locally constant function on the preconnected `E`,
so constant, and equal to `γ` at the section; so the orbit map is the point `γ`. On the clopen
piece of `E ⊗ ∐_γ S` where the second coordinate is `γ`, the action is then the orbit map of `γ`
composed with the first projection, which is `γ`.
-/

@[expose] public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {G : Type u}

/-- Points of the constant scheme are natural: precomposing with `h` precomposes the locally
constant function with `h`. -/
lemma constantHomEquiv_comp_apply {T T' : Over S} (h : T ⟶ T') (g : T' ⟶ constant S G)
    (x : T.left) : constantHomEquiv S G T (h ≫ g) x = constantHomEquiv S G T' g (h.left x) := rfl

private lemma constantHomEquiv_toUnit_comp_apply {T : Over S} (c : 𝟙_ (Over S) ⟶ constant S G)
    (x : T.left) :
    constantHomEquiv S G T (toUnit T ≫ c) x =
      constantHomEquiv S G (𝟙_ (Over S)) c ((toUnit T).left x) := rfl

variable (S G) in
/-- The point of the constant scheme `∐_γ S` given by the copy indexed by `γ`. -/
noncomputable def constantPoint (γ : G) : 𝟙_ (Over S) ⟶ constant S G :=
  (constantHomEquiv S G (𝟙_ (Over S))).symm (LocallyConstant.const _ γ)

@[simp]
lemma constantHomEquiv_toUnit_comp_constantPoint {T : Over S} (γ : G) (x : T.left) :
    constantHomEquiv S G T (toUnit T ≫ constantPoint S G γ) x = γ := by
  rw [constantHomEquiv_toUnit_comp_apply, constantPoint, Equiv.apply_symm_apply]
  rfl

/-- **A preconnected scheme with a section acts trivially on a constant scheme.** Let `E` be a
scheme over `S` with a section `e`, whose underlying scheme is preconnected, and
`a : E ⊗ ∐_γ S ⟶ ∐_γ S` a morphism over `S` on which `e` acts as the identity. Then `a` is the
second projection: `a(g, γ) = γ` on points. The case of a monoid object `E` with connected
underlying scheme, with `e` its unit, is a special case. Connectedness of the base `S` alone does
not suffice. -/
theorem eq_snd_of_connectedSpace {E : Over S} {e : 𝟙_ (Over S) ⟶ E} [PreconnectedSpace E.left]
    (a : E ⊗ constant S G ⟶ constant S G)
    (hone : lift (toUnit _ ≫ e) (𝟙 _) ≫ a = 𝟙 (constant S G)) :
    a = snd E (constant S G) := by
  -- the orbit map of each point of the constant scheme is constant
  have horbit (δ : G) :
      lift (𝟙 E) (toUnit E ≫ constantPoint S G δ) ≫ a = toUnit E ≫ constantPoint S G δ := by
    apply (constantHomEquiv S G E).injective
    ext x
    let s : S := E.hom x
    rw [constantHomEquiv_toUnit_comp_constantPoint]
    set f := constantHomEquiv S G E (lift (𝟙 E) (toUnit E ≫ constantPoint S G δ) ≫ a)
    have hc : f x = f (e.left s) :=
      f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _
    rw [hc, ← constantHomEquiv_comp_apply]
    have : e ≫ lift (𝟙 E) (toUnit E ≫ constantPoint S G δ) ≫ a = constantPoint S G δ := by
      have h1 : e ≫ lift (𝟙 E) (toUnit E ≫ constantPoint S G δ) =
          constantPoint S G δ ≫ lift (toUnit _ ≫ e) (𝟙 _) := by
        ext1
        · simp only [Category.assoc, lift_fst, Category.comp_id]
          rw [← Category.assoc, toUnit_unique (constantPoint S G δ ≫ toUnit _) (𝟙 _),
            Category.id_comp]
        · simp only [Category.assoc, lift_snd, Category.comp_id]
          rw [← Category.assoc, toUnit_unique (e ≫ toUnit E) (𝟙 _), Category.id_comp]
      rw [← Category.assoc, h1, Category.assoc, hone, Category.comp_id]
    rw [this, constantPoint, Equiv.apply_symm_apply]
    rfl
  apply (constantHomEquiv S G _).injective
  ext x
  let ψ := constantHomEquiv S G _ (snd E (constant S G))
  let δ := ψ x
  let U := locallyConstantFiber ψ δ
  have hx : x ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact rfl
  obtain ⟨u, hu⟩ := hx
  let Uo : Over S := Over.mk (U.ι ≫ (E ⊗ constant S G).hom)
  let ιU : Uo ⟶ E ⊗ constant S G := Over.homMk U.ι
  have hsnd : ιU ≫ snd E (constant S G) = toUnit Uo ≫ constantPoint S G (δ) := by
    apply (constantHomEquiv S G Uo).injective
    ext v
    rw [constantHomEquiv_toUnit_comp_constantPoint, constantHomEquiv_comp_apply]
    exact (v.2 : ψ (U.ι v) = δ)
  have ha : ιU ≫ a = ιU ≫ snd E (constant S G) := by
    have : ιU = (ιU ≫ fst E (constant S G)) ≫
        lift (𝟙 E) (toUnit E ≫ constantPoint S G (δ)) := by
      ext1
      · simp
      · simp only [Category.assoc, lift_snd]
        rw [hsnd, ← Category.assoc, ← Category.assoc,
          toUnit_unique ((ιU ≫ fst _ _) ≫ toUnit E) (toUnit Uo)]
    rw [this, Category.assoc, horbit, ← Category.assoc, toUnit_unique ((ιU ≫ fst _ _) ≫ toUnit E)
      (toUnit Uo), ← hsnd, ← this]
  rw [← hu, show U.ι u = ιU.left u from rfl, ← constantHomEquiv_comp_apply, ha,
    constantHomEquiv_comp_apply]

section Action

attribute [local instance] MonoidalCategory.selfLeftAction

/-- **Preconnected group schemes act trivially on constant group schemes.** For a monoid object
`E` in schemes over `S` with preconnected underlying scheme, every action of `E` on a constant
scheme `∐_γ S` is trivial: its action map is the second projection. The case of a connected
underlying scheme (for instance a connected group scheme) is a special case. -/
theorem smul_eq_snd_of_connectedSpace {E : Over S} [MonObj E] [PreconnectedSpace E.left]
    [ModObj E (constant S G)] :
    (ModObj.smul (M := E) (X := constant S G) : E ⊗ constant S G ⟶ constant S G) =
      snd E (constant S G) := by
  apply eq_snd_of_connectedSpace (e := MonObj.one)
  have h := ModObj.one_smul (M := E) (constant S G)
  have e : lift (toUnit (constant S G) ≫ MonObj.one) (𝟙 (constant S G)) =
      (λ_ (constant S G)).inv ≫ ((MonObj.one : 𝟙_ (Over S) ⟶ E) ▷ constant S G) := by
    ext1 <;> simp
  have h' : ((MonObj.one : 𝟙_ (Over S) ⟶ E) ▷ constant S G) ≫ ModObj.smul (M := E) =
      (λ_ (constant S G)).hom := h
  rw [e, Category.assoc, h', Iso.inv_hom_id]

end Action

end AlgebraicGeometry.Scheme
