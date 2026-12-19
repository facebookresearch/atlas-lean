/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Characterization of categories fibered in groupoids

For a functor `p : S ⥤ C`, three conditions are equivalent: the two conditions defining a
category fibered in groupoids (lifts of base arrows with prescribed codomain, and unique
factorization of arrows over a given base factorization); `p` is fibered and every arrow of `S` is
strongly cartesian; and `p` is fibered and every fiber category is a groupoid.

## Main results

* `characterization`, in the namespace `WantedExt.AlgebraicGeometry.FiberedInGroupoids`: the
  three conditions are equivalent. It keeps the full name, statement and docstring of the wanted
  statement it proves.

## Implementation notes

The proof uses the fibered-category API of Mathlib. The unique factorization condition is the
universal property of a strongly cartesian arrow over its image. Over a fibered category with
groupoid fibers, an arrow factors as a fiber morphism, hence an isomorphism, followed by a
strongly cartesian lift of its image, so it is strongly cartesian. Conversely, a fiber morphism
that is strongly cartesian lies over an isomorphism and is therefore an isomorphism.

## References

* The Stacks Project, Lemma 4.35.2 (Tag 003V), <https://stacks.math.columbia.edu/tag/003V>: a
  category fibered in groupoids is a fibered category with groupoid fibers, shown by exhibiting
  inverses, and conversely, by factoring through a strongly cartesian lift; it adds that in this
  case every arrow is strongly cartesian. That condition (2) implies the others, and the
  arrangement of the proof here, are derived here.
-/

@[expose] public section

open CategoryTheory Functor

universe uC vC uS vS

namespace WantedExt.AlgebraicGeometry.FiberedInGroupoids

variable {C : Type uC} {S : Type uS} [Category.{vC} C] [Category.{vS} S] (p : S ⥤ C)

/-- An arrow lifts a base arrow between the images of its endpoints exactly when its image is
that arrow. -/
private theorem isHomLift_iff_map_eq {a b : S} (f : p.obj a ⟶ p.obj b) (φ : a ⟶ b) :
    p.IsHomLift f φ ↔ p.map φ = f :=
  ⟨fun _ => (IsHomLift.eq_of_isHomLift (p := p) f φ).symm, fun h => h ▸ IsHomLift.map φ⟩

/-- The unique factorization condition makes every arrow strongly cartesian over its image. -/
private theorem isStronglyCartesian_of_existsUnique
    (h2 : ∀ (x y z : S) (φ : y ⟶ x) (ψ : z ⟶ x) (h : p.obj y ⟶ p.obj z),
      h ≫ p.map ψ = p.map φ → ∃! χ : y ⟶ z, p.map χ = h ∧ χ ≫ ψ = φ)
    {x z : S} (ψ : z ⟶ x) : p.IsStronglyCartesian (p.map ψ) ψ := by
  refine IsStronglyCartesian.mk fun {a'} g φ' _ => ?_
  have hφ' : p.map φ' = g ≫ p.map ψ := (IsHomLift.eq_of_isHomLift (p := p) _ φ').symm
  obtain ⟨χ, ⟨hχ, hχψ⟩, huniq⟩ := h2 x a' z φ' ψ g hφ'.symm
  refine ⟨χ, ⟨(isHomLift_iff_map_eq p g χ).2 hχ, hχψ⟩, fun χ' ⟨h1, h2'⟩ => ?_⟩
  exact huniq χ' ⟨(isHomLift_iff_map_eq p g χ').1 h1, h2'⟩

/-- An arrow that is strongly cartesian over its image is strongly cartesian over every base
arrow it lifts. -/
private theorem isStronglyCartesian_of_map {R T : C} (f : R ⟶ T) {a b : S} (φ : a ⟶ b)
    [p.IsHomLift f φ] [p.IsStronglyCartesian (p.map φ) φ] : p.IsStronglyCartesian f φ := by
  have ha := IsHomLift.domain_eq p f φ
  have hb := IsHomLift.codomain_eq p f φ
  subst ha hb
  have hf : f = p.map φ := IsHomLift.eq_of_isHomLift (p := p) f φ
  subst hf
  infer_instance

/-- In a fibered category whose fibers are groupoids, every arrow is strongly cartesian over its
image. -/
private theorem isStronglyCartesian_of_isGroupoid [p.IsFibered]
    (hgr : ∀ U : C, IsGroupoid (p.Fiber U)) {x z : S} (ψ : z ⟶ x) :
    p.IsStronglyCartesian (p.map ψ) ψ := by
  let ψ' := IsPreFibered.pullbackMap (p := p) (rfl : p.obj x = p.obj x) (p.map ψ)
  have hf : p.map ψ = 𝟙 (p.obj z) ≫ p.map ψ := (Category.id_comp _).symm
  let i := IsStronglyCartesian.map p (p.map ψ) ψ' hf ψ
  have hi : ψ = i ≫ ψ' := (IsStronglyCartesian.fac p (p.map ψ) ψ' hf ψ).symm
  let i' : (Fiber.mk (p := p) (rfl : p.obj z = p.obj z)) ⟶
      Fiber.mk (p := p) (IsPreFibered.pullbackObj_proj (p := p) (rfl : p.obj x = p.obj x)
        (p.map ψ)) :=
    ⟨i, IsStronglyCartesian.map_isHomLift p (p.map ψ) ψ' hf ψ⟩
  have : IsIso i' := IsGroupoid.all_isIso (C := p.Fiber (p.obj z)) i'
  have : IsIso i := (inferInstance : IsIso (Fiber.fiberInclusion.map i'))
  have : p.IsStronglyCartesian (𝟙 (p.obj z)) i := IsStronglyCartesian.of_isIso p _ i
  have hc : p.IsStronglyCartesian (𝟙 (p.obj z) ≫ p.map ψ) (i ≫ ψ') :=
    IsStronglyCartesian.comp p
  rw [← hf, ← hi] at hc
  exact hc

/-- **Characterization of categories fibered in groupoids.** For categories `C` and `S` and a
functor `p : S ⥤ C`, the following are equivalent:
1. Every base arrow admits a lift with prescribed codomain, and for arrows `φ : y ⟶ x`,
   `ψ : z ⟶ x` and `h : p.obj y ⟶ p.obj z` with `h ≫ p.map ψ = p.map φ`, there is a unique
   `χ : y ⟶ z` with `p.map χ = h` and `χ ≫ ψ = φ`.
2. `p` is fibered and every arrow of `S` is strongly cartesian.
3. `p` is fibered and every fiber category `p.Fiber U` is a groupoid.

Lifts are expressed by `Functor.IsHomLift`; pullbacks here mean cartesian lifts along base
arrows. In Lean, `f ≫ g` means first `f`, then `g`.

Sources: The Stacks Project, [Definition, Tag 003T](https://stacks.math.columbia.edu/tag/003T)
and [Lemma, Tag 003V](https://stacks.math.columbia.edu/tag/003V), revision `a04446e57ec1`;
A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in
*Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, §3.3,
Proposition 3.22, pp. 58–60. -/
theorem characterization
    (C : Type uC) (S : Type uS) [Category.{vC} C] [Category.{vS} S] (p : S ⥤ C) :
    List.TFAE [
      ((∀ (U V : C) (f : V ⟶ U) (x : p.Fiber U),
          ∃ (y : S) (φ : y ⟶ x.val), p.IsHomLift f φ) ∧
        ∀ (x y z : S) (φ : y ⟶ x) (ψ : z ⟶ x) (h : p.obj y ⟶ p.obj z),
          h ≫ p.map ψ = p.map φ →
            ∃! χ : y ⟶ z, p.map χ = h ∧ χ ≫ ψ = φ),
      (p.IsFibered ∧ ∀ (x y : S) (φ : x ⟶ y), p.IsStronglyCartesian (p.map φ) φ),
      (p.IsFibered ∧ ∀ U : C, IsGroupoid (p.Fiber U))] := by
  tfae_have 1 → 2 := by
    rintro ⟨h1, h2⟩
    have hsc : ∀ (x y : S) (φ : x ⟶ y), p.IsStronglyCartesian (p.map φ) φ :=
      fun _ _ φ => isStronglyCartesian_of_existsUnique p h2 φ
    refine ⟨IsFibered.of_exists_isStronglyCartesian fun a R f => ?_, hsc⟩
    obtain ⟨b, φ, hφ⟩ := h1 (p.obj a) R f ⟨a, rfl⟩
    have := hsc _ _ φ
    exact ⟨b, φ, isStronglyCartesian_of_map p f φ⟩
  tfae_have 2 → 3 := by
    rintro ⟨hfib, hsc⟩
    refine ⟨hfib, fun U => ⟨fun {a b} ψ => ?_⟩⟩
    let φ := Fiber.fiberInclusion.map ψ
    have : IsIso (p.map φ) := by
      rw [IsHomLift.fac' p (𝟙 U) φ]
      infer_instance
    have := hsc _ _ φ
    have hφ : IsIso φ := IsStronglyCartesian.isIso_of_base_isIso p (p.map φ) φ
    refine ⟨⟨⟨@CategoryTheory.inv _ _ _ _ φ hφ,
      @IsHomLift.lift_id_inv_isIso _ _ _ _ p U _ _ φ hφ inferInstance⟩, ?_, ?_⟩⟩
    · ext
      exact IsIso.hom_inv_id φ
    · ext
      exact IsIso.inv_hom_id φ
  tfae_have 3 → 1 := by
    rintro ⟨hfib, hgr⟩
    refine ⟨fun U V f x => ?_, fun x y z φ ψ h hh => ?_⟩
    · obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian p x.2 f
      exact ⟨b, φ, inferInstance⟩
    · have := isStronglyCartesian_of_isGroupoid p hgr ψ
      obtain ⟨χ, ⟨h1, h2⟩, hu⟩ :=
        IsStronglyCartesian.universal_property p (p.map ψ) ψ h (p.map φ) hh.symm φ
      exact ⟨χ, ⟨(isHomLift_iff_map_eq p h χ).1 h1, h2⟩,
        fun χ' ⟨h1', h2'⟩ => hu χ' ⟨(isHomLift_iff_map_eq p h χ').2 h1', h2'⟩⟩
  tfae_finish

end WantedExt.AlgebraicGeometry.FiberedInGroupoids
