/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiberMaps

/-!
# Local injectivity and lifting criteria for endpoint-fiber row maps

For a row morphism `φ : S ⟶ T`, a lift over `y` maps to a lift over
`y ≫ φ.τ₃`. Splittings identify the ambiguity of these lifts with
`Hom(P,S.X₁)`. Thus a monic first component reflects lift equality, and
a right inverse on the first component lifts every point of the target
fiber. These conditions concern the fixed row and fixed source only.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} (s : S.Splitting) (t : T.Splitting) {P : C}

include t in
/-- Equality of row-mapped lifts is exactly vanishing of their first-coordinate image.

\(\phi_*(x)=\phi_*(z)\Longleftrightarrow d_s(x,z)\star\phi_1=0\).

Source: derived here. -/
theorem fiberRowMap_eq_iff_difference (φ : S ⟶ T) {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    endpointFiberRowMap φ x = endpointFiberRowMap φ z ↔
      s.fiberDifference x z ≫ φ.τ₁ = 0 := by
  rw [← fiberDifference_row s t φ x z, fiberDifference_eq_zero_iff t]

include s t in
/-- A monic first component gives injectivity on each endpoint fiber.

\(\phi_1\text{ monic}\Longrightarrow\phi_*|_{\operatorname{Fiber}(y)}\text{ injective}\).

Source: derived here. -/
theorem fiberRowMap_injective_of_mono_first (φ : S ⟶ T) [Mono φ.τ₁]
    (y : P ⟶ S.X₃) : Function.Injective (endpointFiberRowMap φ (y := y)) := by
  intro x z h
  apply (fiberDifference_eq_zero_iff s x z).mp
  have hv : x.val ≫ φ.τ₂ = z.val ≫ φ.τ₂ := congrArg Subtype.val h
  have hzero : (s.fiberDifference x z ≫ φ.τ₁) ≫ T.f = 0 := by
    rw [Category.assoc, φ.comm₁₂, ← Category.assoc, fiberDifference_comp_f s x z,
      Preadditive.sub_comp, hv, sub_self]
  have hh : s.fiberDifference x z ≫ φ.τ₁ = 0 := by
    have := congrArg (fun q : P ⟶ T.X₂ => q ≫ t.r) hzero
    simpa only [Category.assoc, t.f_r, Category.comp_id, zero_comp] using this
  have hz : (0 : P ⟶ S.X₁) ≫ φ.τ₁ = 0 := by simp only [zero_comp]
  exact (cancel_mono φ.τ₁).mp (hh.trans hz.symm)

include s t in
/-- A first-component right inverse lifts every point of the corresponding target fiber.

\(r\star\phi_1=1\Longrightarrow\phi_*|_{\operatorname{Fiber}(y)}\text{ surjective}\).

Source: derived here. -/
theorem fiberRowMap_surjective_of_first_retraction (φ : S ⟶ T)
    (r : T.X₁ ⟶ S.X₁) (hr : r ≫ φ.τ₁ = 𝟙 _)
    (y : P ⟶ S.X₃) : Function.Surjective (endpointFiberRowMap φ (y := y)) := by
  intro z
  let base : S.endpointFiber y := fiberBase s y
  let b : P ⟶ T.X₁ := fiberDifference t z (endpointFiberRowMap φ base)
  refine ⟨fiberTranslate (b ≫ r) base, ?_⟩
  rw [fiberTranslate_row]
  have hb : (b ≫ r) ≫ φ.τ₁ = b := by
    rw [Category.assoc, hr, Category.comp_id]
  rw [hb]
  exact fiberTranslate_difference t z (endpointFiberRowMap φ base)

include s t in
/-- An invertible first component gives a bijection on every endpoint fiber.

\(\phi_1\text{ invertible}\Longrightarrow\phi_*|_{\operatorname{Fiber}(y)}\text{ bijective}\).

Source: derived here. -/
theorem fiberRowMap_bijective_of_isIso_first (φ : S ⟶ T) [IsIso φ.τ₁]
    (y : P ⟶ S.X₃) : Function.Bijective (endpointFiberRowMap φ (y := y)) := by
  constructor
  · exact fiberRowMap_injective_of_mono_first s t φ y
  · exact fiberRowMap_surjective_of_first_retraction s t φ (inv φ.τ₁)
      (IsIso.inv_hom_id φ.τ₁) y

include s in
/-- Noninjective first-component Hom action produces failure of fiber injectivity.

\((a\mapsto a\star\phi_1)\text{ not injective}\Longrightarrow\phi_*\text{ not injective}\).

Source: derived here. -/
theorem fiberRowMap_not_injective_of_first (φ : S ⟶ T)
    (h : ¬ Function.Injective (fun a : P ⟶ S.X₁ => a ≫ φ.τ₁))
    (y : P ⟶ S.X₃) : ¬ Function.Injective (endpointFiberRowMap φ (y := y)) := by
  intro hinj
  apply h
  intro a b hab
  change a ≫ φ.τ₁ = b ≫ φ.τ₁ at hab
  have hh : endpointFiberRowMap φ (fiberTranslate a (fiberBase s y)) =
      endpointFiberRowMap φ (fiberTranslate b (fiberBase s y)) := by
    rw [fiberTranslate_row, fiberTranslate_row, hab]
  have hp := hinj hh
  have hc := congrArg (fun x : S.endpointFiber y => fiberDifference s x (fiberBase s y)) hp
  simpa only [fiberDifference_translate s] using hc

end CategoryTheory.ShortComplex.Splitting
