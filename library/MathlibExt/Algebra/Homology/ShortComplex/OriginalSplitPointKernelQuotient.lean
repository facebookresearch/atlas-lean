/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplitPointFunctorExactness

/-!
# Kernel lifts and ambiguity of endpoint points

A middle point killed by g has the first-map lift x⋆r. Differences of points with the same
endpoint have unique first-map lifts; every point decomposes into its first and last
coordinates.

Let C be preadditive with a zero object, S₁ → S₂ → S₃ a short complex with splitting s, and P
a source object. Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. The symbol x⋆y denotes diagrammatic composition (first x, then y),
matching Lean `x ≫ y`. Put G_{s,P}(x)=x⋆g and Q_s(P)=Hom(P,S₂)/ker G_{s,P}, with class [x]
and endpoint reader ε_{s,P}([x])=x⋆g. This is an endpoint Hom quotient; the homology of the
split row is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

/-- Last-map Hom vanishing is exactly membership in the first-map Hom image.

\(x\star g=0\Longleftrightarrow\exists a,\ a\star f=x\).

Source: derived here. -/
theorem originalPoint_kernel_iff_first_lift (x : P ⟶ S.X₂) :
    x ≫ S.g = 0 ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x := by
  constructor
  · intro hx
    exact ⟨x ≫ s.r, originalPoint_kernel_lift s P x hx⟩
  · rintro ⟨a, rfl⟩
    rw [Category.assoc, S.zero, Limits.comp_zero]

/-- Every last endpoint point is hit by the last-map Hom map.

\((x\mapsto x\star g)\text{ is surjective}\).

Source: derived here. -/
theorem originalPoint_last_surjective :
    Function.Surjective (fun x : P ⟶ S.X₂ => x ≫ S.g) := by
  intro x
  exact ⟨x ≫ s.s, originalPoint_section_lift s P x⟩

/-- The first-map Hom map is injective by the supplied retraction.

\((x\mapsto x\star f)\text{ is injective}\).

Source: derived here. -/
theorem originalPoint_first_injective :
    Function.Injective (fun x : P ⟶ S.X₁ => x ≫ S.f) := by
  intro x y h
  exact originalPoint_first_lift_unique s P x y h

/-- Two middle lifts of the same endpoint differ by exactly an first-map image.

\(x\star g=y\star g\Longleftrightarrow\exists a,\ a\star f=x-y\).

Source: derived here. -/
theorem originalPoint_same_endpoint_iff_first_difference (x y : P ⟶ S.X₂) :
    x ≫ S.g = y ≫ S.g ↔ ∃ a : P ⟶ S.X₁, a ≫ S.f = x - y := by
  rw [← sub_eq_zero, ← Preadditive.sub_comp]
  exact originalPoint_kernel_iff_first_lift s P (x - y)

/-- The difference coefficient of two endpoint lifts is unique.

\(a\star f=x-y=b\star f\Longrightarrow a=b\).

Source: derived here. -/
theorem originalPoint_difference_lift_unique
    (x y : P ⟶ S.X₂) (a b : P ⟶ S.X₁)
    (ha : a ≫ S.f = x - y) (hb : b ≫ S.f = x - y) : a = b :=
  originalPoint_first_lift_unique s P a b (ha.trans hb.symm)

/-- The supplied section gives a canonical representative of every endpoint Hom fiber.

\(x=(x\star r)\star f+(x\star g)\star\sigma\).

Source: derived here. -/
theorem originalPoint_fiber_decomposition (x : P ⟶ S.X₂) :
    x = (x ≫ s.r) ≫ S.f + (x ≫ S.g) ≫ s.s := by
  have h := congrArg (fun z : S.X₂ ⟶ S.X₂ => x ≫ z) s.id
  rw [Preadditive.comp_add, Category.comp_id] at h
  simpa only [Category.assoc] using h.symm

variable [HasKernel S.g]

/-- The killed middle point retains its supplied lift after kernel factoring.

\(\operatorname{lift}_g(x)\star(\iota_g\star r)=x\star r\quad\text{if }x\star g=0\).

Source: derived here. -/
theorem originalPoint_nativeKernel_retraction
    (x : P ⟶ S.X₂) (hx : x ≫ S.g = 0) :
    kernel.lift S.g x hx ≫ (kernel.ι S.g ≫ s.r) = x ≫ s.r := by
  rw [← Category.assoc, kernel.lift_ι]


end CategoryTheory.ShortComplex.Splitting
