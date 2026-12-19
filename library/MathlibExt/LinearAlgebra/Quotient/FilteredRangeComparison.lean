/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictness
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The comparison with a filtered range

For a filtration-compatible map f, restricting f to the source filtration
lands in `range f ∩ G`. The image of this comparison is the original filtered
image in those coordinates. Strictness is therefore surjectivity of the
comparison, or equivalently vanishing of its native module cokernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)

/-- The filtered image lies in the intersection of the range and target filtration. -/
theorem filteredImage_le_rangeInf (h : F ≤ G.comap f) : F.map f ≤ f.range ⊓ G := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨⟨x, rfl⟩, h hx⟩

/-- The original map, restricted to the source filtration and its filtered range. -/
def filteredRangeComparison (h : F ≤ G.comap f) : F →ₗ[R] (f.range ⊓ G) :=
  (f.comp F.subtype).codRestrict (f.range ⊓ G)
    (fun x => ⟨⟨(x : M), rfl⟩, h x.property⟩)

/-- The comparison retains the original image of each source vector. -/
@[simp]
theorem filteredRangeComparison_coe (h : F ≤ G.comap f) (x : F) :
    (f.filteredRangeComparison F G h x : N) = f (x : M) := rfl

/-- The comparison range is the filtered image viewed inside `range f ∩ G`. -/
theorem filteredRangeComparison_range (h : F ≤ G.comap f) :
    (f.filteredRangeComparison F G h).range =
      (F.map f).comap (f.range ⊓ G).subtype := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x : M), x.property, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact hxy

/-- The filtered-range comparison is surjective exactly when the map is strict. -/
theorem filteredRangeComparison_surjective_iff (h : F ≤ G.comap f) :
    Function.Surjective (f.filteredRangeComparison F G h) ↔ f.IsStrictAt F G := by
  constructor
  · intro hs
    change F.map f = f.range ⊓ G
    apply le_antisymm (f.filteredImage_le_rangeInf F G h)
    intro y hy
    obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
    exact ⟨(x : M), x.property, congrArg Subtype.val hx⟩
  · intro hs y
    change F.map f = f.range ⊓ G at hs
    have hy : (y : N) ∈ F.map f := by
      rw [hs]
      exact y.property
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact hxy

/-- Strictness is equivalently epimorphicity of the actual module comparison. -/
theorem filteredRangeComparison_epi_iff (h : F ≤ G.comap f) :
    Epi (ModuleCat.ofHom (f.filteredRangeComparison F G h)) ↔ f.IsStrictAt F G := by
  rw [ModuleCat.epi_iff_surjective]
  exact f.filteredRangeComparison_surjective_iff F G h

/-- The native cokernel of the filtered-range comparison. -/
abbrev filteredRangeCokernel (h : F ≤ G.comap f) : ModuleCat R :=
  cokernel (ModuleCat.ofHom (f.filteredRangeComparison F G h))

/-- The comparison cokernel vanishes exactly for a strict filtered map. -/
theorem filteredRangeCokernel_isZero_iff (h : F ≤ G.comap f) :
    IsZero (f.filteredRangeCokernel F G h) ↔ f.IsStrictAt F G := by
  constructor
  · intro hz
    have hp : cokernel.π (ModuleCat.ofHom (f.filteredRangeComparison F G h)) = 0 :=
      hz.eq_of_tgt _ _
    have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (ShortComplex.cokernelSequence_exact
        (ModuleCat.ofHom (f.filteredRangeComparison F G h)))
    rw [hp] at he
    have hs : Function.Surjective (f.filteredRangeComparison F G h) :=
      LinearMap.range_eq_top.mp (by simpa using he)
    exact (f.filteredRangeComparison_surjective_iff F G h).mp hs
  · intro hs
    letI : Epi (ModuleCat.ofHom (f.filteredRangeComparison F G h)) :=
      (f.filteredRangeComparison_epi_iff F G h).mpr hs
    exact isZero_cokernel_of_epi _

end LinearMap
