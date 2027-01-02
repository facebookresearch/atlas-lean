/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Complex points of an algebra

`ComplexPts R` is the space of `ℂ`-algebra homomorphisms from `R` to `ℂ`, with the topology of
pointwise convergence. `ComplexPts.cell 𝔭 g` is the set of points which vanish on the ideal `𝔭`
and not at `g`.
-/

@[expose] public noncomputable section

open Topology Set

namespace MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal

/-- The complex points of an algebra. -/
structure ComplexPts (R : Type) [CommRing R] [Algebra ℂ R] where
  /-- Evaluation at the point. -/
  ev : R →ₐ[ℂ] ℂ

namespace ComplexPts

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The topology of pointwise convergence on the complex points of an algebra. -/
instance instTopologicalSpace : TopologicalSpace (ComplexPts R) :=
  TopologicalSpace.induced (fun x r ↦ x.ev r) Pi.topologicalSpace

/-- Two complex points of an algebra with the same values are equal. -/
theorem ext' {x y : ComplexPts R} (h : ∀ r, x.ev r = y.ev r) : x = y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  congr 1
  exact AlgHom.ext h

private theorem isEmbedding_ev : IsEmbedding (fun (x : ComplexPts R) (r : R) ↦ x.ev r) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ ext' (congrFun h)⟩

/-- The complex points of an algebra form a Hausdorff space. -/
instance instT2Space : T2Space (ComplexPts R) := isEmbedding_ev.t2Space

/-- The evaluation of complex points at an element of the algebra is continuous. -/
theorem continuous_ev (r : R) : Continuous fun x : ComplexPts R ↦ x.ev r :=
  (continuous_apply r).comp isEmbedding_ev.continuous

/-- A map to `ComplexPts R` is continuous if and only if its value at every `r : R` is. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → ComplexPts R} :
    Continuous f ↔ ∀ r, Continuous fun z ↦ (f z).ev r := by
  rw [isEmbedding_ev.continuous_iff, continuous_pi_iff]
  exact Iff.rfl

/-- The map on complex points induced by an algebra homomorphism. -/
def comap (φ : R →ₐ[ℂ] S) (x : ComplexPts S) : ComplexPts R := ⟨x.ev.comp φ⟩

/-- The value of `comap φ x` at `r` is the value of `x` at `φ r`. -/
@[simp] theorem comap_ev (φ : R →ₐ[ℂ] S) (x : ComplexPts S) (r : R) :
    (comap φ x).ev r = x.ev (φ r) := rfl

/-- The map on complex points induced by an algebra homomorphism is continuous. -/
theorem continuous_comap (φ : R →ₐ[ℂ] S) : Continuous (comap φ) :=
  continuous_iff.mpr fun r ↦ continuous_ev (φ r)

/-- The points vanishing on an ideal and not at an element. -/
def cell (𝔭 : Ideal R) (g : R) : Set (ComplexPts R) :=
  {x | (∀ f ∈ 𝔭, x.ev f = 0) ∧ x.ev g ≠ 0}

/-- The cell of a product `g * h` is contained in the cell of `g`. -/
theorem cell_mul_subset_left (𝔭 : Ideal R) (g h : R) : cell 𝔭 (g * h) ⊆ cell 𝔭 g :=
  fun x hx ↦ ⟨hx.1, fun h0 ↦ hx.2 (by rw [map_mul, h0, zero_mul])⟩

/-- The cell of a product `g * h` is contained in the cell of `h`. -/
theorem cell_mul_subset_right (𝔭 : Ideal R) (g h : R) : cell 𝔭 (g * h) ⊆ cell 𝔭 h :=
  fun x hx ↦ ⟨hx.1, fun h0 ↦ hx.2 (by rw [map_mul, h0, mul_zero])⟩

/-- Algebra surjections embed complex points by `Function.Surjective.isEmbedding_comp`. -/
theorem isEmbedding_comap {φ : R →ₐ[ℂ] S} (hφ : Function.Surjective φ) :
    IsEmbedding (comap φ) :=
  isEmbedding_ev.of_comp_iff.mp ((hφ.isEmbedding_comp (X := ℂ) φ).comp isEmbedding_ev)

end ComplexPts

end MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal
