/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.GeometricLemma
public import CSLibExt.Computability.Complexity.QMA.PathPoincare

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.GeometricLemmaTests

open Matrix
open scoped ComplexOrder
open Cslib.Complexity.Classes.QMA

/-- The block path Laplacian meets the gap hypothesis of the geometric lemma, so adding any
Hermitian term with a gap and a kernel angle bound gives a lower bound on the sum. -/
theorem blockPathLaplacian_add_gap {T : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix (Fin (T + 1) × κ) (Fin (T + 1) × κ) ℂ} (hB : B.IsHermitian) {vB c : ℝ}
    (hvB : 0 ≤ vB) (hc : 0 ≤ c)
    (hgapB : ∀ x, (∀ y, B *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      vB * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re)
    (hang : ∀ a b, blockPathLaplacian T κ *ᵥ a = 0 → B *ᵥ b = 0 →
      ‖star a ⬝ᵥ b‖ ^ 2 ≤ c ^ 2 * (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re)
    (x : Fin (T + 1) × κ → ℂ) :
    min (1 / (2 * ((T : ℝ) + 1) ^ 2)) vB * (1 - c) * (star x ⬝ᵥ x).re ≤
      (star x ⬝ᵥ ((blockPathLaplacian T κ + B) *ᵥ x)).re :=
  kitaev_geometric_lemma_min (blockPathLaplacian_posSemidef T).isHermitian hB
    (by positivity) hvB hc blockPathLaplacian_gap_of_orthogonal hgapB hang x

/-- A non-constant vector is not in the kernel of the path Laplacian. -/
example : pathLaplacian 1 *ᵥ ![1, 0] ≠ 0 := by
  rw [Ne, pathLaplacian_mulVec_eq_zero_iff]
  intro h
  simpa using h 1

/-- The constant vectors are in the kernel of the block path Laplacian. -/
example (φ : Fin 3 → ℂ) : blockPathLaplacian 4 (Fin 3) *ᵥ (fun p => φ p.2) = 0 :=
  (blockPathLaplacian_mulVec_eq_zero_iff _).mpr ⟨φ, fun _ _ => rfl⟩

end Cslib.Complexity.Classes.QMA.GeometricLemmaTests
