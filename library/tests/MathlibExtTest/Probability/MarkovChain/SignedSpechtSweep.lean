/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.SignedSpechtSweep

/-! # Tests for the Hilbert Specht sweep model -/

namespace ProbabilityTheory.SignedSpechtSweep

open Module
open scoped TensorProduct

-- Check occurrence against the linear-map condition on the actual three factors.
-- The middle factor is transposed, and an equivariant map alone does not suffice.
example {u v l n : ℕ} (h : u + v + l = n)
    (α : LabeledDiagram u) (β : LabeledDiagram v) (γ : LabeledDiagram l)
    (lam : LabeledDiagram n) :
    SignedOccurrence h α β γ lam ↔
      ∃ f : ((Specht α ⊗[ℂ] Specht β.transpose) ⊗[ℂ] Specht γ) →ₗ[ℂ] Specht lam,
        Function.Injective f ∧
          ∀ (a : SymmetricGroup u) (b : SymmetricGroup v) (c : SymmetricGroup l) x,
            f (TensorProduct.map (TensorProduct.map (spechtRepresentation α a)
              (spechtRepresentation β.transpose b)) (spechtRepresentation γ c) x) =
              spechtRepresentation lam (blockEmbedding h (a, b, c)) (f x) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.toLinearMap, hf, fun a b c x ↦ f.isIntertwining _ _ (a, b, c) x⟩
  · rintro ⟨f, hf, hcomm⟩
    exact ⟨f.intertwiningMap_of_isIntertwiningMap _ _
      (fun g x ↦ hcomm g.1 g.2.1 g.2.2 x), hf⟩

-- A transposition in the middle block relabels positions 1 and 2 but neither endpoint.
example :
    let p := blockEmbedding (show 1 + 2 + 1 = 4 by decide)
      (1, Equiv.swap (0 : Fin 2) 1, 1)
    p 0 = 0 ∧ p 1 = 2 ∧ p 2 = 1 ∧ p 3 = 3 := by
  decide

-- Left translation really transports a delta at `x` to the point `g * x`.
example (g x : SymmetricGroup 3) :
    regularRepresentation 3 g (EuclideanSpace.single x 1) (g * x) = 1 := by
  classical
  simp [EuclideanSpace.single, PiLp.single_apply, ← mul_assoc]

-- There are no off-coordinate restrictions on the one-bit cube.
example (e : (Fin 1 → Bool) ≃ Fin (2 ^ 1)) :
    coordinateSubgroup e (0 : Fin 1) = ⊤ := by
  ext g
  simp only [coordinateSubgroup, mem_fiberSubgroup, Subgroup.mem_top, iff_true]
  intro x
  funext j
  exact (j.property (Subsingleton.elim _ _)).elim

-- In dimension two, swapping words differing off the chosen coordinate is forbidden.
example (e : (Fin 2 → Bool) ≃ Fin (2 ^ 2)) :
    let u : Fin 2 → Bool := fun _ ↦ false
    let v : Fin 2 → Bool := fun i ↦ decide (i = 1)
    Equiv.swap (e u) (e v) ∉ coordinateSubgroup e (0 : Fin 2) := by
  intro u v hm
  have h := (mem_fiberSubgroup _ _).mp hm
  have hx := congrFun (h (e u)) (⟨1, by decide⟩ : {j : Fin 2 // j ≠ 0})
  simp [u, v] at hx

-- The two-layer action composes in the stated direction, even for noncommuting layers.
example {d : ℕ} (lam : LabeledDiagram (2 ^ d)) (e : (Fin d → Bool) ≃ Fin (2 ^ d))
    (i j : Fin d) (x : Specht lam) :
    orderedOperator lam e [i, j] x = layerOperator lam e j (layerOperator lam e i x) := by
  change (layerOperator lam e j * (layerOperator lam e i * 1)) x = _
  rw [mul_one]
  rfl

-- In dimension zero the full sweep is the identity, not the zero map.
example (lam : LabeledDiagram (2 ^ 0)) (e : (Fin 0 → Bool) ≃ Fin (2 ^ 0)) :
    sweepOperator lam e = 1 := rfl

-- At moment order zero the trace is the dimension; the extra weight makes its square.
example {d : ℕ} (lam : LabeledDiagram (2 ^ d)) (e : (Fin d → Bool) ≃ Fin (2 ^ d)) :
    weightedMoment lam e 0 = (finrank ℂ (Specht lam) : ℝ) ^ 2 := by
  simp [weightedMoment, LinearMap.trace_one, pow_two]

-- The adjoint is on the left of the composite, not on the right.
example {d : ℕ} (lam : LabeledDiagram (2 ^ d)) (e : (Fin d → Bool) ≃ Fin (2 ^ d)) :
    sweepSquare lam e =
      LinearMap.adjoint (𝕜 := ℂ) (E := Specht lam) (F := Specht lam) (sweepOperator lam e) *
        sweepOperator lam e := rfl

example {d : ℕ} (lam : LabeledDiagram (2 ^ d)) (e : (Fin d → Bool) ≃ Fin (2 ^ d))
    (r : ℕ) (h : weightedMoment lam e r = 0) : logWeightedMoment lam e r = ⊥ := by
  simp [logWeightedMoment, h]

end ProbabilityTheory.SignedSpechtSweep
