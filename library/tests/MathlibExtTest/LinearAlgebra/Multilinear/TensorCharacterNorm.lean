/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Multilinear.TensorCharacterNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Lattice

-- The general statement, for any degree and any irreducible set of automorphisms.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {m : ℕ}
    (Φ : (Fin m → V) →ₘₗ[ℂ] ℂ) (hΦ : Φ ≠ 0) {G : Set (V ≃ₗ[ℂ] V)}
    (hG : ∀ W : Submodule ℂ V, (∀ g ∈ G, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hg : ∀ g ∈ G, ∃ a : ℂ, ∀ v, Φ (g ∘ v) = a * Φ v) (T : Module.End ℂ V)
    (hT : ‖LinearMap.det T‖ = 1) {c : ℂ} (h : ∀ v, Φ (T ∘ v) = c * Φ v) : ‖c‖ = 1 :=
  Φ.norm_eq_one_of_irreducible hΦ hG hg T hT h

-- On `ℂ` the empty set is irreducible, and multiplication by `t` multiplies the product of the
-- `m` coordinates by `t ^ m`; the case `m = 0` is included.
example (m : ℕ) (t : ℂ) (ht : ‖t‖ = 1) : ‖t ^ m‖ = 1 := by
  refine (MultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).norm_eq_one_of_irreducible ?_ (G := ∅)
    (fun W _ => Ideal.eq_bot_or_top W) (by simp) (t • LinearMap.id) ?_ fun v => ?_
  · intro h
    have h₁ := congrArg (fun Φ : (Fin m → ℂ) →ₘₗ[ℂ] ℂ => Φ fun _ => 1) h
    simp at h₁
  · rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one, ht]
  · simp [Finset.prod_mul_distrib]

-- Irreducibility cannot be dropped: on `ℂ²`, the map `diag(2, 1/2)` has determinant one and
-- multiplies the form `(v, w) ↦ v₀ w₀` by `4`.
example : ∃ (Φ : (Fin 2 → Fin 2 → ℂ) →ₘₗ[ℂ] ℂ) (T : Module.End ℂ (Fin 2 → ℂ)),
    Φ ≠ 0 ∧ ‖LinearMap.det T‖ = 1 ∧ (∀ v, Φ (T ∘ v) = 4 * Φ v) ∧ ‖(4 : ℂ)‖ ≠ 1 := by
  refine ⟨(MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap fun _ => LinearMap.proj 0,
    Matrix.toLin' !![2, 0; 0, 1 / 2], fun h => ?_, ?_, fun v => ?_, ?_⟩
  · have h₁ := congrArg (fun Φ : (Fin 2 → Fin 2 → ℂ) →ₘₗ[ℂ] ℂ => Φ fun _ _ => 1) h
    simp at h₁
  · rw [LinearMap.det_toLin', Matrix.det_fin_two_of,
      show (2 : ℂ) * (1 / 2) - 0 * 0 = 1 by norm_num, norm_one]
  · simp [dotProduct, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  · norm_num
