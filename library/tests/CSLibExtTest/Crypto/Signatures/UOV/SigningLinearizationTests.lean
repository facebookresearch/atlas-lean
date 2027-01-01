/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.UOV.SigningLinearization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Tests of the UOV signing equation and both outcomes of a signing attempt. -/

namespace Cslib.Crypto.Signatures.UOV

open Matrix

-- Over `𝔽₂`, take `p(a,b,c) = a b` and `O = (1,0)ᵀ`. Only the transpose term
-- contributes to `L` at `u = (1,1)`. The attempt succeeds and hits the target.
example (t : Fin 1 → ZMod 2) :
    ∃ z, signingAttempt !![1; 0] (fun _ => !![0, 1; 0, 0]) (fun _ => 0) ![1, 1] t = some z ∧
      z (Sum.inl 0) * z (Sum.inl 1) = t 0 := by
  have h := signing_linearization !![1; 0] (fun _ => !![0, 1; 0, 0]) (fun _ => 0)
    (fun _ => 0) (by
      intro i z hz
      obtain ⟨x, rfl⟩ := mem_oilSpace.mp hz
      simp [dotProduct, mulVec, Fin.sum_univ_two]) ![1, 1] t
  obtain ⟨-, -, hretry, hvalid⟩ := h
  cases ha : signingAttempt !![1; 0] (fun _ => !![0, 1; 0, 0]) (fun _ => 0) ![1, 1] t with
  | none =>
    have hzero := hretry.mp ha
    simp [vecHead, vecTail, Function.swap] at hzero
  | some z =>
    refine ⟨z, rfl, ?_⟩
    have hz := congrFun (hvalid z ha) 0
    rw [← Sum.elim_comp_inl_inr z] at hz
    simpa [fromBlocks_mulVec, dotProduct, mulVec, Fin.sum_univ_two] using hz

-- A zero draw requests a retry even for an attainable target, since `L` is singular.
example {F : Type*} [Field F] {v : ℕ} (O : Matrix (Fin v) (Fin 1) F)
    (P₁ : Fin 1 → Matrix (Fin v) (Fin v) F) (P₂ : Fin 1 → Matrix (Fin v) (Fin 1) F) :
    signingAttempt O P₁ P₂ 0 0 = none := by
  simp [signingAttempt]

-- With no oil variables the empty system is nonsingular, even at a zero draw.
example {F : Type*} [Field F] {v : ℕ} (O : Matrix (Fin v) (Fin 0) F) :
    signingAttempt O 0 0 0 0 ≠ none := by
  simp [signingAttempt, det_isEmpty]

-- In characteristic zero the two copies of the diagonal term add rather than cancel.
-- For `p(a,b) = a² + a b - 2 b²` and `O = (1)` the equation is `3 u x = t - u²`.
example (u x t : ℚ) :
    (u + x) ^ 2 + (u + x) * x - 2 * x ^ 2 = t ↔ 3 * u * x = t - u ^ 2 := by
  have h := signing_linearization !![1] (fun _ => !![1]) (fun _ => !![1]) (fun _ => !![-2])
    (by
      intro i z hz
      obtain ⟨b, rfl⟩ := mem_oilSpace.mp hz
      simp [dotProduct, mulVec]
      ring) ![u] ![t]
  have heq := h.2.1 ![x]
  simp [funext_iff, mulVec, dotProduct, vecHead, Function.swap] at heq
  convert heq using 2 <;> ring

-- For the public blocks from the UOV construction, any distribution of vinegar draws
-- gives only valid outputs on successful attempts.
example {F : Type*} [Field F] {v o : ℕ} (O : Matrix (Fin v) (Fin o) F)
    (P₁ : Fin o → Matrix (Fin v) (Fin v) F) (P₂ : Fin o → Matrix (Fin v) (Fin o) F)
    (P₃ : Fin o → Matrix (Fin o) (Fin o) F) (htri : ∀ i, (P₃ i).BlockTriangular id)
    (h₃ : ∀ i, P₃ i = upper (-(Oᵀ * P₁ i * O) - Oᵀ * P₂ i))
    (draw : PMF (Fin v → F)) (t : Fin o → F) (z : Fin v ⊕ Fin o → F)
    (hz : some z ∈ (draw.map fun u => signingAttempt O P₁ P₂ u t).support) (i : Fin o) :
    z ⬝ᵥ (fromBlocks (P₁ i) (P₂ i) 0 (P₃ i) *ᵥ z) = t i := by
  rw [PMF.support_map] at hz
  obtain ⟨u, -, hu⟩ := hz
  have h := signing_linearization O P₁ P₂ P₃
    (fun j => (eq_zero_on_oilSpace_iff_eq_upper O (P₁ j) (P₂ j) (htri j)).mpr (h₃ j)) u t
  exact congrFun (h.2.2.2 z hu) i

end Cslib.Crypto.Signatures.UOV
