/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.AbstractIndex

/-! # Tests of mixed tensor slot and component conventions -/

open AbstractIndex Module TensorProduct

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

-- The unordered product is evaluation, including the empty product.
example {I : Type*} [Fintype I] (x : I → V) (f : I → Dual k V) :
    asForm k V I (PiTensorProduct.tprod k x) f = ∏ i, f i (x i) := by
  simp [asForm, PiTensorProduct.lift_symm]
  rw [Subsingleton.elim (Fintype.ofFinite I) ‹Fintype I›]

-- An upper slot is a vector and a lower one is a covector, not the other way round.
example (x v : V) (f : Dual k V) :
    asEnd k V () () (word k V (fun _ ↦ x) (fun _ ↦ f)) v = f v • x := by
  simp [asEnd, word]

example (v : V) : asEnd k V () () (delta k V () ()) v = v := by simp

-- Relabelling one block does not move the other block.
example (x : Fin 2 → V) (y : Fin 1 → Dual k V) :
    ordered k V (Equiv.refl _) (Equiv.refl _)
      (relabel k V (Equiv.swap 0 1) (Equiv.refl _) (word k V x y)) =
      PiTensorProduct.tprod k (x ∘ Equiv.swap 0 1) ⊗ₜ[k] PiTensorProduct.tprod k y := by
  simp

-- Nullary signed averaging acts even on a scalar.
example (T : Tensor k V (Fin 0) (Fin 0)) :
    average k V (Sum.inr (Function.Embedding.refl (Fin 0))) true T = T := by
  have h (σ : Equiv.Perm (Fin 0)) (i : Fin 0 ↪ Fin 0) : σ.viaEmbedding i = Equiv.refl _ :=
    Subsingleton.elim _ _
  simp [average, h, relabel]

example {ι U D : Type*} [Finite ι] [Finite U] [Finite D] (B : Basis ι k V)
    (T : Tensor k V U D) (h : ∀ i j, component k V B T i j = 0) : T = 0 := by
  rw [eq_iff_component k V B]
  intro i j
  rw [h]
  simp [component]
