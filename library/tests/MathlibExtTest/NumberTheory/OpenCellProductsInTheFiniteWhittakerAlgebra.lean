/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OpenCellProductsInTheFiniteWhittakerAlgebra

import Mathlib

open Matrix

open Classical in
example (ψ : AddChar (ZMod 3) ℂ) (hp : ψ ≠ 1) :
    let F := ZMod 3
    let G := Matrix.GeneralLinearGroup (Fin 2) F
    ∃ (n : F → G) (z : Fˣ → G) (b : Fˣ → Fˣ → G),
    (∀ t, (n t).val = !![1,t;0,1]) ∧ (∀ a, (z a).val = !![(a:F),0;0,(a:F)]) ∧
    (∀ c d, (b c d).val = !![0,(d:F);(c:F),0]) ∧
    let pt (g : G) : MonoidAlgebra ℂ G := MonoidAlgebra.single g 1
    let e := (3 : ℂ)⁻¹ • ∑ t : F, ψ (-t) • pt (n t)
    let Z (a : Fˣ) := e * pt (z a) * e
    let B (c d : Fˣ) := e * pt (b c d) * e
    (3 : ℂ) • (B 1 1 * B 1 1) = Z 1 + (ψ 1 • B 1 (-1) + ψ (-1) • B (-1) 1) := by
  dsimp only
  obtain ⟨n, z, b, hn, hz, hb, _, _, _, _, _, h⟩ :=
    MetaMathlibExt.open_cell_products_in_the_finite_whittaker_algebra (ZMod 3) ψ hp
  refine ⟨n, z, b, hn, hz, hb, ?_⟩
  have U0 : (Finset.univ : Finset (ZMod 3)ˣ) = {1,-1} := by decide +kernel
  have U (I : Fintype (ZMod 3)ˣ) : @Finset.univ _ I = {1,-1} := by
    exact (congrArg (fun ft ↦ @Finset.univ (ZMod 3)ˣ ft) (Subsingleton.elim I _)).trans U0
  have ne : (1 : (ZMod 3)ˣ) ∉ ({-1} : Finset (ZMod 3)ˣ) := by decide
  have W := h 1 1 1 1
  simp only [U, Finset.sum_insert ne,
    Finset.sum_singleton] at W
  have P : ((1 : ZMod 3) + 1) / (-1) + 1 = -1 := by rw [div_neg,div_one]; ring
  simpa [ZMod.card, P] using W
