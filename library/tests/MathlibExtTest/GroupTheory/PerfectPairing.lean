/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import MathlibExt.GroupTheory.PerfectPairing

/-! # Tests for perfect pairings of abelian groups -/

-- Perfect means that both curried maps are group isomorphisms.
example {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C] (e : A →* B →* C) :
    e.IsPerfectPairing ↔ (∃ f : A ≃* (B →* C), ∀ a b, f a b = e a b) ∧
      ∃ g : B ≃* (A →* C), ∀ a b, g b a = e a b := by
  refine ⟨fun h ↦ ⟨⟨.ofBijective e h.1, fun _ _ ↦ rfl⟩, .ofBijective e.flip h.2, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨⟨f, hf⟩, g, hg⟩
  have hf : ⇑f = e := funext fun a ↦ MonoidHom.ext (hf a)
  have hg : ⇑g = e.flip := funext fun b ↦ MonoidHom.ext (hg · b)
  exact ⟨hf ▸ f.bijective, hg ▸ g.bijective⟩

-- For integer-valued pairings this is Mathlib's notion for modules over `ℤ`.
example {A B : Type*} [AddCommGroup A] [AddCommGroup B] (p : A →ₗ[ℤ] B →ₗ[ℤ] ℤ) :
    (LinearMap.toAddMonoidHom'.comp p.toAddMonoidHom).IsPerfectPairing ↔ p.IsPerfPair := by
  have hA := (addMonoidHomLequivInt (A := A) (B := ℤ) ℤ).symm.bijective
  have hB := (addMonoidHomLequivInt (A := B) (B := ℤ) ℤ).symm.bijective
  exact ⟨fun h ↦ ⟨(hB.of_comp_iff' p).1 h.1, (hA.of_comp_iff' p.flip).1 h.2⟩,
    fun h ↦ ⟨hB.comp h.bijective_left, hA.comp h.bijective_right⟩⟩

-- Multiplication `ℤ/n × ℤ/n → ℤ/n` is a perfect pairing.
example (n : ℕ) : (AddMonoidHom.mul : ZMod n →+ ZMod n →+ ZMod n).IsPerfectPairing := by
  have h : Function.Bijective (AddMonoidHom.mul : ZMod n →+ ZMod n →+ ZMod n) := by
    refine ⟨fun x y h ↦ by simpa using DFunLike.congr_fun h 1, fun f ↦ ⟨f 1, ?_⟩⟩
    ext y
    simpa [mul_comm] using (ZMod.map_smul f y 1).symm
  refine ⟨h, ?_⟩
  convert h using 2
  ext
  simp [mul_comm]

-- Two injective curried maps are not enough: take `(x, y) ↦ 2 * (x * y)` on `ℤ × ℤ`.
example : let e : ℤ →+ ℤ →+ ℤ := 2 • AddMonoidHom.mul
    Function.Injective e ∧ Function.Injective e.flip ∧ ¬ e.IsPerfectPairing := by
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_, fun h ↦ ?_⟩
  · simpa using DFunLike.congr_fun h 1
  · simpa using DFunLike.congr_fun h 1
  · obtain ⟨x, hx⟩ := h.1.2 (.id ℤ)
    have : 2 * x = 1 := by simpa using DFunLike.congr_fun hx 1
    omega

-- One bijective curried map is not enough: take evaluation on `(ℤ →+ ZMod 2) × ℤ`.
example : let e := AddMonoidHom.id (ℤ →+ ZMod 2)
    Function.Bijective e ∧ ¬ e.IsPerfectPairing := by
  refine ⟨Function.bijective_id, fun h ↦ ?_⟩
  have : (2 : ℤ) = 0 := h.2.1 <| AddMonoidHom.ext fun f ↦ by
    simpa using (map_add f 1 1).trans (CharTwo.add_self_eq_zero (f 1))
  omega
