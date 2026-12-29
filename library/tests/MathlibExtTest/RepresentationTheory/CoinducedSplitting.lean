/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.CoinducedSplitting
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.ZMod.Defs

/-!
# Tests for the splitting of the coinduced embedding

The tests use the units `ℤˣ = {1, -1}` acting on `ℤ` by multiplication.

* The embedding sends `m` to the map `u ↦ u • m`, so `3` goes to the map with `-1 ↦ -3`.
* The splitting makes the embedding injective, and the isomorphism sends `φ` to `φ 1` and the
  class of `φ`.
* The embedding is a homomorphism for the action `(h • φ) x = φ (x * h)` on maps.
* After tensoring with `ZMod 2` the sequence is still exact.
-/

namespace MathlibExtTest.RepresentationTheory.CoinducedSplitting

open DistribMulAction

/-- The embedding sends `3` to the map `u ↦ u • 3`, whose value at `-1` is `-3`. -/
example : (AddMonoidHom.pi (DistribSMul.toAddMonoidHom ℤ) (3 : ℤ) : ℤˣ → ℤ) (-1) = -3 := by
  simp

/-- The splitting makes the embedding `ℤ → (ℤˣ → ℤ)` injective. -/
example :
    Function.Injective (AddMonoidHom.pi (DistribSMul.toAddMonoidHom ℤ) : ℤ →+ (ℤˣ → ℤ)) := by
  obtain ⟨-, ⟨e, -, he⟩, -⟩ := coinduced_embedding_splits.{0} ℤˣ ℤ
  intro a b hab
  have h := he a
  rw [hab, he b] at h
  exact (Prod.ext_iff.1 h).1.symm

/-- The isomorphism of abelian groups sends a map `φ` to its value at `1` and its class. -/
example : ∃ e : (ℤˣ → ℤ) ≃+
      ℤ × ((ℤˣ → ℤ) ⧸ (AddMonoidHom.pi (DistribSMul.toAddMonoidHom ℤ) : ℤ →+ (ℤˣ → ℤ)).range),
    ∀ φ, e φ = (φ 1, QuotientAddGroup.mk φ) := by
  obtain ⟨-, ⟨e, he, -⟩, -⟩ := coinduced_embedding_splits.{0} ℤˣ ℤ
  exact ⟨e, he⟩

/-- The embedding is a homomorphism for the action `(h • φ) x = φ (x * h)`: the image of
`(-1) • 3 = -3` takes at `1` the value of the image of `3` at `-1`. -/
example : (AddMonoidHom.pi (DistribSMul.toAddMonoidHom ℤ) ((-1 : ℤˣ) • (3 : ℤ)) : ℤˣ → ℤ) 1 =
    (AddMonoidHom.pi (DistribSMul.toAddMonoidHom ℤ) (3 : ℤ) : ℤˣ → ℤ) (1 * -1) :=
  (coinduced_embedding_splits.{0} ℤˣ ℤ).1 (-1) 3 1

/-- Tensoring with `ZMod 2` keeps the sequence `0 → ℤ → (ℤˣ → ℤ) → (ℤˣ → ℤ)/ℤ → 0` exact. -/
example :
    let ι : ℤ →+ (ℤˣ → ℤ) := AddMonoidHom.pi (DistribSMul.toAddMonoidHom ℤ)
    Function.Injective (ι.toIntLinearMap.rTensor (ZMod 2)) ∧
      Function.Exact (ι.toIntLinearMap.rTensor (ZMod 2))
        ((QuotientAddGroup.mk' ι.range).toIntLinearMap.rTensor (ZMod 2)) ∧
      Function.Surjective ((QuotientAddGroup.mk' ι.range).toIntLinearMap.rTensor (ZMod 2)) :=
  (coinduced_embedding_splits ℤˣ ℤ).2.2 (ZMod 2)

end MathlibExtTest.RepresentationTheory.CoinducedSplitting
