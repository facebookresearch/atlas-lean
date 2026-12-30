/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.NondegenerateSymplecticSubspaceCount
import Mathlib.Algebra.Field.ZMod

namespace LinearMap.BilinForm

open Module

private noncomputable abbrev count {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (r : ℕ) :=
  Nat.card {U : Submodule K V // (B.restrict U).Nondegenerate ∧ finrank K U = 2 * r}

private theorem small (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (n r : ℕ) (hd : finrank (ZMod p) V = 2 * n) (hr : r ≤ n) :
    count B r = p ^ (2 * r * (n - r)) * MathlibExt.gaussBinom (p ^ 2) n r := by
  have h := natCard_nondegenerate_symplectic_subspace (ZMod p) V B ha hn n r hd hr
  rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h

section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (ha : B.IsAlt) (hn : B.Nondegenerate)
include ha hn

example (hd : finrank (ZMod 2) V = 4) : count B 1 = 20 := small 2 B ha hn 2 1 hd (by decide)
example (hd : finrank (ZMod 2) V = 6) : count B 1 = count B 2 := by
  rw [small 2 B ha hn 3 1 hd (by decide), small 2 B ha hn 3 2 hd (by decide)]
  decide
example (hd : finrank (ZMod 2) V = 4) : count B 0 = 1 ∧ count B 2 = 1 :=
  ⟨small 2 B ha hn 2 0 hd (by decide), small 2 B ha hn 2 2 hd (by decide)⟩
example (hd : finrank (ZMod 2) V = 0) : count B 0 = 1 := small 2 B ha hn 0 0 hd (by decide)
end

example {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (B : LinearMap.BilinForm (ZMod 3) V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (hd : finrank (ZMod 3) V = 4) : count B 1 = 90 := small 3 B ha hn 2 1 hd (by decide)

-- In binary four-space, directly enumerate normalized pairs: six span each nondegenerate plane.
private abbrev normalized (p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) : Prop :=
  p.1 0 * p.2 2 - p.1 2 * p.2 0 + p.1 1 * p.2 3 - p.1 3 * p.2 1 = 1

set_option maxRecDepth 4096 in
example : (Finset.univ.filter normalized).card = 6 * 20 := by decide

end LinearMap.BilinForm
