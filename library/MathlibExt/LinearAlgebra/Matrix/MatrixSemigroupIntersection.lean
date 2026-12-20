/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneratedSemigroup
public import Mathlib.Data.Int.Basic

/-!
# The matrix semigroup intersection problem

A yes-instance consists of two finite sets of square integer matrices whose generated
semigroups have a common element. Generators can be used more than once, but both
products must be nonempty. This file does not assert that the problem can be decided.

## Reference

* R. Dong, *Recent advances in algorithmic problems for semigroups*,
  [arXiv:2309.10943v1](https://arxiv.org/abs/2309.10943v1), §1, problem (v).
  The source asks whether the intersection is empty; here a yes-instance means it is nonempty.
-/

@[expose] public section

namespace Matrix

variable {n : ℕ}

/-- **Semigroup intersection problem for matrix semigroups.** Two finite sets `G` and `H`
of `n × n` integer matrices are a yes-instance if some matrix belongs to both generated
semigroups. The identity is not adjoined to either semigroup. -/
def SemigroupIntersection (G H : Finset (Matrix (Fin n) (Fin n) ℤ)) : Prop :=
  ∃ M, M ∈ generatedSemigroup (fun g : G ↦ g.val) ∧
    M ∈ generatedSemigroup (fun h : H ↦ h.val)

/-- A yes-instance admits two nonempty words with the same ordered matrix product.
Each word has a first generator, followed by a possibly empty list of generators;
an empty list of remaining generators does not represent an empty word. -/
theorem semigroupIntersection_iff_products (G H : Finset (Matrix (Fin n) (Fin n) ℤ)) :
    SemigroupIntersection G H ↔
      ∃ (g : G) (gs : List G) (h : H) (hs : List H),
        gs.foldl (fun P a ↦ P * a.val) g.val = hs.foldl (fun P a ↦ P * a.val) h.val := by
  constructor
  · rintro ⟨M, hG, hH⟩
    obtain ⟨g, gs, hg⟩ := (mem_generatedSemigroup_iff _).mp hG
    obtain ⟨h, hs, hh⟩ := (mem_generatedSemigroup_iff _).mp hH
    exact ⟨g, gs, h, hs, hg.trans hh.symm⟩
  · rintro ⟨g, gs, h, hs, eq⟩
    exact ⟨_, (mem_generatedSemigroup_iff _).mpr ⟨g, gs, rfl⟩,
      (mem_generatedSemigroup_iff _).mpr ⟨h, hs, eq.symm⟩⟩

end Matrix
