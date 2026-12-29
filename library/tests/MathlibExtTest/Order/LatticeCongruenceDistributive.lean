/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.LatticeCongruenceDistributive

open LatticeCon

variable {α β : Type*} [Lattice α] [Lattice β]

-- The dual distributive law is available without assuming distributivity on `α`.
example (a b c : LatticeCon α) : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c) :=
  sup_inf_left a b c

-- The projection kernels meet in equality, but their join connects any two pairs.
example (u v : α × β) : (ker LatticeHom.fst ⊓ ker LatticeHom.snd).r u v ↔ u = v :=
  ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ (ker LatticeHom.fst ⊓ ker LatticeHom.snd).refl _⟩

example (x x' : α) (y y' : β) :
    (ker LatticeHom.fst ⊔ ker LatticeHom.snd).r (x, y) (x', y') := by
  let p : LatticeCon (α × β) := ker LatticeHom.fst
  let q : LatticeCon (α × β) := ker LatticeHom.snd
  have hp : p.toSetoid ≤ (p ⊔ q).toSetoid := le_sup_left
  have hq : q.toSetoid ≤ (p ⊔ q).toSetoid := le_sup_right
  exact (p ⊔ q).trans (hp (show p.r (x, y) (x, y') from rfl))
    (hq (show q.r (x, y') (x', y') from rfl))
