/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.FrameLattices

open MathlibExt.OrbitSeries MvPolynomial

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))}

-- A row supported at the identity is unaffected by the twist.
example [DecidableEq G] (f : MvPolynomial (Fin n) (ZMod p)) :
    twist G (Pi.single 1 f) = Pi.single 1 f := by
  funext g
  by_cases hg : g = 1
  · subst g; simp [twist]
  · simp [twist, hg]

-- A frame with all degrees zero acts without a shift.
example [Fintype G] [DecidableEq G] (c : Frame G) (h : c.d = 0) (m : ℕ)
    (v : G → MvPolynomial (Fin n) (ZMod p)) :
    c.compareMap v ∈ rowPiece G m ↔ v ∈ rowPiece G m := by
  rw [c.compare_mem, h]; rfl
