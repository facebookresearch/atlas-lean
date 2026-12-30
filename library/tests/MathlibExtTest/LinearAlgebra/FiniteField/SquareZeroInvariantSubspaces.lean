/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.SquareZeroInvariantSubspaces
import Mathlib.Algebra.Field.ZMod

namespace Module.End

open Module LinearMap MathlibExt

private noncomputable abbrev count {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : End K V) (k s : ℕ) :=
  Nat.card {L : Submodule K V // L.map N ≤ L ∧ finrank K L = k ∧ finrank K (L.map N) = s}

private theorem small (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (N : End (ZMod p) V) (hN : N ^ 2 = 0) (n r k s : ℕ)
    (hd : finrank (ZMod p) V = n) (hr : finrank (ZMod p) N.range = r) :
    count N k s = if s ≤ r ∧ 2 * s ≤ k ∧ k - s ≤ n - r then
      gaussBinom p r s * gaussBinom p (n - r - s) (k - 2 * s) * p ^ (s * ((n - r) - (k - s)))
      else 0 := by
  have h := natCard_invariant_squareZero_rank (ZMod p) V N hN k s
  dsimp only at h
  rw [hd, hr, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h

section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (N : End (ZMod 2) V) (hz : N ^ 2 = 0)
include hz

-- Two length-two Jordan blocks: one invariant plane is killed by N; six have restricted rank one.
example (hn : finrank (ZMod 2) V = 4) (hr : finrank (ZMod 2) N.range = 2) :
    count N 2 0 = 1 ∧ count N 2 1 = 6 ∧ count N 2 2 = 0 := by
  rw [small 2 N hz 4 2 2 0 hn hr, small 2 N hz 4 2 2 1 hn hr, small 2 N hz 4 2 2 2 hn hr]
  decide

-- k > dim ker N: subtract the intersection dimension k−s, not k, in the exponent.
example (hn : finrank (ZMod 2) V = 5) (hr : finrank (ZMod 2) N.range = 2) :
    count N 4 1 = 3 ∧ count N 4 0 = 0 ∧ count N 5 2 = 1 := by
  rw [small 2 N hz 5 2 4 1 hn hr, small 2 N hz 5 2 4 0 hn hr, small 2 N hz 5 2 5 2 hn hr]
  decide
end

-- Over F₂ the planes in F₂³ are kernels of unique nonzero functionals (a,b,c). For
-- N(x,y,z)=(z,0,0), stability with nonzero restricted rank requires a=0 and b≠0.
example : (Finset.univ.filter fun u : Fin 3 → ZMod 2 => u 0 = 0 ∧ u 1 ≠ 0).card = 2 := by decide

end Module.End
