/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.WittVector.Frobenius
import Mathlib.FieldTheory.Finite.Basic

/-! Tests for the naturality of the Witt vector Frobenius under ring maps (the reduction
`ℤ → ZMod p`, and a ring automorphism, which therefore commutes with `φ`), and for the Frobenius
lift `φ(x) ≡ x ^ p` modulo `p` over a perfect ring of characteristic `p` (over `ZMod p`, and as
`φ(x) = x ^ p + p a` over any such ring). -/

variable (p : ℕ) [Fact p.Prime]

-- Naturality under the reduction `ℤ → ZMod p`.
example (x : WittVector p ℤ) :
    WittVector.map (Int.castRingHom (ZMod p)) (WittVector.frobenius x) =
      WittVector.frobenius (WittVector.map (Int.castRingHom (ZMod p)) x) :=
  WittVector.map_frobenius _ x

-- A ring automorphism `σ` of `R` commutes with the Frobenius of `W(R)`, as the Galois action on
-- `A_inf = W(𝓞_ℂ_[p]♭)` does.
example {R : Type} [CommRing R] (σ : R ≃+* R) (x : WittVector p R) :
    WittVector.frobenius (WittVector.map σ.toRingHom x) =
      WittVector.map σ.toRingHom (WittVector.frobenius x) :=
  (WittVector.map_frobenius _ x).symm

-- Over the perfect ring `ZMod p` of characteristic `p`, `φ(x) - x ^ p ∈ (p)`.
example (x : WittVector p (ZMod p)) :
    WittVector.frobenius x - x ^ p ∈ Ideal.span {(p : WittVector p (ZMod p))} :=
  WittVector.frobenius_sub_pow_mem_span x

-- Equivalently, `φ(x) = x ^ p + p a` for some `a`, over any perfect ring of characteristic `p`.
example {R : Type} [CommRing R] [CharP R p] [PerfectRing R p] (x : WittVector p R) :
    ∃ a : WittVector p R, WittVector.frobenius x = x ^ p + (p : WittVector p R) * a := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (WittVector.frobenius_sub_pow_mem_span x)
  exact ⟨a, by rw [mul_comm (p : WittVector p R) a, ha]; ring⟩
