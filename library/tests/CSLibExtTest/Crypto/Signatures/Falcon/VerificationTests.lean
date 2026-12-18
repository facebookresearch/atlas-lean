/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.Falcon.Verification
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! Tests for Falcon signature verification: degenerate bounds, centered coefficients and the
Falcon-512 bound. -/

namespace Cslib.Crypto.Signatures.Falcon

-- The hash point `0` with `s₂ = 0` is accepted for every bound `β`, every `q` and every `h`.
example {α : Type*} (q n : ℕ) [NeZero n] (H : List α → NegacyclicRing (ZMod q) n) (β : ℝ)
    (h : NegacyclicRing (ZMod q) n) (m r : List α) (hH : H (r ++ m) = 0) :
    Verify q n H β h m r 0 :=
  verify_of_add_mul_eq H β h m r 0 0 (by simp [ofIntCoeffs, hH, ← Pi.zero_def])
    (by simpa using Int.floor_nonneg.mpr (sq_nonneg β))

-- With `β = 0`, a nonzero `s₂` is rejected, whatever `s₁` is.
example {α : Type*} (q : ℕ) (H : List α → NegacyclicRing (ZMod q) 1)
    (h : NegacyclicRing (ZMod q) 1) (m r : List α) :
    ¬ Verify q 1 H 0 h m r (fun _ => 1) := by
  unfold Verify
  simp only [Fin.sum_univ_one, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Int.floor_zero, not_le]
  positivity

-- Centering: modulo `12289`, the residue of `12288` is represented by `-1`.
example : centeredCoeffs (ofIntCoeffs (q := 12289) (n := 1) fun _ => 12288) 0 = -1 := by
  simp only [centeredCoeffs, ofIntCoeffs, LinearEquiv.apply_symm_apply]
  decide

-- Modulo `12289`, every centered coefficient lies in `[-6144, 6144]`.
example (a : NegacyclicRing (ZMod 12289) 512) (i : Fin 512) : (centeredCoeffs a i).natAbs ≤ 6144 :=
  ZMod.natAbs_valMinAbs_le _

-- Centering lowers the norm: modulo `5`, with `h = 0` and `H (r ++ m)` the residue of `4`, the
-- signature `s₂ = 0` is accepted with `β = 1`, since `s₁` is represented by `-1`, not `4`.
example {α : Type*} (m r : List α) :
    Verify 5 1 (fun _ => ofIntCoeffs fun _ => 4) 1 0 m r 0 := by
  unfold Verify
  simp only [mul_zero, sub_zero, centeredCoeffs, ofIntCoeffs, LinearEquiv.apply_symm_apply,
    Fin.sum_univ_one, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, one_pow, Int.floor_one]
  decide

-- The Falcon-512 parameters: `q = 12289`, `n = 512` and `⌊β²⌋ = 34034726` for
-- `β = √34034726`.
example {α : Type*} (H : List α → NegacyclicRing (ZMod 12289) 512)
    (h : NegacyclicRing (ZMod 12289) 512) (m r : List α) (s₂ : Fin 512 → ℤ) :
    Verify 12289 512 H (Real.sqrt 34034726) h m r s₂ ↔
      ∑ i, centeredCoeffs (H (r ++ m) - ofIntCoeffs s₂ * h) i ^ 2 + ∑ i, s₂ i ^ 2 ≤
        34034726 := by
  rw [Verify, Real.sq_sqrt (by norm_num)]
  norm_num

end Cslib.Crypto.Signatures.Falcon
