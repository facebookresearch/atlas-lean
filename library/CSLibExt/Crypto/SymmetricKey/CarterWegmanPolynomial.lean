/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.PolynomialHashing
public import CSLibExt.Crypto.SymmetricKey.CarterWegman

import Mathlib.Algebra.Field.ZMod

/-!
# Carter–Wegman MACs with polynomial hashing

Boneh and Shoup's polynomial hash `H_poly` is universal but not difference unpredictable: the
one-element messages `(a)` and `(a + 1)` hash to values that differ by `1` under every key.
Multiplying by the key repairs this. The hash `H_xpoly(k, m) = k * H_poly(k, m)` sends a message
`(a₁, …, a_v)` to `k ^ (v + 1) + a₁ * k ^ v + ⋯ + a_v * k`. Over a finite field `F`, the hashes of
two distinct messages of length at most `ℓ` differ by a given `δ` only at the roots of a nonzero
polynomial of degree at most `ℓ + 1`, so on such messages `H_xpoly` is an `(ℓ + 1) / |F|`-DUF.
For `F = ZMod p` this is Boneh and Shoup's Lemma 7.8, and for `F = GF(2ⁿ)` their Remark 7.4.
With a uniform pad it gives the `(ℓ + 1) / p`-PUF of equation (7.33), the hash of the
Carter–Wegman one-time MAC with a truly random pad.

## Main declarations

* `xpolyHash`: the hash `H_xpoly` of equation (7.23); `xpolyHash_eq_pow_add_sum` is its closed
  form.
* `xpolyHash_isDifferenceUnpredictable`: over a finite field `F`, `H_xpoly` on messages of length
  at most `ℓ` is an `(ℓ + 1) / |F|`-DUF.
* `xpolyHash_isDifferenceUnpredictable_zmod`: the case `F = ZMod p` for a prime `p`, Lemma 7.8.
* `padHash_xpolyHash_isPairwiseUnpredictable_zmod`: the padded hash of equation (7.33) is an
  `(ℓ + 1) / p`-PUF.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 7.4 (equation (7.23), Lemma 7.8 and Remark 7.4) and Section 7.6.2 (equation (7.33)).
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.PolynomialHashing

/-- **The hash `H_xpoly`** (Boneh and Shoup, equation (7.23)). For a key `k` and a message
`m = (a₁, …, a_v)` over a commutative ring, `xpolyHash k m` is `k * polyHash k m`, the key times
the polynomial hash. Its value is `k ^ (v + 1) + a₁ * k ^ v + ⋯ + a_v * k`
(`xpolyHash_eq_pow_add_sum`); the empty message hashes to `k`. -/
def xpolyHash {F : Type*} [CommRing F] (k : F) (m : List F) : F :=
  k * polyHash k m

/-- The `H_xpoly` polynomial: `X` times the Horner polynomial. -/
private noncomputable def P {F : Type*} [CommRing F] (m : List F) :
    Polynomial F :=
  hornerPoly m * Polynomial.X

/-- Evaluating `P m` recovers `xpolyHash`. -/
private theorem P_eval {F : Type*} [CommRing F] (k : F) (m : List F) :
    (P m).eval k = xpolyHash k m := by
  simp only [P, Polynomial.eval_mul, eval_hornerPoly, Polynomial.eval_X, xpolyHash]
  exact mul_comm _ _

/-- `P m` has degree `m.length + 1`. -/
private theorem P_degree {F : Type*} [Field F] (m : List F) :
    (P m).natDegree = m.length + 1 := by
  have hne : hornerPoly m ≠ 0 := (monic_hornerPoly m).ne_zero
  simp only [P, Polynomial.natDegree_mul hne Polynomial.X_ne_zero, natDegree_hornerPoly,
    Polynomial.natDegree_X]

/-- `P m` vanishes at `0`: it has no constant term. -/
private theorem P_eval_zero {F : Type*} [CommRing F] (m : List F) :
    (P m).eval 0 = 0 := by
  simp [P, Polynomial.eval_mul, Polynomial.eval_X]

/-- `P` is injective. -/
private theorem P_injective {F : Type*} [Field F] :
    Function.Injective (@P F _) := by
  intro m₁ m₂ h
  have hX : hornerPoly m₁ * Polynomial.X = hornerPoly m₂ * Polynomial.X := h
  have hE : hornerPoly m₁ = hornerPoly m₂ := mul_right_cancel₀ Polynomial.X_ne_zero hX
  exact hornerPoly_injective hE

/-- **Closed form of `H_xpoly`** (Boneh and Shoup, equation (7.23)). For a key `k` and a message
`m` of length `v`, `xpolyHash k m = k ^ (v + 1) + ∑ m[i] * k ^ (v - i)`, the sum over the
positions `i = 0, …, v - 1`; the first entry carries `k ^ v` and the last carries `k`. -/
theorem xpolyHash_eq_pow_add_sum {F : Type*} [CommRing F] (k : F) (m : List F) :
    xpolyHash k m = k ^ (m.length + 1) + ∑ i : Fin m.length, m[i] * k ^ (m.length - i) := by
  rw [xpolyHash, polyHash_eq_pow_add_sum, mul_add, Finset.mul_sum]
  congr 1
  · rw [pow_succ, mul_comm]
  · apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < m.length := i.2
    have hexp : m.length - (i : ℕ) = (m.length - 1 - (i : ℕ)) + 1 := by omega
    rw [hexp, pow_succ]
    ring

/-- **`H_xpoly` is difference unpredictable.** Over a finite field `F`, `H_xpoly` on messages of
length at most `ℓ` is an `(ℓ + 1) / |F|`-DUF: under a uniformly random key in `F`, the hashes of
two distinct messages of length at most `ℓ` differ by any given `δ` with probability at most
`(ℓ + 1) / |F|`. For `F = GF(2ⁿ)` this is Boneh and Shoup's Remark 7.4. -/
theorem xpolyHash_isDifferenceUnpredictable {F : Type*} [Field F] [Fintype F] (ℓ : ℕ) :
    IsDifferenceUnpredictable
      (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / Fintype.card F) := by
  obtain ⟨hF, -, hbound⟩ := eval_isBoundedUniversal (F := F) (ℓ + 1)
  refine ⟨hF, by positivity, fun m₀ m₁ hne δ => ?_⟩
  -- The hashes differ by `δ` where the polynomials `P m₁` and `P m₀ + C δ` agree.
  have hP : P m₁.1 ≠ P m₀.1 + Polynomial.C δ := by
    intro h
    have hδ : δ = 0 := by simpa [P_eval_zero] using (congrArg (Polynomial.eval 0) h).symm
    rw [hδ, Polynomial.C_0, add_zero] at h
    exact hne (Subtype.ext (P_injective h).symm)
  convert hbound ⟨P m₁.1, (P_degree _).trans_le (Nat.succ_le_succ m₁.2)⟩
    ⟨P m₀.1 + Polynomial.C δ,
      (Polynomial.natDegree_add_C.trans (P_degree _)).trans_le (Nat.succ_le_succ m₀.2)⟩
    (fun h => hP (congrArg Subtype.val h)) using 1
  · unfold differenceProbability BoundedUniversalHashing.collisionProbability
    congr! 4 with k
    simp only [Polynomial.eval_add, Polynomial.eval_C, P_eval, sub_eq_iff_eq_add']
  · rw [Nat.cast_add, Nat.cast_one]

/-- **`H_xpoly` modulo a prime** (Boneh and Shoup, Lemma 7.8). For a prime `p` and a length bound
`ℓ`, the hash `H_xpoly` with keys and digests in `ZMod p`, on messages of at most `ℓ` elements of
`ZMod p`, is an `(ℓ + 1) / p`-DUF. -/
theorem xpolyHash_isDifferenceUnpredictable_zmod (p ℓ : ℕ) [Fact p.Prime] :
    IsDifferenceUnpredictable
      (fun (k : ZMod p) (m : {m : List (ZMod p) // m.length ≤ ℓ}) => xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / p) := by
  have h := xpolyHash_isDifferenceUnpredictable (F := ZMod p) ℓ
  rwa [ZMod.card] at h

/-- **The padded `H_xpoly` is pairwise unpredictable** (Boneh and Shoup, equation (7.33)). For a
prime `p` and a length bound `ℓ`, the hash with key `(k₁, k₂)` in `ZMod p × ZMod p` that sends a
message `(a₁, …, a_v)` of length at most `ℓ` to `k₁ ^ (v + 1) + a₁ * k₁ ^ v + ⋯ + a_v * k₁ + k₂`
is an `(ℓ + 1) / p`-PUF. -/
theorem padHash_xpolyHash_isPairwiseUnpredictable_zmod (p ℓ : ℕ) [Fact p.Prime] :
    IsPairwiseUnpredictable
      (padHash fun (k : ZMod p) (m : {m : List (ZMod p) // m.length ≤ ℓ}) => xpolyHash k m.1)
      (((ℓ : ℝ) + 1) / p) := by
  exact (xpolyHash_isDifferenceUnpredictable_zmod p ℓ).isPairwiseUnpredictable_padHash

end Cslib.Crypto.CarterWegman
