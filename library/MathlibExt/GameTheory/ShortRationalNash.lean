/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SupportSystemEncoding
public import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Tactic

/-!
# Short rational witnesses for support systems and a short rational Nash equilibrium

For an explicit bimatrix game `G` with rational payoffs (`ExplicitBimatrix`, input size
`G.size`), the integer encoding of `MathlibExt.GameTheory.SupportSystemEncoding` has at most
`4 * G.size + 2` equations, `4 * G.size + 4` variables and coefficients of absolute value at most
`2 ^ G.size`. If the support system has a real solution, the integer bound
`LPBasic.exists_rat_nonneg_mulVec_eq_size_le` gives a short nonnegative rational solution of the
encoding. Decoding gives a short rational solution of the support system.

With `K = (9 * G.size + 8) ^ 2`:

* `exists_short_supportSystem`: if the support system for outer supports `I`, `J` has a real
  solution, it has a rational solution for the same `I`, `J`. Each weight's absolute numerator
  and denominator use at most `K` bits each. For each payoff level `u`, `v`, the absolute
  numerator uses at most `2K + 1` bits and the denominator uses at most `2K` bits. The total size
  `Σ ratBitLength xᵢ + Σ ratBitLength yⱼ + ratBitLength u + ratBitLength v` is at most
  `(2 * G.size + 4) * (2K + 1)`.
* `exists_short_rat_isBimatrixNash`: every explicit bimatrix game has a Nash equilibrium with
  rational weights of that size, whose expected payoffs are the short levels `u`, `v`. No real
  equilibrium is assumed: one is supplied by `exists_isBimatrixNash`.

These are statements about the existence and size of witnesses. They say nothing about the running
time of any procedure that finds or checks one.

## References

* R. Savani and B. von Stengel, *Hard-to-solve bimatrix games*, Econometrica 74 (2006), 397–429,
  Section 2 (support systems).
* X. Chen, X. Deng and S.-H. Teng, *Settling the complexity of computing two-player Nash
  equilibria*, arXiv:0704.1678, the paragraph before the definition of BIMATRIX: every bimatrix
  game with rational payoffs has at least one rational Nash equilibrium of total bit size
  polynomial in the input size. Not every equilibrium need be rational. The encoding, the route
  through an integer linear system and the constants here are this file's.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SupportSystemEncoding

open MathlibExt.GameTheory.SupportEnumeration MathlibExt.GameTheory.LemkeHowsonWanted Convexity
open ExplicitGame (ratBitLength)
open scoped Matrix

/-- **Short rational solutions of support systems.** If a support system of an explicit bimatrix
game `G` has a real solution, it has a rational solution for the same outer supports. Write
`K = (9 * G.size + 8) ^ 2`. Each weight's absolute numerator and denominator use at most `K` bits
each. Each payoff level's absolute numerator uses at most `2K + 1` bits and its denominator uses
at most `2K` bits. The total size of `(x, y, u, v)` is at most `(2 * G.size + 4) * (2K + 1)`. -/
theorem exists_short_supportSystem (G : ExplicitBimatrix) (I : Finset (Fin G.rows))
    (J : Finset (Fin G.cols)) {x : Fin G.rows → ℝ} {y : Fin G.cols → ℝ} {u v : ℝ}
    (h : SupportSystem (realMatrix G.rowPayoff) (realMatrix G.colPayoff) I J x y u v) :
    ∃ (x' : Fin G.rows → ℚ) (y' : Fin G.cols → ℚ) (u' v' : ℚ),
      SupportSystem G.rowPayoff G.colPayoff I J x' y' u' v' ∧
      (∀ i, (x' i).num.natAbs.size ≤ (9 * G.size + 8) ^ 2 ∧
        (x' i).den.size ≤ (9 * G.size + 8) ^ 2) ∧
      (∀ j, (y' j).num.natAbs.size ≤ (9 * G.size + 8) ^ 2 ∧
        (y' j).den.size ≤ (9 * G.size + 8) ^ 2) ∧
      (u'.num.natAbs.size ≤ 2 * (9 * G.size + 8) ^ 2 + 1 ∧
        u'.den.size ≤ 2 * (9 * G.size + 8) ^ 2) ∧
      (v'.num.natAbs.size ≤ 2 * (9 * G.size + 8) ^ 2 + 1 ∧
        v'.den.size ≤ 2 * (9 * G.size + 8) ^ 2) ∧
      ∑ i, ratBitLength (x' i) + ∑ j, ratBitLength (y' j) + ratBitLength u' + ratBitLength v' ≤
        (2 * G.size + 4) * (2 * (9 * G.size + 8) ^ 2 + 1) := by
  set K := (9 * G.size + 8) ^ 2 with hKdef
  obtain ⟨hz, hE⟩ := intMatrix_mulVec_encode (K := ℝ) (G := G) h
  obtain ⟨q, hq0, hq, hbits⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le (intMatrix G I J)
      (intRhs G) G.size (abs_intMatrix_le G I J) (abs_intRhs_le G) hz hE
  have hS : SupportSystem G.rowPayoff G.colPayoff I J (decodeX q) (decodeY q) (decodeU q)
      (decodeV q) := supportSystem_decode_int (K := ℚ) hq0 hq
  have hdim : Fintype.card (Col (Fin G.rows) (Fin G.cols)) +
      Fintype.card (Row (Fin G.rows) (Fin G.cols)) + G.size + 2 ≤ 9 * G.size + 8 := by
    have := card_row_le G; have := card_col_le G; omega
  have hK : ∀ c, (q c).num.natAbs.size ≤ K ∧ (q c).den.size ≤ K := fun c =>
    ⟨(hbits c).1.trans (Nat.pow_le_pow_left hdim 2),
      (hbits c).2.trans (Nat.pow_le_pow_left hdim 2)⟩
  have hu := size_sub_le (hK (.inr (.inr (.inl .uPos)))).1 (hK (.inr (.inr (.inl .uPos)))).2
    (hK (.inr (.inr (.inl .uNeg)))).1 (hK (.inr (.inr (.inl .uNeg)))).2
  have hv := size_sub_le (hK (.inr (.inr (.inl .vPos)))).1 (hK (.inr (.inr (.inl .vPos)))).2
    (hK (.inr (.inr (.inl .vNeg)))).1 (hK (.inr (.inr (.inl .vNeg)))).2
  refine ⟨_, _, _, _, hS, fun i => hK _, fun j => hK _, hu, hv, ?_⟩
  have hx : ∀ i, ratBitLength (decodeX q i) ≤ 2 * K + 1 := fun i => by
    have := hK (.inl i); simp only [ratBitLength, decodeX]; omega
  have hy : ∀ j, ratBitLength (decodeY q j) ≤ 2 * K + 1 := fun j => by
    have := hK (.inr (.inl j)); simp only [ratBitLength, decodeY]; omega
  have hU : ratBitLength (decodeU q) ≤ 2 * (2 * K + 1) := by
    simp only [ratBitLength, decodeU]; omega
  have hV : ratBitLength (decodeV q) ≤ 2 * (2 * K + 1) := by
    simp only [ratBitLength, decodeV]; omega
  have hsx : ∑ i, ratBitLength (decodeX q i) ≤ G.rows * (2 * K + 1) := by
    calc ∑ i, ratBitLength (decodeX q i) ≤ ∑ _i : Fin G.rows, (2 * K + 1) :=
          Finset.sum_le_sum fun i _ => hx i
      _ = G.rows * (2 * K + 1) := by simp
  have hsy : ∑ j, ratBitLength (decodeY q j) ≤ G.cols * (2 * K + 1) := by
    calc ∑ j, ratBitLength (decodeY q j) ≤ ∑ _j : Fin G.cols, (2 * K + 1) :=
          Finset.sum_le_sum fun j _ => hy j
      _ = G.cols * (2 * K + 1) := by simp
  have hrc : G.rows + G.cols + 4 ≤ 2 * G.size + 4 := by
    have := rows_le_size G; have := cols_le_size G; omega
  calc _ ≤ G.rows * (2 * K + 1) + G.cols * (2 * K + 1) + 2 * (2 * K + 1) + 2 * (2 * K + 1) := by
        omega
    _ = (G.rows + G.cols + 4) * (2 * K + 1) := by ring
    _ ≤ (2 * G.size + 4) * (2 * K + 1) := Nat.mul_le_mul_right _ hrc

/-- **Short rational Nash equilibria.** Every explicit bimatrix game `G` has a Nash equilibrium
`(σ, τ)` with rational weights `x`, `y` and rational expected payoffs `u`, `v`. Write
`K = (9 * G.size + 8) ^ 2`. Each weight's absolute numerator and denominator use at most `K` bits
each. Each payoff's absolute numerator uses at most `2K + 1` bits and its denominator uses at
most `2K` bits. The total size of `(x, y, u, v)` is at most `(2 * G.size + 4) * (2K + 1)`, a
polynomial in `G.size`. -/
theorem exists_short_rat_isBimatrixNash (G : ExplicitBimatrix) :
    ∃ (x : Fin G.rows → ℚ) (y : Fin G.cols → ℚ) (u v : ℚ) (σ : StdSimplex ℝ (Fin G.rows))
      (τ : StdSimplex ℝ (Fin G.cols)),
      (⇑σ.weights = fun i => (x i : ℝ)) ∧ (⇑τ.weights = fun j => (y j : ℝ)) ∧
      IsBimatrixNash G.realRowPayoff G.realColPayoff σ τ ∧
      bilinPayoff G.realRowPayoff σ τ = u ∧ bilinPayoff G.realColPayoff σ τ = v ∧
      (∀ i, (x i).num.natAbs.size ≤ (9 * G.size + 8) ^ 2 ∧
        (x i).den.size ≤ (9 * G.size + 8) ^ 2) ∧
      (∀ j, (y j).num.natAbs.size ≤ (9 * G.size + 8) ^ 2 ∧
        (y j).den.size ≤ (9 * G.size + 8) ^ 2) ∧
      (u.num.natAbs.size ≤ 2 * (9 * G.size + 8) ^ 2 + 1 ∧
        u.den.size ≤ 2 * (9 * G.size + 8) ^ 2) ∧
      (v.num.natAbs.size ≤ 2 * (9 * G.size + 8) ^ 2 + 1 ∧
        v.den.size ≤ 2 * (9 * G.size + 8) ^ 2) ∧
      ∑ i, ratBitLength (x i) + ∑ j, ratBitLength (y j) + ratBitLength u + ratBitLength v ≤
        (2 * G.size + 4) * (2 * (9 * G.size + 8) ^ 2 + 1) := by
  have : Nonempty (Fin G.rows) := ⟨⟨0, G.rows_pos⟩⟩
  have : Nonempty (Fin G.cols) := ⟨⟨0, G.cols_pos⟩⟩
  obtain ⟨σ₀, τ₀, h₀⟩ := exists_isBimatrixNash (realMatrix G.rowPayoff) (realMatrix G.colPayoff)
  obtain ⟨u₀, v₀, hs₀⟩ := (isBimatrixNash_iff_exists_supportSystem _ _ σ₀ τ₀).mp h₀
  obtain ⟨x, y, u, v, hq, hx, hy, hu, hv, htot⟩ := exists_short_supportSystem G _ _ hs₀
  have hR := hq.ratCast
  obtain ⟨σ, τ, hσ, hτ, hN⟩ := hR.exists_isBimatrixNash
  rw [← hσ, ← hτ] at hR
  exact ⟨x, y, u, v, σ, τ, hσ, hτ, hN, hR.bilinPayoff_eq_rowLevel, hR.bilinPayoff_eq_colLevel,
    hx, hy, hu, hv, htot⟩

end MathlibExt.GameTheory.SupportSystemEncoding
