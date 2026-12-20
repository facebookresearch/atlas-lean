/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ZigZagProduct
public import MathlibExt.Combinatorics.RotationMapExpansion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral gap of the derandomized square

Group the walks by their middle vertex `v`. The quadratic form contributed by `v` is the
quadratic form of the small graph on the values at the neighbours of `v`, indexed by labels.
Only the constant part of this vector escapes the small graph's spectral bound, and the sum
of those values is precisely the large graph's adjacency operator applied at `v`.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.RotationMap

variable {V K L : Type*} [Fintype V] [Fintype K] [Fintype L] [DecidableEq V] [DecidableEq K]
  [Nonempty K] {G : RotationMap V K} {H : RotationMap K L} {lam μ : ℝ}

-- Split off the constant part of a vector on K. Its contribution is exact, so the
-- coefficient of the squared sum is d(1 - μ)/D rather than just d/D.
private lemma abs_dotProduct_adjMatrix_mulVec_le (hH : H.IsNDLambdaGraph μ) (z : K → ℝ) :
    |z ⬝ᵥ (H.adjMatrix *ᵥ z)| ≤ Fintype.card L * μ * (z ⬝ᵥ z) +
      Fintype.card L * (1 - μ) / Fintype.card K * (∑ i, z i) ^ 2 := by
  let D : ℝ := Fintype.card K
  let d : ℝ := Fintype.card L
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hμ₀ := hH.1
  let a := (∑ i, z i) / D
  let y := z - a • (1 : K → ℝ)
  have ha : D * a = ∑ i, z i := mul_div_cancel₀ _ hD.ne'
  have hy : ∑ i, y i = 0 := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact sub_eq_zero.mpr ha.symm
  have hy₀ : 0 ≤ y ⬝ᵥ y := Fintype.sum_nonneg fun i => mul_self_nonneg (y i)
  have hq : |y ⬝ᵥ (H.adjMatrix *ᵥ y)| ≤ d * μ * (y ⬝ᵥ y) := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (y ⬝ᵥ y) * ((H.adjMatrix *ᵥ y) ⬝ᵥ (H.adjMatrix *ᵥ y)) := by
        simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ y (H.adjMatrix *ᵥ y)
      _ ≤ (y ⬝ᵥ y) * ((d * μ) ^ 2 * (y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left (hH.2 y hy) hy₀
      _ = _ := by ring
  have hz : z = y + a • (1 : K → ℝ) := (sub_add_cancel _ _).symm
  have hnorm : z ⬝ᵥ z = y ⬝ᵥ y + D * a ^ 2 := by
    rw [hz]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct]
    simp only [one_dotProduct, dotProduct_one, hy, smul_eq_mul, Pi.one_apply, sum_const,
      card_univ, nsmul_eq_mul, D]
    ring
  have hform : z ⬝ᵥ (H.adjMatrix *ᵥ z) = y ⬝ᵥ (H.adjMatrix *ᵥ y) + d * D * a ^ 2 := by
    rw [hz, mulVec_add, mulVec_smul, adjMatrix_mulVec_one]
    simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct]
    simp only [one_dotProduct, dotProduct_one, sum_adjMatrix_mulVec, hy, smul_eq_mul,
      Pi.one_apply, sum_const, card_univ, nsmul_eq_mul, D, d]
    ring
  change _ ≤ d * μ * (z ⬝ᵥ z) + d * (1 - μ) / D * (∑ i, z i) ^ 2
  rw [hform, hnorm, ← ha]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ d * D * a ^ 2 by positivity)]
  refine (add_le_add_left hq _).trans_eq ?_
  field_simp
  ring

/-- For an `(N, D, λ)`-graph `G` and a `(D, d, μ)`-graph `H` with `D > 0` and `μ ≤ 1`,
the derandomized square on the same vertices with label set `K × L` is an
`(N, Dd, 1 - (1 - λ²)(1 - μ))`-graph. The unnormalized bound needs no upper bound on `λ`.

Source: [E. Rozenman and S. Vadhan, *Derandomized Squaring of Graphs*
(Theorem 3.2)][rozenman2005derandomized] (not read; unverified). -/
theorem IsNDLambdaGraph.derandomized_square (hG : G.IsNDLambdaGraph lam)
    (hH : H.IsNDLambdaGraph μ) (hμ : μ ≤ 1) :
    (RozenmanVadhan.derandomized_square V K L G H).1.IsNDLambdaGraph
      (1 - (1 - lam ^ 2) * (1 - μ)) := by
  let D : ℝ := Fintype.card K
  let d : ℝ := Fintype.card L
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hμ₀ := hH.1
  have hgap := sub_nonneg.mpr hμ
  have hγ : 0 ≤ 1 - (1 - lam ^ 2) * (1 - μ) := by
    rw [show 1 - (1 - lam ^ 2) * (1 - μ) = μ + (1 - μ) * lam ^ 2 by ring]
    positivity
  refine ⟨hγ, isSpectralBound_of_abs_dotProduct_le (adjMatrix_transpose _)
    (fun x hx => by rw [sum_adjMatrix_mulVec, hx, mul_zero]) (by positivity) ?_⟩
  intro x hx
  let z (v : V) (i : K) := x (G.rot (v, i)).1
  -- Reverse the first dart, so the two labels at the middle vertex form an edge of H.
  have hwalk : x ⬝ᵥ ((RozenmanVadhan.derandomized_square V K L G H).1.adjMatrix *ᵥ x) =
      ∑ v, z v ⬝ᵥ (H.adjMatrix *ᵥ z v) := by
    let f (p : V × K) := x p.1 * (H.adjMatrix *ᵥ z (G.rot p).1) (G.rot p).2
    calc
      _ = ∑ p, f p := by
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, adjMatrix_mulVec_apply, Fintype.sum_prod_type, mul_sum, f]
        rfl
      _ = ∑ p, f (G.rot p) :=
        (Equiv.sum_comp (Function.Involutive.toPerm G.rot G.rot_rot) f).symm
      _ = _ := by simp only [Fintype.sum_prod_type, f, G.rot_rot, dotProduct, z]
  have hmass : ∑ v, z v ⬝ᵥ z v = D * (x ⬝ᵥ x) := by
    simpa only [adjMatrix_mulVec_apply, dotProduct, z, D] using
      G.sum_adjMatrix_mulVec (fun v => x v * x v)
  have hsum : ∑ v, (∑ i, z v i) ^ 2 ≤ (D * lam) ^ 2 * (x ⬝ᵥ x) := by
    simpa only [dotProduct, adjMatrix_mulVec_apply, z, D, sq] using hG.2 x hx
  rw [hwalk, Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ ∑ v, |z v ⬝ᵥ (H.adjMatrix *ᵥ z v)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, (d * μ * (z v ⬝ᵥ z v) + d * (1 - μ) / D * (∑ i, z v i) ^ 2) :=
      sum_le_sum fun v _ => abs_dotProduct_adjMatrix_mulVec_le hH (z v)
    _ ≤ d * μ * (D * (x ⬝ᵥ x)) + d * (1 - μ) / D * ((D * lam) ^ 2 * (x ⬝ᵥ x)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hmass]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hsum (by positivity)) _
    _ = _ := by
      change _ = D * d * _ * _
      field_simp
      ring

/-- **Spectral improvement by derandomized squaring.** Suppose `G` and `H` have parameters
`(N, D, λ)` and `(D, d, μ)` with positive degrees and `λ, μ ∈ [0, 1]`. Their derandomized square
is an `(N, Dd, γ)`-graph for its least walk bound `γ`. We have
`γ ≤ 1 - (1 - λ²)(1 - μ) = λ² + μ - λ²μ ≤ λ² + μ`, and the first upper bound is at most one.
This holds also for an empty vertex set of `G`.

Source: [E. Rozenman and S. Vadhan, *Derandomized Squaring of Graphs*
(Theorem 3.2)][rozenman2005derandomized] (not read; unverified). -/
theorem _root_.RozenmanVadhan.spectral_improvement [Nonempty L] (hG : G.IsNDLambdaGraph lam)
    (hH : H.IsNDLambdaGraph μ) (hlam : lam ≤ 1) (hμ : μ ≤ 1) :
    let R := (RozenmanVadhan.derandomized_square V K L G H).1
    let b := 1 - (1 - lam ^ 2) * (1 - μ)
    R.IsNDLambdaGraph R.walkLambda ∧ R.walkLambda ≤ b ∧ b ≤ 1 ∧
      b = lam ^ 2 + μ - lam ^ 2 * μ ∧ lam ^ 2 + μ - lam ^ 2 * μ ≤ lam ^ 2 + μ := by
  intro R b
  refine ⟨(R.isWalkBound_iff_isNDLambdaGraph _).mp R.walkLambda_isLeast.1,
    R.walkLambda_le_of_bound ((R.isWalkBound_iff_isNDLambdaGraph b).mpr
      (hG.derandomized_square hH hμ)), ?_, by unfold b; ring, ?_⟩
  · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hG.1 hlam)) (sub_nonneg.mpr hμ))
  · exact sub_le_self _ (mul_nonneg (sq_nonneg _) hH.1)

end MathlibExt.Combinatorics.RotationMap
