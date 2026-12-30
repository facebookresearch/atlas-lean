/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ResidueChoice
import Mathlib.Tactic

/-!
# Two sets of forbidden residues

The first set of residues is uniform. After seeing it, use the capped
votes to select the second set. The resulting estimate includes an extra
set of points for which we count only survival of the first draw.
-/

open Finset Real
open scoped BigOperators

namespace MathlibExt.NumberTheory.GapCover

variable {S P Q : Finset ℕ} {w k y : ℕ} {ε B D T δ : ℝ} {b : ℕ → ℕ → ℝ}

private lemma target_sum (H : JointLaw S k y ε) (hs : BoxShape P Q w k y)
    (hb : WeightedBox P Q (offsets w k) y B T δ b)
    (hsmall : k ^ 2 * B ≤ ε * (survival S ^ k) ^ 2)
    (hD : 1 ≤ D) (ht : 2 * D * survival S ≤ T) :
    (𝔼 a : Draw S, ∑ q ∈ Q, avoids a {q} * exp (-score P (offsets w k) (vote w k b a) q)) ≤
      survival S * Q.card * (δ + exp (-D) + 16 * ε) := by
  have hσ := (survival_bounds H.moduli).1
  let bad := fun q => score P (offsets w k) b q < T
  have he := H.error
  rw [expect_sum_comm]
  refine le_trans (b := ∑ q ∈ Q, ((if bad q then survival S else 0) +
      survival S * (exp (-D) + 16 * ε))) ?_ ?_
  · apply sum_le_sum
    intro q hq
    by_cases h : bad q
    · rw [ite_eq_left h]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine le_trans ?_ (expect_avoids_singleton (fun p hp =>
        Nat.zero_lt_one.trans (H.moduli p hp)) q).le
      apply expect_le_expect
      intro a _
      apply mul_le_of_le_one_right (avoids_bounds a _).1
      rw [exp_le_one_iff, neg_nonpos]
      exact sum_nonneg fun p _ => sum_nonneg fun j _ => vote_nonneg H.moduli hb.nonneg _ _ _ _ _
    · rw [ite_eq_right h, zero_add]
      exact expected_target_miss H hs hb hsmall hq hD (ht.trans (le_of_not_gt h))
  · rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    unfold bad
    linarith [mul_le_mul_of_nonneg_right hb.bad hσ.le]

/-- Suppose `JointLaw S k y ε`, `BoxShape P Q w k y` and `WeightedBox` for `P, Q` with
offsets `offsets w k`, row length `y`, entry bound `B`, threshold `T` and exceptional
fraction `δ`. Write `σ = survival S`. If `D ≥ 1`, `2 D σ ≤ T` and `k² B ≤ ε σ^(2k)`, then
for every finite `U` there exist draws on `S` and `P` such that the number of points in `U`
surviving the first draw plus the number in `Q` surviving both draws is at most
`σ |U| + σ |Q| (δ + exp(-D) + 16 ε) + 2 ε k |P|`. -/
public theorem random_cover (H : JointLaw S k y ε) (hs : BoxShape P Q w k y)
    (hb : WeightedBox P Q (offsets w k) y B T δ b)
    (hsmall : k ^ 2 * B ≤ ε * (survival S ^ k) ^ 2)
    (hD : 1 ≤ D) (ht : 2 * D * survival S ≤ T) (U : Finset ℕ) :
    ∃ (a : Draw S) (c : Draw P), (∑ n ∈ U, avoids a {n}) +
      (∑ q ∈ Q, avoids a {q} * avoids c {q}) ≤
        survival S * U.card + survival S * Q.card * (δ + exp (-D) + 16 * ε) +
          2 * ε * k * P.card := by
  let : Nonempty (Draw S) := ⟨fun p => ⟨0, Nat.zero_lt_one.trans (H.moduli _ p.property)⟩⟩
  let v := vote w k b (S := S)
  let J (a : Draw S) (q : ℕ) := avoids a {q}
  let f (a : Draw S) := (∑ n ∈ U, J a n) + (∑ q ∈ Q, J a q *
      exp (-score P (offsets w k) (v a) q)) +
    k * ∑ p ∈ P, max ((∑ n ∈ Icc 1 y, v a p n) - 1) 0
  have he : 𝔼 a, f a ≤
      survival S * U.card + survival S * Q.card * (δ + exp (-D) + 16 * ε) +
        2 * ε * k * P.card := by
    unfold f
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect]
    refine add_le_add (add_le_add ?_ (target_sum H hs hb hsmall hD ht)) ?_
    · rw [expect_sum_comm]
      simp [J, expect_avoids_singleton (fun p hp => Nat.zero_lt_one.trans (H.moduli p hp)),
        mul_comm]
    · rw [expect_sum_comm]
      have h := sum_le_sum fun p hp => expected_row_excess H hs hb hsmall hp
      rw [sum_const, nsmul_eq_mul] at h
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)).trans_eq (by ring)
  obtain ⟨a, -, ha⟩ := exists_le_of_expect_le univ_nonempty he
  have hv (p n : ℕ) : 0 ≤ v a p n := vote_nonneg H.moduli hb.nonneg _ _ _ _ _
  obtain ⟨c, hc⟩ := choose_residues hs (fun p n => (capped_bounds hv y p n).1)
    (fun p _ => (sum_capped y (v a) p).1) (J a) (fun q => (avoids_bounds a _).1)
  refine ⟨a, c, le_trans ?_ ha⟩
  unfold f
  rw [add_assoc]
  exact add_le_add le_rfl (hc.trans (capped_miss_le hs hv (J a) (fun _ => avoids_bounds _ _)))

end MathlibExt.NumberTheory.GapCover
