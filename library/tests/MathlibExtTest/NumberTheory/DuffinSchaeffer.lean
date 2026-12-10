/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DuffinSchaeffer

/-!
# Tests for the Duffin–Schaeffer conjecture
-/

open MeasureTheory NNReal ENNReal
open scoped Nat

namespace MathlibExt.NumberTheory.DuffinSchaeffer.Tests

/-! ### The sets $\mathcal{A}_q$ -/

-- No numerator is coprime to `0` except `1`, which exceeds `0`: the set for `q = 0` is empty.
example (ψ : ℕ → ℝ) : approxSet ψ 0 = ∅ := approxSet_zero ψ

-- For `q = 1` and `ψ ≡ 1/2` the two half-intervals at `0` and `1` cover `[0, 1]`.
example : volume (approxSet (fun _ ↦ (1 / 2 : ℝ)) 1) = 1 := by
  rw [volume_approxSet (fun _ ↦ ⟨by norm_num, le_rfl⟩) one_pos]
  norm_num

-- The measure formula `2 φ(q) ψ(q) / q` at `q = 6`, `ψ ≡ 1/4`: `2 * 2 * (1/4) / 6 = 1/6`.
example : volume (approxSet (fun _ ↦ (1 / 4 : ℝ)) 6) = ENNReal.ofReal (1 / 6) := by
  rw [volume_approxSet (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by norm_num)]
  have : Nat.totient 6 = 2 := by decide
  rw [this]
  norm_num

/-! ### The `2M(q, r)` indicator of the overlap estimate -/

-- For `q = 1`, `r = 2` (so `gcd(q, r) = 1`), no pair of numerators is that close when
-- `2M < gcd(q, r)`.
example : (approxNumerators 1 ×ˢ approxNumerators 2).filter (fun ab : ℕ × ℕ ↦
    |(ab.1 : ℝ) * (2 : ℕ) - ab.2 * (1 : ℕ)| ≤ 2 * (2 / 5)) = ∅ :=
  card_close_pairs_eq_empty one_pos (by decide) (by norm_num)

-- With `ψ(2) = 3/10` and `ψ(3) = 9/20`, `M(2, 3) = 9/10` lies below `gcd(2, 3) = 1`, which lies
-- below `2M(2, 3)`.
private noncomputable def ψBoundary : ℕ → ℝ := fun q ↦ if q = 2 then 3 / 10 else 9 / 20

example :
    overlapM ψBoundary 2 3 < Nat.gcd 2 3 ∧ (Nat.gcd 2 3 : ℝ) ≤ 2 * overlapM ψBoundary 2 3 := by
  norm_num [overlapM, ψBoundary]

-- Yet `2/5` lies in both `A_2` and `A_3`: the sets meet although `M(2, 3) < gcd(2, 3)`, so the
-- indicator `M(q, r) ≥ gcd(q, r)` printed in Lemma 5.3 would miss this overlap, while the
-- indicator `2M(q, r) ≥ gcd(q, r)` of `OverlapEstimate` is on.
example : (2 / 5 : ℝ) ∈ approxSet ψBoundary 2 ∩ approxSet ψBoundary 3 := by
  simp only [approxSet, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iUnion, Finset.mem_filter,
    Finset.mem_range, Metric.mem_closedBall, Real.dist_eq, exists_prop]
  refine ⟨⟨by norm_num, 1, ⟨by norm_num, by norm_num⟩, ?_⟩,
    ⟨by norm_num, 1, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · rw [abs_le]; norm_num [ψBoundary]
  · rw [abs_le]; norm_num [ψBoundary]

/-! ### Gallagher's zero-one law -/

-- For `ψ ≡ 1/2`, `ψ(q)/q → 0`, so the limsup set has measure `0` or `1`.
example : volume (limsupSet fun _ ↦ (1 / 2 : ℝ)) = 0 ∨ volume (limsupSet fun _ ↦ (1 / 2 : ℝ)) = 1 :=
  volume_limsupSet_eq_zero_or_one _ (fun _ ↦ by norm_num) (tendsto_const_div_atTop_nhds_zero_nat _)

end MathlibExt.NumberTheory.DuffinSchaeffer.Tests

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture.Tests

/-! ### Theorem 1 and Corollary 3 -/

private lemma quarter_le_of_prime {q : ℕ+} (hq : (q : ℕ).Prime) :
    (1 / 4 : ℝ≥0) ≤ ((1 / 2 : ℝ≥0) * φ q) / q := by
  have h2 : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast hq.two_le
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one, le_div_iff₀ (by linarith)]
  linarith

-- The series `∑ φ(q) / (2q)` diverges: its terms at the primes are at least `1/4`.
private lemma not_summable_half : ¬ Summable fun q : ℕ+ ↦ ((1 / 2 : ℝ≥0) * φ q) / q := by
  intro h
  have hfin : {q : ℕ+ | ¬ ((1 / 2 : ℝ≥0) * φ q) / q < 1 / 4}.Finite :=
    Filter.eventually_cofinite.1
      ((NNReal.tendsto_cofinite_zero_of_summable h).eventually (gt_mem_nhds (by norm_num)))
  have hinf : {q : ℕ+ | (q : ℕ).Prime}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun p : Nat.Primes ↦ (⟨p, p.prop.pos⟩ : ℕ+))
      (fun p p' h ↦ Subtype.ext (congrArg PNat.val h)) fun p ↦ p.prop
  exact hinf (hfin.subset fun q hq ↦ not_lt.2 (quarter_le_of_prime hq))

-- Theorem 1 for `ψ ≡ 1/2`.
example : MeasurableSet (𝒜 fun _ ↦ (1 / 2 : ℝ≥0)) ∧ volume (𝒜 fun _ ↦ (1 / 2 : ℝ≥0)) = 1 :=
  theorem_1 _ not_summable_half

-- For `ψ(n) = n`, `ψ*(q) ≥ φ(q) ψ(q)/q ≥ 1`, so `∑ ψ*(q)` diverges.
private lemma one_le_ψ_star_self (q : ℕ+) : 1 ≤ ψ_star (fun n ↦ (n : ℝ≥0)) q := by
  unfold ψ_star
  calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
    _ ≤ _ := by
      refine mul_le_mul' (Nat.one_le_cast.2 (Nat.totient_pos.2 q.pos)) ?_
      refine le_trans (le_of_eq ?_) (le_sSup ⟨q, dvd_rfl, rfl⟩)
      rw [ENNReal.coe_natCast, ENNReal.div_self (by simp) (by simp)]

-- Theorem 2(b) for `ψ(n) = n`.
example : MeasurableSet (𝒦 fun n : ℕ+ ↦ (n : ℝ≥0)) ∧ volume (𝒦 fun n : ℕ+ ↦ (n : ℝ≥0)) = 1 :=
  theorem_2_b _ (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
    (tsum_le_tsum one_le_ψ_star_self)))

-- Corollary 3 for `ψ ≡ 0`: the series converges for every exponent `β > 0`, so `s(0) = 0` and
-- the set has Hausdorff dimension `0`.
example : dimH (𝒜 fun _ ↦ (0 : ℝ≥0)) = 0 := by
  have hs : s_inf (fun _ ↦ (0 : ℝ≥0)) = 0 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) bot_le
    refine csInf_le (OrderBot.bddBelow _) ?_
    simp [NNReal.zero_rpow (NNReal.coe_ne_zero.2 hε.ne')]
  rw [corollary_3 _ fun _ ↦ ⟨le_rfl, by norm_num⟩, hs]
  simp

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture.Tests

namespace MathlibExt.NumberTheory.DuffinSchaefferWanted.NumberTheory.DuffinSchaeffer.Tests

/-! ### The conjecture on the circle -/

-- The series `∑ φ(n)/n` diverges: its terms at the primes are at least `1/2`.
private lemma not_summable_totient_div : ¬ Summable fun n : ℕ ↦ (n.totient : ℝ) * (1 / n) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 2)
  have hlt := hN p (by omega)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, mul_one_div,
    div_lt_iff₀ (by linarith)] at hlt
  linarith

-- For `δ(n) = 1/n` the series diverges, so the set has measure `1`.
example : volume (addWellApproximable UnitAddCircle fun n : ℕ ↦ (1 / n : ℝ)) = 1 :=
  (duffin_schaeffer _ fun _ ↦ by positivity).2 not_summable_totient_div

-- For `δ ≡ 0` the series converges, so the set does not have measure `1`.
example : volume (addWellApproximable UnitAddCircle fun _ ↦ (0 : ℝ)) ≠ 1 := fun h ↦
  (duffin_schaeffer _ fun _ ↦ le_rfl).1 h (by simp)

end MathlibExt.NumberTheory.DuffinSchaefferWanted.NumberTheory.DuffinSchaeffer.Tests
