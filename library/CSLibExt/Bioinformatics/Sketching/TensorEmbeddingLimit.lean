/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Sketching.TensorEmbeddingPairs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Substitution rate from the normalized tensor embedding distance

`expectedSquaredDistance` sums the raw squared distance against the joint substitution law.
For fixed subsequence length, pairs of index sets sharing one site give the leading term;
the contribution of pairs sharing more sites vanishes after normalization.
-/

namespace Cslib.Bioinformatics.Sketching.TensorEmbedding

open Finset Filter Topology

variable {n t k s : ℕ}

private theorem rank_bound (I J : Positions n t) :
    sameRank (positions I) (positions J) + #(I.val ∪ J.val) ≤ t + t := by
  have hi := (mem_powersetCard.mp I.property).2
  have hj := (mem_powersetCard.mp J.property).2
  have e := card_inter_add_card_union I.val J.val
  rw [hi, hj] at e
  rw [← e, sameRank, sum_boole, Nat.cast_id]
  refine Nat.add_le_add_right (card_le_card_of_injOn (positions I) ?_
    (positions I).injective.injOn) _
  intro i h
  exact mem_inter.mpr ⟨I.val.orderEmbOfFin_mem hi i,
    (mem_filter.mp h).2.symm ▸ J.val.orderEmbOfFin_mem hj i⟩

private theorem small_unions (hn : 2 * k ≤ n) :
    #{p : Positions n (k + 1) × Positions n (k + 1) | #(p.1.val ∪ p.2.val) ≤ 2 * k} ≤
      n.choose (2 * k) * (2 ^ (2 * k)) ^ 2 := by
  let sets := (univ : Finset (Fin n)).powersetCard (2 * k)
  let pairs (U : Finset (Fin n)) := U.powerset ×ˢ U.powerset
  have h := card_biUnion_le_card_mul sets pairs ((2 ^ (2 * k)) ^ 2) fun U hU => by
    simp only [pairs, card_product, card_powerset, (mem_powersetCard.mp hU).2, sq, le_refl]
  rw [show #sets = n.choose (2 * k) by simp [sets, card_powersetCard]] at h
  refine le_trans (card_le_card_of_injOn (fun p => (p.1.val, p.2.val)) ?_ ?_) h
  · intro p hp
    obtain ⟨U, hs, ht, hc⟩ := exists_subsuperset_card_eq (subset_univ _)
      (mem_filter.mp hp).2 (by simpa using hn)
    exact mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨ht, hc⟩,
      mem_product.mpr ⟨mem_powerset.mpr (subset_union_left.trans hs),
        mem_powerset.mpr (subset_union_right.trans hs)⟩⟩
  · intro p _ q _ e
    exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)

private theorem residual (hn : 2 * k ≤ n) (hs : 2 ≤ s) (r : Set.Icc (0 : ℝ) 1) :
    expectedSquaredDistance n (k + 1) s r -
      (n.choose (2 * k + 1) : ℝ) * (2 ^ (2 * k + 1) * (s : ℝ)⁻¹ ^ k * r) ∈
        Set.Icc 0 (2 * (n.choose (2 * k) : ℝ) * (2 ^ (2 * k)) ^ 2) := by
  let P := Positions n (k + 1) × Positions n (k + 1)
  let u (p : P) := #(p.1.val ∪ p.2.val)
  let m (p : P) := sameRank (positions p.1) (positions p.2)
  let f (p : P) := (s : ℝ)⁻¹ ^ (k + 1 - m p) * (1 - (1 - (r : ℝ)) ^ m p)
  have main : (∑ p : P with ¬ u p ≤ 2 * k, f p) =
      (n.choose (2 * k + 1) : ℝ) * 4 ^ k * ((s : ℝ)⁻¹ ^ k * r) := by
    rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_pow, ← Nat.cast_mul,
      ← sum_sameRank_of_union_card n k, Nat.cast_sum, sum_mul, sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    have h : m p + u p ≤ k + 1 + (k + 1) := rank_bound p.1 p.2
    change (if ¬ u p ≤ 2 * k then f p else 0) =
      if u p = 2 * k + 1 then (m p : ℝ) * _ else 0
    by_cases he : u p = 2 * k + 1
    · rcases show m p = 0 ∨ m p = 1 by omega with hm | hm <;> simp [f, he, hm]
    · by_cases hl : u p ≤ 2 * k
      · simp [he, hl]
      · simp [f, he, hl, show m p = 0 by omega]
  have hb (p : P) : f p ∈ Set.Icc (0 : ℝ) 1 := by
    have a := sub_nonneg.mpr r.property.2
    have b := pow_le_one₀ (n := m p) a (sub_le_self 1 r.property.1)
    have c : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr b), ?_⟩
    exact (mul_le_of_le_one_left (sub_nonneg.mpr b)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ c))).trans
        (sub_le_self _ (pow_nonneg a _))
  have upper := sum_le_card_nsmul (univ.filter fun p : P => u p ≤ 2 * k) f 1
    fun p _ => (hb p).2
  rw [nsmul_eq_mul, mul_one] at upper
  have hsum := upper.trans (Nat.cast_le (α := ℝ) |>.mpr (small_unions hn))
  push_cast at hsum
  have he : expectedSquaredDistance n (k + 1) s r = 2 * ∑ p : P, f p := by
    rw [expectedSquaredDistance_eq _ _ hs, Fintype.sum_prod_type]
  have pow : (2 : ℝ) ^ (2 * k + 1) = 4 ^ k * 2 := by rw [pow_succ, pow_mul]; norm_num
  rw [he, ← sum_filter_add_sum_filter_not univ (fun p => u p ≤ 2 * k), main, pow]
  have hlo : 0 ≤ ∑ p : P with u p ≤ 2 * k, f p := sum_nonneg fun p _ => (hb p).1
  exact ⟨by linarith, by linarith⟩

/-- **Tensor embedding distance preserves the substitution rate.** For a fixed positive
subsequence length `t`, a uniform word of length `n` on `s ≥ 2` symbols, and independent
substitutions at rate `r ∈ [0,1]` to a uniformly chosen different symbol, the expected squared
distance of the gapped count vectors divided by `choose n (2*t-1)` is asymptotic to
`2^(2*t-1) * s^(1-t) * r`. The multiplicative formula includes `r = 0`. Division by zero at
short lengths is interpreted as zero.

Source: A. Joudaki, A. Meterez, H. Mustafa, R. Groot Koerkamp, A. Kahles, G. Rätsch,
*Aligning distant sequences to graphs using long seed sketches*, Genome Research 33 (2023),
1208–1217, equations (1)–(2) and Lemma 1 (not read; unverified). -/
public theorem expectedSquaredDistance_asymptotic (ht : 1 ≤ t) (hs : 2 ≤ s)
    (r : Set.Icc (0 : ℝ) 1) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n,
      expectedSquaredDistance n t s r / n.choose (2 * t - 1) =
        (1 + ε n) * (2 ^ (2 * t - 1) * (s : ℝ)⁻¹ ^ (t - 1) * r) := by
  by_cases hr : (r : ℝ) = 0
  · exact ⟨fun _ => 0, tendsto_const_nhds, fun n => by
      simp [hr, expectedSquaredDistance_zero_rate n t hs]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [show 2 * k.succ - 1 = 2 * k + 1 by omega, Nat.succ_sub_one]
  let C := 2 ^ (2 * k + 1) * (s : ℝ)⁻¹ ^ k * r
  let x (n : ℕ) := expectedSquaredDistance n (k + 1) s r / n.choose (2 * k + 1)
  let B : ℝ := 2 * (2 ^ (2 * k)) ^ 2 * ↑(2 * k + 1 : ℕ)
  have htop : Tendsto (fun n : ℕ => ((n - 2 * k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_sub_atTop_nat _)
  have hbound : ∀ᶠ n in atTop, 0 ≤ x n - C ∧ x n - C ≤ B / ↑(n - 2 * k : ℕ) := by
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
    obtain ⟨hl, hu⟩ := residual (by omega : 2 * k ≤ n) hs r
    have hd : 0 < (n.choose (2 * k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hm : 0 < ((n - 2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have eq : (n.choose (2 * k + 1) : ℝ) * ↑(2 * k + 1 : ℕ) =
        (n.choose (2 * k) : ℝ) * ↑(n - 2 * k : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq n (2 * k)
    have e : x n - C = (expectedSquaredDistance n (k + 1) s r -
        (n.choose (2 * k + 1) : ℝ) * C) / n.choose (2 * k + 1) := by
      rw [sub_div, mul_div_cancel_left₀ _ hd.ne']
    rw [e]
    refine ⟨div_nonneg hl hd.le, (div_le_div_iff₀ hd hm).mpr ?_⟩
    refine (mul_le_mul_of_nonneg_right hu hm.le).trans ?_
    unfold B
    rw [mul_assoc _ (↑(2 * k + 1 : ℕ) : ℝ), mul_comm (↑(2 * k + 1 : ℕ) : ℝ), eq]
    exact le_of_eq (by ring)
  have limit : Tendsto (fun n => x n - C) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htop.const_div_atTop B)
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  have hC : C ≠ 0 := mul_ne_zero (by positivity) hr
  refine ⟨fun n => (x n - C) / C, by simpa using limit.div_const C, fun n => ?_⟩
  change x n = (1 + (x n - C) / C) * C
  rw [add_mul, one_mul, div_mul_cancel₀ _ hC, add_sub_cancel]

end Cslib.Bioinformatics.Sketching.TensorEmbedding
