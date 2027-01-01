/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.Seeds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp

/-!
# Selecting two disjoint seeds

At a scale with slow support growth, enlarge a maximizing subset by charging a factor for each
new index. If the remaining indices have lost too much support at this scale, discard the seed
and start again. The product of the capacities over all tested scales pays for each restart.
-/

open Finset
open scoped Pointwise

noncomputable section

namespace NonAveraging

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A R H : Finset ℕ} {f : ℕ → G} {M γ α T : ℝ} {K t : ℕ}

private def capacity (f : ℕ → G) (R : Finset ℕ) (t : ℕ) : ℝ :=
  ((R.powerset.filter fun H ↦ H.card ≤ t).sup fun H ↦ (sums f H).card : ℕ)

private lemma attain (f : ℕ → G) (R : Finset ℕ) (t : ℕ) :
    ∃ H ⊆ R, H.card ≤ t ∧ capacity f R t = (sums f H).card := by
  obtain ⟨H, hH, he⟩ := exists_mem_eq_sup (R.powerset.filter fun H ↦ H.card ≤ t)
    ⟨∅, by simp⟩ (fun H ↦ (sums f H).card)
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hH
  exact ⟨H, mem_powerset.mp h₁, h₂, congrArg Nat.cast he⟩

private lemma le_capacity (h : H ⊆ R) (ht : H.card ≤ t) :
    ((sums f H).card : ℝ) ≤ capacity f R t := by
  apply Nat.cast_le.mpr
  exact le_sup (f := fun U ↦ (sums f U).card)
    (s := R.powerset.filter fun U ↦ U.card ≤ t) (mem_filter.mpr ⟨mem_powerset.mpr h, ht⟩)

private lemma capacity_one (f : ℕ → G) (R : Finset ℕ) (t : ℕ) : 1 ≤ capacity f R t := by
  exact (show (1 : ℝ) ≤ (sums f ∅).card by
    exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr (sums_nonempty f ∅))).trans
    (le_capacity (empty_subset R) (by simp))

private lemma capacity_mono (f : ℕ → G) (h : H ⊆ R) (t : ℕ) :
    capacity f H t ≤ capacity f R t := by
  obtain ⟨U, hU, ht, he⟩ := attain f H t
  exact he.trans_le (le_capacity (hU.trans h) ht)

private lemma choose_scale (hM : ∀ H ⊆ R, ((sums f H).card : ℝ) ≤ M)
    (hg : 1 < γ) (hk : M < γ ^ K) (t : ℕ) :
    ∃ i ∈ range K, capacity f R (4 * (4 ^ i * t)) ≤ γ * capacity f R (4 ^ i * t) := by
  by_contra! hn
  have h (i : ℕ) (hi : i ≤ K) : γ ^ i ≤ capacity f R (4 ^ i * t) := by
    induction i with
    | zero => rw [pow_zero]; exact capacity_one _ _ _
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans
        (hn i (mem_range.mpr hi)).le
  obtain ⟨H, hH, -, he⟩ := attain f R (4 ^ K * t)
  exact hk.not_ge (((h K le_rfl).trans_eq he).trans (hM H hH))

private lemma greedy (hM : ∀ H ⊆ R, ((sums f H).card : ℝ) ≤ M) (hα : 0 ≤ α)
    (ht : M < (1 + α) ^ t) :
    ∃ H ⊆ R, H.card ≤ 2 * t ∧ ∀ b ∈ R \ H,
      ((sums f (insert b H)).card : ℝ) ≤ (1 + α) * (sums f H).card := by
  by_contra! hn
  have aux (n : ℕ) (hn' : n ≤ t) :
      ∃ H ⊆ R, H.card ≤ t + n ∧ (1 + α) ^ n ≤ ((sums f H).card : ℝ) := by
    induction n with
    | zero =>
      obtain ⟨U, hu, hc, he⟩ := attain f R t
      exact ⟨U, hu, hc, by rw [pow_zero, ← he]; exact capacity_one _ _ _⟩
    | succ n ih =>
      obtain ⟨H, hH, hc, he⟩ := ih (by omega)
      obtain ⟨b, hb, hg⟩ := hn H hH (by omega)
      obtain ⟨hb, hb'⟩ := mem_sdiff.mp hb
      exact ⟨insert b H, insert_subset hb hH, by rw [card_insert_of_notMem hb']; omega,
        by rw [pow_succ']; exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hg.le⟩
  obtain ⟨H, hH, -, he⟩ := aux t le_rfl
  exact ht.not_ge (he.trans (hM H hH))

private def potential (f : ℕ → G) (K t : ℕ) (R : Finset ℕ) : ℝ :=
  ∏ i ∈ range K, capacity f R (4 ^ i * t)

private lemma drop {i : ℕ} (hi : i ∈ range K)
    (h : γ * capacity f (R \ H) (4 ^ i * t) < capacity f R (4 ^ i * t)) :
    γ * potential f K t (R \ H) ≤ potential f K t R := by
  unfold potential
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase (range K) (fun j ↦ capacity f R (4 ^ j * t)) hi,
    ← mul_assoc]
  exact mul_le_mul h.le (prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (capacity_one _ _ _))
    fun _ _ ↦ capacity_mono _ sdiff_subset _) (prod_nonneg fun _ _ ↦
      zero_le_one.trans (capacity_one _ _ _)) (zero_le_one.trans (capacity_one _ _ _))

private lemma finish {a : ℕ} (ha : a ∈ A) (hR : R ⊆ A.erase a)
    (hH : H ⊆ R) (hh : H.card ≤ 2 * t) (hg : 1 < γ) (hT : 0 ≤ T) (hα : 0 ≤ α)
    (hs : γ ^ 2 * (T * α) < 1) (hgrow : capacity f R (4 * t) ≤ γ * capacity f R t)
    (h : ∀ b ∈ R \ H, ((sums f (insert b H)).card : ℝ) ≤ (1 + α) * (sums f H).card)
    (hkeep : capacity f R t ≤ γ * capacity f (R \ H) t) :
    ∃ B ⊆ R, R.card ≤ B.card + 3 * t ∧ Flexible A B f T := by
  obtain ⟨J, hJ, hj, he⟩ := attain f (R \ H) t
  have hJR : J ⊆ R := hJ.trans sdiff_subset
  have hd : Disjoint H J := disjoint_left.mpr fun _ hb hc ↦ (mem_sdiff.mp (hJ hc)).2 hb
  let B := R \ (H ∪ J)
  have hU : H ∪ J ⊆ R := union_subset hH hJR
  have hA : R ⊆ A := hR.trans (erase_subset _ _)
  have hsub : H ∪ J ⊆ A \ B := fun b hb ↦ mem_sdiff.mpr
    ⟨hA (hU hb), fun hb' ↦ (mem_sdiff.mp hb').2 hb⟩
  have hn : a ∉ R := fun ha' ↦ (mem_erase.mp (hR ha')).1 rfl
  refine ⟨B, sdiff_subset, ?_, flexible_of_seeds (subset_union_left.trans hsub)
    (subset_union_right.trans hsub) hd ⟨a, mem_sdiff.mpr ⟨ha, fun h ↦ hn (sdiff_subset h)⟩,
      fun h ↦ hn (hU h)⟩ hT hα (fun b hb ↦ h b ?_) ?_⟩
  · have hu := card_union_le H J
    have := card_sdiff_add_card_eq_card hU
    unfold B
    omega
  · exact mem_sdiff.mpr ⟨sdiff_subset hb, fun h ↦ (mem_sdiff.mp hb).2 (mem_union_left _ h)⟩
  · have hsize : (H ∪ J).card ≤ 4 * t := by have := card_union_le H J; omega
    have hl := (Nat.cast_le (α := ℝ)).mpr (card_le_card (add_sums f hd))
    have hy : (0 : ℝ) < (sums f J).card := by exact_mod_cast card_pos.mpr (sums_nonempty f J)
    rw [he] at hkeep
    calc
      _ ≤ γ * (γ * ((sums f J).card : ℝ)) * (T * α) :=
        mul_le_mul_of_nonneg_right ((hl.trans (le_capacity hU hsize)).trans (hgrow.trans
          (mul_le_mul_of_nonneg_left hkeep (by linarith)))) (by positivity)
      _ = γ ^ 2 * (T * α) * (sums f J).card := by ring
      _ < _ := mul_lt_of_lt_one_left hy hs

private lemma restart {a : ℕ} (ha : a ∈ A) (hM : ∀ H ⊆ A, ((sums f H).card : ℝ) ≤ M)
    (hg : 1 < γ) (hk : M < γ ^ K) (hα : 0 ≤ α) (ht : M < (1 + α) ^ t)
    (hT : 0 ≤ T) (hs : γ ^ 2 * (T * α) < 1) (ℓ : ℕ) (hR : R ⊆ A.erase a)
    (hp : potential f K t R < γ ^ ℓ) :
    ∃ B ⊆ R, R.card ≤ B.card + ℓ * (3 * (4 ^ K * t)) ∧ Flexible A B f T := by
  induction ℓ generalizing R with
  | zero =>
    rw [pow_zero] at hp
    exact (hp.not_ge (one_le_prod₀ fun i _ ↦ capacity_one f R (4 ^ i * t))).elim
  | succ ℓ ih =>
    have hM' : ∀ H ⊆ R, ((sums f H).card : ℝ) ≤ M :=
      fun H hH ↦ hM H (hH.trans (hR.trans (erase_subset _ _)))
    obtain ⟨i, hi, hgr⟩ := choose_scale hM' hg hk t
    have h₁ : t ≤ 4 ^ i * t := Nat.le_mul_of_pos_left _ (by positivity)
    have h₂ : 4 ^ i * t ≤ 4 ^ K * t :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le)
    obtain ⟨H, hH, hh, h⟩ := greedy hM' hα
      (ht.trans_le (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + α) h₁))
    by_cases he : capacity f R (4 ^ i * t) ≤ γ * capacity f (R \ H) (4 ^ i * t)
    · obtain ⟨B, hB, hn, hf⟩ := finish ha hR hH hh hg hT hα hs hgr h he
      exact ⟨B, hB, by rw [Nat.succ_mul]; omega, hf⟩
    · rw [pow_succ'] at hp
      have hp' := lt_of_mul_lt_mul_left ((drop hi (lt_of_not_ge he)).trans_lt hp)
        (by linarith : 0 ≤ γ)
      obtain ⟨B, hB, hn, hf⟩ := ih (sdiff_subset.trans hR) hp'
      have := card_sdiff_add_card_eq_card hH
      exact ⟨B, hB.trans sdiff_subset, by rw [Nat.succ_mul]; omega, hf⟩

/-- Let every indexed subset of the nonempty `A` have at most `M` distinct sums. If `γ > 1`,
`M < γ^K`, `M < (1 + α)^t`, and `γ² T α < 1` for nonnegative `T, α`, then removing at most
`1 + (K² + 1) 3 · 4^K t` indices, including at least one, makes the remaining set flexible
relative to `A` for words of length at most `T`. -/
public theorem select_seeds (ha : A.Nonempty) (hM : ∀ H ⊆ A, ((sums f H).card : ℝ) ≤ M)
    (hg : 1 < γ) (hk : M < γ ^ K) (hα : 0 ≤ α) (ht : M < (1 + α) ^ t)
    (hT : 0 ≤ T) (hs : γ ^ 2 * (T * α) < 1) :
    ∃ B ⊆ A, B.card < A.card ∧ A.card ≤ B.card + 1 + (K * K + 1) * (3 * (4 ^ K * t)) ∧
      Flexible A B f T := by
  obtain ⟨a, ha⟩ := ha
  have hp : potential f K t (A.erase a) < γ ^ (K * K + 1) := by
    calc
      _ ≤ ∏ _i ∈ range K, γ ^ K := by
        refine prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (capacity_one _ _ _)) fun i _ ↦ ?_
        obtain ⟨H, hH, -, he⟩ := attain f (A.erase a) (4 ^ i * t)
        rw [he]
        exact (hM H (hH.trans (erase_subset _ _))).trans hk.le
      _ < _ := by
        rw [prod_const, card_range, ← pow_mul, pow_succ]
        exact lt_mul_of_one_lt_right (pow_pos (by linarith) _) hg
  obtain ⟨B, hB, hn, hf⟩ := restart ha hM hg hk hα ht hT hs _ (Subset.refl _) hp
  have := card_erase_add_one ha
  exact ⟨B, hB.trans (erase_subset _ _), (card_le_card hB).trans_lt (card_erase_lt_of_mem ha),
    by omega, hf⟩

end NonAveraging
