/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PairAnticoncentration
import MathlibExt.GraphTheory.RamseyInducedSizes.WeightMatching
import Mathlib.Tactic.Linarith

/-!
# Atoms near zero without a balance assumption

A sample attaining `t` either contains many zeros, which can be paired with nonzero population
entries, or has large nonzero support of its own, to which the signed-total matching bound applies.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem pairs_from_sample {V : Type*} [DecidableEq V] (U X : Finset V) (w : V → ℤ)
    {m : ℕ} (hX : X ∈ U.powersetCard m) {k : ℤ} (hk : 1 ≤ k) (hw : ∀ v ∈ U, |w v| ≤ k) :
    ∃ F : Finset (Finset V), (F : Set (Finset V)).Pairwise Disjoint ∧
      (∀ D ∈ F, D ⊆ U ∧ ∃ a b, D = {a, b} ∧ w a ≠ w b) ∧
      (min m (U.filter fun v => w v ≠ 0).card : ℕ) ≤
        4 * k * F.card + 2 * |∑ v ∈ X, w v| := by
  obtain ⟨hXU, hXm⟩ := mem_powersetCard.mp hX
  let supp := U.filter fun v => w v ≠ 0
  by_cases h : m ≤ 2 * (X.filter fun v => w v ≠ 0).card
  · obtain ⟨F, hd, hf, hc⟩ := exists_unequal_pairs X w (fun v hv => hw v (hXU hv))
    refine ⟨F, hd, fun D hD => ⟨((hf D hD).1).trans hXU, (hf D hD).2⟩, ?_⟩
    have hmin : min m supp.card ≤ m := min_le_left ..
    have hh : (m : ℤ) ≤ 2 * ((X.filter fun v => w v ≠ 0).card : ℤ) := by exact_mod_cast h
    change ((min m supp.card : ℕ) : ℤ) ≤ _
    linarith only [(Nat.cast_le.mpr hmin : ((min m supp.card : ℕ) : ℤ) ≤ m), hh, hc]
  · let zeros := U.filter fun v => w v = 0
    have hd : Disjoint supp zeros := disjoint_left.mpr fun _ hv hz => (mem_filter.mp hv).2
      (mem_filter.mp hz).2
    obtain ⟨F, hc, hf, hp⟩ := cross_pairs supp zeros hd
    refine ⟨F, hf, ?_, ?_⟩
    · intro D hD
      obtain ⟨u, hu, v, hv, rfl⟩ := hp D hD
      obtain ⟨huU, hn⟩ := mem_filter.mp hu
      obtain ⟨hvU, hz⟩ := mem_filter.mp hv
      exact ⟨insert_subset huU (singleton_subset_iff.mpr hvU), u, v, rfl, hz ▸ hn⟩
    · have hs := card_filter_add_card_filter_not (s := X) (fun v => w v = 0)
      have hsame : (X.filter (fun v => ¬w v = 0)).card = (X.filter (fun v => w v ≠ 0)).card :=
        congrArg Finset.card (filter_congr_decidable ..)
      rw [hsame, hXm] at hs
      have hsub : (X.filter fun v => w v = 0).card ≤ zeros.card :=
        card_le_card (filter_subset_filter _ hXU)
      have hmin : min m supp.card ≤ 2 * F.card := by
        rw [hc]
        rcases le_total supp.card zeros.card with hle | hle
        · rw [min_eq_left hle]
          omega
        · rw [min_eq_right hle]
          omega
      change ((min m supp.card : ℕ) : ℤ) ≤ _
      have hm' : ((min m supp.card : ℕ) : ℤ) ≤ 2 * F.card := by exact_mod_cast hmin
      nlinarith only [hm', abs_nonneg (∑ v ∈ X, w v), Nat.cast_nonneg (α := ℤ) F.card,
        mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α := ℤ) F.card)]

/-- If integer weights on `U` are bounded in absolute value by `k ≥ 1`, write `r` for their
nonzero support and `p₂` for the pair splitting rate. For a uniform `m`-subset with
`0 < m < U.card`, the probability of total `t` times `√((min(m,r) - 2|t|) p₂ / (4k))` is
at most `10`. This finite counting inequality needs no restriction on the population total;
it is informative when `2|t| < min(m,r)`. -/
public theorem central_atom_bound {V : Type*} (U : Finset V) (w : V → ℤ) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) {k : ℤ} (hk : 1 ≤ k) (hw : ∀ v ∈ U, |w v| ≤ k) (t : ℤ) :
    let r := (U.filter fun v => w v ≠ 0).card
    Real.sqrt ((((min m r : ℕ) : ℝ) - 2 * (|t| : ℤ)) / (4 * (k : ℝ)) * pairSplitRate U.card m) *
      (((U.powersetCard m).filter fun x => ∑ v ∈ x, w v = t).card : ℝ) ≤
        10 * (U.powersetCard m).card := by
  classical
  let H := (U.powersetCard m).filter fun x => ∑ v ∈ x, w v = t
  obtain hz | hne := H.eq_empty_or_nonempty
  · change _ * (H.card : ℝ) ≤ _
    rw [hz, card_empty, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨X, hX, he⟩ := (show ∃ X ∈ U.powersetCard m, ∑ v ∈ X, w v = t from by
    obtain ⟨X, hx⟩ := hne; exact ⟨X, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
  obtain ⟨F, hd, hF, hc⟩ := pairs_from_sample U X w hX hk hw
  rw [he] at hc
  apply le_trans _ (weight_atom_bound U F w hm hmn t (fun D hD => (hF D hD).1) hd
    (fun D hD => (hF D hD).2))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  have hn : (1 : ℝ) < U.card := by exact_mod_cast (by omega : 1 < U.card)
  have hq : 0 ≤ pairSplitRate U.card m := by
    unfold pairSplitRate
    apply div_nonneg
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hmn.le))
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  apply mul_le_mul_of_nonneg_right _ hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  apply (div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mpr
  rw [mul_comm (F.card : ℝ)]
  have hi := sub_le_iff_le_add.mpr hc
  exact_mod_cast hi

end MathlibExt.GraphTheory.RamseyInducedSizes
