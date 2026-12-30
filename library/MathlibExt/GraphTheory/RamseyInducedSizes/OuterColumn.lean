/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.GraphCommonCentres
public import MathlibExt.GraphTheory.RamseyInducedSizes.OuterValueWindow
public import MathlibExt.GraphTheory.RamseyInducedSizes.EdgeColumn
import Mathlib.Tactic.Linarith

/-!
# A large edge-count column from the outer walk

The quantities used for separation are the smoothly interpolated scores. The individual bin
centres used to obtain the augmentation probability do not enter the separation argument.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Coefficient obtained by packing the fixed-order windows: a fraction of the centres, the
linear yield per row, and a constant overlap bound depending only on the balance tolerance. -/
@[expose] public noncomputable def columnRate (η b B : ℝ) : ℝ :=
  η / 400 * b * (1 / 100) / (2 * (4485 + B) + (1 / 100))

/-- If each switching row produces at least `b n` balanced augmentations on a quarter of
the deletions, the score rises by `68η n√n`, and each augmenting petal has degree within
`260√n` of its smooth centre, the order `t + (|U|-m) + kz` has at least `columnRate η b B n^(3/2)`
edge counts. Here `k ≤ 65`, `z ≤ √n`, `1010 ≤ η√n`, `24000√m ≤ η√n`, and `Bm` is the common
balance tolerance. -/
public theorem column_of_augmented_walk {n k z t m : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) (W : ℕ → Finset (Fin n))
    (M : ℕ → Finset (Finset (Fin n)))
    (a : ℕ → ℝ) (target : ℝ) {η b B : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b) (hn : 0 < n)
    (hm : 0 < m) (hmU : m < U.card) (ht : t ≤ n) (hk : k ≤ 65) (hz : (z : ℝ) ≤ Real.sqrt n)
    (hbig : 1010 ≤ η * Real.sqrt n) (hsmall : 24000 * Real.sqrt m ≤ η * Real.sqrt n)
    (hW : ∀ i ≤ t, (W i).card = t ∧ Disjoint (W i) U ∧
      ((M i : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ x ∈ M i, x.card = k ∧ Disjoint x (W i ∪ U) ∧ |(entries G.Adj x (W i) : ℝ) - a i| ≤
        260 * Real.sqrt n)
    (hw : ∀ i < t, |a (i + 1) - a i| ≤ 65 ∧ ∃ u v : Fin n, ∃ C : Finset (Fin n),
      u ∉ C ∧ v ∉ C ∧ W i = insert u C ∧ W (i + 1) = insert v C)
    (hgood : ∀ i ≤ t, (U.powersetCard m).card ≤ 4 * ((U.powersetCard m).filter fun D =>
      b * n ≤ (augmentationValues G (W i) (U \ D) (M i) z target (B * m)).card).card)
    (hspan : let α := 1 - (m : ℝ) / U.card
      68 * η * Real.sqrt n * n ≤ outerScore G (W t) U α z (a t) - outerScore G (W 0) U α z (a 0)) :
    columnRate η b B * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (edgeColumn G (t + (U.card - m) + k * z)).card := by
  classical
  let values D i := augmentationValues G (W i) (U \ D) (M i) z target (B*m)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
    nlinarith only [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n)]⟩
  obtain ⟨D,hD,J,hJ,hJc,hg,hsep⟩ := graph_common_centres G U W a
    (fun D i => b*n ≤ (values D i).card) hn hm hmU ht ((Nat.cast_le (α := ℝ)).mp (hz.trans hroot))
    hbig hsmall hw hgood hspan
  obtain ⟨hDU,hDc⟩ := mem_powersetCard.mp hD
  let p i := outerScore G (W i) (U \ D) 1 z (a i) + edgesIn G (U \ D) + target
  have hm' : (m : ℝ) ≤ n := Nat.cast_le.mpr (hmU.le.trans (by simpa using card_le_univ U))
  apply many_at_one_order G J (values D) p hn hb (show 0 ≤ 4485+B by positivity)
    (show (0:ℝ)<1/100 by norm_num) hJc
  · intro i hi
    obtain ⟨hc,hd,hpair,hp⟩ := hW i (Nat.le_of_lt_succ (mem_range.mp (hJ hi)))
    have h := augmentation_subset_column G (W i) (U \ D) (M i) k z target (B*m)
      (hd.mono_right sdiff_subset) hpair (fun x hx => ⟨(hp x hx).1,((hp x hx).2.1.symm).mono_left
        (union_subset_union Subset.rfl sdiff_subset)⟩)
    rw [hc,card_sdiff_of_subset hDU,hDc] at h
    exact ⟨h,hg i hi⟩
  · intro i hi v hv
    obtain ⟨_,hd,hpair,hp⟩ := hW i (Nat.le_of_lt_succ (mem_range.mp (hJ hi)))
    have h := outer_values_window G (W i) (U \ D) (M i) (hd.mono_right sdiff_subset) hpair
      (fun x hx => ⟨(hp x hx).1.le,(hp x hx).2.1.mono_right
        (union_subset_union Subset.rfl sdiff_subset), (hp x hx).2.2⟩) hv
    apply h.trans
    have hzk := mul_le_mul hz (show (k : ℝ) ≤ 65 by exact_mod_cast hk)
      (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hsq := pow_le_pow_left₀ (by positivity) hzk 2
    rw [mul_pow (Real.sqrt n) (65 : ℝ),Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hrad := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (n : ℝ))
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hrad
    linarith only [hsq,hrad,mul_le_mul_of_nonneg_left hm' hB]
  · intro i hi j hj hij
    dsimp only [p]
    linarith only [hsep i hi j hj hij]

end MathlibExt.GraphTheory.RamseyInducedSizes
