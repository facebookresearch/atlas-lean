/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.PetalCollision
public import MathlibExt.GraphTheory.RamseyInducedSizes.ExceptionalCounts
public import Mathlib.Data.Finset.Prod
public import MathlibExt.GraphTheory.RamseyInducedSizes.SimultaneousCapture
import MathlibExt.GraphTheory.RamseyInducedSizes.TupleTests
import Mathlib.Tactic.Linarith

/-!
# Separation and collisions in the first augmentation exposure

The test sets are subsets of the reservoir, indexed by distinct pairs of petals. Restricting to
a random set of `2m` reservoir vertices simultaneously preserves their separations. Degree
collisions of other pairs are counted by summing the atom bound over the pair index.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem diff_card {ι : Type*} (F : Finset ι) :
    F.offDiag.card ≤ F.card ^ 2 := by rw [offDiag_card, sq]; exact Nat.sub_le ..

/-- If all distinct pairs of petals in `F` have at least `δ U.card` disagreement coordinates,
the fraction of `2m`-samples of `U` failing to retain `δ m` disagreements for some pair is at
most `F.card² exp (-δ² (2m)/16)`. Counts are used, for `0 < m` and `2m ≤ U.card`. -/
public theorem first_separation_loss {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (F : Finset (Finset V)) {m : ℕ} (hm : 0 < m)
    (hn : 2 * m ≤ U.card) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : (F : Set (Finset V)).Pairwise (fun x y => δ * U.card ≤ (disagreements G U x y).card)) :
    (((U.powersetCard (2 * m)).filter fun D => ∃ p ∈ F.offDiag,
      ((disagreements G D p.1 p.2).card : ℝ) < δ * m).card : ℝ) ≤
        (U.powersetCard (2 * m)).card * (F.card ^ 2 * Real.exp (-(δ ^ 2 * (2 * m)) / 16)) := by
  classical
  let T := F.offDiag.image (fun p => disagreements G U p.1 p.2)
  have hT (B : Finset V) (hB : B ∈ T) : B ⊆ U ∧ δ * U.card ≤ B.card := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hB
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
    exact ⟨filter_subset _ _, hsep hx hy hne⟩
  have hb := simultaneous_capture U T (by omega : 0 < 2*m) hn hδ hT
  have he : δ * ((2 * m : ℕ) : ℝ) / 2 = δ * m := by push_cast; ring
  rw [he] at hb
  have hsz : T.card ≤ F.card ^ 2 := (card_image_le ..).trans (diff_card F)
  calc
    _ ≤ (((U.powersetCard (2 * m)).filter fun D => ∃ B ∈ T,
        ((D ∩ B).card : ℝ) < δ * m).card : ℝ) := by
      apply Nat.cast_le.mpr (card_le_card ?_)
      intro D hD
      obtain ⟨hd, p, hp, h⟩ := mem_filter.mp hD
      rw [disagreements_restrict G (mem_powersetCard.mp hd).1] at h
      exact mem_filter.mpr ⟨hd, _, mem_image.mpr ⟨p,hp,rfl⟩, h⟩
    _ ≤ _ := hb.trans (by
      push_cast
      have hsz' : (T.card : ℝ) ≤ (F.card : ℝ)^2 := by exact_mod_cast hsz
      nlinarith only [mul_le_mul_of_nonneg_right hsz' (mul_nonneg
        (Nat.cast_nonneg (α := ℝ) (U.powersetCard (2*m)).card)
        (Real.exp_pos (-(δ ^ 2 * (2 * (m : ℝ))) / 16)).le)])

/-- For equally ranked petals of size at most `k`, of common degree `d` into `U` and pairwise
separation at least `δ U.card`, all but `1/16` of the `2m`-subsets have at most
`160 * F.card² / √(δ m/(2k))` ordered off-diagonal degree collisions (`m,k,δ > 0`, `3m ≤ |U|`). -/
public theorem first_collision_loss {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (F : Finset (Finset V)) {k d m : ℕ} (hm : 0 < m)
    (hn : 3 * m ≤ U.card) (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ x ∈ F, x.card ≤ k ∧ entries G.Adj x U = d)
    (hsep : (F : Set (Finset V)).Pairwise (fun x y => δ * U.card ≤ (disagreements G U x y).card)) :
    let collisions (D : Finset V) := (F.offDiag.filter fun p =>
      entries G.Adj p.1 D = entries G.Adj p.2 D).card
    16 * (((U.powersetCard (2 * m)).filter fun D =>
      160 * (F.card : ℝ)^2 / Real.sqrt (δ * m / (2 * k)) < collisions D).card : ℝ) ≤
        (U.powersetCard (2 * m)).card := by
  let S := U.powersetCard (2 * m)
  let J := F.offDiag
  let a := Real.sqrt (δ * m / (2 * k))
  have ha : 0 < a := by dsimp only [a]; positivity
  let bad (D : Finset V) (p : Finset V × Finset V) := entries G.Adj p.1 D = entries G.Adj p.2 D
  let c D := ((J.filter (bad D)).card : ℝ)
  have hxy (p : Finset V × Finset V) (h : p ∈ J) :
      ((S.filter (bad · p)).card : ℝ) ≤ S.card * (10/a) := by
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h
    have hα := first_exposure_atom G U p.1 p.2 hk (hp _ hx).1 (hp _ hy).1 hm hn
      ((hp _ hx).2.trans (hp _ hy).2.symm) hδ (hsep hx hy hne) 0
    simp only [sub_eq_zero, Nat.cast_inj] at hα
    rw [← mul_div_assoc, le_div_iff₀ ha]
    change _ ≤ (S.card : ℝ) * 10
    linarith only [hα]
  have hmean := sum_flag_count_le S J bad hxy
  let T := 160 * (F.card : ℝ)^2 / a
  let B := S.filter fun D => T < c D
  change 16 * (B.card : ℝ) ≤ S.card
  obtain rfl | hpos := F.eq_empty_or_nonempty
  · simp [B, T, c, J]
  have hF : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hpos)
  have hmark : (B.card : ℝ) * T ≤ S.card * (10 / a * J.card) :=
    (count_large_mul_le S c (fun _ _ => Nat.cast_nonneg _) T).trans hmean
  have hJ : (J.card : ℝ) ≤ (F.card : ℝ)^2 := by exact_mod_cast diff_card F
  have h' := hmark.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 10/a)) (Nat.cast_nonneg (α := ℝ) S.card))
  apply le_of_mul_le_mul_right (a := 10/a * (F.card : ℝ)^2) _ (by positivity)
  apply le_trans _ h'
  exact le_of_eq (by dsimp only [T]; ring)

end MathlibExt.GraphTheory.RamseyInducedSizes
