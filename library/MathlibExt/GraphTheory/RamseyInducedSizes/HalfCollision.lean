/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.CollisionSupport
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Shifted degree collisions at the second reservoir exposure

Given the outer sample, degrees at every switching index differ from minus the degree into the
random half by known offsets. Most indices have few collisions even though they all depend on
the very same half sample.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem half_mean_collisions {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (X : Finset (Finset V)) {k m : ℕ} (hm : 0 < m)
    (hR : R.card = 2 * m) (hk : 0 < k) (hx : ∀ x ∈ X, x.card ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (offset : Finset V → ℤ) (ht : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      δ * m + 2 * (|offset x - offset y| : ℤ) ≤ (min m (disagreements G R x y).card : ℕ)) :
    let a := Real.sqrt (δ * m / (8 * k))
    let f (D x : Finset V) := offset x - (entries G.Adj x D : ℤ)
    (∑ D ∈ R.powersetCard m, ((offCollisions X (f D)).card : ℝ)) ≤
      (R.powersetCard m).card * (10 / a * (X.card : ℝ)^2) := by
  intro a f
  let S := R.powersetCard m
  let J := X.offDiag
  have ha : 0 < a := by dsimp only [a]; positivity
  let fail (D : Finset V) (p : Finset V × Finset V) := f D p.1 = f D p.2
  have hb (p : Finset V × Finset V) (hp : p ∈ J) : ((S.filter (fail · p)).card : ℝ) ≤
      S.card * (10/a) := by
    obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp hp
    have heq : S.filter (fail · p) = S.filter (fun D => (entries G.Adj p.1 D : ℤ) -
        entries G.Adj p.2 D = offset p.1 - offset p.2) := filter_congr fun D _ => by
      dsimp only [fail,f]
      omega
    rw [heq, ← mul_div_assoc, le_div_iff₀ ha]
    have h := half_exposure_atom G R p.1 p.2 hk (hx _ hu) (hx _ hv) hm hR hδ _ (ht _ hu _ hv hne)
    change a * ((S.filter _).card : ℝ) ≤ 10 * S.card at h
    linarith only [h]
  have hsum := sum_flag_count_le S J fail hb
  apply hsum.trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : J.card ≤ X.card ^ 2 := by
    change X.offDiag.card ≤ X.card ^ 2
    rw [offDiag_card, sq]
    exact Nat.sub_le ..
  exact_mod_cast hc

/-- For a half sample of `R` of size `m > 0`, assign a deterministic integer offset to each
petal at each `i ∈ I`. If every distinct pair in `X` satisfies the displayed support bound for
these offsets and sizes are at most `k ≥ 1`, all but a fraction `1/(H h)` of samples have at
most a fraction `h` of indices whose shifted-label collision count exceeds `H` times the common
expectation bound. Fractions are cross-multiplied. -/
public theorem half_many_collision_indices {V ι : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) (X : Finset (Finset V)) (I : Finset ι) {m k : ℕ}
    (hm : 0 < m) (hR : R.card = 2 * m) (hk : 0 < k) (hx : ∀ x ∈ X, x.card ≤ k)
    {δ H h : ℝ} (hδ : 0 < δ) (hH : 0 < H) (offset : ι → Finset V → ℤ)
    (ht : ∀ i ∈ I, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ * m + 2 * (|offset i x - offset i y| : ℤ) ≤
      (min m (disagreements G R x y).card : ℕ)) :
    let L := 10 / Real.sqrt (δ * m / (8 * k)) * (X.card : ℝ) ^ 2
    let f (D : Finset V) i x := offset i x - (entries G.Adj x D : ℤ)
    let bad (D : Finset V) i := H * L < ((offCollisions X (f D i)).card : ℝ)
    ((R.powersetCard m).filter fun D => h * I.card < ((I.filter (bad D)).card : ℝ)).card *
      h * H ≤ (R.powersetCard m).card := by
  intro L f bad
  let S := R.powersetCard m
  have hi (i : ι) (hi : i ∈ I) : ((S.filter (bad · i)).card : ℝ) ≤ S.card * (1/H) := by
    obtain he | hpos := X.eq_empty_or_nonempty
    · have hz : S.filter (bad · i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro D hD
        have h := (mem_filter.mp hD).2
        simp [bad, L, offCollisions, he] at h
      rw [hz, card_empty, Nat.cast_zero]
      positivity
    have hL : 0 < L := by
      have hx' : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hpos)
      dsimp only [L]; positivity
    have hs := half_mean_collisions G R X hm hR hk hx hδ (offset i) (ht i hi)
    have hc := count_large_mul_le S (fun D => ((offCollisions X (f D i)).card : ℝ))
      (fun D _ => Nat.cast_nonneg _) (H*L)
    have hz : (S.filter (bad · i)).card * (H*L) ≤ S.card * L := hc.trans hs
    rw [mul_one_div, le_div_iff₀ hH]
    apply le_of_mul_le_mul_right (a := L) _ hL
    linarith only [hz]
  have hb := count_many_flags S I bad (h := h) (by positivity : 0 ≤ 1 / H) hi
  rw [mul_one_div, le_div_iff₀ hH] at hb
  exact hb

end MathlibExt.GraphTheory.RamseyInducedSizes
