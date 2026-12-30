/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.DescentBounds
public import MathlibExt.MeasureTheory.ScottishBook163.Gaps

/-!
# Provenance and price bounds for old marks in the descent

Every mark from `stage (q + 1) p` has a level `r` that bounds its weight below by `(1 / 2) ^ r`.
If `r ≥ q`, an interval containing at least a fraction `1 / 2 ^ (q + 6)` of the mark's indices
admits a covering mark at the same stage for the prefix pullback, of at most twice the weight.

For at most `2 ^ (q + 5)` windows, a prefix-preserving map fixing all coordinates outside their
union pulls a mark of weight `w < 32` back to an event costing at most `w * 4 ^ exponent q`.
At least half the indices must lie outside the union, and all must lie outside when `r < q`.

## References

* [M. Talagrand, *Maharam's problem* (§5, Lemmas 5.3 and 5.5)][talagrand2006maharam]
-/

@[expose] public section

open Finset
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- The base-family predicate with the responsible level made explicit. -/
def BaseAt (r : ℕ) (x : Mark Event) : Prop := 0 < r ∧ x.indices.Nonempty ∧ 0 ∉ x.indices ∧
  x.indices.card ≤ baseBudget r ∧ x.weight = price r (baseBudget r) x.indices.card ∧
  ∃ z : Point, x.carrier = avoid x.indices z

/-- Data describing either kind of mark from an earlier step of the downward induction. -/
def OldAt (q p r : ℕ) (x : Mark Event) : Prop := BaseAt r x ∨
  q < r ∧ r < p ∧ x ∈ thinFamily r (coverCost (stage (r + 1) p))

/-- Every old mark admits a level classification. -/
theorem exists_oldAt {q p : ℕ} {x : Mark Event} (hx : x ∈ stage (q + 1) p) :
    ∃ r, OldAt q p r x := by
  by_cases hb : x ∈ baseFamily
  · obtain ⟨r, hr⟩ := hb
    exact ⟨r, Or.inl hr⟩
  · obtain ⟨r, hqr, hrp, h⟩ := exists_layer_of_mem_stage hb (q + 1) p hx
    exact ⟨r, Or.inr ⟨hqr, hrp, h⟩⟩

/-- The dyadic price at the classified level is a lower bound. -/
theorem OldAt.dyadic_le {q p r : ℕ} {x : Mark Event} (h : OldAt q p r x) :
    (1 / 2 : ℝ≥0) ^ r ≤ x.weight := by
  rcases h with ⟨_, hne, _, hc, hw, _⟩ | ⟨_, _, hne, _, hc, hw, _⟩ <;>
    rw [hw] <;> exact dyadic_le_price (card_pos.mpr hne) hc

/-- The enlargement factor for retaining at least a `2^(-q-6)` fraction of the indices. -/
theorem window_ratio {q r a b : ℕ} (hqr : q ≤ r) (hb : 0 < b) (ha : a ≤ 2 ^ (q + 6) * b) :
    ((a : ℝ≥0) / b) ^ exponent r ≤ 2 := by
  have h : (a : ℝ≥0) / b ≤ 2 ^ (q + 6) :=
    (div_le_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast ha)
  have he : 0 ≤ exponent r := by unfold exponent; positivity
  have hex : ((q + 6 : ℕ) : ℝ) * exponent r ≤ 1 := by
    unfold exponent
    rw [← div_eq_mul_inv, div_le_one₀ (by positivity)]
    push_cast
    have hq : (q : ℝ) ≤ r := by exact_mod_cast hqr
    nlinarith [sq_nonneg (r : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
  calc _ ≤ ((2 : ℝ≥0) ^ (q + 6)) ^ exponent r := NNReal.rpow_le_rpow h he
       _ = (2 : ℝ≥0) ^ (((q + 6 : ℕ) : ℝ) * exponent r) := by
         rw [← NNReal.rpow_natCast, NNReal.rpow_mul]
       _ ≤ (2 : ℝ≥0) ^ (1 : ℝ) := NNReal.rpow_le_rpow_of_exponent_le (by norm_num) hex
       _ = _ := NNReal.rpow_one _

/-- A mark of level at least `q` can be projected to a sufficiently occupied window with
weight at most twice its old weight. -/
theorem OldAt.project {q p r : ℕ} {x : Mark Event} (h : OldAt q p r x) (hr : q ≤ r)
    (m n : ℕ) (z : Point) (hfrac : x.indices.card ≤
      2 ^ (q + 6) * (x.indices.filter (fun i ↦ m < i ∧ i ≤ n)).card) :
    ∃ y ∈ stage (q + 1) p, pinPreimage m z x.carrier ≤ y.carrier ∧ AtRank n y.carrier ∧
      y.weight ≤ 2 * x.weight := by
  let J := x.indices.filter (fun i ↦ m < i ∧ i ≤ n)
  have hpos (hne : x.indices.Nonempty) : 0 < J.card := by
    have hI := card_pos.mpr hne
    by_contra! hzero
    have hj : J.card = 0 := Nat.eq_zero_of_le_zero hzero
    change x.indices.card ≤ _ * J.card at hfrac
    rw [hj, Nat.mul_zero] at hfrac
    omega
  have hwt (hne : x.indices.Nonempty) :
      x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent r ≤ 2 * x.weight := by
    rw [mul_comm (2 : ℝ≥0)]
    exact mul_le_mul_of_nonneg_left (window_ratio hr (hpos hne) hfrac) zero_le
  rcases h with ⟨hrp, hne, hz, hc, hw, u, he⟩ | ⟨hqr, hrp, ht⟩
  · let y : Mark Event := ⟨avoid J u, J, price r (baseBudget r) J.card⟩
    have hb : y ∈ baseFamily :=
      ⟨r, hrp, card_pos.mp (hpos hne), fun hh ↦ hz ((filter_subset _ _) hh),
      (card_le_card (filter_subset _ _)).trans hc, rfl, u, rfl⟩
    refine ⟨y, base_subset_stage _ _ hb, ?_, ?_, ?_⟩
    · intro a ha
      apply mem_avoid.mpr
      intro i hi
      have h' := mem_avoid.mp (he ▸ (show pin m z a ∈ x.carrier from ha)) i (mem_filter.mp hi).1
      simpa [pin, Nat.not_le.mpr (mem_filter.mp hi).2.1] using h'
    · intro a b hag
      simp only [y, mem_avoid]
      exact forall₂_congr fun i hi ↦ by rw [hag i (mem_filter.mp hi).2.2]
    · change price r _ J.card ≤ _
      rw [price_restrict _ _ _ _ (card_ne_zero.mpr hne), ← hw]
      exact hwt hne
  · let y : Mark Event := ⟨hull n (pinPreimage m z x.carrier), J,
      x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent r⟩
    have hy : y ∈ stage r p := by
      rw [stage_eq_union]
      apply Or.inr
      simpa only [newMarks, ite_eq_left hrp] using
        restrict_thin_mark ht m n z (card_pos.mp (hpos ht.1))
    refine ⟨y, stage_antitone p hqr hy,
      fun a ha ↦ mem_hull.mpr ⟨a, ha, fun _ _ ↦ rfl⟩, ?_, hwt ht.1⟩
    intro a b hag
    let V := restrictPrefix n '' (pinPreimage m z x.carrier : Set Point)
    change restrictPrefix n a ∈ V ↔ restrictPrefix n b ∈ V
    rw [prefix_eq_iff.mpr hag]

/-- The exponent decreases with the level. -/
theorem exponent_antitone : Antitone exponent := by
  intro i j h
  unfold exponent
  gcongr

/-- An old mark meeting less than half the modified coordinates can be pulled back at price
at most `4 ^ exponent q` times its own. Earlier base coordinates must remain untouched. -/
theorem OldAt.cost_pull_le {s q p r : ℕ} (w : Fin s → Window) {x : Mark Event} (h : OldAt q p r x)
    (hs : s ≤ 2 ^ (q + 5)) (hw : x.weight < 32) {f : Point → Point} (hp : PreservesPrefixes f)
    (hfix : ∀ a i, i ∉ univ.biUnion (fun j ↦ Ioc (w j).left (w j).right) → f a i = a i)
    (hprotect : r < q → Disjoint x.indices (univ.biUnion (fun j ↦ Ioc (w j).left (w j).right)))
    (hout : x.indices.card ≤
      2 * (x.indices \ univ.biUnion (fun j ↦ Ioc (w j).left (w j).right)).card) :
    coverCost (stage (q + 1) p) (pull f hp.continuous x.carrier) ≤
      ↑(x.weight * (4 : ℝ≥0) ^ exponent q) := by
  classical
  let U := univ.biUnion fun j ↦ Ioc (w j).left (w j).right
  have hex (hqr : q ≤ r) : (4 : ℝ≥0) ^ exponent r ≤ 4 ^ exponent q :=
    NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (exponent_antitone hqr)
  rcases h with hb | ⟨hqr, hrp, ht⟩
  · obtain ⟨hr, hne, hz, hc, he, z, hX⟩ := hb
    by_cases hlow : r < q
    · have heq : pull f hp.continuous x.carrier ≤ x.carrier := by
        intro a ha
        have hb' : f a ∈ avoid x.indices z := hX ▸ (show f a ∈ x.carrier from ha)
        rw [hX]
        exact mem_avoid.mpr fun i hi ↦ by
          simpa [hfix a i (disjoint_left.mp (hprotect hlow) hi)] using mem_avoid.mp hb' i hi
      have hmem : x ∈ baseFamily := ⟨r, hr, hne, hz, hc, he, z, hX⟩
      refine ((coverCost_mono _ heq).trans
        (coverCost_le_weight (base_subset_stage _ _ hmem))).trans ?_
      exact_mod_cast le_mul_of_one_le_right' (a := x.weight)
        (NNReal.one_le_rpow (by norm_num : (1 : ℝ≥0) ≤ 4)
          (by unfold exponent; positivity : 0 ≤ exponent q))
    · let J := x.indices \ U
      have hJ : J.Nonempty := by
        apply card_pos.mp
        have hi := card_pos.mpr hne
        change x.indices.card ≤ 2 * J.card at hout
        omega
      let y : Mark Event := ⟨avoid J z, J, price r (baseBudget r) J.card⟩
      have hsub : J ⊆ x.indices := sdiff_subset
      have hy : y ∈ baseFamily := ⟨r, hr, hJ, fun hh ↦ hz (hsub hh), (card_le_card hsub).trans hc,
        rfl, z, rfl⟩
      have hle : pull f hp.continuous x.carrier ≤ y.carrier := by
        intro a ha
        apply mem_avoid.mpr
        intro i hi
        have h' := mem_avoid.mp (hX ▸ (show f a ∈ x.carrier from ha)) i (hsub hi)
        simpa [hfix a i (mem_sdiff.mp hi).2] using h'
      refine ((coverCost_mono _ hle).trans
        (coverCost_le_weight (base_subset_stage _ _ hy))).trans ?_
      apply ENNReal.coe_le_coe.mpr
      change price r _ J.card ≤ _
      rw [price_restrict _ _ _ _ (card_ne_zero.mpr hne), ← he]
      have hratio : (x.indices.card : ℝ≥0) / J.card ≤ 4 := by
        apply (div_le_iff₀ (by exact_mod_cast card_pos.mpr hJ)).mpr
        change x.indices.card ≤ 2 * J.card at hout
        exact_mod_cast (show x.indices.card ≤ 4 * J.card by omega)
      exact mul_le_mul_of_nonneg_left ((NNReal.rpow_le_rpow hratio
        (by unfold exponent; positivity)).trans (hex (Nat.le_of_not_gt hlow))) zero_le
  · have h1 : 4 * s ≤ 2 ^ (2 * r + 10) := calc
      _ ≤ 4 * 2 ^ (q + 5) := Nat.mul_le_mul_left _ hs
      _ = 2 ^ ((q + 5) + 2) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := cheap_thin_card ht hw
    have h3 : 4 * s ≤ x.indices.card := h1.trans ((Nat.le_mul_of_pos_right _
      (by omega : 0 < 8 + baseBudget (r - 1))).trans h2.le)
    obtain ⟨y, hy, he, hwt⟩ := pull_thin_after_windows w (coverCost_mono _) ht hp hfix h3 hout
    have hym : y ∈ stage r p := by
      rw [stage_eq_union]; exact Or.inr (by simpa [newMarks, hrp] using hy)
    rw [← he]
    refine (coverCost_le_weight (stage_antitone p hqr hym)).trans (ENNReal.coe_le_coe.mpr ?_)
    exact hwt.trans (mul_le_mul_of_nonneg_left (hex hqr.le) zero_le)

end MathlibExt.MeasureTheory.Talagrand
