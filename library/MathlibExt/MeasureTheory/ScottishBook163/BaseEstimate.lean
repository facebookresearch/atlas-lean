/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Stages
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Lower bound at the base of the finite-stage construction

The base-family cost of the whole product is at least `32`: no finite family of base marks
of total weight less than `32` covers it. A thin mark at level `k` of weight less than `32`
has more than `k` marked indices, independently of the truncation.

## References

* [M. Talagrand, *Maharam's problem* (§3, Proposition 3.2; §5, base case)][talagrand2006maharam]
-/

@[expose] public section

open scoped NNReal ENNReal
open Finset TopologicalSpace
namespace MathlibExt.MeasureTheory.Talagrand

/-- An admissible mark costs at least the dyadic amount for its level. -/
theorem dyadic_le_price {k N s : ℕ} (hs : 0 < s) (hsN : s ≤ N) :
    (1 / 2 : ℝ≥0) ^ k ≤ price k N s := by
  have hr : (1 : ℝ≥0) ≤ N / (s : ℝ≥0) := by
    apply (one_le_div (by exact_mod_cast hs)).mpr
    exact_mod_cast hsN
  have he : 0 ≤ exponent k := by unfold exponent; positivity
  exact le_mul_of_one_le_right' (NNReal.one_le_rpow hr he)

/-- A base mark with few indices necessarily costs at least `32`. -/
theorem base_price_ge {k s : ℕ} (hs : 0 < s) (hc : s ≤ 2 ^ (k + 6)) :
    32 ≤ price k (baseBudget k) s := by
  let r := (k + 5) ^ 3
  let a : ℝ≥0 := 2 ^ (k + 5)
  have hr : (a ^ r : ℝ≥0) ≤ baseBudget k / (s : ℝ≥0) := by
    apply (le_div_iff₀ (by exact_mod_cast hs)).mpr
    calc a ^ r * s ≤ a ^ r * 2 ^ (k + 6) := by gcongr; exact_mod_cast hc
         _ = (baseBudget k : ℝ≥0) := by simp [baseBudget, a, r, mul_comm]
  have hpow : (a ^ r : ℝ≥0) ^ exponent k = a := by
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    have h : (r : ℝ) * exponent k = 1 := by
      simp [r, exponent, ne_of_gt (by positivity : 0 < (k : ℝ) + 5)]
    rw [h, NNReal.rpow_one]
  have he : 0 ≤ exponent k := by unfold exponent; positivity
  have h := NNReal.rpow_le_rpow hr he
  rw [hpow] at h
  calc (32 : ℝ≥0) = (1 / 2 : ℝ≥0) ^ k * a := by
         dsimp [a]
         rw [pow_add, ← mul_assoc, ← mul_pow]
         norm_num
       _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- A larger coordinate budget cannot reduce the price at fixed level and index count. -/
theorem price_mono_budget (k s : ℕ) : Monotone (fun N ↦ price k N s) := by
  intro N M h
  unfold price
  refine mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow ?_ ?_) zero_le
  · gcongr
  · unfold exponent
    positivity

/-- The thin-mark budget dominates the level's base budget. -/
theorem baseBudget_le_thinBudget (k : ℕ) : baseBudget k ≤ thinBudget k := by
  unfold baseBudget thinBudget
  rw [← pow_mul, ← pow_add]
  have e : (k + 5) * (k + 5) ^ 3 = (k + 5) ^ 4 := by ring
  rw [e]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
    (Nat.le_mul_of_pos_right _ (by omega))

/-- The level of a cheap thin mark is bounded by the number of its indices,
independently of the truncation. -/
theorem level_lt_card_of_cheap_thin {k : ℕ} {x : Mark Event} {ν : Event → ℝ≥0∞}
    (hx : x ∈ thinFamily k ν) (hw : x.weight < 32) : k < x.indices.card := by
  obtain ⟨hne, _, _, heq, _⟩ := hx
  by_contra! h
  have hc : x.indices.card ≤ 2 ^ (k + 6) :=
    h.trans (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact hw.not_ge (heq ▸ (base_price_ge (Finset.card_pos.mpr hne) hc).trans
    (price_mono_budget _ _ (baseBudget_le_thinBudget k)))

private theorem cheap_representatives {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (I : ι → Finset ℕ)
    (k : ι → ℕ) (hc : (∑ i, w i) < 32) (hw : ∀ i, (1 / 2 : ℝ≥0) ^ k i ≤ w i)
    (hI : ∀ i, 2 ^ (k i + 6) < (I i).card) :
    ∃ f : ι → ℕ, Function.Injective f ∧ ∀ i, f i ∈ I i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' I).mp
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i, hi, hk⟩ := s.exists_max_image k hs
  have hprice : (s.card : ℝ≥0) * (1 / 2 : ℝ≥0) ^ k i < 32 := calc
    _ = ∑ _j ∈ s, (1 / 2 : ℝ≥0) ^ k i := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, w j := sum_le_sum fun j hj ↦ (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (hk j hj)).trans (hw j)
    _ ≤ ∑ j, w j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ zero_le)
    _ < _ := hc
  have hdiv : (s.card : ℝ≥0) / 2 ^ k i < 32 := by
    simpa [div_eq_mul_inv] using hprice
  have hbound : (s.card : ℝ≥0) < 2 ^ (k i + 5) := by
    rw [div_lt_iff₀ (by positivity)] at hdiv
    rw [pow_add, show (2 : ℝ≥0) ^ 5 = 32 by norm_num, mul_comm]
    exact hdiv
  have hnat : s.card < 2 ^ (k i + 5) := by exact_mod_cast hbound
  have hstep : 2 ^ (k i + 5) ≤ 2 ^ (k i + 6) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hnat.le.trans (hstep.trans ((hI i).le.trans (card_le_card (subset_biUnion_of_mem I hi))))

/-- No family of base marks of total price less than `32` covers the product space. -/
theorem baseCost_top : 32 ≤ coverCost baseFamily ⊤ := by
  classical
  by_contra! h
  obtain ⟨F, hF, hcost⟩ := coverCost_lt_iff.mp h
  have htotal : (∑ i : F, i.val.weight) < 32 := by
    rw [Finset.sum_coe_sort]
    exact_mod_cast hcost
  choose k hk hne hzero hcard hw hz using (fun i : F ↦ hF.1 i.property)
  choose z hz using hz
  have hlow (i : F) : (1 / 2 : ℝ≥0) ^ k i ≤ i.val.weight := by
    rw [hw i]
    exact dyadic_le_price (card_pos.mpr (hne i)) (hcard i)
  have hlarge (i : F) : 2 ^ (k i + 6) < i.val.indices.card := by
    by_contra! hsmall
    have hl := base_price_ge (k := k i) (card_pos.mpr (hne i)) hsmall
    rw [← hw i] at hl
    exact htotal.not_ge (hl.trans (single_le_sum (f := fun i : F ↦ i.val.weight)
      (fun _ _ ↦ zero_le) (mem_univ i)))
  obtain ⟨f, hf, hmem⟩ := cheap_representatives _ _ _ htotal hlow hlarge
  let x (n : ℕ) : Fin (2 ^ n) := if h : ∃ i, f i = n then z h.choose n else ⟨0, by positivity⟩
  have hx (i : F) : x (f i) = z i (f i) := by
    have he : ∃ j, f j = f i := ⟨i, rfl⟩
    simp only [x, dite_eq_left he, hf he.choose_spec]
  have hxF : x ∈ (↑(F.sup Mark.carrier) : Set Point) := hF.2 (Set.mem_univ x)
  simp only [Clopens.coe_finset_sup, Set.mem_iUnion] at hxF
  obtain ⟨m, hm, hxm⟩ := hxF
  let i : F := ⟨m, hm⟩
  have he : x ∈ avoid i.val.indices (z i) := hz i ▸ hxm
  exact mem_avoid.mp he (f i) (hmem i) (hx i)

end MathlibExt.MeasureTheory.Talagrand
