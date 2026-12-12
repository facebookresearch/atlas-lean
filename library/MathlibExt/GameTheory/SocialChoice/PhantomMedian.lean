/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FacilityLocation
public import MathlibExt.GameTheory.SocialChoice.OrdinalSinglePeaked
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Anonymous rules given by phantom medians -/

open MathlibExt.GameTheory.SocialChoice
open MathlibExt.GameTheory.FacilityLocation (median le_median_iff_card_ge)
open scoped BigOperators

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PhantomMedian

/-- The number of ballots at or above a threshold. Repeated values count with their
multiplicities, and ballots equal to the threshold count on the upper side.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

This is the upper-count test of the order statistic. -/
noncomputable def upperCount {m : ℕ} (x : Fin m → ℝ) (z : ℝ) : ℕ :=
  ∑ i, if z ≤ x i then 1 else 0

/-- Absence of a qualifying ballot means the upper count is zero.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

Sum the zero indicators. -/
theorem upperCount_eq_zero {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (h : ∀ i, x i < z) :
    upperCount x z = 0 := by
  simp [upperCount, fun i => not_le.mpr (h i)]

/-- If all ballots qualify, the upper count equals the number of ballots.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

Sum the unit indicators. -/
theorem upperCount_eq_card {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (h : ∀ i, z ≤ x i) :
    upperCount x z = m := by
  simp [upperCount, h]

private theorem upperCount_le_card {m : ℕ} (x : Fin m → ℝ) (z : ℝ) : upperCount x z ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = _ := by simp

private theorem upperCount_le_of_imp {m : ℕ} {x y : Fin m → ℝ} {z : ℝ}
    (h : ∀ i, z ≤ x i → z ≤ y i) : upperCount x z ≤ upperCount y z := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : z ≤ x i
  · simp [hi, h i hi]
  · simp [hi]

/-- Appending ballots adds the qualifying counts of the two blocks.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Eq. (10.1).

Split the sum of indicators by index block. -/
theorem upperCount_append {p q : ℕ} (x : Fin p → ℝ) (y : Fin q → ℝ) (z : ℝ) :
    upperCount (Fin.append x y) z = upperCount x z + upperCount y z := by
  simp only [upperCount, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem le_median_iff_upperCount {m : ℕ} [NeZero m] (x : Fin m → ℝ) (z : ℝ) :
    z ≤ median x ↔ m - (m - 1) / 2 ≤ upperCount x z := by
  have hc : (Finset.univ.filter fun i => z ≤ x i).card = upperCount x z := by
    simpa only [Nat.cast_id, upperCount] using
      Finset.natCast_card_filter (R := ℕ) (fun i => z ≤ x i) Finset.univ
  rw [le_median_iff_card_ge, hc]

/-- With `n+1` voters and `n` phantoms, the sorted sample has `2n+1` entries.
Consequently the outcome is at least `z` if and only if at least `n+1` entries qualify.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

Append the two populations, apply the lower-median rank characterization, and
split the count over the two index blocks. -/
theorem le_amended_median_iff {n : ℕ} (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (z : ℝ) :
    z ≤ median (Fin.append x y) ↔ n + 1 ≤ upperCount x z + upperCount y z := by
  have h : (n + 1 + n) - ((n + 1 + n) - 1) / 2 = n + 1 := by omega
  rw [le_median_iff_upperCount, upperCount_append, h]

/-- Raising ballots coordinate by coordinate cannot lower the phantom median.
In particular, the order statistic is not an average of its middle neighbors.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

Qualifying ballots stay qualified at the original median threshold. -/
theorem amended_median_mono {n : ℕ} {x x' : Fin (n + 1) → ℝ} {y y' : Fin n → ℝ}
    (hx : ∀ i, x i ≤ x' i) (hy : ∀ i, y i ≤ y' i) :
    median (Fin.append x y) ≤ median (Fin.append x' y') := by
  let z := median (Fin.append x y)
  apply (le_amended_median_iff x' y' z).mpr
  exact ((le_amended_median_iff x y z).mp le_rfl).trans
    (Nat.add_le_add (upperCount_le_of_imp fun i h => h.trans (hx i))
      (upperCount_le_of_imp fun i h => h.trans (hy i)))

/-- Adding an outer pair of phantoms preserves the lower median. In particular,
adding the two endpoints changes the `n-1` convention for `n` voters into an
`n+1` list with the same rule; it does not enlarge the rule's range.

Source: Moulin, *On Strategy-Proofness and Single Peakedness*, §2 and Proposition 2;
Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

For `a < z ≤ b`, exactly one outer ballot qualifies, and the target count also
increases by one. Outside the bounds, neither median can cross the input range. -/
theorem median_append_outer_pair {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    {a b l u : ℝ} (hl : l ≤ a) (hu : b ≤ u) (h : ∀ i, a ≤ x i ∧ x i ≤ b) :
    median (Fin.append x (fun i : Fin 2 => if i = 0 then l else u)) = median x := by
  have hm : m ≠ 0 := NeZero.ne m
  have hn : m + 2 - (m + 2 - 1) / 2 = (m - (m - 1) / 2) + 1 := by omega
  let y : Fin 2 → ℝ := fun i => if i = 0 then l else u
  have hy (z : ℝ) : upperCount y z = (if z ≤ l then 1 else 0) + (if z ≤ u then 1 else 0) := by
    rw [upperCount, Fin.sum_univ_two]
    simp [y]
  change median (Fin.append x y) = median x
  apply eq_of_forall_le_iff
  intro z
  rw [le_median_iff_upperCount, le_median_iff_upperCount, upperCount_append, hn, hy]
  by_cases hza : z ≤ a
  · let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hzu := hza.trans ((h i).1.trans ((h i).2.trans hu))
    rw [upperCount_eq_card x z (fun i => hza.trans (h i).1), ite_eq_left hzu]
    split <;> omega
  · have hzl : ¬ z ≤ l := fun hz => hza (hz.trans hl)
    rw [ite_eq_right hzl]
    by_cases hzb : z ≤ b
    · rw [ite_eq_left (hzb.trans hu)]
      omega
    · rw [upperCount_eq_zero x z (fun i => (h i).2.trans_lt (lt_of_not_ge hzb))]
      split <;> omega

/-- When all real and phantom ballots are in the interval, the amended median is too.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

No ballot can lie above the upper endpoint or below the lower endpoint. -/
theorem amended_median_mem {n : ℕ} {a b : ℝ}
    (x : Fin (n + 1) → Set.Icc a b) (y : Fin n → Set.Icc a b) :
    median (Fin.append (fun i => (x i : ℝ)) (fun i => (y i : ℝ))) ∈ Set.Icc a b := by
  let X : Fin (n + 1) → ℝ := fun i => x i
  let Y : Fin n → ℝ := fun i => y i
  let v := median (Fin.append X Y)
  change a ≤ v ∧ v ≤ b
  constructor
  · apply (le_amended_median_iff X Y a).mpr
    rw [upperCount_eq_card X a (fun i => (x i).2.1)]
    omega
  · by_contra! hv
    have h := (le_amended_median_iff X Y v).mp le_rfl
    rw [upperCount_eq_zero X v (fun i => (x i).2.2.trans_lt hv),
      upperCount_eq_zero Y v (fun i => (y i).2.2.trans_lt hv)] at h
    omega

/-- The phantom median rule on full ordinal reports in `[a,b]`. The parameter `n`
is the number of fixed phantoms; there are `n+1` real voters, so the sample is odd.
Only the reported peaks enter the outcome. Endpoints and coinciding phantoms are allowed.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2 and Eq. (10.1);
Moulin, *On Strategy-Proofness and Single Peakedness*, §2.

This uses the existing sorted median, not a new selection rule. -/
noncomputable def rule {n : ℕ} {a b : ℝ} (y : Fin n → Set.Icc a b) :
    OrdinalSinglePeaked.Rule (Fin (n + 1)) a b := fun P =>
  ⟨median (Fin.append (fun i => ((P i).peak : ℝ)) (fun i => (y i : ℝ))),
    amended_median_mem (fun i => (P i).peak) y⟩

/-- An anonymous rule is unchanged by permuting voters, without changing their
full preferences. The phantoms are not voters and are held fixed.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2. -/
def IsAnonymous {n : ℕ} {a b : ℝ} (f : OrdinalSinglePeaked.Rule (Fin (n + 1)) a b) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (n + 1))) P, f (P ∘ σ) = f P

/-- A peaks-only rule cannot distinguish profiles that agree on every peak,
even if the reports order alternatives on opposite sides differently.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, before Theorem 10.2. -/
def IsPeaksOnly {n : ℕ} {a b : ℝ} (f : OrdinalSinglePeaked.Rule (Fin (n + 1)) a b) : Prop :=
  ∀ P Q, (∀ i, (P i).peak = (Q i).peak) → f P = f Q

/-- A phantom median depends only on peaks, even with ties among reported alternatives.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Eq. (10.1). -/
theorem rule_isPeaksOnly {n : ℕ} {a b : ℝ} (y : Fin n → Set.Icc a b) : IsPeaksOnly (rule y) := by
  intro P Q h
  apply Subtype.ext
  have he : (fun i => ((P i).peak : ℝ)) = fun i => ((Q i).peak : ℝ) :=
    funext fun i => congrArg Subtype.val (h i)
  exact congrArg (fun x => median (Fin.append x fun i => (y i : ℝ))) he

/-- The amended median is anonymous because reindexing the real ballots preserves
all upper counts. The proof allows repeated ballots and arbitrary weights of ties
coming from their multiplicities, not just a set of distinct peaks.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

Compare the median thresholds in both directions after reindexing the sum. -/
theorem rule_isAnonymous {n : ℕ} {a b : ℝ} (y : Fin n → Set.Icc a b) : IsAnonymous (rule y) := by
  intro σ P
  apply Subtype.ext
  let X : Fin (n + 1) → ℝ := fun i => (P i).peak
  let Y : Fin n → ℝ := fun i => y i
  change median (Fin.append (X ∘ σ) Y) = median (Fin.append X Y)
  have he (z : ℝ) : upperCount (X ∘ σ) z = upperCount X z := by
    unfold upperCount
    exact Equiv.sum_comp σ (fun i => if z ≤ X i then (1 : ℕ) else 0)
  apply le_antisymm
  · apply (le_amended_median_iff X Y _).mpr
    rw [← he]
    exact (le_amended_median_iff _ Y _).mp le_rfl
  · apply (le_amended_median_iff (X ∘ σ) Y _).mpr
    rw [he]
    exact (le_amended_median_iff _ Y _).mp le_rfl

/-- A common reported peak is chosen, since the true ballots form a strict majority
of the amended sample. The fixed phantoms alone cannot meet the threshold above it.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

Count the `n+1` real ballots at the common peak and the at most `n` phantoms above it. -/
theorem rule_isUnanimous {n : ℕ} {a b : ℝ} (y : Fin n → Set.Icc a b) :
    OrdinalSinglePeaked.Rule.IsUnanimous (rule y) := by
  intro P p hp
  apply Subtype.ext
  let X : Fin (n + 1) → ℝ := fun i => (P i).peak
  let Y : Fin n → ℝ := fun i => y i
  let v := median (Fin.append X Y)
  change v = (p : ℝ)
  have hX (i : Fin (n + 1)) : X i = (p : ℝ) := congrArg Subtype.val (hp i)
  apply le_antisymm
  · by_contra! h
    have hc := (le_amended_median_iff X Y v).mp le_rfl
    rw [upperCount_eq_zero X v (fun i => (hX i).trans_lt h)] at hc
    have hY := upperCount_le_card Y v
    omega
  · apply (le_amended_median_iff X Y (p : ℝ)).mpr
    rw [upperCount_eq_card X (p : ℝ) (fun i => (hX i).ge)]
    omega

/-- A phantom median is strategy-proof for ordinal single-peaked preferences.
Any unilateral change that raises the outcome moves further above the true peak;
any change that lowers it moves further below the true peak. This uses no
assumptions about comparisons across the peak or about cardinal distances.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2;
Moulin, *On Strategy-Proofness and Single Peakedness*, Proposition 1.

Use upper counts at the old median or at the minimum of a raised outcome and the true peak. -/
theorem rule_isStrategyProof {n : ℕ} {a b : ℝ} (y : Fin n → Set.Icc a b) :
    OrdinalSinglePeaked.Rule.IsStrategyProof (rule y) := by
  rw [OrdinalSinglePeaked.Rule.isStrategyProof_iff_weakly_prefers_truth]
  intro P i Q hPQ
  let X : Fin (n + 1) → ℝ := fun j => (P j).peak
  let X' : Fin (n + 1) → ℝ := fun j => (Q j).peak
  let Y : Fin n → ℝ := fun j => y j
  have eq_off (j : Fin (n + 1)) (hj : j ≠ i) : X j = X' j := by
    exact congrArg (fun p : OrdinalSinglePeaked a b => (p.peak : ℝ)) (hPQ j hj)
  rcases lt_trichotomy (rule y P) (rule y Q) with h | h | h
  · have hpeak : (P i).peak ≤ rule y P := by
      by_contra! hn
      let z : ℝ := min ((P i).peak : ℝ) (rule y Q : ℝ)
      have hz : (rule y P : ℝ) < z := lt_min hn h
      have hQ : z ≤ (rule y Q : ℝ) := min_le_right _ _
      have hc := (le_amended_median_iff X' Y z).mp hQ
      have hh : upperCount X' z ≤ upperCount X z := by
        apply upperCount_le_of_imp
        intro j hj
        by_cases he : j = i
        · subst j
          exact min_le_left _ _
        · rwa [eq_off j he]
      exact (not_le_of_gt hz) <|
        (le_amended_median_iff X Y z).mpr (hc.trans (Nat.add_le_add_right hh _))
    exact ((P i).order.lt_iff_le_not_ge _ _).mp ((P i).lt_of_peak_le_of_lt hpeak h) |>.1
  · rw [h]
    exact (P i).order.le_refl _
  · have hpeak : rule y P ≤ (P i).peak := by
      by_contra! hn
      let z : ℝ := (rule y P : ℝ)
      have hc := (le_amended_median_iff X Y z).mp le_rfl
      have hh : upperCount X z ≤ upperCount X' z := by
        apply upperCount_le_of_imp
        intro j hj
        by_cases he : j = i
        · subst j
          exact (not_le_of_gt hn hj).elim
        · rwa [← eq_off j he]
      exact (not_le_of_gt h) <|
        (le_amended_median_iff X' Y z).mpr (hc.trans (Nat.add_le_add_right hh _))
    exact ((P i).order.lt_iff_le_not_ge _ _).mp ((P i).lt_of_lt_of_le_peak h hpeak) |>.1

end MathlibExt.GameTheory.SocialChoice.PhantomMedian
