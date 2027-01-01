/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.WindowPrimeCover
public import MathlibExt.NumberTheory.CrootUnitFractions.OutsidePair

/-!
# The short-window dichotomy for regular squarefree denominators

One heavy integer covers the entire family. If two are needed, divisibility by their
product follows prime by prime, and apart from a small exceptional set every denominator
divides one of the two integers itself.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Some integer in `W` is divisible by every denominator in `E`. -/
@[expose] public def HasCommonMultiple (E : Finset ℕ) (W : Finset ℤ) : Prop :=
  ∃ w ∈ W, ∀ n ∈ E, (n : ℤ) ∣ w

/-- Mass on prime divisors of `w` from the finite family `E`. -/
@[expose] public noncomputable def windowPrimeMass (E : Finset ℕ) (w : ℤ) : ℝ :=
  ∑ p ∈ primeSupportAt (familyPrimes E) w, (p : ℝ)⁻¹

/-- The alternative with two distinct window integers: their product is a common multiple,
at most `2*B^111` denominators divide neither, and each integer's prime mass lies between
`0.365 * log log B` and `0.64 * log log B`. -/
@[expose] public def HasSplitPair (B : ℕ) (E : Finset ℕ) (W : Finset ℤ) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ (∀ n ∈ E, (n : ℤ) ∣ a * b) ∧
    (E.filter (fun n : ℕ ↦ ¬((n : ℤ) ∣ a ∨ (n : ℤ) ∣ b))).card ≤ 2 * B ^ 111 ∧
    (∀ w ∈ ({a, b} : Finset ℤ), 0.365 * log (log B) ≤ windowPrimeMass E w ∧
      windowPrimeMass E w < 0.64 * log (log B))

private theorem squarefree_dvd_int {n : ℕ} {w : ℤ} (hs : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ w) : (n : ℤ) ∣ w := by
  by_cases hw : w = 0
  · simp [hw]
  apply Int.natAbs_dvd_natAbs.mp
  change n ∣ w.natAbs
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply (Nat.prod_primeFactors_dvd_iff (Int.natAbs_ne_zero.mpr hw)).mpr
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    by simpa using Int.natAbs_dvd_natAbs.mpr (h p hp), Int.natAbs_ne_zero.mpr hw⟩

private theorem familyPrimes_nonempty {B : ℕ} {E : Finset ℕ} (he : E.Nonempty)
    (hE : ∀ n ∈ E, AdmissibleDenominator B n) : (familyPrimes E).Nonempty := by
  obtain ⟨n, hn⟩ := he
  obtain ⟨p, hp⟩ := card_pos.mp ((by decide : 0 < 7).trans_le (hE n hn).2.2.2.2.2)
  exact ⟨p, mem_biUnion.mpr ⟨n, hn, (mem_inter.mp hp).2⟩⟩

private theorem pair_mass_sum_lt {B : ℕ} {E : Finset ℕ} {a b : ℤ}
    (hQ : (∑ p ∈ familyPrimes E, (p : ℝ)⁻¹) < 1.001 * log (log B))
    (hpair : (∑ p ∈ primeSupportAt (familyPrimes E) a ∩ primeSupportAt (familyPrimes E) b,
      (p : ℝ)⁻¹) < 0.0001 * log (log B)) :
    windowPrimeMass E a + windowPrimeMass E b < 1.0011 * log (log B) := by
  let X := primeSupportAt (familyPrimes E) a
  let Y := primeSupportAt (familyPrimes E) b
  have hle : (∑ p ∈ X ∪ Y, (p : ℝ)⁻¹) ≤ ∑ p ∈ familyPrimes E, (p : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset ..) (filter_subset ..))
      fun p _ _ ↦ by positivity
  have h := sum_union_inter (s₁ := X) (s₂ := Y) (f := fun p : ℕ ↦ (p : ℝ)⁻¹)
  change (∑ p ∈ X ∩ Y, (p : ℝ)⁻¹) < _ at hpair
  change (∑ p ∈ X, (p : ℝ)⁻¹) + (∑ p ∈ Y, (p : ℝ)⁻¹) < _
  linarith

/-- At every sufficiently large scale, a nonempty regular admissible family for which at most
`B^111` denominators miss a window of diameter at most `B^105` has either a single common
multiple in the window or a split pair there. -/
public theorem eventually_window_dichotomy : ∀ᶠ B : ℕ in atTop, ∀ (E : Finset ℕ) (W : Finset ℤ),
    E.Nonempty → (∀ n ∈ E, AdmissibleDenominator B n) → HasRegularFibers B E →
    (missed E W).card ≤ B ^ 111 → (∀ x ∈ W, ∀ y ∈ W, (x - y).natAbs ≤ B ^ 105) →
    HasCommonMultiple E W ∨ HasSplitPair B E W := by
  have hg : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_two_integer_prime_cover, eventually_few_outside_pair,
    eventually_total_prime_mass_lt (r := 28) (by decide) (by norm_num : (0 : ℝ) < 0.001),
    eventually_window_overlap_lt (by norm_num : (0 : ℝ) < 0.0001), hg.eventually_gt_atTop 0]
    with B hc hf ht ho hpos
  intro E W he hE hr hm hd
  obtain ⟨V, hVW, hcard, hcover, hheavy⟩ := hc E W hE hr hm hd
  have hne : V.Nonempty := by
    obtain ⟨p, hp⟩ := familyPrimes_nonempty he hE
    obtain ⟨w, hw, _⟩ := hcover p hp
    exact ⟨w, hw⟩
  rcases Nat.lt_or_ge V.card 2 with h | h
  · left
    obtain ⟨w, hw⟩ := hne
    refine ⟨w, hVW hw, fun n hn ↦ squarefree_dvd_int (hE n hn).1 ?_⟩
    intro p hp
    obtain ⟨x, hx, hpx⟩ := hcover p (mem_biUnion.mpr ⟨n, hn, hp⟩)
    exact (card_le_one.mp (by omega : V.card ≤ 1) x hx w hw) ▸ hpx
  · right
    obtain ⟨a, b, hab, hV⟩ := card_eq_two.mp (hcard.antisymm h)
    have ha : a ∈ V := hV ▸ mem_insert_self _ _
    have hb : b ∈ V := hV ▸ mem_insert_of_mem (mem_singleton_self _)
    have hprod (n : ℕ) (hn : n ∈ E) : (n : ℤ) ∣ a * b := by
      apply squarefree_dvd_int (hE n hn).1
      intro p hp
      obtain ⟨w, hw, hpd⟩ := hcover p (mem_biUnion.mpr ⟨n, hn, hp⟩)
      rw [hV, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact dvd_mul_of_dvd_left hpd _
      · exact dvd_mul_of_dvd_right hpd _
    have hQ := familyPrimes_subset hE
    have hsum : (∑ p ∈ familyPrimes E, (p : ℝ)⁻¹) < 1.001 * log (log B) := by
      exact (sum_le_sum_of_subset_of_nonneg hQ (fun p _ _ ↦ by positivity)).trans_lt
        (by norm_num at ht ⊢; exact ht)
    have habsum := pair_mass_sum_lt hsum (ho _ a b (fun p hp ↦ Nat.prime_of_mem_primesLE (hQ hp))
      hab (hd a (hVW ha) b (hVW hb)))
    change 0 < log (log (B : ℝ)) at hpos
    have ha' : 0.365 * log (log B) ≤ windowPrimeMass E a := hheavy a ha
    have hb' : 0.365 * log (log B) ≤ windowPrimeMass E b := hheavy b hb
    refine ⟨a, hVW ha, b, hVW hb, hab, hprod, hf E W a b (hVW ha) (hVW hb) hd hm
      (fun n hn ↦ ⟨(hE n hn).1, hprod n hn⟩), ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨ha', by linarith⟩
    · obtain rfl := mem_singleton.mp hw
      exact ⟨hb', by linarith⟩

end MathlibExt.NumberTheory.CrootUnitFractions
