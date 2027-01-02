/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.BlockConcentration

/-!
# A denominator family with the short-window property

Among six disjoint small blocks, choose three with a large common prime support. Any window
that almost covers their union covers each block at a single integer; the common prime
mass forces these integers to coincide.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem choose_three {L : ℝ} (hL : 0 < L) {Q : Finset ℕ} {S : Fin 6 → Finset ℕ}
    (hQ : ρ[Q] < 1.001 * L) (hS : ∀ i, S i ⊆ Q) (hm : ∀ i, 0.365 * L ≤ ρ[S i]) :
    ∃ t : Finset (Fin 6), t.card = 3 ∧ ∃ R ⊆ Q, (∀ i ∈ t, R ⊆ S i) ∧ 0.009 * L < ρ[R] := by
  classical
  obtain ⟨t, hcard, ht⟩ := exists_large_triple_intersection Q S hS
  let R := Q.filter fun p ↦ ∀ i ∈ t, p ∈ S i
  refine ⟨t, hcard, R, filter_subset _ _, fun i hi p hp ↦ (mem_filter.mp hp).2 i hi, ?_⟩
  have htotal : 6 * (0.365 * L) ≤ ∑ i, ρ[S i] := by
    simpa using (sum_le_sum (s := univ) fun i _ ↦ hm i)
  change (∑ i, ρ[S i]) - 2 * ρ[Q] ≤ 20 * ρ[R] at ht
  linarith

private theorem triple_mass {B : ℕ} {t : Finset (Fin 6)} {f : Fin 6 → Finset ℕ}
    (ht : t.card = 3) (hf : ∀ i, IsSmallBlock B (f i))
    (hd : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
    2 - 3 * ((B : ℝ) ^ 140)⁻¹ ≤ ρ[t.biUnion f] ∧ ρ[t.biUnion f] < 2 := by
  have heq : ρ[t.biUnion f] = ∑ i ∈ t, ρ[f i] := sum_biUnion (fun _ _ _ _ hij ↦ hd hij)
  have hl := sum_le_sum (s := t) fun i _ ↦ (hf i).2.1
  have hu := sum_lt_sum_of_nonempty (s := t) (card_pos.mp (by omega)) fun i _ ↦ (hf i).2.2.1
  rw [sum_const, ht, nsmul_eq_mul] at hl hu
  change _ ≤ ∑ i ∈ t, ρ[f i] at hl
  change (∑ i ∈ t, ρ[f i]) < _ at hu
  norm_num only [Nat.cast_ofNat] at hl hu
  rw [heq]
  constructor <;> linarith

private theorem triple_common_multiple {B : ℕ} {W : Finset ℤ} {Q R : Finset ℕ}
    {t : Finset (Fin 6)} {f : Fin 6 → Finset ℕ} (ht : t.Nonempty) (hRQ : R ⊆ Q)
    (hR : ∀ i ∈ t, R ⊆ familyPrimes (f i))
    (hm : 0.0001 * log (log B) < ρ[R])
    (hover : ∀ w ∈ W, ∀ z ∈ W, w ≠ z →
      ρ[primeSupportAt Q w ∩ primeSupportAt Q z] < 0.0001 * log (log B))
    (hcommon : ∀ i ∈ t, HasCommonMultiple (f i) W) : HasCommonMultiple (t.biUnion f) W := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨w, hw, hdiv⟩ := hcommon i hi
  have hs {j : Fin 6} (hj : j ∈ t) {x : ℤ} (hx : ∀ n ∈ f j, (n : ℤ) ∣ x) :
      R ⊆ primeSupportAt Q x := by
    intro p hp
    obtain ⟨n, hn, hpn⟩ := mem_biUnion.mp (hR j hj hp)
    exact mem_filter.mpr ⟨hRQ hp,
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hpn)).trans (hx n hn)⟩
  refine ⟨w, hw, ?_⟩
  intro n hn
  obtain ⟨j, hj, hnj⟩ := mem_biUnion.mp hn
  obtain ⟨z, hz, hdz⟩ := hcommon j hj
  have he : w = z := by
    by_contra hne
    have hin := subset_inter (hs hi hdiv) (hs hj hdz)
    exact hm.not_ge ((sum_le_sum_of_subset_of_nonneg hin (fun p _ _ ↦ by positivity)).trans
      (hover w hw z hz hne).le)
  exact he ▸ hdz n hnj

/-- At every sufficiently large scale, every admissible squarefree family of reciprocal mass
above six has a subset of mass in `[2 - 3/B^140,2)` with a common multiple in every short
window missed by at most `B^111` of its members. -/
public theorem eventually_exists_interval_core : ∀ᶠ B : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ n ∈ S, AdmissibleDenominator B n) → 6 < (∑ n ∈ S, (n : ℝ)⁻¹) →
      ∃ D ⊆ S, IsIntervalCore B D := by
  classical
  have hg : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_core_or_six_blocks, eventually_small_block_concentration,
    eventually_total_prime_mass_lt (r := 28) (by decide) (by norm_num : (0 : ℝ) < 0.001),
    eventually_window_overlap_lt (by norm_num : (0 : ℝ) < 0.0001), hg.eventually_gt_atTop 0]
    with B hpick hblock htotal hpair hL
  intro S hS hmass
  rcases hpick S hS hmass with h | ⟨f, hf, hd⟩
  · exact h
  let Q := (B ^ 28).primesLE
  have hfA (i) (n) (hn : n ∈ f i) := hS n ((hf i).1 hn)
  have hc (i) := hblock (f i) (hfA i) (hf i).2
  have hQ : ρ[Q] < 1.001 * log (log B) := by
    simpa only [show (1 + 0.001 : ℝ) = 1.001 by norm_num] using htotal
  obtain ⟨t, ht, R, hRQ, hRi, hRm⟩ := choose_three hL hQ
    (fun i ↦ familyPrimes_subset (hfA i)) (fun i ↦ (hc i).1)
  have hm := triple_mass ht (fun i ↦ (hf i).2) hd
  refine ⟨t.biUnion f, biUnion_subset.mpr (fun i _ ↦ (hf i).1), hm.1, hm.2, ?_⟩
  intro W hmiss hdiam
  refine triple_common_multiple (B := B) (card_pos.mp (by omega)) hRQ hRi ?_ ?_ ?_
  · change 0 < log (log (B : ℝ)) at hL
    linarith
  · exact fun w hw z hz he ↦ hpair Q w z (fun p hp ↦ Nat.prime_of_mem_primesLE hp) he
      (hdiam w hw z hz)
  · intro i hi
    apply (hc i).2 W _ hdiam
    exact (card_le_card (filter_subset_filter _ (subset_biUnion_of_mem f hi))).trans hmiss

end MathlibExt.NumberTheory.CrootUnitFractions
