/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DivisorInDyadicInterval.Basic
import MathlibExt.NumberTheory.DivisorInDyadicInterval.Estimates
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds

/-!
# Upper bound for the dyadic divisor density

The density of the integers with a divisor in `(n,2n)` is at most a constant times
`(log n)^(-α) (log log n)^(-3/2)` for all sufficiently large `n`.
-/

namespace MathlibExt.NumberTheory.DivisorInDyadicInterval

open Finset Filter Asymptotics
open scoped Topology
open DivisorInDyadicIntervalErdosProblem446Wanted

/-! ### The largest prime power in a divisor -/

open scoped Classical in
/- One term of the union bound `dyadicDensity_le_sum`. -/
noncomputable def pivotTerm (n p j : ℕ) : ℝ :=
  ((p : ℝ) ^ j)⁻¹ * primeProdBelow p *
    ∑' a : Nat.smoothNumbers p,
      if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0

theorem pivotTerm_nonneg (n p j : ℕ) : 0 ≤ pivotTerm n p j := by
  classical
  unfold pivotTerm
  have := (primeProdBelow_pos p).le
  have : 0 ≤ ∑' a : Nat.smoothNumbers p,
      (if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0) :=
    tsum_nonneg fun a ↦ by split_ifs <;> positivity
  positivity

/- The terms `j = 1` of the union bound. -/
noncomputable def pivotOne (n : ℕ) : ℝ := ∑ p ∈ Nat.primesBelow (2 * n), pivotTerm n p 1

/- The terms `j ≥ 2` of the union bound. -/
noncomputable def pivotHigh (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesBelow (2 * n), ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)), pivotTerm n p j

theorem dyadicDensity_le_pivot (n : ℕ) : dyadicDensity n ≤ pivotOne n + pivotHigh n := by
  have h : dyadicDensity n ≤ ∑ p ∈ Nat.primesBelow (2 * n),
      ∑ j ∈ Finset.Icc 1 (Nat.log p (2 * n)), pivotTerm n p j := dyadicDensity_le_sum n
  refine h.trans ?_
  rw [pivotOne, pivotHigh, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have hsub : Finset.Icc 1 (Nat.log p (2 * n)) ⊆ insert 1 (Finset.Icc 2 (Nat.log p (2 * n))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_insert, Finset.mem_Icc]
    omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ pivotTerm_nonneg n p j).trans ?_
  rw [Finset.sum_insert (by simp)]

/- **Chebyshev on a dyadic cell**: `∑_{2^k < p ≤ 2^{k+1}} 1/(p log p) ≤ 16/(log 2 · (k+1)²)`. -/
theorem sum_primes_cell_le (k : ℕ) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹ ≤
      16 / Real.log 2 / ((k : ℝ) + 1) ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h : (Finset.Ioc (2 ^ 0) (2 ^ (0 + 1))).filter Nat.Prime = {2} := by decide
    rw [h, sum_singleton]
    norm_num
    have hi : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hl2
    rw [div_eq_mul_inv]
    have : (Real.log 2)⁻¹ * (1 / 2) ≤ 16 * (Real.log 2)⁻¹ := by nlinarith
    simpa [div_eq_mul_inv] using this
  · set S := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hS
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmem : ∀ p ∈ S, 2 ^ k < p ∧ p ≤ 2 ^ (k + 1) ∧ p.Prime := fun p hp ↦ by
      rw [hS, mem_filter, mem_Ioc] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
    have hlog : ∀ p ∈ S, (k : ℝ) * Real.log 2 ≤ Real.log p := fun p hp ↦ by
      have h1 : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast (hmem p hp).1.le
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have hterm : ∀ p ∈ S, ((p : ℝ) * Real.log p)⁻¹ ≤ ((2 : ℝ) ^ k * (k * Real.log 2))⁻¹ :=
      fun p hp ↦ by
        have h1 : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast (hmem p hp).1.le
        apply inv_anti₀ (by positivity)
        exact mul_le_mul h1 (hlog p hp) (by positivity) (by positivity)
    have hcard : (S.card : ℝ) * (k * Real.log 2) ≤ Real.log 4 * 2 ^ (k + 1) := by
      have h1 : (S.card : ℝ) * (k * Real.log 2) ≤ ∑ p ∈ S, Real.log p := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hlog
      have h2 : ∑ p ∈ S, Real.log p ≤ Chebyshev.theta ((2 : ℝ) ^ (k + 1)) := by
        rw [Chebyshev.theta]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ Real.log_natCast_nonneg p
        intro p hp
        obtain ⟨h1, h2, h3⟩ := hmem p hp
        rw [mem_filter, mem_Ioc]
        refine ⟨⟨h3.pos, ?_⟩, h3⟩
        have : ⌊((2 : ℝ) ^ (k + 1))⌋₊ = 2 ^ (k + 1) := by exact_mod_cast Nat.floor_natCast _
        rw [this]; exact h2
      have h3 := Chebyshev.theta_le_log4_mul_x (x := (2 : ℝ) ^ (k + 1)) (by positivity)
      linarith
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    calc ∑ p ∈ S, ((p : ℝ) * Real.log p)⁻¹ ≤ ∑ p ∈ S, ((2 : ℝ) ^ k * (k * Real.log 2))⁻¹ :=
          sum_le_sum hterm
      _ = S.card * ((2 : ℝ) ^ k * (k * Real.log 2))⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Real.log 4 * 2 ^ (k + 1) / (k * Real.log 2)) * ((2 : ℝ) ^ k * (k * Real.log 2))⁻¹ := by
          gcongr
          rw [le_div_iff₀ (by positivity)]; exact hcard
      _ = 4 / Real.log 2 / (k : ℝ) ^ 2 := by
          rw [hl4]; field_simp; ring
      _ ≤ 16 / Real.log 2 / ((k : ℝ) + 1) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
          have h4 : 0 < 4 / Real.log 2 := by positivity
          calc 4 / Real.log 2 * ((k : ℝ) + 1) ^ 2 ≤ 4 / Real.log 2 * (4 * (k : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left this h4.le
            _ = 16 / Real.log 2 * (k : ℝ) ^ 2 := by ring

/- **Few cells meet `ℒ(a)`.** If for every `k ∈ K` some `t ∈ ℒ(a)` lies in
`[c - (k+1) log 2, c - k log 2)`, then `|K| log 2 ≤ 3 L(a)`. -/
theorem card_cells_le (a : ℕ) (c : ℝ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, ∃ t ∈ fordSet a, c - (k + 1) * Real.log 2 ≤ t ∧ t < c - k * Real.log 2) :
    (K.card : ℝ) * Real.log 2 ≤ 3 * fordMeasure a := by
  classical
  set ℓ := Real.log 2 with hℓ
  have hl2 : 0 < ℓ := Real.log_pos one_lt_two
  set J : ℕ → Set ℝ := fun k ↦ Set.Ico (c - (k + 2) * ℓ) (c - (k - 1) * ℓ) with hJ
  have hmeasL : MeasurableSet (fordSet a) := by
    unfold fordSet
    exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
  -- each cell carries measure `ℓ` of `ℒ(a)` inside `J k`
  have hcell : ∀ k ∈ K, ENNReal.ofReal ℓ ≤ MeasureTheory.volume (fordSet a ∩ J k) := by
    intro k hk
    obtain ⟨t, ht, h1, h2⟩ := hK k hk
    simp only [fordSet, Set.mem_iUnion, Set.mem_Ico] at ht
    obtain ⟨d, hd, h3, h4⟩ := ht
    have hsub : Set.Ico (Real.log d - ℓ) (Real.log d) ⊆ fordSet a ∩ J k := by
      intro u hu
      rw [Set.mem_Ico] at hu
      refine ⟨?_, ?_⟩
      · simp only [fordSet, Set.mem_iUnion, Set.mem_Ico]; exact ⟨d, hd, hu.1, hu.2⟩
      · simp only [hJ, Set.mem_Ico]; constructor <;> nlinarith
    calc ENNReal.ofReal ℓ = MeasureTheory.volume (Set.Ico (Real.log d - ℓ) (Real.log d)) := by
          rw [Real.volume_Ico]; ring_nf
      _ ≤ _ := MeasureTheory.measure_mono hsub
  have hres : ∀ r : ℕ, ((K.filter (· % 3 = r)).card : ENNReal) * ENNReal.ofReal ℓ ≤
      MeasureTheory.volume (fordSet a) := by
    intro r
    set Kr := K.filter (· % 3 = r)
    have hdisj : (Kr : Set ℕ).PairwiseDisjoint (fun k ↦ fordSet a ∩ J k) := by
      intro k hk k' hk' hkk'
      rw [Function.onFun, Set.disjoint_left]
      rintro u ⟨-, hu⟩ ⟨-, hu'⟩
      simp only [Kr, Finset.mem_coe, Finset.mem_filter] at hk hk'
      simp only [hJ, Set.mem_Ico] at hu hu'
      have hmod : k % 3 = k' % 3 := hk.2.trans hk'.2.symm
      rcases lt_or_gt_of_ne hkk' with h | h
      · have : k + 3 ≤ k' := by omega
        have : (k : ℝ) + 3 ≤ k' := by exact_mod_cast this
        nlinarith
      · have : k' + 3 ≤ k := by omega
        have : (k' : ℝ) + 3 ≤ k := by exact_mod_cast this
        nlinarith
    calc ((Kr.card : ENNReal)) * ENNReal.ofReal ℓ = ∑ k ∈ Kr, ENNReal.ofReal ℓ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Kr, MeasureTheory.volume (fordSet a ∩ J k) :=
          sum_le_sum fun k hk ↦ hcell k (mem_filter.mp hk).1
      _ = MeasureTheory.volume (⋃ k ∈ Kr, fordSet a ∩ J k) :=
          (MeasureTheory.measure_biUnion_finset hdisj fun k _ ↦ hmeasL.inter measurableSet_Ico).symm
      _ ≤ MeasureTheory.volume (fordSet a) :=
          MeasureTheory.measure_mono (Set.iUnion₂_subset fun k _ ↦ Set.inter_subset_left)
  have hsplit : K.card ≤ (K.filter (· % 3 = 0)).card + (K.filter (· % 3 = 1)).card +
      (K.filter (· % 3 = 2)).card := by
    calc K.card ≤ (K.filter (· % 3 = 0) ∪ K.filter (· % 3 = 1) ∪ K.filter (· % 3 = 2)).card := by
          refine card_le_card fun k hk ↦ ?_
          rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
            simp [hk, h]
      _ ≤ _ := (card_union_le _ _).trans (by gcongr; exact card_union_le _ _)
  have hfin := volume_fordSet_lt_top a
  have hreal : ∀ r : ℕ, ((K.filter (· % 3 = r)).card : ℝ) * ℓ ≤ fordMeasure a := by
    intro r
    have h := ENNReal.toReal_mono hfin.ne (hres r)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hl2.le] at h
    simpa [fordMeasure] using h
  have := hreal 0
  have := hreal 1
  have := hreal 2
  have hsplit' : (K.card : ℝ) ≤ (K.filter (· % 3 = 0)).card + (K.filter (· % 3 = 1)).card +
      (K.filter (· % 3 = 2)).card := by exact_mod_cast hsplit
  nlinarith

/- The largest prime factor of `a` (`0` for `a = 1`). -/
def largestPrimeFactor (a : ℕ) : ℕ := a.primeFactors.sup id

/- The weight `log² max(P⁺(a), n/a, 2)` in the bound for the terms `j = 1`. -/
noncomputable def fordWeight (n a : ℕ) : ℝ :=
  Real.log (max (max (largestPrimeFactor a : ℝ) ((n : ℝ) / a)) 2) ^ 2

theorem largestPrimeFactor_lt {a p : ℕ} (hp : 0 < p) (ha : a ∈ Nat.smoothNumbers p) :
    largestPrimeFactor a < p := by
  unfold largestPrimeFactor
  rw [Finset.sup_lt_iff hp]
  intro q hq
  exact (Nat.mem_smoothNumbers'.mp ha) q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq)

open scoped Classical in
/- **The prime sum for one `a`.** The primes `p > P⁺(a)`, `p < 2n`, with `log (n/p) ∈ ℒ(a)`
satisfy `∑ ∏_{q<p}(1-1/q)/p ≤ 48 L(a) / log² max(P⁺(a), n/a, 2)`. -/
theorem sum_pivotOne_le (n a : ℕ) (ha : a ≠ 0) :
    ∑ p ∈ (Nat.primesBelow (2 * n)).filter (fun p ↦ a ∈ Nat.smoothNumbers p),
      (if Real.log n - Real.log p ∈ fordSet a then primeProdBelow p * (p : ℝ)⁻¹ else 0) ≤
      48 * fordMeasure a / fordWeight n a := by
  set ℓ := Real.log 2 with hℓ
  have hl2 : 0 < ℓ := Real.log_pos one_lt_two
  set X : ℝ := max (max (largestPrimeFactor a : ℝ) ((n : ℝ) / a)) 2 with hX
  have hX2 : (2 : ℝ) ≤ X := le_max_right _ _
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hw : fordWeight n a = Real.log X ^ 2 := rfl
  set Q := ((Nat.primesBelow (2 * n)).filter (fun p ↦ a ∈ Nat.smoothNumbers p)).filter
    (fun p : ℕ ↦ Real.log n - Real.log p ∈ fordSet a) with hQ
  have hmemQ : ∀ p ∈ Q, p.Prime ∧ a ∈ Nat.smoothNumbers p ∧
      Real.log n - Real.log p ∈ fordSet a := by
    intro p hp
    rw [hQ, mem_filter, mem_filter] at hp
    exact ⟨Nat.prime_of_mem_primesBelow hp.1.1, hp.1.2, hp.2⟩
  -- every prime of `Q` is at least `X`
  have hXp : ∀ p ∈ Q, X ≤ p := by
    intro p hp
    obtain ⟨hpp, hsm, hcond⟩ := hmemQ p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    refine max_le (max_le ?_ ?_) (by exact_mod_cast hpp.two_le)
    · exact_mod_cast (largestPrimeFactor_lt hpp.pos hsm).le
    · have h1 := (fordSet_subset a hcond).2
      have ha0 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      rw [div_le_iff₀ ha0]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, Nat.cast_zero]; positivity
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have : Real.log n < Real.log (p * a) := by
          rw [Real.log_mul hp0.ne' ha0.ne']; linarith
        exact ((Real.log_lt_log_iff hn0 (by positivity)).mp this).le
  have hsum1 : ∑ p ∈ (Nat.primesBelow (2 * n)).filter (fun p ↦ a ∈ Nat.smoothNumbers p),
      (if Real.log n - Real.log p ∈ fordSet a then primeProdBelow p * (p : ℝ)⁻¹ else 0) =
      ∑ p ∈ Q, primeProdBelow p * (p : ℝ)⁻¹ := by
    rw [hQ]; exact (Finset.sum_filter _ _).symm
  rw [hsum1]
  have hsum2 : ∑ p ∈ Q, primeProdBelow p * (p : ℝ)⁻¹ ≤ ∑ p ∈ Q, ((p : ℝ) * Real.log p)⁻¹ := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpp, -, -⟩ := hmemQ p hp
    have h1 := primeProdBelow_le_inv_log hpp.two_le
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
    rw [mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using h1) (by positivity)
  set f : ℕ → ℕ := fun p ↦ Nat.log 2 (p - 1) with hf
  have hcellp : ∀ p ∈ Q, 2 ^ f p < p ∧ p ≤ 2 ^ (f p + 1) := by
    intro p hp
    obtain ⟨hpp, -, -⟩ := hmemQ p hp
    have h1 : p - 1 ≠ 0 := by have := hpp.two_le; omega
    have h2 : 2 ^ Nat.log 2 (p - 1) ≤ p - 1 := Nat.pow_log_le_self 2 h1
    have h3 : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    change 2 ^ Nat.log 2 (p - 1) < p ∧ p ≤ 2 ^ (Nat.log 2 (p - 1) + 1)
    constructor <;> omega
  set K := Q.image f with hK
  have hsum3 : ∑ p ∈ Q, ((p : ℝ) * Real.log p)⁻¹ =
      ∑ k ∈ K, ∑ p ∈ Q.filter (fun p ↦ f p = k), ((p : ℝ) * Real.log p)⁻¹ :=
    (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ mem_image_of_mem f hp) _).symm
  have hcell : ∀ k ∈ K, ∑ p ∈ Q.filter (fun p ↦ f p = k), ((p : ℝ) * Real.log p)⁻¹ ≤
      16 * ℓ / Real.log X ^ 2 := by
    intro k hk
    have h1 : ∑ p ∈ Q.filter (fun p ↦ f p = k), ((p : ℝ) * Real.log p)⁻¹ ≤
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦ ?_
      · intro p hp
        rw [mem_filter] at hp
        obtain ⟨h2, h3⟩ := hcellp p hp.1
        rw [hp.2] at h2 h3
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2, h3⟩, (hmemQ p hp.1).1⟩
      · have hpp := (mem_filter.mp hp).2
        have : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
        positivity
    have h2 := sum_primes_cell_le k
    obtain ⟨p, hpQ, hpk⟩ := mem_image.mp hk
    have h3 : Real.log X ≤ ((k : ℝ) + 1) * ℓ := by
      have h4 : X ≤ (2 : ℝ) ^ (k + 1) := by
        have := (hcellp p hpQ).2
        rw [hpk] at this
        exact (hXp p hpQ).trans (by exact_mod_cast this)
      have := Real.log_le_log (by linarith) h4
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have h5 : 16 / ℓ / ((k : ℝ) + 1) ^ 2 ≤ 16 * ℓ / Real.log X ^ 2 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : Real.log X ^ 2 ≤ (((k : ℝ) + 1) * ℓ) ^ 2 := by
        exact pow_le_pow_left₀ hlX.le h3 2
      nlinarith
    linarith
  have hK : (K.card : ℝ) * ℓ ≤ 3 * fordMeasure a := by
    refine card_cells_le a (Real.log n) K fun k hk ↦ ?_
    obtain ⟨p, hpQ, hpk⟩ := mem_image.mp hk
    obtain ⟨hpp, -, hcond⟩ := hmemQ p hpQ
    obtain ⟨h1, h2⟩ := hcellp p hpQ
    rw [hpk] at h1 h2
    refine ⟨_, hcond, ?_, ?_⟩
    · have : Real.log p ≤ ((k : ℝ) + 1) * ℓ := by
        have := Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast h2 :
          (p : ℝ) ≤ (2 : ℝ) ^ (k + 1))
        rw [Real.log_pow] at this; push_cast at this; linarith
      linarith
    · have : (k : ℝ) * ℓ < Real.log p := by
        have := Real.log_lt_log (by positivity) (by exact_mod_cast h1 :
          (2 : ℝ) ^ k < (p : ℝ))
        rw [Real.log_pow] at this; linarith
      linarith
  rw [hw]
  calc ∑ p ∈ Q, primeProdBelow p * (p : ℝ)⁻¹ ≤ ∑ p ∈ Q, ((p : ℝ) * Real.log p)⁻¹ := hsum2
    _ = _ := hsum3
    _ ≤ ∑ k ∈ K, 16 * ℓ / Real.log X ^ 2 := sum_le_sum hcell
    _ = K.card * ℓ * (16 / Real.log X ^ 2) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 3 * fordMeasure a * (16 / Real.log X ^ 2) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 48 * fordMeasure a / Real.log X ^ 2 := by ring

/- `∑_{a t-smooth} τ(a)/a` converges. -/
theorem summable_card_divisors_div (t : ℕ) :
    Summable (fun a : Nat.smoothNumbers t ↦ (((a : ℕ).divisors.card : ℝ) / (a : ℕ))) := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun a : ℕ ↦ ((a.divisors.card : ℝ) / a)) (by simp) (fun {m n} hmn ↦ by
      rw [Nat.Coprime.card_divisors_mul hmn]
      push_cast
      rw [mul_div_mul_comm]) (fun {p} hp ↦ by
      have hr : ‖((p : ℝ))⁻¹‖ < 1 := by
        rw [norm_inv, Real.norm_natCast]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        (summable_geometric_of_norm_lt_one hr)
      refine (h1.congr fun k ↦ ?_)
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      rw [Real.norm_of_nonneg (by positivity)]
      push_cast
      rw [inv_pow]
      ring) t).1
  exact h.of_norm

theorem fordWeight_ge (n a : ℕ) : Real.log 2 ^ 2 ≤ fordWeight n a := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold fordWeight
  have h : Real.log 2 ≤ Real.log (max (max (largestPrimeFactor a : ℝ) ((n : ℝ) / a)) 2) :=
    Real.log_le_log (by norm_num) (le_max_right _ _)
  exact pow_le_pow_left₀ hl2.le h 2

theorem summable_fordMeasure_div_weight (n t : ℕ) :
    Summable (fun a : Nat.smoothNumbers t ↦ fordMeasure a / ((a : ℕ) * fordWeight n a)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ((summable_card_divisors_div t).mul_left (Real.log 2)⁻¹).of_nonneg_of_le
    (fun a ↦ ?_) (fun a ↦ ?_)
  · exact div_nonneg (fordMeasure_nonneg a) (mul_nonneg (Nat.cast_nonneg _)
      (le_trans (by positivity) (fordWeight_ge n a)))
  · have ha : (0 : ℝ) < (a : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers a.2)
    have hw := fordWeight_ge n a
    have hL := fordMeasure_le_card_mul_log_two a
    have hL0 := fordMeasure_nonneg a
    rw [div_le_iff₀ (mul_pos ha (lt_of_lt_of_le (by positivity) hw))]
    calc fordMeasure a ≤ ((a : ℕ).divisors.card : ℝ) * Real.log 2 := hL
      _ = (Real.log 2)⁻¹ * (((a : ℕ).divisors.card : ℝ) / (a : ℕ)) *
          ((a : ℕ) * Real.log 2 ^ 2) := by field_simp
      _ ≤ _ := by gcongr

/- **The terms `j = 1`, through `L(a)`.** For fixed `a`, the primes `p > P⁺(a)` with
`log (n/p) ∈ ℒ(a)` satisfy `p > n/a` and lie in at most `3 L(a)/log 2` dyadic intervals, each
contributing `O(1/log² p)` to `∑ 1/(p log p)` (Chebyshev), while `∏_{q<p}(1-1/q) ≤ 1/log p`. -/
theorem pivotOne_le_tsum : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → pivotOne n ≤
    C * ∑' a : Nat.smoothNumbers (2 * n), fordMeasure a / ((a : ℕ) * fordWeight n a) := by
  classical
  refine ⟨48, by norm_num, fun n hn ↦ ?_⟩
  set c : ℕ → ℝ := fun p ↦ ((p : ℝ) ^ 1)⁻¹ * primeProdBelow p with hc
  set I : ℕ → ℕ → ℝ := fun p ↦ (Nat.smoothNumbers p).indicator
    (fun a : ℕ ↦ if Real.log n - ((1 : ℕ) : ℝ) * Real.log p ∈ fordSet a then (a : ℝ)⁻¹ else 0)
    with hI
  set H : ℕ → ℝ := (Nat.smoothNumbers (2 * n)).indicator
    (fun a : ℕ ↦ fordMeasure a / ((a : ℝ) * fordWeight n a)) with hH
  have hSI : ∀ p, Summable (I p) := by
    intro p
    rw [hI, ← summable_subtype_iff_indicator]
    refine (summable_inv_smoothNumbers p).of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_)
    · simp only [Function.comp]; split_ifs <;> positivity
    · simp only [Function.comp]; split_ifs <;> simp
  have hSH : Summable H := by
    rw [hH, ← summable_subtype_iff_indicator]
    exact summable_fordMeasure_div_weight n (2 * n)
  have hpiv : pivotOne n = ∑' a : ℕ, ∑ p ∈ Nat.primesBelow (2 * n), c p * I p a := by
    rw [Summable.tsum_finsetSum fun p _ ↦ (hSI p).mul_left (c p), pivotOne]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [tsum_mul_left, pivotTerm, hI, ← _root_.tsum_subtype]
  have hRHS : ∑' a : Nat.smoothNumbers (2 * n), fordMeasure a / ((a : ℕ) * fordWeight n a) =
      ∑' a : ℕ, H a := by
    rw [hH, ← _root_.tsum_subtype]
  rw [hpiv, hRHS, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun a ↦ ?_) (summable_sum fun p _ ↦ (hSI p).mul_left _)
    (hSH.mul_left _)
  by_cases ha : a ∈ Nat.smoothNumbers (2 * n)
  · have ha0 : a ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers ha
    have hapos : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have key := sum_pivotOne_le n a ha0
    have h1 : ∑ p ∈ Nat.primesBelow (2 * n), c p * I p a = (a : ℝ)⁻¹ *
        ∑ p ∈ (Nat.primesBelow (2 * n)).filter (fun p ↦ a ∈ Nat.smoothNumbers p),
          (if Real.log n - Real.log p ∈ fordSet a then primeProdBelow p * (p : ℝ)⁻¹ else 0) := by
      rw [Finset.sum_filter, mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      simp only [hc, hI, Set.indicator, Nat.cast_one, one_mul, pow_one]
      split_ifs <;> ring
    rw [h1, hH, Set.indicator_of_mem ha]
    calc (a : ℝ)⁻¹ * _ ≤ (a : ℝ)⁻¹ * (48 * fordMeasure a / fordWeight n a) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 48 * (fordMeasure a / ((a : ℝ) * fordWeight n a)) := by
          have := fordWeight_ge n a
          have : 0 < fordWeight n a := lt_of_lt_of_le (by positivity) this
          field_simp
  · have hzero : ∀ p ∈ Nat.primesBelow (2 * n), I p a = 0 := by
      intro p hp
      simp only [hI]
      rw [Set.indicator_of_notMem]
      intro hap
      exact ha (Nat.smoothNumbers_mono (Nat.lt_of_mem_primesBelow hp).le hap)
    rw [sum_eq_zero fun p hp ↦ by rw [hzero p hp, mul_zero], hH, Set.indicator_of_notMem ha,
      mul_zero]

/-! ### Logarithmic weights -/

theorem fordExponent_lt_one : fordExponent < 1 := by
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have he : Real.exp (-1) < Real.log 2 := by
    have : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    linarith
  have hl : -1 < Real.log (Real.log 2) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact he
  unfold fordExponent
  have : 0 < (1 + Real.log (Real.log 2)) / Real.log 2 := div_pos (by linarith) (by linarith)
  linarith

theorem inv_log_le_fordBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    1 / Real.log n ≤ C * fordBound n := by
  have hα : 0 < 1 - fordExponent := by linarith [fordExponent_lt_one]
  have ho := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) hα).bound one_pos
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [hlog.eventually ho, hlog.eventually_gt_atTop 1] with n hn h1
  have h0 : 0 < Real.log n := by linarith
  have hll : 0 < Real.log (Real.log n) := Real.log_pos h1
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hll.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] at hn
  rw [one_mul]
  unfold fordBound
  have hpos : 0 < Real.log n ^ fordExponent * Real.log (Real.log n) ^ (3 / 2 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos hll _)
  rw [one_div_le_one_div h0 hpos]
  calc Real.log n ^ fordExponent * Real.log (Real.log n) ^ (3 / 2 : ℝ)
      ≤ Real.log n ^ fordExponent * Real.log n ^ (1 - fordExponent) :=
        mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg h0.le _)
    _ = Real.log n := by
        rw [← Real.rpow_add h0, add_sub_cancel, Real.rpow_one]

/- The weight of the prime `q` in the large-`a` part of `tsum_fordWeight_le`. -/
noncomputable def primeWeight (n q : ℕ) : ℝ :=
  Real.log ((q : ℝ) + 1) ^ (2 - fordExponent) *
    Real.log (Real.log ((q : ℝ) + 1)) ^ (-(3 / 2 : ℝ)) *
    Real.exp (-(Real.log n / (4 * Real.log ((q : ℝ) + 1)))) / (q * Real.log q ^ 2)

/- Chebyshev on a dyadic cell: `∑_{2^k < p ≤ 2^{k+1}} 1/p ≤ 16/(k+1)`. -/
theorem sum_inv_primes_cell_le (k : ℕ) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹ ≤ 16 / ((k : ℝ) + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := sum_primes_cell_le k
  have h2 : ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
        ((k : ℝ) + 1) * Real.log 2 * ((p : ℝ) * Real.log p)⁻¹ := by
    refine sum_le_sum fun p hp ↦ ?_
    rw [mem_filter, mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.2.one_lt)
    have hle : Real.log p ≤ ((k : ℝ) + 1) * Real.log 2 := by
      have := Real.log_le_log hp0 (by exact_mod_cast hp.1.2 : (p : ℝ) ≤ (2 : ℝ) ^ (k + 1))
      rw [Real.log_pow] at this; push_cast at this; linarith
    rw [mul_inv, ← mul_assoc]
    calc (p : ℝ)⁻¹ = Real.log p * (p : ℝ)⁻¹ * (Real.log p)⁻¹ := by field_simp
      _ ≤ ((k : ℝ) + 1) * Real.log 2 * (p : ℝ)⁻¹ * (Real.log p)⁻¹ := by gcongr
  rw [← mul_sum] at h2
  calc _ ≤ ((k : ℝ) + 1) * Real.log 2 *
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, ((p : ℝ) * Real.log p)⁻¹ := h2
    _ ≤ ((k : ℝ) + 1) * Real.log 2 * (16 / Real.log 2 / ((k : ℝ) + 1) ^ 2) := by gcongr
    _ = 16 / ((k : ℝ) + 1) := by field_simp

/- `∑_{q<2n} exp(-log n/(8 log(q+1)))/q ≤ 768`. -/
theorem sum_exp_div_primes_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ q ∈ Nat.primesBelow (2 * n),
      Real.exp (-(Real.log n / (8 * Real.log ((q : ℝ) + 1)))) / q ≤ 768 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hLpos : 0 < Real.log n := lt_of_lt_of_le hl2 hL
  set K := Nat.log 2 (2 * n) with hK
  set f : ℕ → ℕ := fun q ↦ Nat.log 2 (q - 1) with hf
  have hmaps : ∀ q ∈ Nat.primesBelow (2 * n), f q ∈ Finset.range (K + 1) := by
    intro q hq
    have := Nat.lt_of_mem_primesBelow hq
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcell : ∀ k, ∑ q ∈ (Nat.primesBelow (2 * n)).filter (fun q ↦ f q = k),
      Real.exp (-(Real.log n / (8 * Real.log ((q : ℝ) + 1)))) / q ≤
      128 * Real.log 2 * ((k : ℝ) + 2) / (((k : ℝ) + 1) * Real.log n) := by
    intro k
    have hmem : ∀ q ∈ (Nat.primesBelow (2 * n)).filter (fun q ↦ f q = k),
        q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime := by
      intro q hq
      rw [mem_filter] at hq
      have hqp := Nat.prime_of_mem_primesBelow hq.1
      have h1 : q - 1 ≠ 0 := by have := hqp.two_le; omega
      have h2 : 2 ^ Nat.log 2 (q - 1) ≤ q - 1 := Nat.pow_log_le_self 2 h1
      have h3 : q - 1 < 2 ^ (Nat.log 2 (q - 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have hk : Nat.log 2 (q - 1) = k := hq.2
      rw [hk] at h2 h3
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hqp⟩
    have hexp : ∀ q ∈ (Nat.primesBelow (2 * n)).filter (fun q ↦ f q = k),
        Real.exp (-(Real.log n / (8 * Real.log ((q : ℝ) + 1)))) ≤
        8 * ((k : ℝ) + 2) * Real.log 2 / Real.log n := by
      intro q hq
      have hq' := hmem q hq
      rw [mem_filter, mem_Ioc] at hq'
      have hq1 : (1 : ℝ) < (q : ℝ) + 1 := by
        have : (0 : ℝ) < q := by exact_mod_cast hq'.2.pos
        linarith
      have hlq : 0 < Real.log ((q : ℝ) + 1) := Real.log_pos hq1
      have hlq2 : Real.log ((q : ℝ) + 1) ≤ ((k : ℝ) + 2) * Real.log 2 := by
        have h4 : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 2) := by
          have : q + 1 ≤ 2 ^ (k + 2) := by
            have := hq'.1.2; rw [pow_succ 2 (k + 1)]; omega
          exact_mod_cast this
        have := Real.log_le_log (by linarith) h4
        rw [Real.log_pow] at this; push_cast at this; linarith
      have hx : 0 < Real.log n / (8 * Real.log ((q : ℝ) + 1)) := by positivity
      calc Real.exp (-(Real.log n / (8 * Real.log ((q : ℝ) + 1)))) ≤
          1 / (Real.log n / (8 * Real.log ((q : ℝ) + 1))) := by
            rw [Real.exp_neg, ← one_div]
            apply one_div_le_one_div_of_le hx
            linarith [Real.add_one_le_exp (Real.log n / (8 * Real.log ((q : ℝ) + 1)))]
        _ = 8 * Real.log ((q : ℝ) + 1) / Real.log n := by field_simp
        _ ≤ 8 * ((k : ℝ) + 2) * Real.log 2 / Real.log n :=
            div_le_div_of_nonneg_right (by linarith) hLpos.le
    calc ∑ q ∈ (Nat.primesBelow (2 * n)).filter (fun q ↦ f q = k),
        Real.exp (-(Real.log n / (8 * Real.log ((q : ℝ) + 1)))) / q ≤
        ∑ q ∈ (Nat.primesBelow (2 * n)).filter (fun q ↦ f q = k),
          8 * ((k : ℝ) + 2) * Real.log 2 / Real.log n * (q : ℝ)⁻¹ := by
          refine sum_le_sum fun q hq ↦ ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hexp q hq) (by positivity)
      _ = 8 * ((k : ℝ) + 2) * Real.log 2 / Real.log n *
          ∑ q ∈ (Nat.primesBelow (2 * n)).filter (fun q ↦ f q = k), (q : ℝ)⁻¹ := by
          rw [mul_sum]
      _ ≤ 8 * ((k : ℝ) + 2) * Real.log 2 / Real.log n *
          ∑ q ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (q : ℝ)⁻¹ := by
          exact mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hmem fun q _ _ ↦ by positivity) (by positivity)
      _ ≤ 8 * ((k : ℝ) + 2) * Real.log 2 / Real.log n * (16 / ((k : ℝ) + 1)) := by
          gcongr; exact sum_inv_primes_cell_le k
      _ = 128 * Real.log 2 * ((k : ℝ) + 2) / (((k : ℝ) + 1) * Real.log n) := by
          field_simp; ring
  have hK' : (K : ℝ) + 1 ≤ 3 * Real.log n / Real.log 2 := by
    have h1 : (K : ℝ) * Real.log 2 ≤ Real.log (2 * n) := by
      have h2 : ((2 : ℝ) ^ K) ≤ 2 * n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow] at this
    rw [Real.log_mul (by norm_num) hn0.ne'] at h1
    rw [le_div_iff₀ hl2]
    have h3 : ((K : ℝ) + 1) * Real.log 2 = (K : ℝ) * Real.log 2 + Real.log 2 := by ring
    rw [h3]
    linarith
  calc _ ≤ ∑ k ∈ Finset.range (K + 1),
        128 * Real.log 2 * ((k : ℝ) + 2) / (((k : ℝ) + 1) * Real.log n) :=
        sum_le_sum fun k _ ↦ hcell k
    _ ≤ ∑ k ∈ Finset.range (K + 1), 256 * Real.log 2 / Real.log n := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [div_le_div_iff₀ (by positivity) hLpos]
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have : ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by linarith
        calc 128 * Real.log 2 * ((k : ℝ) + 2) * Real.log n ≤
            128 * Real.log 2 * (2 * ((k : ℝ) + 1)) * Real.log n := by gcongr
          _ = 256 * Real.log 2 * (((k : ℝ) + 1) * Real.log n) := by ring
    _ = ((K : ℝ) + 1) * (256 * Real.log 2 / Real.log n) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 3 * Real.log n / Real.log 2 * (256 * Real.log 2 / Real.log n) := by gcongr
    _ = 768 := by field_simp; ring

theorem rpow_mul_exp_le {v α : ℝ} (hv : 0 ≤ v) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    v ^ α * Real.exp (-(v / 4)) ≤ 8 * Real.exp (-(v / 8)) := by
  have h1 : v ^ α ≤ 1 + v := by
    rcases le_or_gt v 1 with h | h
    · linarith [Real.rpow_le_one hv h hα0]
    · have := Real.rpow_le_rpow_of_exponent_le h.le hα1
      rw [Real.rpow_one] at this; linarith
  have h2 : 1 + v ≤ 8 * Real.exp (v / 8) := by linarith [Real.add_one_le_exp (v / 8)]
  have h3 : Real.exp (v / 8) * Real.exp (-(v / 4)) = Real.exp (-(v / 8)) := by
    rw [← Real.exp_add]; ring_nf
  calc v ^ α * Real.exp (-(v / 4)) ≤ 8 * Real.exp (v / 8) * Real.exp (-(v / 4)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = 8 * Real.exp (-(v / 8)) := by rw [mul_assoc, h3]

theorem fordExponent_nonneg : 0 ≤ fordExponent := by
  unfold fordExponent
  have h1 : Real.log (Real.log 2) ≤ Real.log 2 - 1 :=
    Real.log_le_sub_one_of_pos (Real.log_pos one_lt_two)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [sub_nonneg, div_le_one h2]
  linarith

/- **The prime sum of the large-`a` part**: `∑_{q<2n} primeWeight n q = O(fordBound n)`, an
estimate of Chebyshev–Mertens type (cells `q ∈ (2^k, 2^{k+1}]` carry `∑ 1/q ≤ C/(k+1)`; the factor
`exp (-log n/(4 log q))` makes the cells with `log q ≤ log n/(8 log log n)` negligible). -/
theorem sum_primeWeight_le : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∑ q ∈ Nat.primesBelow (2 * n), primeWeight n q ≤ C * fordBound n := by
  obtain ⟨C₃, hC₃, h₃⟩ := inv_log_le_fordBound
  have hl3 : 0 < Real.log (Real.log 3) := Real.log_pos (by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith)
  set KB := Real.log (Real.log 3) ^ (-(3 / 2 : ℝ)) with hKB
  have hKB0 : 0 ≤ KB := Real.rpow_nonneg hl3.le _
  have hα0 := fordExponent_nonneg
  have hα1 := fordExponent_lt_one
  refine ⟨12 * KB * C₃ + 96 * 768, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ x : ℝ in atTop, 8 * Real.log x ≤ Real.sqrt x := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le),
      Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hx
    linarith
  filter_upwards [h₃, hlog.eventually hev, hlog.eventually_gt_atTop (Real.exp 1),
    eventually_ge_atTop 3] with n hn3 hsq he hn
  set L := Real.log n with hL
  have hL1 : 1 < L := lt_trans (by linarith [Real.add_one_le_exp 1]) he
  have hLL : 1 < Real.log L := by rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set S := Nat.primesBelow (2 * n) with hS
  have hF : fordBound n = L ^ (-fordExponent) * Real.log L ^ (-(3 / 2 : ℝ)) := by
    unfold fordBound
    rw [← hL, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), ← mul_inv, one_div]
  have hF0 : 0 ≤ fordBound n := by
    rw [hF]; exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  -- facts on `u = log (q+1)`
  have hu : ∀ q ∈ S, 1 < Real.log ((q : ℝ) + 1) ∧
      Real.log ((q : ℝ) + 1) ≤ 2 * Real.log q := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesBelow hq).two_le
    refine ⟨?_, ?_⟩
    · rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    · have h1 : (q : ℝ) + 1 ≤ (q : ℝ) ^ 2 := by nlinarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
  -- the per-prime bounds
  have hP : ∀ q ∈ S, primeWeight n q ≤
      4 * KB / (L ^ 2 * q) +
        96 * fordBound n * (Real.exp (-(L / (8 * Real.log ((q : ℝ) + 1)))) / q) := by
    intro q hq
    obtain ⟨hu1, hu2⟩ := hu q hq
    set u := Real.log ((q : ℝ) + 1) with hudef
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesBelow hq).two_le
    have hq0 : (0 : ℝ) < q := by linarith
    have hlq : 0 < Real.log q := Real.log_pos (by linarith)
    have hu0 : 0 < u := by linarith
    have hA : u ^ (2 - fordExponent) / Real.log q ^ 2 ≤ 4 * u ^ (-fordExponent) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : u ^ (2 - fordExponent) = u ^ (2 : ℝ) * u ^ (-fordExponent) := by
        rw [← Real.rpow_add hu0]; ring_nf
      rw [h1, Real.rpow_two]
      have h2 : u ^ 2 ≤ 4 * Real.log q ^ 2 := by nlinarith
      have h3 : 0 ≤ u ^ (-fordExponent) := Real.rpow_nonneg hu0.le _
      nlinarith
    have hpw : primeWeight n q = (u ^ (2 - fordExponent) / Real.log q ^ 2) *
        Real.log u ^ (-(3 / 2 : ℝ)) * Real.exp (-(L / (4 * u))) / q := by
      unfold primeWeight; rw [← hL, ← hudef]; field_simp
    have hlu : 0 < Real.log u := Real.log_pos hu1
    have hE0 : 0 ≤ Real.exp (-(L / (4 * u))) := (Real.exp_pos _).le
    rcases le_or_gt (8 * Real.log L * u) L with hsmall | hbig
    · -- small `u`: the exponential is at most `L^{-2}`
      have hE : Real.exp (-(L / (4 * u))) ≤ 1 / L ^ 2 := by
        have h1 : 2 * Real.log L ≤ L / (4 * u) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        calc Real.exp (-(L / (4 * u))) ≤ Real.exp (-(2 * Real.log L)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = 1 / L ^ 2 := by
              rw [Real.exp_neg, show 2 * Real.log L = Real.log L * 2 by ring, Real.exp_mul,
                Real.exp_log (by linarith)]
              norm_num
      have hB : Real.log u ^ (-(3 / 2 : ℝ)) ≤ KB := by
        rw [hKB]
        refine Real.rpow_le_rpow_of_nonpos hl3 (Real.log_le_log (Real.log_pos (by norm_num))
          ?_) (by norm_num)
        rw [hudef]; exact Real.log_le_log (by norm_num) (by linarith)
      have hA' : u ^ (2 - fordExponent) / Real.log q ^ 2 ≤ 4 := by
        refine hA.trans ?_
        have : u ^ (-fordExponent) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by linarith)
        linarith
      have hsecond : 0 ≤
          96 * fordBound n * (Real.exp (-(L / (8 * Real.log ((q : ℝ) + 1)))) / q) := by
        positivity
      rw [hpw]
      have h1 : (u ^ (2 - fordExponent) / Real.log q ^ 2) * Real.log u ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(L / (4 * u))) ≤ 4 * KB * (1 / L ^ 2) := by
        have hA0 : 0 ≤ u ^ (2 - fordExponent) / Real.log q ^ 2 :=
          div_nonneg (Real.rpow_nonneg hu0.le _) (sq_nonneg _)
        have hB0 : 0 ≤ Real.log u ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hlu.le _
        calc _ ≤ 4 * KB * Real.exp (-(L / (4 * u))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hA' hB hB0 (by norm_num)) hE0
          _ ≤ 4 * KB * (1 / L ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
      calc _ ≤ 4 * KB * (1 / L ^ 2) / q := div_le_div_of_nonneg_right h1 hq0.le
        _ = 4 * KB / (L ^ 2 * q) := by field_simp
        _ ≤ _ := le_add_of_nonneg_right hsecond
    · -- large `u`: `log u ≥ (log L)/2`
      have hlogu : Real.log L / 2 ≤ Real.log u := by
        have h1 : Real.sqrt L ≤ L / (8 * Real.log L) := by
          rw [le_div_iff₀ (by positivity)]
          have h2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
          nlinarith [Real.sqrt_nonneg L]
        have h3 : L / (8 * Real.log L) < u := by rw [div_lt_iff₀ (by positivity)]; linarith
        have h4 : Real.log (Real.sqrt L) ≤ Real.log u :=
          Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (by linarith)
        rw [Real.log_sqrt (by linarith)] at h4
        exact h4
      have hB : Real.log u ^ (-(3 / 2 : ℝ)) ≤ 3 * Real.log L ^ (-(3 / 2 : ℝ)) := by
        have hLL0 : (0 : ℝ) ≤ Real.log L := le_of_lt (lt_trans zero_lt_one hLL)
        have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_one, ← Real.sqrt_eq_rpow]
          have : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith
        calc Real.log u ^ (-(3 / 2 : ℝ)) ≤ (Real.log L / 2) ^ (-(3 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hlogu (by norm_num)
          _ = Real.log L ^ (-(3 / 2 : ℝ)) * (2⁻¹ : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow hLL0 (by norm_num)]
          _ = Real.log L ^ (-(3 / 2 : ℝ)) * 2 ^ (3 / 2 : ℝ) := by
              rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
          _ ≤ 3 * Real.log L ^ (-(3 / 2 : ℝ)) := by
              have := Real.rpow_nonneg hLL0 (-(3 / 2 : ℝ))
              nlinarith
      have hE : u ^ (-fordExponent) * Real.exp (-(L / (4 * u))) ≤
          8 * L ^ (-fordExponent) * Real.exp (-(L / (8 * u))) := by
        have hv : 0 ≤ L / u := by positivity
        have h1 := rpow_mul_exp_le hv hα0 hα1.le
        have h2 : u ^ (-fordExponent) = L ^ (-fordExponent) * (L / u) ^ fordExponent := by
          rw [Real.div_rpow (by linarith) hu0.le, Real.rpow_neg hu0.le,
            Real.rpow_neg (by linarith : (0 : ℝ) ≤ L)]
          have : 0 < L ^ fordExponent := Real.rpow_pos_of_pos (by linarith) _
          field_simp
        rw [h2]
        have h3 : L / u / 4 = L / (4 * u) := by ring
        have h4 : L / u / 8 = L / (8 * u) := by ring
        rw [h3, h4] at h1
        have h5 : 0 ≤ L ^ (-fordExponent) := Real.rpow_nonneg (by linarith) _
        calc L ^ (-fordExponent) * (L / u) ^ fordExponent * Real.exp (-(L / (4 * u))) =
            L ^ (-fordExponent) * ((L / u) ^ fordExponent * Real.exp (-(L / (4 * u)))) := by ring
          _ ≤ L ^ (-fordExponent) * (8 * Real.exp (-(L / (8 * u)))) :=
              mul_le_mul_of_nonneg_left h1 h5
          _ = 8 * L ^ (-fordExponent) * Real.exp (-(L / (8 * u))) := by ring
      have hfirst : 0 ≤ 4 * KB / (L ^ 2 * q) := by positivity
      rw [hpw]
      have hA0 : 0 ≤ u ^ (2 - fordExponent) / Real.log q ^ 2 :=
        div_nonneg (Real.rpow_nonneg hu0.le _) (sq_nonneg _)
      have hB0 : 0 ≤ Real.log u ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hlu.le _
      have hmain : (u ^ (2 - fordExponent) / Real.log q ^ 2) * Real.log u ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(L / (4 * u))) ≤
          96 * fordBound n * Real.exp (-(L / (8 * u))) := by
        calc _ ≤ (4 * u ^ (-fordExponent)) * Real.log u ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(L / (4 * u))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hB0) hE0
          _ = 4 * Real.log u ^ (-(3 / 2 : ℝ)) *
              (u ^ (-fordExponent) * Real.exp (-(L / (4 * u)))) := by ring
          _ ≤ 4 * (3 * Real.log L ^ (-(3 / 2 : ℝ))) *
              (8 * L ^ (-fordExponent) * Real.exp (-(L / (8 * u)))) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) hE
                (mul_nonneg (Real.rpow_nonneg hu0.le _) hE0) (by positivity)
          _ = 96 * fordBound n * Real.exp (-(L / (8 * u))) := by rw [hF]; ring
      calc _ ≤ 96 * fordBound n * Real.exp (-(L / (8 * u))) / q :=
            div_le_div_of_nonneg_right hmain hq0.le
        _ = 96 * fordBound n * (Real.exp (-(L / (8 * u))) / q) := by ring
        _ ≤ _ := le_add_of_nonneg_left hfirst
  -- sum the two parts
  have hharm : ∑ q ∈ S, (1 : ℝ) / q ≤ 3 * L := by
    have h1 : ∑ q ∈ S, (1 : ℝ) / q ≤ ∑ m ∈ Finset.Icc 1 (2 * n), (m : ℝ)⁻¹ := by
      simp only [one_div]
      refine sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) fun m _ _ ↦ by positivity
      have h1 := (Nat.prime_of_mem_primesBelow hq).two_le
      have h2 := Nat.lt_of_mem_primesBelow hq
      rw [mem_Icc]; constructor <;> omega
    have h2 := harmonic_le_one_add_log (2 * n)
    rw [harmonic_eq_sum_Icc] at h2
    push_cast at h2
    have h3 : Real.log (2 * n) ≤ 1 + L := by
      rw [Real.log_mul (by norm_num) hn0.ne']
      have := Real.log_two_lt_d9; linarith
    linarith
  have hsumexp := sum_exp_div_primes_le (n := n) (by omega)
  calc ∑ q ∈ S, primeWeight n q ≤ ∑ q ∈ S, (4 * KB / (L ^ 2 * q) +
        96 * fordBound n * (Real.exp (-(L / (8 * Real.log ((q : ℝ) + 1)))) / q)) :=
        sum_le_sum hP
    _ = 4 * KB / L ^ 2 * ∑ q ∈ S, (1 : ℝ) / q + 96 * fordBound n *
        ∑ q ∈ S, Real.exp (-(L / (8 * Real.log ((q : ℝ) + 1)))) / q := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun q _ ↦ ?_
        field_simp
    _ ≤ 4 * KB / L ^ 2 * (3 * L) + 96 * fordBound n * 768 := by
        gcongr
    _ = 12 * KB * (1 / L) + 96 * 768 * fordBound n := by field_simp; ring
    _ ≤ 12 * KB * (C₃ * fordBound n) + 96 * 768 * fordBound n := by
        gcongr
    _ = (12 * KB * C₃ + 96 * 768) * fordBound n := by ring

/-! ### Smooth sums grouped by largest prime -/

theorem one_mem_smoothNumbers (m : ℕ) : 1 ∈ Nat.smoothNumbers m :=
  Nat.mem_smoothNumbers.mpr ⟨one_ne_zero, by simp⟩

/- **Grouping the large `a` by their largest prime factor** `q`: `a = q a'` with `a'`
`(q+1)`-smooth. -/
theorem tsum_large_le (n : ℕ) (hn : 1 ≤ n) (g : ℕ → ℝ) (hg0 : ∀ a, 0 ≤ g a)
    (hgs : ∀ q, Summable (fun a' : Nat.smoothNumbers (q + 1) ↦ g (q * a'))) :
    ∑' a : Nat.smoothNumbers (2 * n), (if n < (a : ℕ) * a then g a else 0) ≤
      ∑ q ∈ Nat.primesBelow (2 * n), ∑' a' : Nat.smoothNumbers (q + 1),
        (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0) := by
  classical
  have hG0 : ∀ q (a' : Nat.smoothNumbers (q + 1)),
      0 ≤ (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0) := fun q a' ↦ by
    split_ifs
    · exact hg0 _
    · exact le_rfl
  have hGs : ∀ q, Summable (fun a' : Nat.smoothNumbers (q + 1) ↦
      (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0)) := fun q ↦
    (hgs q).of_nonneg_of_le (hG0 q) (fun a' ↦ by split_ifs <;> first | exact le_rfl | exact hg0 _)
  refine tsum_le_of_sum_le' (sum_nonneg fun q _ ↦ tsum_nonneg (hG0 q)) fun F ↦ ?_
  set F' := F.filter (fun a : Nat.smoothNumbers (2 * n) ↦ n < (a : ℕ) * a) with hF'
  have h1 : ∑ a ∈ F, (if n < (a : ℕ) * a then g a else 0) = ∑ a ∈ F', g a :=
    (Finset.sum_filter _ _).symm
  rw [h1]
  -- facts about the large `a`
  have hbig : ∀ a ∈ F', 2 ≤ (a : ℕ) := by
    intro a ha
    have h2 := (mem_filter.mp ha).2
    have h0 : (a : ℕ) ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers a.2
    by_contra hlt
    push Not at hlt
    have : (a : ℕ) = 1 := by omega
    rw [this] at h2; omega
  have hlpf : ∀ a ∈ F', largestPrimeFactor a ∈ (a : ℕ).primeFactors := by
    intro a ha
    have hne : (a : ℕ).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (hbig a ha)
    obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup _ hne id
    unfold largestPrimeFactor
    rw [hqe]; exact hq
  have hmaps : ∀ a ∈ F', largestPrimeFactor a ∈ Nat.primesBelow (2 * n) := by
    intro a ha
    have hq := hlpf a ha
    refine Nat.mem_primesBelow.mpr ⟨?_, Nat.prime_of_mem_primeFactors hq⟩
    exact (Nat.mem_smoothNumbers'.mp a.2) _ (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun q hq ↦ ?_
  set Fq := F'.filter (fun a : Nat.smoothNumbers (2 * n) ↦ largestPrimeFactor a = q) with hFq
  have hqmem : ∀ a ∈ Fq, q ∣ (a : ℕ) ∧ (a : ℕ) / q ∈ Nat.smoothNumbers (q + 1) := by
    intro a ha
    rw [hFq, mem_filter] at ha
    have hqa := hlpf a ha.1
    rw [ha.2] at hqa
    have hqd := Nat.dvd_of_mem_primeFactors hqa
    refine ⟨hqd, ?_⟩
    have h0 : (a : ℕ) ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers a.2
    have hq0 : 0 < q := (Nat.prime_of_mem_primeFactors hqa).pos
    rw [Nat.mem_smoothNumbers']
    intro r hr hrd
    have hra : r ∣ (a : ℕ) := hrd.trans (Nat.div_dvd_of_dvd hqd)
    have : r ≤ largestPrimeFactor a := by
      unfold largestPrimeFactor
      exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hr, hra, h0⟩)
    rw [ha.2] at this
    omega
  set φ : Nat.smoothNumbers (2 * n) → Nat.smoothNumbers (q + 1) := fun a ↦
    if h : (a : ℕ) / q ∈ Nat.smoothNumbers (q + 1) then ⟨(a : ℕ) / q, h⟩
    else ⟨1, one_mem_smoothNumbers _⟩ with hφ
  have hφv : ∀ a ∈ Fq, ((φ a : Nat.smoothNumbers (q + 1)) : ℕ) = (a : ℕ) / q := by
    intro a ha
    simp only [hφ, dite_eq_left (hqmem a ha).2]
  have hinj : ∀ x ∈ Fq, ∀ y ∈ Fq, φ x = φ y → x = y := by
    intro x hx y hy hxy
    have h1 := congrArg Subtype.val hxy
    rw [hφv x hx, hφv y hy] at h1
    apply Subtype.ext
    rw [← Nat.div_mul_cancel (hqmem x hx).1, ← Nat.div_mul_cancel (hqmem y hy).1, h1]
  calc ∑ a ∈ Fq, g a = ∑ a ∈ Fq, (if n < q * ((φ a : Nat.smoothNumbers (q + 1)) : ℕ) *
        (q * (φ a : Nat.smoothNumbers (q + 1))) then
        g (q * (φ a : Nat.smoothNumbers (q + 1))) else 0) := by
        refine sum_congr rfl fun a ha ↦ ?_
        have hqa : q * ((a : ℕ) / q) = a := Nat.mul_div_cancel' (hqmem a ha).1
        rw [hφv a ha, hqa, ite_eq_left (mem_filter.mp (mem_filter.mp ha).1).2]
    _ = ∑ a' ∈ Fq.image φ, (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0) :=
        (Finset.sum_image (f := fun a' : Nat.smoothNumbers (q + 1) ↦
          (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0)) hinj).symm
    _ ≤ _ := (hGs q).sum_le_tsum _ (fun a' _ ↦ hG0 q a')

theorem le_fordWeight_of_dvd {n a q : ℕ} (ha : a ≠ 0) (hq : q.Prime) (hqa : q ∣ a) :
    Real.log q ^ 2 ≤ fordWeight n a := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hle : (q : ℝ) ≤ largestPrimeFactor a := by
    have : q ≤ largestPrimeFactor a := by
      unfold largestPrimeFactor
      exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq, hqa, ha⟩)
    exact_mod_cast this
  unfold fordWeight
  have h1 : Real.log q ≤ Real.log (max (max (largestPrimeFactor a : ℝ) ((n : ℝ) / a)) 2) :=
    Real.log_le_log (by linarith) (le_max_of_le_left (le_max_of_le_left hle))
  exact pow_le_pow_left₀ (Real.log_nonneg hq1) h1 2

theorem fordWeight_ge_of_sq_le {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (haa : a * a ≤ n) :
    Real.log n ^ 2 / 4 ≤ fordWeight n a := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hla : 2 * Real.log a ≤ Real.log n := by
    have h : ((a : ℝ) * a) ≤ n := by exact_mod_cast haa
    have := Real.log_le_log (by positivity) h
    rw [Real.log_mul ha0.ne' ha0.ne'] at this; linarith
  have hla0 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hnl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  unfold fordWeight
  have h1 : Real.log n / 2 ≤ Real.log (max (max (largestPrimeFactor a : ℝ) ((n : ℝ) / a)) 2) := by
    calc Real.log n / 2 ≤ Real.log ((n : ℝ) / a) := by
          rw [Real.log_div hn0.ne' ha0.ne']; linarith
      _ ≤ _ := Real.log_le_log (by positivity) (le_max_of_le_left (le_max_right _ _))
  calc Real.log n ^ 2 / 4 = (Real.log n / 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2

/- **Ford's weighted sum.** Split at `a = √n`: below, the weight is `≥ (log n)²/4` and
`fordMeasure_tsum_le` applies; above, group by `q = P⁺(a)` and use Rankin's trick with
`fordMeasure_tsum_le` at `t = q + 1`. -/
theorem tsum_fordWeight_le : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∑' a : Nat.smoothNumbers (2 * n), fordMeasure a / ((a : ℕ) * fordWeight n a) ≤
      C * fordBound n := by
  classical
  obtain ⟨CK, hK⟩ := fordMeasure_tsum_le
  obtain ⟨CP, hP⟩ := sum_primeWeight_le
  have hl3 : 0 < Real.log (Real.log 3) := Real.log_pos (by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith)
  have hCK : 0 ≤ CK := by
    have h := hK 3 le_rfl 0 le_rfl (by simp)
    simp only [Nat.cast_ofNat] at h
    have h0 : 0 ≤ ∑' a : Nat.smoothNumbers 3, fordMeasure a * ((a : ℕ) : ℝ) ^ ((0 : ℝ) - 1) :=
      tsum_nonneg fun a ↦ mul_nonneg (fordMeasure_nonneg a) (by positivity)
    have hpos : 0 < Real.log 3 ^ (2 - fordExponent) * Real.log (Real.log 3) ^ (-(3 / 2 : ℝ)) :=
      mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _) (Real.rpow_pos_of_pos hl3 _)
    have h1 := h0.trans h
    rw [mul_assoc] at h1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith
  refine ⟨16 * CK + 2 * Real.exp (1 / 2) * CK * CP, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hP, hlog.eventually_gt_atTop (Real.exp 1), eventually_ge_atTop 2]
    with n hPn he hn2
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set L := Real.log n with hL
  have hL1 : 1 < L := lt_trans (by linarith [Real.add_one_le_exp 1]) he
  have hLL : 1 < Real.log L := by rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  set g : ℕ → ℝ := fun a ↦ fordMeasure a / ((a : ℝ) * fordWeight n a) with hg
  have hg0 : ∀ a, 0 ≤ g a := fun a ↦ div_nonneg (fordMeasure_nonneg a)
    (mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) (fordWeight_ge n a)))
  have hgs : Summable (fun a : Nat.smoothNumbers (2 * n) ↦ g a) :=
    summable_fordMeasure_div_weight n (2 * n)
  -- the two parts
  have hsplit : ∀ a : Nat.smoothNumbers (2 * n), g a =
      (if (a : ℕ) * a ≤ n then g a else 0) + (if n < (a : ℕ) * a then g a else 0) := by
    intro a
    by_cases h : (a : ℕ) * a ≤ n
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]
  have hs1 : Summable (fun a : Nat.smoothNumbers (2 * n) ↦
      (if (a : ℕ) * a ≤ n then g a else 0)) :=
    hgs.of_nonneg_of_le (fun a ↦ by split_ifs <;> first | exact hg0 _ | exact le_rfl)
      (fun a ↦ by split_ifs <;> first | exact le_rfl | exact hg0 _)
  have hs2 : Summable (fun a : Nat.smoothNumbers (2 * n) ↦
      (if n < (a : ℕ) * a then g a else 0)) :=
    hgs.of_nonneg_of_le (fun a ↦ by split_ifs <;> first | exact hg0 _ | exact le_rfl)
      (fun a ↦ by split_ifs <;> first | exact le_rfl | exact hg0 _)
  have htot : ∑' a : Nat.smoothNumbers (2 * n), fordMeasure a / ((a : ℕ) * fordWeight n a) =
      ∑' a : Nat.smoothNumbers (2 * n), (if (a : ℕ) * a ≤ n then g a else 0) +
      ∑' a : Nat.smoothNumbers (2 * n), (if n < (a : ℕ) * a then g a else 0) := by
    rw [← Summable.tsum_add hs1 hs2]
    exact tsum_congr hsplit
  rw [htot]
  -- part 1: `a ≤ √n`
  have hpart1 : ∑' a : Nat.smoothNumbers (2 * n), (if (a : ℕ) * a ≤ n then g a else 0) ≤
      16 * CK * fordBound n := by
    have hpt : ∀ a : Nat.smoothNumbers (2 * n), (if (a : ℕ) * a ≤ n then g a else 0) ≤
        4 / L ^ 2 * (fordMeasure a * ((a : ℕ) : ℝ) ^ ((0 : ℝ) - 1)) := by
      intro a
      have ha1 : 1 ≤ (a : ℕ) := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_smoothNumbers a.2)
      have ha0 : (0 : ℝ) < (a : ℕ) := by exact_mod_cast ha1
      split_ifs with haa
      · have hw := fordWeight_ge_of_sq_le hn1 ha1 haa
        rw [zero_sub, Real.rpow_neg_one]
        simp only [hg]
        rw [div_le_iff₀ (mul_pos ha0 (lt_of_lt_of_le (by positivity) hw))]
        have hLm := fordMeasure_nonneg a
        calc fordMeasure a = 4 / L ^ 2 * (fordMeasure a * ((a : ℕ) : ℝ)⁻¹) *
            ((a : ℕ) * (L ^ 2 / 4)) := by field_simp
          _ ≤ _ := by gcongr
      · exact mul_nonneg (by positivity) (mul_nonneg (fordMeasure_nonneg a) (by positivity))
    have hsumK : Summable (fun a : Nat.smoothNumbers (2 * n) ↦
        fordMeasure a * ((a : ℕ) : ℝ) ^ ((0 : ℝ) - 1)) :=
      summable_fordMeasure_rpow (2 * n) (by norm_num)
    have hK2 := hK (2 * n) (by omega) 0 le_rfl (by simp)
    push_cast at hK2
    have hl2n : Real.log (2 * n) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hn0.ne', ← hL]
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have hl2n' : L ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
    have hll : Real.log L ≤ Real.log (Real.log (2 * n)) := Real.log_le_log (by linarith) hl2n'
    have hα := fordExponent_lt_one
    have hα0 : 0 ≤ 2 - fordExponent := by linarith
    have hA : Real.log (2 * n) ^ (2 - fordExponent) ≤ 4 * L ^ (2 - fordExponent) := by
      calc Real.log (2 * n) ^ (2 - fordExponent) ≤ (2 * L) ^ (2 - fordExponent) :=
            Real.rpow_le_rpow (by linarith) hl2n hα0
        _ = 2 ^ (2 - fordExponent) * L ^ (2 - fordExponent) := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]
        _ ≤ 4 * L ^ (2 - fordExponent) := by
            gcongr
            calc (2 : ℝ) ^ (2 - fordExponent) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                    have : 0 ≤ fordExponent := by
                      unfold fordExponent
                      have h1 : Real.log (Real.log 2) ≤ Real.log 2 - 1 :=
                        Real.log_le_sub_one_of_pos (Real.log_pos one_lt_two)
                      have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
                      rw [sub_nonneg, div_le_one h2]
                      linarith
                    linarith)
              _ = 4 := by norm_num
    have hB : Real.log (Real.log (2 * n)) ^ (-(3 / 2 : ℝ)) ≤ Real.log L ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hll (by norm_num)
    have hF : fordBound n = L ^ (2 - fordExponent) * Real.log L ^ (-(3 / 2 : ℝ)) / L ^ 2 := by
      unfold fordBound
      rw [← hL, Real.rpow_sub (by linarith), Real.rpow_neg (by linarith), Real.rpow_two]
      have h1 : 0 < L ^ fordExponent := Real.rpow_pos_of_pos (by linarith) _
      have h2 : 0 < Real.log L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      field_simp
    calc ∑' a : Nat.smoothNumbers (2 * n), (if (a : ℕ) * a ≤ n then g a else 0) ≤
        ∑' a : Nat.smoothNumbers (2 * n),
          4 / L ^ 2 * (fordMeasure a * ((a : ℕ) : ℝ) ^ ((0 : ℝ) - 1)) :=
          Summable.tsum_le_tsum hpt hs1 (hsumK.mul_left _)
      _ = 4 / L ^ 2 * ∑' a : Nat.smoothNumbers (2 * n),
          fordMeasure a * ((a : ℕ) : ℝ) ^ ((0 : ℝ) - 1) := tsum_mul_left
      _ ≤ 4 / L ^ 2 * (CK * Real.log (2 * n) ^ (2 - fordExponent) *
          Real.log (Real.log (2 * n)) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hK2 (by positivity)
      _ ≤ 4 / L ^ 2 * (CK * (4 * L ^ (2 - fordExponent)) * Real.log L ^ (-(3 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left hA hCK) hB
            (Real.rpow_nonneg (by linarith) _) (mul_nonneg hCK (by positivity))
      _ = 16 * CK * fordBound n := by rw [hF]; field_simp; ring
  -- part 2: `a > √n`
  have hpart2 : ∑' a : Nat.smoothNumbers (2 * n), (if n < (a : ℕ) * a then g a else 0) ≤
      2 * Real.exp (1 / 2) * CK * CP * fordBound n := by
    have hgq : ∀ q, Summable (fun a' : Nat.smoothNumbers (q + 1) ↦ g (q * a')) := by
      intro q
      refine ((summable_fordMeasure_rpow (q + 1) (by norm_num : (0 : ℝ) < 1)).mul_left
        ((q.divisors.card : ℝ) / Real.log 2 ^ 2)).of_nonneg_of_le (fun a' ↦ hg0 _) (fun a' ↦ ?_)
      have ha1 : 1 ≤ (a' : ℕ) := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_smoothNumbers a'.2)
      have ha0 : (0 : ℝ) < (a' : ℕ) := by exact_mod_cast ha1
      have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      change fordMeasure (q * a') / (((q * a' : ℕ) : ℝ) * fordWeight n (q * a')) ≤ _
      have hc0 : 0 ≤ (q.divisors.card : ℝ) / Real.log 2 ^ 2 :=
        div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have hr0 : 0 ≤ ((a' : ℕ) : ℝ) ^ ((0 : ℝ) - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rcases Nat.eq_zero_or_pos q with hq | hq
      · have h0 : q * (a' : ℕ) = 0 := mul_eq_zero.mpr (Or.inl hq)
        rw [h0, Nat.cast_zero, zero_mul, div_zero]
        exact mul_nonneg hc0 (mul_nonneg (fordMeasure_nonneg _) hr0)
      · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hw := fordWeight_ge n (q * a')
        have hL := fordMeasure_mul_le (a' : ℕ) q
        rw [mul_comm (a' : ℕ) q] at hL
        rw [zero_sub, Real.rpow_neg_one]
        push_cast
        have hl22 : 0 < Real.log 2 ^ 2 := pow_pos hl2 2
        have hw0 : 0 < fordWeight n (q * a') := lt_of_lt_of_le hl22 hw
        have hqa0 : (0 : ℝ) ≤ (q : ℝ) * (a' : ℕ) := mul_nonneg (Nat.cast_nonneg _) ha0.le
        have hcard0 : (0 : ℝ) ≤ (q.divisors.card : ℝ) := Nat.cast_nonneg _
        calc fordMeasure (q * a') / ((q : ℝ) * (a' : ℕ) * fordWeight n (q * a'))
            ≤ ((q.divisors.card : ℝ) * fordMeasure a') /
              ((q : ℝ) * (a' : ℕ) * fordWeight n (q * a')) :=
              div_le_div_of_nonneg_right hL (mul_nonneg hqa0 hw0.le)
          _ ≤ ((q.divisors.card : ℝ) * fordMeasure a') / ((a' : ℕ) * Real.log 2 ^ 2) := by
              apply div_le_div_of_nonneg_left (mul_nonneg hcard0 (fordMeasure_nonneg _))
                (mul_pos ha0 hl22)
              calc ((a' : ℕ) : ℝ) * Real.log 2 ^ 2 ≤ (q : ℝ) * (a' : ℕ) * Real.log 2 ^ 2 := by
                    have : (0 : ℝ) ≤ (a' : ℕ) * Real.log 2 ^ 2 := (mul_pos ha0 hl22).le
                    nlinarith
                _ ≤ (q : ℝ) * (a' : ℕ) * fordWeight n (q * a') :=
                    mul_le_mul_of_nonneg_left hw hqa0
          _ = (q.divisors.card : ℝ) / Real.log 2 ^ 2 * (fordMeasure a' * ((a' : ℕ) : ℝ)⁻¹) := by
              ring
    refine (tsum_large_le n hn1 g hg0 hgq).trans ?_
    have hinner : ∀ q ∈ Nat.primesBelow (2 * n), ∑' a' : Nat.smoothNumbers (q + 1),
        (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0) ≤
        2 * Real.exp (1 / 2) * CK * primeWeight n q := by
      intro q hq
      have hqp := Nat.prime_of_mem_primesBelow hq
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
      have hq0 : (0 : ℝ) < q := by linarith
      set t : ℕ := q + 1 with ht
      have ht3 : 3 ≤ t := by have := hqp.two_le; omega
      have htR : ((t : ℕ) : ℝ) = (q : ℝ) + 1 := by rw [ht]; push_cast; ring
      have hlt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
      set ε := 1 / (2 * Real.log t) with hε
      have hε0 : 0 ≤ ε := by positivity
      have hεt : ε * Real.log t ≤ 1 := by rw [hε]; field_simp; norm_num
      have hKq := hK t ht3 ε hε0 hεt
      have hlq : 0 < Real.log q := Real.log_pos (by linarith)
      have hqε : (q : ℝ) ^ ε ≤ Real.exp (1 / 2) := by
        rw [Real.rpow_def_of_pos hq0]
        refine Real.exp_le_exp.mpr ?_
        have : Real.log q ≤ Real.log t := Real.log_le_log hq0 (by rw [htR]; linarith)
        rw [hε]
        calc Real.log q * (1 / (2 * Real.log t)) ≤ Real.log t * (1 / (2 * Real.log t)) := by
              gcongr
          _ = 1 / 2 := by field_simp
      have hnε : (n : ℝ) ^ (-(ε / 2)) =
          Real.exp (-(Real.log n / (4 * Real.log ((q : ℝ) + 1)))) := by
        rw [Real.rpow_def_of_pos hn0, ← htR, hε]
        congr 1
        field_simp
        ring
      set c := 2 * (q : ℝ) ^ ε * (n : ℝ) ^ (-(ε / 2)) / (q * Real.log q ^ 2) with hc
      have hc0 : 0 ≤ c := by positivity
      have hpt : ∀ a' : Nat.smoothNumbers t,
          (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0) ≤
          c * (fordMeasure a' * ((a' : ℕ) : ℝ) ^ (ε - 1)) := by
        intro a'
        have ha1 : 1 ≤ (a' : ℕ) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_smoothNumbers a'.2)
        have ha0 : (0 : ℝ) < (a' : ℕ) := by exact_mod_cast ha1
        split_ifs with hbig
        · have hqa0 : q * (a' : ℕ) ≠ 0 := Nat.mul_ne_zero hqp.ne_zero (by omega)
          have hw := le_fordWeight_of_dvd (n := n) hqa0 hqp (dvd_mul_right q _)
          have hL := fordMeasure_mul_le (a' : ℕ) q
          rw [mul_comm (a' : ℕ) q, hqp.divisors, Finset.card_pair hqp.one_lt.ne] at hL
          have hbig' : (n : ℝ) < (q * (a' : ℕ) : ℝ) * (q * (a' : ℕ)) := by exact_mod_cast hbig
          have hR : 1 ≤ ((q : ℝ) * (a' : ℕ)) ^ ε * (n : ℝ) ^ (-(ε / 2)) := by
            have hqa : (0 : ℝ) < (q : ℝ) * (a' : ℕ) := by positivity
            have h1 : (n : ℝ) ^ (ε / 2) ≤ ((q : ℝ) * (a' : ℕ)) ^ ε := by
              have h2 : (n : ℝ) ^ (ε / 2) ≤ (((q : ℝ) * (a' : ℕ)) * ((q : ℝ) * (a' : ℕ))) ^
                  (ε / 2) := Real.rpow_le_rpow hn0.le (by linarith) (by positivity)
              rwa [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hqa.le, show ((2 : ℕ) : ℝ) * (ε / 2) =
                ε by push_cast; ring] at h2
            rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
            exact h1
          change fordMeasure (q * a') / (((q * a' : ℕ) : ℝ) * fordWeight n (q * a')) ≤ _
          push_cast
          have hgw : 0 < (q : ℝ) * (a' : ℕ) * fordWeight n (q * a') := by
            have : 0 < Real.log q ^ 2 := by positivity
            exact mul_pos (by positivity) (lt_of_lt_of_le this hw)
          rw [div_le_iff₀ hgw]
          have hLa := fordMeasure_nonneg a'
          calc fordMeasure (q * a') ≤ 2 * fordMeasure a' := by exact_mod_cast hL
            _ ≤ 2 * fordMeasure a' * (((q : ℝ) * (a' : ℕ)) ^ ε * (n : ℝ) ^ (-(ε / 2))) := by
                nlinarith
            _ = c * (fordMeasure a' * ((a' : ℕ) : ℝ) ^ (ε - 1)) * ((q : ℝ) * (a' : ℕ) *
                Real.log q ^ 2) := by
                rw [hc, Real.mul_rpow hq0.le ha0.le, Real.rpow_sub_one ha0.ne']
                field_simp
            _ ≤ _ := by gcongr
        · exact mul_nonneg hc0 (mul_nonneg (fordMeasure_nonneg _) (by positivity))
      have hS : Summable (fun a' : Nat.smoothNumbers t ↦
          (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0)) :=
        (hgq q).of_nonneg_of_le (fun a' ↦ by split_ifs <;> first | exact hg0 _ | exact le_rfl)
          (fun a' ↦ by split_ifs <;> first | exact le_rfl | exact hg0 _)
      have hSK : Summable (fun a' : Nat.smoothNumbers t ↦
          fordMeasure a' * ((a' : ℕ) : ℝ) ^ (ε - 1)) :=
        summable_fordMeasure_rpow t (by
          have : ε ≤ 1 / (2 * Real.log 3) := by
            rw [hε]
            refine one_div_le_one_div_of_le (by positivity) ?_
            have : Real.log 3 ≤ Real.log t :=
              Real.log_le_log (by norm_num) (by exact_mod_cast ht3)
            linarith
          have h3 : 1 < Real.log 3 := by
            rw [Real.lt_log_iff_exp_lt (by norm_num)]
            have := Real.exp_one_lt_d9; linarith
          have : 1 / (2 * Real.log 3) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith)
      calc ∑' a' : Nat.smoothNumbers t,
          (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0) ≤
          ∑' a' : Nat.smoothNumbers t, c * (fordMeasure a' * ((a' : ℕ) : ℝ) ^ (ε - 1)) :=
            Summable.tsum_le_tsum hpt hS (hSK.mul_left c)
        _ = c * ∑' a' : Nat.smoothNumbers t, fordMeasure a' * ((a' : ℕ) : ℝ) ^ (ε - 1) :=
            tsum_mul_left
        _ ≤ c * (CK * Real.log t ^ (2 - fordExponent) *
            Real.log (Real.log t) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hKq hc0
        _ ≤ 2 * Real.exp (1 / 2) * CK * primeWeight n q := by
            rw [hc, primeWeight, ← hnε, ← htR]
            have hlog3 : 0 < Real.log (Real.log t) := Real.log_pos (by
              rw [Real.lt_log_iff_exp_lt (by positivity)]
              have := Real.exp_one_lt_d9
              have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht3
              linarith)
            have hB : 0 ≤ (n : ℝ) ^ (-(ε / 2)) := by positivity
            have hD : 0 < (q : ℝ) * Real.log q ^ 2 := by positivity
            have alg : ∀ (x y A B N D K : ℝ), 0 ≤ K → 0 ≤ A → 0 ≤ B → 0 ≤ N → 0 < D → x ≤ y →
                2 * x * N / D * (K * A * B) ≤ 2 * y * K * (A * B * N / D) := by
              intro x y A B N D K h1 h2 h3 h4 h5 h6
              have e1 : 2 * x * N / D * (K * A * B) = (2 * K * A * B * N / D) * x := by ring
              have e2 : 2 * y * K * (A * B * N / D) = (2 * K * A * B * N / D) * y := by ring
              rw [e1, e2]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
            exact alg _ _ _ _ _ _ _ hCK (Real.rpow_nonneg hlt.le _)
              (Real.rpow_nonneg hlog3.le _) hB hD hqε
    calc ∑ q ∈ Nat.primesBelow (2 * n), ∑' a' : Nat.smoothNumbers (q + 1),
        (if n < q * (a' : ℕ) * (q * a') then g (q * a') else 0) ≤
        ∑ q ∈ Nat.primesBelow (2 * n), 2 * Real.exp (1 / 2) * CK * primeWeight n q :=
          sum_le_sum hinner
      _ = 2 * Real.exp (1 / 2) * CK * ∑ q ∈ Nat.primesBelow (2 * n), primeWeight n q := by
          rw [mul_sum]
      _ ≤ 2 * Real.exp (1 / 2) * CK * (CP * fordBound n) :=
          mul_le_mul_of_nonneg_left hPn (by positivity)
      _ = 2 * Real.exp (1 / 2) * CK * CP * fordBound n := by ring
  linarith

theorem pivotOne_le : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, pivotOne n ≤ C * fordBound n := by
  obtain ⟨C₁, hC₁, h₁⟩ := pivotOne_le_tsum
  obtain ⟨C₂, h₂⟩ := tsum_fordWeight_le
  refine ⟨C₁ * C₂, ?_⟩
  filter_upwards [h₂, eventually_ge_atTop 2] with n hn hn2
  calc pivotOne n ≤ C₁ * _ := h₁ n hn2
    _ ≤ C₁ * (C₂ * fordBound n) := mul_le_mul_of_nonneg_left hn hC₁
    _ = C₁ * C₂ * fordBound n := by ring

/-! ### The contribution of prime powers of exponent at least two -/

/- One Euler factor of Rankin's bound: for `q ≥ 2` and `0 ≤ t ≤ 1/2`,
`(1 - 1/q)(1 - e^t/q)⁻¹ ≤ exp (10 t / q)`. -/
theorem euler_factor_le {q : ℝ} (hq : 2 ≤ q) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    (1 - q⁻¹) * (1 - Real.exp t / q)⁻¹ ≤ Real.exp (10 * t / q) := by
  have hq0 : 0 < q := by linarith
  have het : Real.exp t ≤ 1.65 := by
    have h1 : Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr ht
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 : Real.exp (1 / 2) ≤ 1.65 := by
      by_contra h
      push Not at h
      nlinarith [Real.exp_pos (1 / 2)]
    linarith
  have hx1 : Real.exp t - 1 ≤ t * Real.exp t := by
    have := Real.add_one_le_exp (-t)
    have h5 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  have hden : q / 6 ≤ q - Real.exp t := by linarith
  have hden0 : 0 < q - Real.exp t := by linarith
  have h1 : (1 - q⁻¹) * (1 - Real.exp t / q)⁻¹ = (q - 1) / (q - Real.exp t) := by
    field_simp
  rw [h1]
  calc (q - 1) / (q - Real.exp t) ≤ 1 + 10 * t / q := by
        rw [div_le_iff₀ hden0]
        have : Real.exp t - 1 ≤ 10 * t / q * (q - Real.exp t) := by
          have h6 : 10 * t / q * (q / 6) ≤ 10 * t / q * (q - Real.exp t) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
          have h7 : 10 * t / q * (q / 6) = 10 / 6 * t := by field_simp
          nlinarith
        nlinarith
    _ ≤ Real.exp (10 * t / q) := by linarith [Real.add_one_le_exp (10 * t / q)]

/- `n ↦ n^s` as a multiplicative map. -/
noncomputable def rpowHom (s : ℝ) : ℕ →* ℝ :=
  Nonneg.coeRingHom.toMonoidHom.comp
    ((NNReal.rpowMonoidHom s).comp (Nat.castRingHom NNReal).toMonoidHom)

/- **Rankin's factor**: with `ε = 1/(2 log p)`,
`∏_{q<p}(1-1/q) ∑_{a p-smooth} a^{ε-1} ≤ e^{100}`. -/
theorem rankin_factor_le {p : ℕ} (hp : 2 ≤ p) :
    primeProdBelow p * ∑' a : Nat.smoothNumbers p,
      ((a : ℕ) : ℝ) ^ (1 / (2 * Real.log p) - 1) ≤ Real.exp 100 := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  set ε := 1 / (2 * Real.log p) with hε
  have hε0 : 0 < ε := by positivity
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlp2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]; linarith
  have hf : ∀ {q : ℕ}, q.Prime → ‖rpowHom (ε - 1) q‖ < 1 := by
    intro q hq
    change ‖((q : ℕ) : ℝ) ^ (ε - 1)‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq.one_lt) (by linarith)
  have hE := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf p).2
  have heq : ∑' a : Nat.smoothNumbers p, ((a : ℕ) : ℝ) ^ (ε - 1) =
      ∏ q ∈ Nat.primesBelow p, (1 - rpowHom (ε - 1) q)⁻¹ := hE.tsum_eq
  rw [heq, primeProdBelow, ← Finset.prod_mul_distrib]
  have hfac : ∀ q ∈ Nat.primesBelow p, (1 - (q : ℝ)⁻¹) * (1 - rpowHom (ε - 1) q)⁻¹ ≤
      Real.exp (10 * (ε * Real.log q) / q) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primesBelow hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    have hq0 : (0 : ℝ) < q := by linarith
    have hlq : Real.log q < Real.log p :=
      Real.log_lt_log hq0 (by exact_mod_cast Nat.lt_of_mem_primesBelow hq)
    have ht0 : 0 ≤ ε * Real.log q := mul_nonneg hε0.le (Real.log_natCast_nonneg q)
    have ht : ε * Real.log q ≤ 1 / 2 := by
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
    have hrp : rpowHom (ε - 1) q = Real.exp (ε * Real.log q) / q := by
      change ((q : ℕ) : ℝ) ^ (ε - 1) = _
      rw [Real.rpow_sub hq0, Real.rpow_one, Real.rpow_def_of_pos hq0, mul_comm]
    rw [hrp]
    exact euler_factor_le hq2 ht0 ht
  calc ∏ q ∈ Nat.primesBelow p, (1 - (q : ℝ)⁻¹) * (1 - rpowHom (ε - 1) q)⁻¹ ≤
      ∏ q ∈ Nat.primesBelow p, Real.exp (10 * (ε * Real.log q) / q) := by
        refine Finset.prod_le_prod₀ (fun q hq ↦ ?_) hfac
        have hqp := Nat.prime_of_mem_primesBelow hq
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
        have h1 : (0 : ℝ) ≤ 1 - (q : ℝ)⁻¹ := by
          have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith
        have h2 : (0 : ℝ) ≤ (1 - rpowHom (ε - 1) q)⁻¹ := by
          have := hf hqp
          rw [Real.norm_of_nonneg (by change (0 : ℝ) ≤ ((q : ℕ) : ℝ) ^ (ε - 1); positivity)]
            at this
          exact inv_nonneg.mpr (by linarith)
        exact mul_nonneg h1 h2
    _ = Real.exp (10 * ε * ∑ q ∈ Nat.primesBelow p, Real.log q / q) := by
        rw [← Real.exp_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun q _ ↦ ?_
        ring
    _ ≤ Real.exp 100 := by
        rw [Real.exp_le_exp]
        have h1 : ∑ q ∈ Nat.primesBelow p, Real.log q / q ≤ 8 * Real.log p :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesBelow_mono p.le_succ)
            (fun q _ _ ↦ by positivity)).trans (Nat.sum_primesLE_log_div_le p)
        have h2 : 10 * ε * (8 * Real.log p) = 40 := by rw [hε]; field_simp; ring
        have h3 : 0 ≤ 10 * ε := by positivity
        nlinarith

theorem pivotTerm_le_inv_pow (n p j : ℕ) : pivotTerm n p j ≤ ((p : ℝ) ^ j)⁻¹ := by
  classical
  unfold pivotTerm
  have hW := primeProdBelow_pos p
  have hsum : ∑' a : Nat.smoothNumbers p,
      (if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0) ≤
      (primeProdBelow p)⁻¹ := by
    rw [← (hasSum_inv_smoothNumbers p).tsum_eq]
    refine Summable.tsum_le_tsum (fun a ↦ ?_) ?_ (summable_inv_smoothNumbers p)
    · split_ifs <;> simp
    · exact (summable_inv_smoothNumbers p).of_nonneg_of_le
        (fun a ↦ by split_ifs <;> positivity) (fun a ↦ by split_ifs <;> simp)
  have hpj : 0 ≤ ((p : ℝ) ^ j)⁻¹ := by positivity
  calc ((p : ℝ) ^ j)⁻¹ * primeProdBelow p * ∑' a : Nat.smoothNumbers p,
        (if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0) ≤
        ((p : ℝ) ^ j)⁻¹ * primeProdBelow p * (primeProdBelow p)⁻¹ := by gcongr
    _ = ((p : ℝ) ^ j)⁻¹ := by field_simp

theorem inv_pow_mul_rpow {p n : ℝ} (hp : 0 < p) (hn : 0 < n) (ε : ℝ) (j : ℕ) :
    (p ^ j)⁻¹ * (p ^ j / n) ^ ε = n ^ (-ε) * (p ^ (ε - 1)) ^ j := by
  have h1 : (p ^ j)⁻¹ = Real.exp (-(j * Real.log p)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have h2 : (p ^ j / n) ^ ε = Real.exp ((j * Real.log p - Real.log n) * ε) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) hn.ne',
      Real.log_pow]
  have h3 : n ^ (-ε) = Real.exp (Real.log n * (-ε)) := Real.rpow_def_of_pos hn _
  have h4 : (p ^ (ε - 1)) ^ j = Real.exp (j * (Real.log p * (ε - 1))) := by
    rw [Real.rpow_def_of_pos hp, ← Real.exp_nat_mul]
  rw [h1, h2, h3, h4, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem pivotTerm_le_rankin (n p j : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    pivotTerm n p j ≤ Real.exp 100 * ((n : ℝ) ^ (-(1 / (2 * Real.log p))) *
      ((p : ℝ) ^ (1 / (2 * Real.log p) - 1)) ^ j) := by
  classical
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  set ε := 1 / (2 * Real.log p) with hε
  have hε0 : 0 < ε := by positivity
  have hp0 : (0 : ℝ) < p := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ a : Nat.smoothNumbers p,
      (if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0) ≤
        ((p : ℝ) ^ j / n) ^ ε * ((a : ℕ) : ℝ) ^ (ε - 1) := by
    intro a
    have ha0 : (0 : ℝ) < (a : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers a.2)
    split_ifs with hc
    · have h1 := (fordSet_subset a hc).2
      have h2 : (n : ℝ) < (a : ℕ) * (p : ℝ) ^ j := by
        have : Real.log n < Real.log ((a : ℕ) * (p : ℝ) ^ j) := by
          rw [Real.log_mul ha0.ne' (by positivity), Real.log_pow]; linarith
        exact (Real.log_lt_log_iff hn0 (by positivity)).mp this
      have h3 : 1 ≤ (((a : ℕ) : ℝ) * (p : ℝ) ^ j / n) ^ ε :=
        Real.one_le_rpow (by rw [le_div_iff₀ hn0]; linarith) hε0.le
      calc ((a : ℕ) : ℝ)⁻¹ ≤ (((a : ℕ) : ℝ) * (p : ℝ) ^ j / n) ^ ε * ((a : ℕ) : ℝ)⁻¹ := by
            nlinarith [inv_pos.mpr ha0]
        _ = ((p : ℝ) ^ j / n) ^ ε * ((a : ℕ) : ℝ) ^ (ε - 1) := by
            rw [mul_div_assoc, Real.mul_rpow ha0.le (by positivity), Real.rpow_sub_one ha0.ne']
            ring
    · positivity
  have hf : ∀ {q : ℕ}, q.Prime → ‖rpowHom (ε - 1) q‖ < 1 := by
    intro q hq
    change ‖((q : ℕ) : ℝ) ^ (ε - 1)‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlp2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
    have hε1 : ε < 1 := by rw [hε, div_lt_one (by positivity)]; linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq.one_lt) (by linarith)
  have hS : Summable (fun a : Nat.smoothNumbers p ↦ ((a : ℕ) : ℝ) ^ (ε - 1)) :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf p).2.summable
  have hSite : Summable (fun a : Nat.smoothNumbers p ↦
      (if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0)) :=
    (summable_inv_smoothNumbers p).of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
      (fun a ↦ by split_ifs <;> simp)
  have hR := rankin_factor_le hp
  have hW := primeProdBelow_pos p
  unfold pivotTerm
  calc ((p : ℝ) ^ j)⁻¹ * primeProdBelow p * ∑' a : Nat.smoothNumbers p,
        (if Real.log n - j * Real.log p ∈ fordSet a then ((a : ℕ) : ℝ)⁻¹ else 0) ≤
        ((p : ℝ) ^ j)⁻¹ * primeProdBelow p * ∑' a : Nat.smoothNumbers p,
          ((p : ℝ) ^ j / n) ^ ε * ((a : ℕ) : ℝ) ^ (ε - 1) :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hpt hSite (hS.mul_left _))
          (by positivity)
    _ = ((p : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ j / n) ^ ε *
        (primeProdBelow p * ∑' a : Nat.smoothNumbers p, ((a : ℕ) : ℝ) ^ (ε - 1)) := by
        rw [tsum_mul_left]; ring
    _ ≤ ((p : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ j / n) ^ ε * Real.exp 100 := by gcongr
    _ = Real.exp 100 * ((n : ℝ) ^ (-ε) * ((p : ℝ) ^ (ε - 1)) ^ j) := by
        rw [inv_pow_mul_rpow hp0 hn0]; ring

theorem sum_Icc_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    ∑ j ∈ Finset.Icc 2 J, r ^ j ≤ r ^ 2 / (1 - r) := by
  have h : Finset.Icc 2 J = Finset.Ico 2 (J + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h]
  exact geom_sum_Ico_le_of_lt_one hr0 hr1

/- **The terms `j ≥ 2`** are `O(1/log n)`: those with `p^j ≥ √n` sum to `O(n^{-1/4})`; for the
others the `p`-smooth part of `m` must exceed `√n`, which Rankin's trick makes rare for
`p ≤ n^{1/(4 log log n)}`, while `∑_{p > y} p^{-2} ≤ 1/y` handles larger `p`. -/
theorem pivotHigh_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, pivotHigh n ≤ C / Real.log n := by
  classical
  refine ⟨34 * Real.exp 100 + 4, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ x : ℝ in atTop, 4 * Real.log x ^ 2 ≤ x := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) one_pos).bound
      (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _),
      Real.norm_of_nonneg (by positivity), Real.rpow_one, Real.rpow_two] at hx
    linarith
  filter_upwards [hlog.eventually hev, hlog.eventually_gt_atTop (Real.exp 1),
    eventually_ge_atTop 2] with n h4 he hn2
  set L := Real.log n with hL
  have hL1 : 1 < L := lt_trans (by linarith [Real.add_one_le_exp 1]) he
  have hLL : 1 < Real.log L := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  set LL := Real.log L with hLLdef
  have hn1 : 1 ≤ n := by omega
  set S := Nat.primesBelow (2 * n) with hS
  set B : ℕ → ℝ := fun p ↦ if 4 * Real.log p * LL ≤ L then
    17 * Real.exp 100 / ((p : ℝ) ^ 2 * L ^ 2) else 2 / (p : ℝ) ^ 2 with hB
  have he12 : Real.exp (1 / 2) ≤ 1.65 := by
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    by_contra h
    push Not at h
    nlinarith [Real.exp_pos (1 / 2)]
  have hpB : ∀ p ∈ S, ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)), pivotTerm n p j ≤ B p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hlp : 0 < Real.log p := Real.log_pos (by linarith)
    simp only [hB]
    split_ifs with hc
    · set ε := 1 / (2 * Real.log p) with hε
      set r := (p : ℝ) ^ (ε - 1) with hr
      have hpe : (p : ℝ) ^ ε = Real.exp (1 / 2) := by
        rw [Real.rpow_def_of_pos hp0, hε]; congr 1; field_simp
      have hr' : r = Real.exp (1 / 2) / p := by
        rw [hr, Real.rpow_sub_one hp0.ne', hpe]
      have hr0 : 0 ≤ r := by rw [hr']; positivity
      have hr1 : r ≤ 0.825 := by
        rw [hr', div_le_iff₀ hp0]; nlinarith
      have hr2 : r ^ 2 ≤ 2.72 / (p : ℝ) ^ 2 := by
        rw [hr', div_pow, ← Real.exp_nat_mul]
        norm_num
        have := Real.exp_one_lt_d9
        gcongr
        linarith
      have hnε : (n : ℝ) ^ (-ε) ≤ 1 / L ^ 2 := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < n by omega)), ← hL]
        have h5 : L * (-ε) ≤ -(2 * LL) := by
          rw [hε]
          have : 2 * LL ≤ L / (2 * Real.log p) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have h6 : L * -(1 / (2 * Real.log p)) = -(L / (2 * Real.log p)) := by ring
          linarith
        calc Real.exp (L * (-ε)) ≤ Real.exp (-(2 * LL)) := Real.exp_le_exp.mpr h5
          _ = 1 / L ^ 2 := by
              rw [Real.exp_neg, show 2 * LL = LL * 2 by ring, Real.exp_mul, hLLdef,
                Real.exp_log (by linarith)]
              norm_num
      have hsumr : ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)), r ^ j ≤ r ^ 2 / (1 - r) :=
        sum_Icc_two_pow_le hr0 (by linarith) _
      have hfrac : r ^ 2 / (1 - r) ≤ 17 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have h7 : r ^ 2 * (p : ℝ) ^ 2 ≤ 2.72 := by
          rw [le_div_iff₀ (by positivity)] at hr2; linarith
        nlinarith
      calc ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)), pivotTerm n p j ≤
          ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)),
            Real.exp 100 * ((n : ℝ) ^ (-ε) * r ^ j) :=
            sum_le_sum fun j _ ↦ pivotTerm_le_rankin n p j hpp.two_le hn1
        _ = Real.exp 100 * (n : ℝ) ^ (-ε) * ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)), r ^ j := by
            rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; ring
        _ ≤ Real.exp 100 * (1 / L ^ 2) * (17 / (p : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnε (by positivity)) (hsumr.trans hfrac)
              (sum_nonneg fun j _ ↦ pow_nonneg hr0 j) (by positivity)
        _ = 17 * Real.exp 100 / ((p : ℝ) ^ 2 * L ^ 2) := by field_simp
    · calc ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)), pivotTerm n p j ≤
          ∑ j ∈ Finset.Icc 2 (Nat.log p (2 * n)), ((p : ℝ)⁻¹) ^ j :=
            sum_le_sum fun j _ ↦ by rw [inv_pow]; exact pivotTerm_le_inv_pow n p j
        _ ≤ ((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹) :=
            sum_Icc_two_pow_le (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) _
        _ ≤ 2 / (p : ℝ) ^ 2 := by
            have h1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
              rw [inv_le_comm₀ hp0 (by norm_num)]; linarith
            rw [div_le_div_iff₀ (by linarith) (by positivity), inv_pow]
            have h2 : ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
            nlinarith
  have hsq : ∀ m : ℕ, ∑ p ∈ S.filter (fun p : ℕ ↦ m < p), 1 / (p : ℝ) ^ 2 ≤
      2 / ((m : ℝ) + 1) := by
    intro m
    have h1 := sum_Ioo_inv_sq_le (α := ℝ) m (2 * n)
    refine le_trans ?_ h1
    have h2 : ∑ p ∈ S.filter (fun p : ℕ ↦ m < p), 1 / (p : ℝ) ^ 2 =
        ∑ p ∈ S.filter (fun p : ℕ ↦ m < p), ((p : ℝ) ^ 2)⁻¹ :=
      sum_congr rfl fun k _ ↦ by rw [one_div]
    rw [h2]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun k _ _ ↦ by positivity
    rw [mem_filter] at hp
    exact mem_Ioo.mpr ⟨hp.2, Nat.lt_of_mem_primesBelow hp.1⟩
  have hsum1 : ∑ p ∈ S.filter (fun p : ℕ ↦ 4 * Real.log p * LL ≤ L),
      17 * Real.exp 100 / ((p : ℝ) ^ 2 * L ^ 2) ≤ 34 * Real.exp 100 / L ^ 2 := by
    have h1 : ∑ p ∈ S.filter (fun p : ℕ ↦ 4 * Real.log p * LL ≤ L), 1 / (p : ℝ) ^ 2 ≤ 2 := by
      have hsub : S.filter (fun p : ℕ ↦ 4 * Real.log p * LL ≤ L) ⊆
          S.filter (fun p : ℕ ↦ 0 < p) := by
        intro p hp
        rw [mem_filter] at hp ⊢
        exact ⟨hp.1, (Nat.prime_of_mem_primesBelow hp.1).pos⟩
      have := hsq 0
      simp only [Nat.cast_zero, zero_add, div_one] at this
      exact (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity).trans this
    calc _ = 17 * Real.exp 100 / L ^ 2 *
          ∑ p ∈ S.filter (fun p : ℕ ↦ 4 * Real.log p * LL ≤ L), 1 / (p : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun p _ ↦ ?_; field_simp
      _ ≤ 17 * Real.exp 100 / L ^ 2 * 2 := by gcongr
      _ = 34 * Real.exp 100 / L ^ 2 := by ring
  have hsum2 : ∑ p ∈ S.filter (fun p : ℕ ↦ ¬ 4 * Real.log p * LL ≤ L), 2 / (p : ℝ) ^ 2 ≤ 4 / L := by
    set P₀ := Real.exp (L / (4 * LL)) with hP₀
    have hP₀L : L ≤ P₀ := by
      calc L = Real.exp LL := (Real.exp_log (by linarith)).symm
        _ ≤ P₀ := by
          rw [hP₀]
          refine Real.exp_le_exp.mpr ?_
          rw [le_div_iff₀ (by positivity)]
          nlinarith
    have hsub : S.filter (fun p : ℕ ↦ ¬ 4 * Real.log p * LL ≤ L) ⊆
        S.filter (fun p : ℕ ↦ ⌊P₀⌋₊ < p) := by
      intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hpp := Nat.prime_of_mem_primesBelow hp.1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have h1 : L / (4 * LL) < Real.log p := by
        rw [div_lt_iff₀ (by positivity)]; push Not at hp; linarith [hp.2]
      have h2 : P₀ < p := by
        rw [hP₀, ← Real.exp_log hp0]; exact Real.exp_lt_exp.mpr h1
      exact Nat.floor_lt (by positivity) |>.mpr h2
    calc _ ≤ ∑ p ∈ S.filter (fun p : ℕ ↦ ⌊P₀⌋₊ < p), 2 / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
      _ = 2 * ∑ p ∈ S.filter (fun p : ℕ ↦ ⌊P₀⌋₊ < p), 1 / (p : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun p _ ↦ ?_; ring
      _ ≤ 2 * (2 / ((⌊P₀⌋₊ : ℝ) + 1)) := by gcongr; exact hsq _
      _ ≤ 2 * (2 / L) := by
          gcongr
          exact hP₀L.trans (Nat.lt_floor_add_one P₀).le
      _ = 4 / L := by ring
  calc pivotHigh n ≤ ∑ p ∈ S, B p := sum_le_sum hpB
    _ = ∑ p ∈ S.filter (fun p : ℕ ↦ 4 * Real.log p * LL ≤ L),
          17 * Real.exp 100 / ((p : ℝ) ^ 2 * L ^ 2) +
        ∑ p ∈ S.filter (fun p : ℕ ↦ ¬ 4 * Real.log p * LL ≤ L), 2 / (p : ℝ) ^ 2 := by
        rw [hB, Finset.sum_ite]
    _ ≤ 34 * Real.exp 100 / L ^ 2 + 4 / L := add_le_add hsum1 hsum2
    _ ≤ (34 * Real.exp 100 + 4) / L := by
        rw [add_div]
        gcongr
        nlinarith

/-- **Ford's upper bound** for the density of the integers with a divisor in `(n, 2n)`. -/
public theorem dyadicDensity_le :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, dyadicDensity n ≤ C * fordBound n := by
  obtain ⟨C₁, h₁⟩ := pivotOne_le
  obtain ⟨C₂, hC₂, h₂⟩ := pivotHigh_le
  obtain ⟨C₃, hC₃, h₃⟩ := inv_log_le_fordBound
  refine ⟨C₁ + C₂ * C₃, ?_⟩
  filter_upwards [h₁, h₂, h₃] with n hn1 hn2 hn3
  have h4 : C₂ / Real.log n ≤ C₂ * (C₃ * fordBound n) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hn3 hC₂
  calc dyadicDensity n ≤ pivotOne n + pivotHigh n := dyadicDensity_le_pivot n
    _ ≤ C₁ * fordBound n + C₂ * (C₃ * fordBound n) := by linarith
    _ = (C₁ + C₂ * C₃) * fordBound n := by ring

end MathlibExt.NumberTheory.DivisorInDyadicInterval
