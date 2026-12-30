/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem884.PairSieve
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating primes on a large interval

The extra Euler factors at primes dividing the shift have bounded mean. Removing the smaller
endpoint of each close pair leaves a positive proportion of the primes above the square root.
-/

namespace MathlibExt.NumberTheory.ReciprocalDivisorGaps
open Finset

private theorem bad_le_six {p : ℕ} (hp : p.Prime) : localBad p ≤ 1 + 6 / (p : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hsub : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  unfold localBad
  field_simp
  have hpos : 0 < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  apply (div_le_iff₀ hpos).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ 4 * (p : ℝ) - 3 by linarith)]

private noncomputable abbrev sixWeight (p : ℕ) : ℝ := 6 / p

private theorem cost_majorant (n N : ℕ) (hn : n ≤ N) : badCost n ≤
    ∑ t ∈ (Nat.primesLE N).powerset, if (∏ p ∈ t, p) ∣ n then ∏ p ∈ t, sixWeight p else 0 := by
  classical
  have hs : n.primeFactors ⊆ Nat.primesLE N := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hn,
      Nat.prime_of_mem_primeFactors hp⟩
  calc
    badCost n ≤ ∏ p ∈ n.primeFactors, (1 + sixWeight p) :=
      prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
        (fun p hp ↦ bad_le_six (Nat.prime_of_mem_primeFactors hp))
    _ = ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, sixWeight p := prod_one_add _
    _ ≤ _ := by
      apply sum_le_sum_of_injOn (s := n.primeFactors.powerset) (t := (Nat.primesLE N).powerset)
        id (Set.injOn_id _) _ _ _
      · simpa using (powerset_mono.mpr hs)
      · intro t ht
        have hd : (∏ p ∈ t, p) ∣ n := (prod_dvd_prod_of_subset t n.primeFactors (fun p ↦ p)
          (mem_powerset.mp ht)).trans n.prod_primeFactors_dvd
        simp [hd]
      · intro t _ _
        split_ifs
        · exact prod_nonneg fun _ _ ↦ by dsimp [sixWeight]; positivity
        · exact le_rfl

private theorem summed_majorant (N : ℕ) :
    (∑ j ∈ range N, badCost (j + 1)) ≤ N * ∏ p ∈ Nat.primesLE N, (1 + 6 / (p : ℝ) ^ 2) := by
  calc
    _ ≤ ∑ j ∈ range N, ∑ t ∈ (Nat.primesLE N).powerset,
        if (∏ p ∈ t, p) ∣ j + 1 then ∏ p ∈ t, sixWeight p else 0 :=
      sum_le_sum fun j hj ↦ cost_majorant _ _ (mem_range.mp hj)
    _ = ∑ t ∈ (Nat.primesLE N).powerset,
        ((N / (∏ p ∈ t, p) : ℕ) : ℝ) * ∏ p ∈ t, sixWeight p := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ ≤ ∑ t ∈ (Nat.primesLE N).powerset, (N : ℝ) * ∏ p ∈ t, (6 / (p : ℝ) ^ 2) := by
      refine sum_le_sum fun t _ ↦ ?_
      have hweight : 0 ≤ ∏ p ∈ t, sixWeight p :=
        prod_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
      have hd := mul_le_mul_of_nonneg_right
        (Nat.cast_div_le (α := ℝ) (m := N) (n := ∏ p ∈ t, p)) hweight
      apply hd.trans_eq
      rw [Nat.cast_prod, div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
      apply congrArg ((N : ℝ) * ·)
      refine prod_congr rfl fun p _ ↦ ?_
      simp only [sixWeight, div_div, sq]
    _ = _ := by rw [← mul_sum, ← prod_one_add]

/-- The shift penalty has bounded mean. The constant is independent of the endpoint. -/
private theorem mean_badCost : ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ,
    (∑ j ∈ range D, badCost (2 * (j + 1))) ≤ C * D := by
  let A := ∑' p : ℕ, 6 / (p : ℝ) ^ 2
  have hsum : Summable (fun p : ℕ ↦ 6 / (p : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 6
  refine ⟨2 * Real.exp A, by positivity, fun D ↦ ?_⟩
  have h0 (n : ℕ) : 0 ≤ badCost n := prod_nonneg fun _ _ ↦ sq_nonneg _
  have hn : (∑ j ∈ range D, badCost (2 * (j + 1))) ≤ ∑ i ∈ range (2 * D), badCost (i + 1) := by
    apply sum_le_sum_of_injOn (fun j : ℕ ↦ 2 * j + 1) _ _ _ _
    · intro i _ j _ h
      change 2 * i + 1 = 2 * j + 1 at h
      omega
    · simpa [image_subset_iff] using (fun j (hj : j < D) ↦ (show 2 * j + 1 < 2 * D by omega))
    · intro i _
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
    · exact fun i _ _ ↦ h0 _
  have hprod := Real.prod_one_add_le_exp_sum (Nat.primesLE (2 * D))
    (f := fun p : ℕ ↦ 6 / (p : ℝ) ^ 2)
  have hA : (∑ p ∈ Nat.primesLE (2 * D), 6 / (p : ℝ) ^ 2) ≤ A :=
    hsum.sum_le_tsum _ fun _ _ ↦ by positivity
  have he := (hprod (fun _ ↦ by positivity)).trans (Real.exp_le_exp.mpr hA)
  have hh := (hn.trans (summed_majorant (2 * D))).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  push_cast at hh
  linarith


/-- Primes in `(lo, X]` after removing the smaller endpoints counted by the pair sieve
at each displacement from one through `D`. -/
@[expose] public def separated (lo X D z : ℕ) := (Nat.primesLE X) \
  (range (lo + 1) ∪ (range D).biUnion (fun j ↦ primePairStarts (j + 1) z X))

/-- Every retained element is prime, strictly above `lo`, and at most `X`. -/
public theorem separated_spec {lo X D z p : ℕ} (hp : p ∈ separated lo X D z) :
    p.Prime ∧ lo < p ∧ p ≤ X := by
  obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
  have hlo : p ∉ range (lo + 1) := fun h ↦ hn (mem_union_left _ h)
  exact ⟨(Nat.mem_primesLE.mp hp).2, by simpa using hlo, (Nat.mem_primesLE.mp hp).1⟩

/-- When the sifting cutoff is at most `lo`, distinct retained primes are more than `D` apart. -/
public theorem separated_gap {lo X D z p q : ℕ} (hz : z ≤ lo) (hp : p ∈ separated lo X D z)
    (hq : q ∈ separated lo X D z) (hpq : p < q) : D < q - p := by
  by_contra! hgap
  obtain ⟨hp', hlp, _⟩ := separated_spec hp
  obtain ⟨hq', _, hqX⟩ := separated_spec hq
  apply (mem_sdiff.mp hp).2 (mem_union_right _ (mem_biUnion.mpr ?_))
  refine ⟨q - p - 1, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_range.mpr (by omega),
    by omega, hp', ?_⟩⟩
  rwa [show p + (q - p - 1 + 1)=q by omega]

private theorem separated_count (lo X D z : ℕ) : (Nat.primesLE X).card ≤
    (separated lo X D z).card + (lo + 1) + ∑ j ∈ range D, primePairCount (j + 1) z X := by
  let bad := (range D).biUnion fun j ↦ primePairStarts (j + 1) z X
  let gone := range (lo + 1) ∪ bad
  have hcov : Nat.primesLE X ⊆ separated lo X D z ∪ gone := by
    exact fun p hp ↦ by
      by_cases h : p ∈ gone
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, h⟩)
  have hb : bad.card ≤ ∑ j ∈ range D, primePairCount (j + 1) z X := card_biUnion_le
  have hg := card_union_le (range (lo + 1)) bad
  have hu := (card_le_card hcov).trans (card_union_le _ _)
  change _ ≤ (separated lo X D z).card + (range (lo + 1) ∪ bad).card at hu
  rw [card_range] at hg
  omega

private theorem close_pair_total : ∃ C : ℝ, 0 < C ∧ ∀ y z X R D : ℕ, 2 ≤ y → y ≤ z → y ^ 32 ≤ R →
    (∑ j ∈ range D, (primePairCount (j + 1) z X : ℝ)) ≤
      (2 * X * C / (Real.log y) ^ 2 + (R : ℝ) ^ 12) * D := by
  obtain ⟨C, hC, h⟩ := mean_badCost
  refine ⟨C, hC, fun y z X R D hy hyz hyR ↦ ?_⟩
  have hh := sum_le_sum (s := range D) (fun j _ ↦ uniform_pair_bound (j + 1) z X R y
    (Nat.succ_pos j) hy hyz hyR)
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hh
  have hmain := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h D)
    (show 0 ≤ 2 * (X : ℝ) by positivity)) (sq_nonneg (Real.log y))
  calc
    _ ≤ _ := hh
    _ ≤ 2 * X * (C * D) / (Real.log y) ^ 2 + D * (R : ℝ) ^ 12 :=
      add_le_add hmain le_rfl
    _ = _ := by ring


private theorem supply_arith {x l a C d T S U E F : ℝ}
    (hx : 0 ≤ x) (hl : 0 < l) (hc : 0 < C) (he : 0 ≤ E) (hd : d ≤ l)
    (hd' : d ≤ a / (8 * C) * l) (ht : a * x ≤ T * l) (hcount : T ≤ S + U + F)
    (hF : F ≤ (2 * x * C / l ^ 2 + E) * d) (hlow : (U + E * l) * l ≤ a * x / 4) :
    a / 2 * x ≤ S * l := by
  have main := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2 * x * C / l by positivity)
  have hid : (2 * x * C / l) * (a / (8 * C) * l) = a * x / 4 := by field_simp; ring
  rw [hid] at main
  have he' := mul_le_mul_of_nonneg_left hd (mul_nonneg he hl.le)
  have hh := mul_le_mul_of_nonneg_right hF hl.le
  have hid' : ((2 * x * C / l ^ 2 + E) * d) * l = (2 * x * C / l) * d + (E * l) * d := by field_simp
  rw [hid'] at hh
  linarith [mul_le_mul_of_nonneg_right hcount hl.le]

private theorem lower_errors {y a : ℝ} (hy : 2 ≤ y) (ha : 12 ≤ a * y) :
    (y ^ 256 + 1 + y ^ 384 * Real.log y) * Real.log y ≤ a * y ^ 512 / 4 := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hl : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
  have hln := Real.log_nonneg hy1
  have hh : y ^ 256 + 1 + y ^ 384 * Real.log y ≤ y ^ 256 + 1 + y ^ 384 * y :=
    add_le_add_right (mul_le_mul_of_nonneg_left hl (by positivity)) _
  have h := mul_le_mul hh hl hln (by positivity)
  have h257 : y ^ 257 ≤ y ^ 511 := pow_le_pow_right₀ hy1 (by decide)
  have h386 : y ^ 386 ≤ y ^ 511 := pow_le_pow_right₀ hy1 (by decide)
  have h1 : y ^ 1 ≤ y ^ 511 := pow_le_pow_right₀ hy1 (by decide)
  have ha' := mul_le_mul_of_nonneg_right ha (show 0 ≤ y ^ 511 by positivity)
  linarith only [h, h257, h386, h1, ha']

/-- There are constants `ε, c > 0` such that, for all sufficiently large natural numbers `y`
and every natural `D ≤ ε log y`, at least `c y^512 / log y` primes remain in `(y^256, y^512]`
after removing the starts of close pairs with sifting cutoff `y^64` and displacements `1` to `D`.
The retained primes are pairwise more than `D` apart. -/
public theorem separated_supply : ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ Y : ℕ, ∀ y ≥ Y, ∀ D : ℕ,
    (D : ℝ) ≤ ε * Real.log y →
      c * (y : ℝ) ^ 512 ≤ (separated (y ^ 256) (y ^ 512) D (y ^ 64)).card * Real.log y := by
  obtain ⟨C, hC, hpair⟩ := close_pair_total
  let a := Real.log 2 / 512
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨Y, hY⟩ := exists_nat_gt (12 / a)
  refine ⟨min 1 (a / (8 * C)), a / 2, lt_min (by norm_num) (by positivity), by positivity,
    max 4 Y, fun y hy D hD ↦ ?_⟩
  have hy4 : 4 ≤ y := (le_max_left ..).trans hy
  have hy2 : 2 ≤ y := by omega
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hyl : 0 < Real.log y := Real.log_pos (by linarith)
  have small_power (k : ℕ) (hk : k ≠ 0) : 4 ≤ y ^ k := hy4.trans (Nat.le_self_pow hk y)
  have hR := small_power 512 (by decide)
  have ht := Chebyshev.pi_ge_of_four_le hR
  rw [← Nat.primesLE_card_eq_primeCounting] at ht
  have ht' := (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < y ^ 512 by omega)))).mp ht
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at ht'
  have hn := separated_count (y ^ 256) (y ^ 512) D (y ^ 64)
  have hf := hpair y (y ^ 64) (y ^ 512) (y ^ 32) D hy2 (Nat.le_self_pow (by decide) _) le_rfl
  simp only [Nat.cast_pow, ← pow_mul, Nat.reduceMul] at hf
  have hyY : (Y : ℝ) ≤ y := by exact_mod_cast (le_max_right 4 Y).trans hy
  have haY := (div_le_iff₀ ha).mp (hY.le.trans hyY)
  have herr := lower_errors (a := a) hy' (by linarith)
  apply supply_arith (a := a) (C := C) (d := (D : ℝ)) (T := ((Nat.primesLE (y ^ 512)).card : ℝ))
    (U := (y : ℝ) ^ 256 + 1) (E := (y : ℝ) ^ 384)
    (F := ∑ j ∈ range D, (primePairCount (j + 1) (y ^ 64) (y ^ 512) : ℝ))
    (by positivity) hyl hC (by positivity)
  · exact hD.trans (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 (a / (8 * C))) hyl.le)
  · exact hD.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hyl.le)
  · dsimp only [a]; linarith
  · exact_mod_cast hn
  · exact hf
  · exact herr

end MathlibExt.NumberTheory.ReciprocalDivisorGaps
