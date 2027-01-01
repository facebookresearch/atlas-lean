/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.PowerOrdering
public import MathlibExt.NumberTheory.DivisorInDyadicInterval.Basic
public import MathlibExt.NumberTheory.DivisorInDyadicInterval.Profiles
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds

/-!
# Smooth sums of logarithmic divisor measures

The sum of `L(a)/a` over integers with prime factors less than `t` is bounded above by a
constant times `(log t)^(2-α) (log log t)^(-3/2)`, even with a weight `a^ε` for
`0 ≤ ε ≤ 1/log t` and `t ≥ 3`. The corresponding lower estimate at scale `n` holds
for integers up to `√n` with prime factors at most `n^(1/4)`.
-/

noncomputable section

namespace MathlibExt.NumberTheory.DivisorInDyadicInterval

-- The helpers up to the logarithmic scale are shared with
-- `MathlibExt.NumberTheory.DivisorInDyadicInterval.ExactlyOne`.
namespace Internal

/-! ### Squarefree products -/

section

open Finset Real

public abbrev baseProd (s : Finset ℕ) : ℕ := DisjointUnitSums.label s

lemma baseProd_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < baseProd s :=
  prod_pos fun p hp => (hs p hp).pos

-- Products determine finite sets of primes, a corollary of Mathlib's `Nat.primeFactors_prod`.
public lemma baseProd_injective {s t : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) (he : baseProd s = baseProd t) : s = t := by
  exact (Nat.primeFactors_prod hs).symm.trans ((congrArg Nat.primeFactors he).trans
    (Nat.primeFactors_prod ht))

public lemma baseProd_divisors {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (baseProd s).divisors.card = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [baseProd, DisjointUnitSums.label]
  | @insert p s hp ih =>
    have hq := hs p (mem_insert_self _ _)
    have ht := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (baseProd s) := by
      rw [hq.coprime_iff_not_dvd]
      intro hd
      have hm := (Nat.mem_primeFactors.mpr ⟨hq,hd,(baseProd_pos ht).ne'⟩)
      rw [show (baseProd s).primeFactors = s from Nat.primeFactors_prod ht] at hm
      exact hp hm
    have hd : p.divisors.card = 2 := by
      simpa using congrArg Finset.card (Nat.divisors_prime_pow hq 1)
    rw [show baseProd (insert p s) = p * baseProd s from prod_insert hp,
      Nat.Coprime.card_divisors_mul hcop, hd, ih ht, card_insert_of_notMem hp, pow_succ']

lemma log_baseProd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    log (baseProd s) = ∑ p ∈ s, log p := by
  rw [baseProd, DisjointUnitSums.label, Nat.cast_prod]
  exact Real.log_prod (fun p hp => by exact_mod_cast (hs p hp).ne_zero)

lemma fordMeasure_one : fordMeasure 1 = log 2 := by
  simp [fordMeasure, fordSet, Real.volume_Ico, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]

variable {P : ℕ → Finset ℕ} {A : ℝ}

@[expose] public def PrimeBlocks (P : ℕ → Finset ℕ) : Prop := ∀ i, ∀ p ∈ P i, Nat.Prime p

@[expose] public def SizeBound (P : ℕ → Finset ℕ) (A : ℝ) : Prop :=
  ∀ i, ∀ p ∈ P i, log p ≤ A * 2 ^ i

public lemma prime_of_mem_parcel (hp : PrimeBlocks P) {s : Finset ℕ} {w : List ℕ}
    (hs : s ∈ parcel P w) : ∀ p ∈ s, Nat.Prime p := by
  intro p h
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (parcel_subset hs h)
  exact hp i p hi

public lemma log_baseProd_le (hP : Separated P) (hp : PrimeBlocks P) (hA : SizeBound P A)
    {w : List ℕ} {s : Finset ℕ} (hs : s ∈ parcel P w) :
    log (baseProd s) ≤ A * 2 ^ w.length * sizeCost w := by
  rw [log_baseProd (prime_of_mem_parcel hp hs)]
  induction w generalizing s with
  | nil => simp [parcel] at hs; simp [hs, sizeCost]
  | cons b v ih =>
    obtain ⟨u,hu,t,ht,rfl⟩ := mem_parcel_cons.mp hs
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    rw [sum_union (parcel_disjoint hP hs ht), List.length_cons, sizeCost_cons]
    calc _ ≤ (∑ _p ∈ u, A * 2 ^ v.length) + A * 2 ^ v.length * sizeCost v :=
            add_le_add (sum_le_sum fun p h => hA v.length p (hs h)) (ih ht)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, hc, pow_succ]
        have h0 : 0 ≤ (b : ℝ) * A * 2 ^ v.length := by
          by_cases hb : b = 0
          · simp [hb]
          obtain ⟨p,hn⟩ := card_pos.mp (by omega : 0 < u.card)
          rw [mul_assoc]
          exact mul_nonneg (Nat.cast_nonneg _) ((log_natCast_nonneg p).trans (hA _ _ (hs hn)))
        linarith only [h0]

lemma measure_baseProd_cut (hP : Separated P) (hp : PrimeBlocks P) (hA : SizeBound P A)
    (hA' : log 2 ≤ A) {w : List ℕ} {s : Finset ℕ} (hs : s ∈ parcel P w)
    (j : ℕ) (hj : j ≤ w.length) :
    fordMeasure (baseProd s) ≤ A * 2 ^ (w.take j).sum * 2 ^ (w.length-j) *
      (1 + sizeCost (w.drop j)) := by
  induction j generalizing w s with
  | zero =>
    have h₁ := fordMeasure_le_log (baseProd_pos (prime_of_mem_parcel hp hs)).ne'
    have h₂ := log_baseProd_le hP hp hA hs
    have h₃ : A ≤ A * 2 ^ w.length := le_mul_of_one_le_right
      ((log_nonneg one_le_two).trans hA') (one_le_pow₀ one_le_two)
    simp only [List.take_zero, List.sum_nil, pow_zero, mul_one, Nat.sub_zero, List.drop_zero]
    linarith
  | succ j ih =>
    cases w with
    | nil => simp at hj
    | cons b v =>
      obtain ⟨u,hu,t,ht,rfl⟩ := mem_parcel_cons.mp hs
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
      have hu' := fun p h => hp _ p (hs h)
      have he : baseProd (u ∪ t) = baseProd t * baseProd u := by
        rw [mul_comm]; exact prod_union (parcel_disjoint hP hs ht)
      rw [he]
      refine (fordMeasure_mul_le _ _).trans ?_
      rw [baseProd_divisors hu', hc, Nat.cast_pow, Nat.cast_ofNat]
      refine (mul_le_mul_of_nonneg_left (ih ht (Nat.succ_le_succ_iff.mp hj))
        (by positivity)).trans_eq ?_
      simp only [List.take_succ_cons, List.sum_cons, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.drop_succ_cons, pow_add]
      ring

lemma primes_block_upper : ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ → Finset ℕ) (g : ℕ → ℝ) (A : ℝ) (n : ℕ),
    Separated P → PrimeBlocks P → SizeBound P A → log 2 ≤ A →
    (∀ p, 0 ≤ g p) → (∀ i, ∑ p ∈ P i, g p ≤ log 2) →
    ∑ s ∈ (blocks P n).powerset, (∏ p ∈ s, g p) * fordMeasure (baseProd s) ≤
      A * (K * scale n * decay n) := by
  obtain ⟨K,hK,H⟩ := block_upper
  refine ⟨K,hK,?_⟩
  intro P g A n hP hp hA hA' hg h
  refine H P g (fun s => fordMeasure (baseProd s)) A n hP hg h
    (fun _ => fordMeasure_nonneg _) ((log_pos one_lt_two).trans_le hA') ?_
  rintro w rfl s hs j hj
  exact measure_baseProd_cut hP hp hA hA' hs j hj

end

/-! ### Prime blocks of prescribed reciprocal mass -/

section

open Finset Real Filter

public def primeMass (m : ℕ) : ℝ := ∑ p ∈ Nat.primesBelow m, (p : ℝ)⁻¹

lemma primeMass_mono : Monotone primeMass := by
  intro a b hab
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
  intro p hp
  exact Nat.mem_primesBelow.mpr ⟨(Nat.lt_of_mem_primesBelow hp).trans_le hab,
    Nat.prime_of_mem_primesBelow hp⟩

lemma log_factor (p : ℕ) (hp : Nat.Prime p) :
    (p : ℝ)⁻¹ ≤ -log (1 - (p : ℝ)⁻¹) ∧
    -log (1 - (p : ℝ)⁻¹) ≤ (p : ℝ)⁻¹ + 2 * (1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have h : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  constructor
  · linarith [log_le_sub_one_of_pos h]
  · rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr h)).trans ?_
    rw [show (1 - (p : ℝ)⁻¹)⁻¹ = p / ((p : ℝ) - 1) by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp]
    have : 0 < (p : ℝ) - 1 := by linarith
    field_simp; nlinarith

public lemma primeMass_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    log (log t) - C ≤ primeMass t ∧ primeMass t ≤ log (log t) + C := by
  obtain ⟨A,hA,h⟩ := primeProdBelow_ge
  let f := fun p : ℕ => 1 / (p : ℝ) ^ 2
  have hf : Summable f := (Real.summable_one_div_nat_pow).mpr (by norm_num)
  have ha := log_nonneg hA
  have h0 : 0 ≤ ∑' p, f p := tsum_nonneg fun _ => by unfold f; positivity
  refine ⟨log A + 2 * ∑' p, f p, by positivity, ?_⟩
  intro t ht
  have hprod : -log (primeProdBelow t) = ∑ p ∈ Nat.primesBelow t, -log (1 - (p : ℝ)⁻¹) := by
    rw [primeProdBelow, Real.log_prod, sum_neg_distrib]
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ this)).ne'
  have hl : 0 < log t := log_pos (by exact_mod_cast ht)
  have hA0 : 0 < A := by linarith
  have h1 := log_le_log (primeProdBelow_pos t) (primeProdBelow_le_inv_log ht)
  have h2 := log_le_log (by positivity) (h t ht)
  rw [one_div, log_inv] at h1
  rw [one_div, log_inv, log_mul hA0.ne' hl.ne'] at h2
  have h3 : primeMass t ≤ -log (primeProdBelow t) := by
    rw [hprod]; exact sum_le_sum fun p hp => (log_factor _ (Nat.prime_of_mem_primesBelow hp)).1
  have h4 : -log (primeProdBelow t) ≤ primeMass t + 2 * ∑' p, f p := by
    rw [hprod]
    refine le_trans (sum_le_sum fun p hp => (log_factor p (Nat.prime_of_mem_primesBelow hp)).2) ?_
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hf.sum_le_tsum _ (fun p _ => by positivity)) (by norm_num))
  constructor <;> linarith

public lemma primeMass_top : Tendsto primeMass atTop atTop := by
  obtain ⟨C, _, h⟩ := primeMass_bounds
  have ht : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (r + C))]
    with t ht ht' using by linarith [(h t ht).1]

lemma primeMass_sub {a b : ℕ} (hab : a ≤ b) :
    primeMass b - primeMass a = ∑ p ∈ (Ico a b).filter Nat.Prime, (p : ℝ)⁻¹ := by
  have h : Nat.primesBelow a ⊆ Nat.primesBelow b := by
    intro p hp
    exact Nat.mem_primesBelow.mpr ⟨(Nat.lt_of_mem_primesBelow hp).trans_le hab,
      Nat.prime_of_mem_primesBelow hp⟩
  rw [primeMass, primeMass, ← sum_sdiff_eq_sub h]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  constructor
  · intro hu
    obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hl,hq⟩ := Nat.mem_primesBelow.mp hb
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt (fun h => ha
      (Nat.mem_primesBelow.mpr ⟨h,hq⟩)), hl⟩, hq⟩
  · intro hu
    obtain ⟨hu,hq⟩ := mem_filter.mp hu
    obtain ⟨ha,hb⟩ := mem_Ico.mp hu
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesBelow.mpr ⟨hb,hq⟩,
      fun h => (not_lt.mpr ha) (Nat.lt_of_mem_primesBelow h)⟩

lemma exists_endpoint {a : ℕ} (ha : 2 ≤ a) :
    ∃ b : ℕ, a < b ∧ log 2 ≤ primeMass b - primeMass a ∧
      primeMass b - primeMass a ≤ log 2 + (3 / a - 3 / b : ℝ) := by
  classical
  have hl : 0 < log 2 := log_pos one_lt_two
  have hx : ∃ b : ℕ, primeMass a + log 2 ≤ primeMass b :=
    (primeMass_top.eventually (eventually_ge_atTop _)).exists
  let b := Nat.find hx
  have hb : primeMass a + log 2 ≤ primeMass b := Nat.find_spec hx
  have hab : a < b := lt_of_not_ge (fun h => by linarith [primeMass_mono h])
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hh := Nat.find_min hx (show b - 1 < b by omega)
  have hu : primeMass b - primeMass (b-1) ≤ 1 / a := by
    rw [primeMass_sub (by omega)]
    have he : Ico (b-1) b = {b-1} := by ext; simp only [mem_Ico, mem_singleton]; omega
    rw [he]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => by positivity)).trans ?_
    rw [sum_singleton, ← one_div]
    exact one_div_le_one_div_of_le ha0 (by exact_mod_cast (show a ≤ b - 1 by omega))
  have hs : primeMass b - primeMass a ≤ ((b : ℝ) - a) / a := by
    rw [primeMass_sub hab.le]
    calc _ ≤ ∑ _p ∈ Ico a b, (a : ℝ)⁻¹ := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun p _ _ => by positivity)).trans ?_
          refine sum_le_sum fun p hp => ?_
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le ha0 (by exact_mod_cast (mem_Ico.mp hp).1)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le, div_eq_mul_inv]
  have hba : 3 * a ≤ 2 * (b : ℝ) := by
    rw [div_eq_mul_inv] at hs
    have h : (a : ℝ) * log 2 ≤ b - a := by
      rw [mul_comm, ← le_div_iff₀ ha0, div_eq_mul_inv]; linarith
    nlinarith [log_two_gt_d9]
  refine ⟨b, hab, by linarith, ?_⟩
  have h : (1 : ℝ) / a ≤ 3 / a - 3 / b := by field_simp; linarith
  linarith

@[expose] public def primeBlock (q : ℕ → ℕ) (i : ℕ) := (Ico (q i) (q (i+1))).filter Nat.Prime

-- Each member of a prime block is prime, by `Finset.mem_filter`.
public lemma primeBlock_prime (q : ℕ → ℕ) : PrimeBlocks (primeBlock q) :=
  fun _ _ hp => (mem_filter.mp hp).2

public lemma primeBlock_sep {q : ℕ → ℕ} (hq : StrictMono q) : Separated (primeBlock q) := by
  intro i
  refine disjoint_left.mpr fun p hp hp' => ?_
  obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hp'
  have hle := hq.monotone (show j+1 ≤ i from mem_range.mp hj)
  have h1 := (mem_Ico.mp (mem_filter.mp hp).1).1
  have h2 := (mem_Ico.mp (mem_filter.mp hp').1).2
  omega

lemma mem_blocks_iff {q : ℕ → ℕ} (hq : StrictMono q) {p i : ℕ} :
    p ∈ blocks (primeBlock q) i ↔ q 0 ≤ p ∧ p < q i ∧ p.Prime := by
  induction i with
  | zero => simp [blocks]; omega
  | succ i ih =>
    rw [blocks_succ, mem_union, ih, primeBlock, mem_filter, mem_Ico]
    have := hq.monotone (Nat.zero_le i)
    have := hq (Nat.lt_succ_self i)
    grind

public structure Partition (q : ℕ → ℕ) : Prop where
  initial : 2 ≤ q 0
  incr : StrictMono q
  lower : ∀ i, log 2 ≤ primeMass (q (i+1)) - primeMass (q i)
  upper : ∀ i, primeMass (q (i+1)) - primeMass (q i) ≤ log 2 + (3 / q i - 3 / q (i+1))

public lemma partition_from {a : ℕ} (ha : 2 ≤ a) : ∃ q : ℕ → ℕ, q 0 = a ∧ Partition q := by
  choose f hf using fun x : {n : ℕ // 2 ≤ n} => exists_endpoint x.property
  let next (x : {n : ℕ // 2 ≤ n}) : {n : ℕ // 2 ≤ n} :=
    ⟨f x, x.property.trans (hf x).1.le⟩
  let z : ℕ → {n : ℕ // 2 ≤ n} := Nat.rec ⟨a,ha⟩ fun _ x => next x
  refine ⟨fun i => (z i).val, rfl, ?_⟩
  constructor
  · exact ha
  · exact strictMono_nat_of_lt_succ fun i => (hf (z i)).1
  · intro i; exact (hf (z i)).2.1
  · intro i; exact (hf (z i)).2.2

variable {q : ℕ → ℕ}

lemma Partition.basic (h : Partition q) (i : ℕ) : 2 ≤ q i :=
  h.initial.trans (h.incr.monotone (Nat.zero_le i))

lemma Partition.bounds (h : Partition q) (i : ℕ) :
    primeMass (q 0) + i * log 2 ≤ primeMass (q i) ∧
    primeMass (q i) ≤ primeMass (q 0) + i * log 2 + (3 / q 0 - 3 / q i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ]; constructor <;> linarith [h.lower i, h.upper i]

public lemma Partition.size (h : Partition q) :
    ∃ A : ℝ, log 2 ≤ A ∧ SizeBound (primeBlock q) A := by
  obtain ⟨C,_,hc⟩ := primeMass_bounds
  let D := primeMass (q 0) + log 2 + 3 / q 0 + C
  refine ⟨max (log 2) (exp D), le_max_left _ _, ?_⟩
  intro i p hp
  have hlt := (mem_Ico.mp (mem_filter.mp hp).1).2
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (primeBlock_prime q i p hp).pos
  have hh : log (log (q (i+1))) ≤ D + i * log 2 := by
    have h1 := (h.bounds (i+1)).2
    rw [Nat.cast_succ] at h1
    unfold D
    linarith only [h1, (hc _ (h.basic (i+1))).1, show 0 ≤ (3 : ℝ) / q (i+1) by positivity]
  have hx : 0 < log (q (i+1)) := log_pos (by exact_mod_cast h.basic (i+1))
  rw [log_le_iff_le_exp hx, exp_add, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] at hh
  exact (log_le_log hpos (Nat.cast_le.mpr hlt.le)).trans (hh.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

public lemma Partition.large (h : Partition q) {B C : ℝ} (hB : 0 < B)
    (hc : ∀ t : ℕ, 2 ≤ t → primeMass t ≤ log (log t) + C)
    (hb : log B + C ≤ primeMass (q 0)) (i : ℕ) : B * 2 ^ i ≤ log (q i) := by
  have hx : 0 < log (q i) := log_pos (by exact_mod_cast h.basic i)
  rw [← log_le_log_iff (by positivity) hx, log_mul hB.ne' (by positivity), log_pow]
  linarith [(h.bounds i).1, hc _ (h.basic i)]

lemma Partition.block_mass (h : Partition q) (i : ℕ) :
    (∑ p ∈ primeBlock q i, (p : ℝ)⁻¹) = primeMass (q (i+1)) - primeMass (q i) :=
  (primeMass_sub (h.incr (Nat.lt_succ_self i)).le).symm

public lemma Partition.weight (h : Partition q) : ∃ g : ℕ → ℝ, (∀ p, 0 ≤ g p) ∧
    (∀ p, g p ≤ (p : ℝ)⁻¹) ∧ (∀ i, ∑ p ∈ primeBlock q i, g p = log 2) := by
  classical
  let idx (p : ℕ) := if h : ∃ i, p ∈ primeBlock q i then h.choose else 0
  have hi (p i : ℕ) (hp : p ∈ primeBlock q i) : idx p = i := by
    have hx : ∃ i, p ∈ primeBlock q i := ⟨i,hp⟩
    rw [show idx p = hx.choose by simp [idx,hx]]
    have hq := primeBlock_sep h.incr
    have hd {i j : ℕ} (hij : i < j) (hi : p ∈ primeBlock q i) (hj : p ∈ primeBlock q j) :
        False := disjoint_left.mp (hq j) hj (mem_biUnion.mpr ⟨i, mem_range.mpr hij, hi⟩)
    rcases lt_trichotomy hx.choose i with hl|he|hl
    · exact (hd hl hx.choose_spec hp).elim
    · exact he
    · exact (hd hl hp hx.choose_spec).elim
  let M (i : ℕ) := primeMass (q (i+1)) - primeMass (q i)
  have hm : ∀ i, 0 < M i := fun i => (log_pos one_lt_two).trans_le (h.lower i)
  refine ⟨fun p => log 2 / M (idx p) * (p : ℝ)⁻¹, ?_, ?_, ?_⟩
  · intro p; have := hm (idx p); positivity
  · intro p; exact mul_le_of_le_one_left (by positivity) ((div_le_one (hm _)).mpr (h.lower _))
  · intro i
    calc _ = ∑ p ∈ primeBlock q i, log 2 / M i * (p : ℝ)⁻¹ :=
            sum_congr rfl fun p hp => by simp only [hi p i hp]
      _ = _ := by rw [← mul_sum, h.block_mass]; exact div_mul_cancel₀ _ (hm i).ne'

end

/-! ### Average overlap after adjoining one prime -/

section

open Finset Real MeasureTheory

@[expose] public def cell (d : ℕ) := Set.Ico (log d - log 2) (log d)

@[expose] public def common (d e p : ℕ) : Set ℝ :=
  cell d ∩ (fun t : ℝ => t + -log p) ⁻¹' cell e

lemma measurable_fordSet (a : ℕ) : MeasurableSet (fordSet a) :=
  measurableSet_biUnion _ fun _ _ => measurableSet_Ico

lemma common_le (d e p : ℕ) : volume.real (common d e p) ≤ 1 := by
  have h : volume.real (cell d) ≤ 1 := by
    rw [cell, Real.volume_real_Ico, sub_sub_cancel]; exact max_le (by linarith [log_two_lt_d9])
      zero_le_one
  exact (measureReal_mono (Set.inter_subset_left (s := cell d))
    (show volume (cell d) ≠ ⊤ by simp [cell])).trans h

lemma union_le (a p : ℕ) (hp : 0 < p) :
    2 * fordMeasure a ≤ fordMeasure (a * p) +
      ∑ d ∈ a.divisors, ∑ e ∈ a.divisors, volume.real (common d e p) := by
  let T := fun t : ℝ => t + -log p
  have ht : Measurable T := by unfold T; fun_prop
  have hu : fordSet a ∪ T ⁻¹' fordSet a ⊆ fordSet (a * p) := by
    intro x hx
    rcases hx with h | h
    · simp only [fordSet, Set.mem_iUnion] at h ⊢
      obtain ⟨d,hd,hx⟩ := h
      obtain ⟨hd,ha⟩ := Nat.mem_divisors.mp hd
      exact ⟨d, Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hd p, mul_ne_zero ha hp.ne'⟩, hx⟩
    · simp only [Set.mem_preimage, fordSet, Set.mem_iUnion, Set.mem_Ico, T] at h ⊢
      obtain ⟨d,hd,h1,h2⟩ := h
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      obtain ⟨hd,ha⟩ := Nat.mem_divisors.mp hd
      refine ⟨d * p, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hd p, mul_ne_zero ha hp.ne'⟩,
        ?_⟩
      rw [Nat.cast_mul, Real.log_mul hd0 (by positivity)]
      constructor <;> linarith
  have hv : volume (T ⁻¹' fordSet a) = volume (fordSet a) := measure_preimage_add_right _ _ _
  have he := measureReal_union_add_inter ((measurable_fordSet a).preimage ht)
    (volume_fordSet_lt_top a).ne (hv.trans_ne (volume_fordSet_lt_top a).ne)
  have ht' : volume.real (T ⁻¹' fordSet a) = fordMeasure a := congrArg ENNReal.toReal hv
  rw [ht', show volume.real (fordSet a) = fordMeasure a from rfl, ← two_mul] at he
  rw [← he]
  refine add_le_add (measureReal_mono hu (volume_fordSet_lt_top _).ne) ?_
  change volume.real ((⋃ d ∈ a.divisors, cell d) ∩ T ⁻¹' (⋃ e ∈ a.divisors, cell e)) ≤ _
  rw [Set.iUnion₂_inter]
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun d _ => ?_)
  rw [Set.preimage_iUnion₂, Set.inter_iUnion₂]
  exact measureReal_biUnion_finset_le _ _

public lemma common_sum_le (d e : ℕ) (P : Finset ℕ) (Y : ℝ) (hY : 0 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hb : ∀ p ∈ P, Y ≤ log p) (g : ℕ → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hle : ∀ p ∈ P, g p ≤ (p : ℝ)⁻¹) :
    ∑ p ∈ P, g p * volume.real (common d e p) ≤ 8 / Y := by
  classical
  let X := exp (log d - log e)
  have hX : 0 < X := exp_pos _
  let Q := P.filter fun p => (common d e p).Nonempty
  have hq : ∀ p ∈ Q, X ≤ (p : ℝ) * 2 ∧ (p : ℝ) ≤ 2 * X := by
    intro p h
    obtain ⟨hp',t,⟨h1,h2⟩,h3,h4⟩ := mem_filter.mp h
    change log d - log 2 ≤ t at h1
    change t < log d at h2
    change log e - log 2 ≤ t + -log p at h3
    change t + -log p < log e at h4
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hp p hp').pos
    have hx : log X = log d - log e := log_exp _
    rw [← Real.log_le_log_iff hX (by positivity), ← Real.log_le_log_iff hp0 (by positivity),
      log_mul hp0.ne' (by norm_num), log_mul (by norm_num) hX.ne', hx]
    constructor <;> linarith
  have hθ : ∑ p ∈ Q, log p ≤ Real.log 4 * (2 * X) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity))
    unfold Chebyshev.theta
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => log_natCast_nonneg p)
    intro p h
    have hpr := hp p (mem_filter.mp h).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, Nat.le_floor (hq p h).2⟩, hpr⟩
  have he : ∑ p ∈ P, g p * volume.real (common d e p) =
      ∑ p ∈ Q, g p * volume.real (common d e p) := by
    symm
    refine sum_subset (filter_subset _ _) fun p hp' hn => ?_
    have h : common d e p = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun h => hn (mem_filter.mpr ⟨hp', h⟩))
    simp [h]
  rw [he]
  calc _ ≤ ∑ p ∈ Q, 2 * log p / (X * Y) := by
        refine sum_le_sum fun p h => ?_
        have hm := (mem_filter.mp h).1
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hp p hm).pos
        refine (mul_le_of_le_one_right (hg p) (common_le d e p)).trans ((hle p hm).trans ?_)
        rw [← one_div, div_le_div_iff₀ hp0 (by positivity), one_mul]
        calc X * Y ≤ p * 2 * log p := mul_le_mul (hq p h).1 (hb p hm) hY.le (by positivity)
          _ = _ := by ring
    _ = 2 * (∑ p ∈ Q, log p) / (X * Y) := by rw [← sum_div, ← mul_sum]
    _ ≤ 2 * (log 4 * (2 * X)) / (X * Y) := by gcongr
    _ ≤ _ := by
      have hl : log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num; linarith [log_two_lt_d9]
      field_simp; linarith

lemma average_measure (a : ℕ) (P : Finset ℕ) (Y : ℝ) (hY : 0 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hb : ∀ p ∈ P, Y ≤ log p) (g : ℕ → ℝ)
    (hg : ∀ p, 0 ≤ g p) (hle : ∀ p ∈ P, g p ≤ (p : ℝ)⁻¹) :
    (∑ p ∈ P, g p) * (2 * fordMeasure a) ≤ (∑ p ∈ P, g p * fordMeasure (a * p)) +
      (a.divisors.card : ℝ) ^ 2 * (8 / Y) := by
  rw [sum_mul]
  calc _ ≤ ∑ p ∈ P, g p * (fordMeasure (a * p) +
          ∑ d ∈ a.divisors, ∑ e ∈ a.divisors, volume.real (common d e p)) :=
            sum_le_sum fun p h => mul_le_mul_of_nonneg_left (union_le a p (hp p h).pos) (hg p)
    _ ≤ _ := by
      simp only [mul_add, mul_sum, sum_add_distrib]
      apply add_le_add_right
      rw [sum_comm]
      calc _ ≤ ∑ _d ∈ a.divisors, ∑ _e ∈ a.divisors, 8 / Y := by
            refine sum_le_sum fun d _ => ?_
            rw [sum_comm]
            exact sum_le_sum fun e _ => common_sum_le d e P Y hY hp hb g hg hle
        _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

public lemma remaining_weight (P s : Finset ℕ) (g : ℕ → ℝ) (Y : ℝ) (hY : 0 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p) (hb : ∀ p ∈ P, Y ≤ log p)
    (hle : ∀ p ∈ P, g p ≤ (p : ℝ)⁻¹) (h : ∑ p ∈ P, g p = log 2) :
    log 2 ≤ (∑ p ∈ P \ s, g p) + 2 ^ s.card / Y := by
  have ht : ∑ p ∈ P ∩ s, g p ≤ 2 ^ s.card / Y := by
    calc _ ≤ ∑ _p ∈ P ∩ s, 1 / Y := by
          refine sum_le_sum fun p h => ?_
          have hm := (mem_inter.mp h).1
          have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hp p hm).pos
          have hy : Y ≤ p := (hb p hm).trans (by linarith [log_le_sub_one_of_pos hp0])
          exact (hle p hm).trans (by rw [← one_div]; exact one_div_le_one_div_of_le hY hy)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
        apply div_le_div_of_nonneg_right _ hY.le
        exact_mod_cast (card_le_card (inter_subset_right (s₁ := P) (s₂ := s))).trans
          (Nat.lt_two_pow_self).le
  have he := sum_sdiff (f := g) (inter_subset_left (s₁ := P) (s₂ := s))
  rw [show P \ (P ∩ s) = P \ s by ext; simp, h] at he
  linarith

lemma insertion_average (s P : Finset ℕ) (g : ℕ → ℝ) (ε : ℝ) (i : ℕ) (hε : 0 < ε)
    (hs : ∀ p ∈ s, Nat.Prime p) (hp : ∀ p ∈ P, Nat.Prime p)
    (hb : ∀ p ∈ P, 10 / ε * 2 ^ i ≤ log p) (hg : ∀ p, 0 ≤ g p)
    (hle : ∀ p ∈ P, g p ≤ (p : ℝ)⁻¹) (h : ∑ p ∈ P, g p = log 2) :
    log 2 * (fordMeasure (baseProd s) / 2 ^ s.card - ε * 2 ^ s.card / 2 ^ i) ≤
      ∑ p ∈ P \ s, g p * (fordMeasure (baseProd (insert p s)) / 2 ^ (insert p s).card) := by
  let Y := 10 / ε * 2 ^ i
  let a := baseProd s
  let W := (2 : ℝ) ^ s.card
  have hW : 0 < W := by unfold W; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hd : (a.divisors.card : ℝ) = W := by
    unfold a W; exact_mod_cast baseProd_divisors hs
  have hl := fordMeasure_le_card_mul_log_two a
  rw [hd] at hl
  have h0 := fordMeasure_nonneg a
  have h1 : fordMeasure a ≤ W :=
    hl.trans (mul_le_of_le_one_right hW.le (by linarith [log_two_lt_d9]))
  have hh := average_measure a (P \ s) Y hY (fun p h => hp p (mem_sdiff.mp h).1)
    (fun p h => hb p (mem_sdiff.mp h).1) g hg (fun p h => hle p (mem_sdiff.mp h).1)
  rw [hd] at hh
  have hw := remaining_weight P s g Y hY hp hb hle h
  have h2 : log 2 * (2 * fordMeasure a) ≤ (∑ p ∈ P \ s, g p * fordMeasure (a * p)) +
      10 * W ^ 2 / Y := by
    change log 2 ≤ (∑ p ∈ P \ s, g p) + W / Y at hw
    have ht := mul_le_mul_of_nonneg_right hw (show 0 ≤ 2 * fordMeasure a by positivity)
    have hu := mul_le_mul_of_nonneg_left h1 (show 0 ≤ W / Y by positivity)
    simp only [div_eq_mul_inv] at ht hu hh ⊢
    linarith only [hh, ht, hu]
  have h3 : 10 * W ^ 2 / Y ≤ 2 * log 2 * ε * W ^ 2 / 2 ^ i := by
    unfold Y; field_simp; linarith [log_two_gt_d9]
  calc _ ≤ (∑ p ∈ P \ s, g p * fordMeasure (a * p)) / (2 * W) := by
        rw [le_div_iff₀ (by positivity)]
        change log 2 * (fordMeasure a / W - ε * W / 2 ^ i) * (2 * W) ≤ _
        rw [mul_assoc, sub_mul, div_mul_eq_mul_div, mul_left_comm (fordMeasure a),
          ← mul_assoc (2 : ℝ) (fordMeasure a) W, mul_div_cancel_right₀ _ hW.ne']
        simp only [div_eq_mul_inv] at h2 h3 ⊢
        linarith only [h2, h3]
    _ = _ := by
      rw [sum_div]; refine sum_congr rfl fun p hp => ?_
      have hn := (mem_sdiff.mp hp).2
      rw [show baseProd (insert p s) = a * p by
            unfold a baseProd DisjointUnitSums.label; rw [prod_insert hn, mul_comm],
        card_insert_of_notMem hn, pow_succ']
      exact mul_div_assoc _ _ _

end

/-! ### Logarithmic scale -/

section

open Real Filter
open DivisorInDyadicIntervalErdosProblem446Wanted

@[expose] public def shape (t : ℕ) : ℝ := log t ^ (2 - fordExponent) * log (log t) ^ (-(3 / 2 : ℝ))

lemma beta_pos : 0 < 2 - fordExponent := by
  have h : -1 < log (log 2) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), Real.exp_neg]
    have : (exp 1)⁻¹ < 1 / 2 := by
      rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [exp_one_gt_d9])
    linarith [log_two_gt_d9]
  unfold fordExponent
  linarith [div_pos (by linarith : 0 < 1 + log (log 2)) (by positivity : 0 < log 2)]

lemma shape_scale (n : ℕ) : scale n = ((2 : ℝ) ^ n) ^ (2 - fordExponent) := by
  have he : (2 : ℝ) ^ (2 - fordExponent) = 2 * log 2 * exp 1 := by
    apply Real.log_injOn_pos
    · exact Set.mem_Ioi.mpr (by positivity)
    · exact Set.mem_Ioi.mpr (by positivity)
    have hp : 0 < log 2 := by positivity
    rw [log_rpow (by norm_num), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hp.ne', log_exp, fordExponent]
    field_simp; ring
  rw [scale, ← he, ← Real.rpow_mul_natCast (by norm_num), mul_comm,
    Real.rpow_natCast_mul (by norm_num)]

lemma shape_decay (n : ℕ) : decay n = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  rw [decay_eq, one_div, Real.rpow_neg (by positivity)]

lemma log_log_pos {t : ℕ} (ht : 3 ≤ t) : 1 < log t := by
  exact lt_of_lt_of_le (by linarith [log_three_gt_d9] : 1 < log 3)
    (log_le_log (by norm_num) (by exact_mod_cast ht))

lemma upper_scale {q : ℕ → ℕ} (hq : Partition q) : ∃ D : ℝ, 0 < D ∧ ∀ t : ℕ, 3 ≤ t →
    ∃ n : ℕ, t ≤ q n ∧ scale n * decay n ≤ D * shape t := by
  obtain ⟨C, hC, h⟩ := primeMass_bounds
  let B := exp (-C)
  have hB : 0 < B := exp_pos _
  have hB' : B ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hC)
  have hM : log B + C ≤ primeMass (q 0) := by
    rw [log_exp, neg_add_cancel]; unfold primeMass; positivity
  have hq' := hq.large hB (fun t ht => (h t ht).2) hM
  refine ⟨(2 / B) ^ (2 - fordExponent), by positivity, ?_⟩
  intro t ht
  have hl := log_log_pos ht
  have h0 : 0 < log t := by linarith
  have hll := log_pos hl
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near ((one_le_div hB).mpr (hB'.trans hl.le))
    (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hB] at hm
  rw [div_lt_iff₀ hB] at hm'
  refine ⟨m+1, ?_, ?_⟩
  · have hx : log t ≤ log (q (m+1)) := by linarith [hq' (m+1)]
    have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hq0 : 0 < (q (m+1) : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) (hq.basic (m+1))
    exact_mod_cast (log_le_log_iff ht' hq0).mp hx
  have h1 : (2 : ℝ) ^ (m+1) ≤ 2 / B * log t := by
    rw [pow_succ, div_mul_eq_mul_div, le_div_iff₀ hB]; linarith
  have h2 : log (log t) ≤ ((m+1 : ℕ) : ℝ) + 1 := by
    have hh : log t ≤ (2 : ℝ) ^ (m+1) := hm'.le.trans (mul_le_of_le_one_right (by positivity) hB')
    have hh' := log_le_log h0 hh
    rw [log_pow] at hh'; push_cast at hh' ⊢
    nlinarith [log_two_lt_d9, Nat.cast_nonneg (α := ℝ) m]
  rw [shape_scale, shape_decay, shape, ← mul_assoc, ← Real.mul_rpow (by positivity) h0.le]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) h1 beta_pos.le)
    (Real.rpow_le_rpow_of_nonpos hll h2 (by norm_num)) (by positivity) (by positivity)

public lemma lower_scale (B : ℝ) (hB : 2 ≤ B) : ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℕ in atTop,
    ∃ n : ℕ, B * 2 ^ n ≤ log t ∧ shape t ≤ D * (scale n * decay n) := by
  have hB0 : 0 < B := by linarith
  have h2 : 0 < log 2 := by positivity
  refine ⟨(2 * B) ^ (2 - fordExponent) * log 2 ^ (-(3 / 2 : ℝ)), by positivity, ?_⟩
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop B)] with t ht
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hB0).mpr ht) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hB0, mul_comm] at hn
  rw [div_lt_iff₀ hB0, pow_succ] at hn'
  refine ⟨n,hn,?_⟩
  have hx : 0 < log t := hB0.trans_le ht
  have h1 : log t ≤ 2 * B * 2 ^ n := by linarith
  have h2' : log 2 * (n + 1 : ℝ) ≤ log (log t) := by
    have hh := (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ (2:ℝ)^n)).trans hn
    rw [← pow_succ'] at hh
    have := log_le_log (by positivity) hh
    rw [log_pow, Nat.cast_succ, mul_comm] at this
    exact this
  rw [shape, shape_scale, shape_decay]
  refine (mul_le_mul (Real.rpow_le_rpow hx.le h1 beta_pos.le)
    (Real.rpow_le_rpow_of_nonpos (by positivity) h2' (by norm_num))
    (Real.rpow_nonneg (log_nonneg (by linarith : 1 ≤ log t)) _) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow h2.le (by positivity)]; ring

end

end Internal

open Internal

/-! ### Prime powers and Rankin weights -/

section

open Finset Real

def tailConst (r : ℝ) := r / (1 - r) ^ 2 + 3 * (1 - r)⁻¹

lemma tailConst_nonneg {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) : 0 ≤ tailConst r := by
  have := sub_pos.mpr hr; unfold tailConst; positivity

lemma tail_sum {r x : ℝ} (hx : 0 ≤ x) (hle : x ≤ r) (hr : r < 1) (N : ℕ) :
    ∑ i ∈ range N, (i + 3 : ℝ) * x ^ i ≤ tailConst r := by
  have h0 := hx.trans hle
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 hr
  simp only [Nat.Ico_zero_eq_range, pow_zero, one_div] at hg
  calc _ ≤ ∑ i ∈ range N, (i + 3 : ℝ) * r ^ i := by gcongr
    _ ≤ _ := by
      simp only [add_mul, sum_add_distrib, ← mul_sum, tailConst]
      exact add_le_add
        (sum_le_hasSum _ (fun n _ => by positivity) (hasSum_coe_mul_geometric_of_norm_lt_one hn))
        (mul_le_mul_of_nonneg_left hg (by norm_num))

def factorCost (r x g : ℝ) := 2 * (x - g) + tailConst r * x ^ 2

lemma prime_power_measure (a : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    fordMeasure (a * p ^ e) ≤ (e + 1 : ℝ) * fordMeasure a := by
  have h := fordMeasure_mul_le a (p ^ e)
  rwa [Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_succ] at h

lemma prime_power_tail (a : ℕ) {p : ℕ} (hp : p.Prime) {r x : ℝ} (hx : 0 ≤ x)
    (hle : x ≤ r) (hr : r < 1) (N : ℕ) :
    ∑ j ∈ range N, x ^ (2+j) * fordMeasure (a * p ^ (2+j)) ≤
      tailConst r * x ^ 2 * fordMeasure a := by
  calc _ ≤ ∑ j ∈ range N, ((j + 3 : ℝ) * x ^ j) * (x ^ 2 * fordMeasure a) := by
        refine sum_le_sum fun j _ => ?_
        refine (mul_le_mul_of_nonneg_left (prime_power_measure a hp (2+j))
          (pow_nonneg hx _)).trans_eq ?_
        rw [pow_add]; push_cast; ring
    _ ≤ _ := by
      rw [← sum_mul, mul_assoc (tailConst r)]
      exact mul_le_mul_of_nonneg_right (tail_sum hx hle hr N)
        (mul_nonneg (sq_nonneg _) (fordMeasure_nonneg _))

lemma prime_power_sum (a : ℕ) {p : ℕ} (hp : p.Prime) {r x g : ℝ} (hg : 0 ≤ g)
    (hx : g ≤ x) (hle : x ≤ r) (hr : r < 1) (N : ℕ) :
    ∑ j ∈ range N, x ^ j * fordMeasure (a * p ^ j) ≤
      exp (factorCost r x g) * (fordMeasure a + g * fordMeasure (a * p)) := by
  have hx0 := hg.trans hx
  have he : 0 ≤ factorCost r x g := add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx))
    (mul_nonneg (tailConst_nonneg (hx0.trans hle) hr) (sq_nonneg _))
  have h0 := fordMeasure_nonneg a
  have h1 := fordMeasure_nonneg (a * p)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (show N ≤ 2 + N by omega))
    (fun j _ _ => mul_nonneg (pow_nonneg hx0 _) (fordMeasure_nonneg _))).trans ?_
  rw [sum_range_add, sum_range_succ, sum_range_one]
  simp only [pow_zero, mul_one, one_mul, pow_one]
  have hw : fordMeasure (a * p) ≤ 2 * fordMeasure a := by
    simpa [one_add_one_eq_two] using prime_power_measure a hp 1
  have htail := prime_power_tail a hp hx0 hle hr N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (factorCost r x g))
    (add_nonneg h0 (mul_nonneg hg h1)))
  have hpos := mul_nonneg he (mul_nonneg hg h1)
  unfold factorCost at hpos ⊢
  linarith only [htail, mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hx), hpos]

def squareSum (P : Finset ℕ) (g : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ s ∈ P.powerset, (∏ p ∈ s, g p) * fordMeasure (a * baseProd s)

lemma squareSum_nonneg (P : Finset ℕ) (g : ℕ → ℝ) (a : ℕ) (hg : ∀ p, 0 ≤ g p) :
    0 ≤ squareSum P g a :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun p _ => hg p) (fordMeasure_nonneg _)

lemma squareSum_insert {P : Finset ℕ} {p : ℕ} (hn : p ∉ P) (g : ℕ → ℝ) (a : ℕ) :
    squareSum (insert p P) g a =
    ∑ s ∈ P.powerset, (∏ q ∈ s, g q) *
      (fordMeasure (a * baseProd s) + g p * fordMeasure (a * baseProd s * p)) := by
  rw [squareSum, sum_powerset_insert hn, ← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hn' : p ∉ s := fun h => hn (mem_powerset.mp hs h)
  rw [prod_insert hn', show baseProd (insert p s) = p * baseProd s from prod_insert hn',
    show a * (p * baseProd s) = a * baseProd s * p by ring]; ring

lemma squareSum_local (P : Finset ℕ) (a : ℕ) {p : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) {r x : ℝ} (hx : g p ≤ x) (hle : x ≤ r)
    (hr : r < 1) (N : ℕ) :
    (∑ j ∈ range N, x ^ j * squareSum P g (a * p ^ j)) ≤
      exp (factorCost r x (g p)) * squareSum (insert p P) g a := by
  rw [squareSum_insert hn]
  simp only [squareSum, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun s hs => ?_
  calc _ = (∏ q ∈ s, g q) * ∑ j ∈ range N, x ^ j * fordMeasure (a * baseProd s * p ^ j) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
        rw [mul_right_comm a (p ^ j)]; ring
    _ ≤ _ := by
      rw [mul_left_comm (exp _)]
      exact mul_le_mul_of_nonneg_left (prime_power_sum _ hp (hg p) hx hle hr N)
        (prod_nonneg fun q _ => hg q)

lemma factored_step (P : Finset ℕ) {p : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (u : Finset (Nat.factoredNumbers (insert p P))) (f : ℕ → ℝ) (h : ∀ b, 0 ≤ f b) :
    ∃ (N : ℕ) (T : Finset (Nat.factoredNumbers P)),
      ∑ b ∈ u, f b ≤ ∑ i ∈ range N, ∑ b ∈ T, f (p ^ i * b) := by
  let e := Nat.equivProdNatFactoredNumbers hp hn
  let v := u.image e.symm
  let N := v.sup Prod.fst + 1
  let T := v.image Prod.snd
  refine ⟨N, T, ?_⟩
  rw [← sum_product']
  refine sum_le_sum_of_injOn e.symm e.symm.injective.injOn ?_ ?_ (fun _ _ _ => h _)
  · intro b hb
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup hb)), mem_image_of_mem _ hb⟩
  · intro b _
    have he : p ^ (e.symm b).1 * (e.symm b).2.val = b.val :=
      congrArg Subtype.val (e.apply_symm_apply b)
    simp only [he, le_refl]

lemma factored_bound (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (z r : ℝ) (hr : r < 1)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hb : ∀ p ∈ P, g p ≤ (p : ℝ) ^ z ∧ (p : ℝ) ^ z ≤ r)
    (u : Finset (Nat.factoredNumbers P)) (a : ℕ) :
    ∑ b ∈ u, ((b : ℕ) : ℝ) ^ z * fordMeasure (a * b) ≤
      exp (∑ p ∈ P, factorCost r ((p : ℝ) ^ z) (g p)) * squareSum P g a := by
  induction P using Finset.induction_on generalizing a with
  | empty =>
    have hs : u ⊆ {⟨1, by simp⟩} := by
      intro b _; apply mem_singleton.mpr; apply Subtype.ext
      simpa using b.property
    refine (sum_le_sum_of_subset_of_nonneg hs (fun b _ _ =>
      mul_nonneg (by positivity) (fordMeasure_nonneg _))).trans_eq ?_
    simp [squareSum, baseProd, DisjointUnitSums.label]
  | @insert p P hn ih =>
    have hpr := hp p (mem_insert_self _ _)
    have ⟨hx, hle⟩ := hb p (mem_insert_self _ _)
    obtain ⟨N,T,hT⟩ := factored_step P hpr hn u
      (fun b => (b : ℝ) ^ z * fordMeasure (a * b))
      (fun b => mul_nonneg (by positivity) (fordMeasure_nonneg _))
    let E := exp (∑ q ∈ P, factorCost r ((q : ℝ) ^ z) (g q))
    have he : 0 < E := exp_pos _
    refine hT.trans ?_
    calc _ ≤ ∑ i ∈ range N, E * (((p : ℝ) ^ z) ^ i * squareSum P g (a * p ^ i)) := by
          refine sum_le_sum fun i _ => ?_
          have H := ih (fun q h => hp q (mem_insert_of_mem h))
            (fun q h => hb q (mem_insert_of_mem h)) T (a * p ^ i)
          rw [mul_left_comm E]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ ((p : ℝ)^z)^i))
          rw [mul_sum]
          refine sum_le_sum fun b _ => ?_
          simp only [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity : 0 ≤ (p:ℝ)^i)
            (Nat.cast_nonneg _), ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
            mul_comm (i : ℝ) z, Real.rpow_mul_natCast (Nat.cast_nonneg p), mul_assoc, le_refl]
      _ ≤ _ := by
        rw [← mul_sum, sum_insert hn, exp_add, mul_comm (exp _) E, mul_assoc]
        exact mul_le_mul_of_nonneg_left (squareSum_local P a hpr hn g hg hx hle hr N) he.le

end

/-! ### Lower estimate -/

section

open Finset Filter Real
open DivisorInDyadicIntervalErdosProblem446Wanted

lemma small_product {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (h : 4 * log a ≤ log t) : a * a ≤ t ∧ a ∈ Nat.smoothNumbers (Nat.sqrt (Nat.sqrt t) + 1) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have he : a * a * (a * a) ≤ t := by
    have hle : (a : ℝ) ^ 4 ≤ t := by
      rw [← log_le_log_iff (by positivity) ht', log_pow]; norm_num; exact h
    exact_mod_cast (show (a : ℝ) * a * (a * a) ≤ t from le_trans (by ring_nf; exact le_rfl) hle)
  have ha1 := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr he)
  have hs := Nat.le_mul_of_pos_right (a*a) (Nat.mul_pos ha ha)
  refine ⟨hs.trans he, Nat.mem_smoothNumbers'.mpr fun p hp hd => ?_⟩
  exact Nat.lt_succ_of_le ((Nat.le_of_dvd ha hd).trans ha1)

lemma sum_baseProd_le (t : ℕ) (g : ℕ → ℝ) (S : Finset (Finset ℕ))
    (ht : 0 < t) (hg : ∀ p, 0 ≤ g p) (hle : ∀ p, g p ≤ (p : ℝ)⁻¹)
    (hp : ∀ s ∈ S, ∀ p ∈ s, Nat.Prime p) (hb : ∀ s ∈ S, 4 * log (baseProd s) ≤ log t) :
    ∑ s ∈ S, (∏ p ∈ s, g p) * fordMeasure (baseProd s) ≤
      ∑' a : Nat.smoothNumbers (Nat.sqrt (Nat.sqrt t) + 1),
        (if (a : ℕ) * a ≤ t then fordMeasure a / (a : ℕ) else 0) := by
  classical
  let f (a : ℕ) := if a * a ≤ t then fordMeasure a / a else 0
  let z := Nat.sqrt (Nat.sqrt t) + 1
  have hf (a : ℕ) : 0 ≤ f a := by
    unfold f; split
    · exact div_nonneg (fordMeasure_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hsum : Summable fun a : Nat.smoothNumbers z => f a := by
    refine (summable_fordMeasure_rpow z (by norm_num : (0 : ℝ) < 1)).of_nonneg_of_le
      (fun a => hf a) (fun a => ?_)
    rw [zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv]
    unfold f; split
    · exact le_rfl
    · exact div_nonneg (fordMeasure_nonneg _) (Nat.cast_nonneg _)
  have hin : Set.InjOn baseProd ↑S := fun _ hs _ ht => baseProd_injective (hp _ hs) (hp _ ht)
  calc _ ≤ ∑ a ∈ S.image baseProd, f a := by
        rw [sum_image hin]
        refine sum_le_sum fun s hs => ?_
        have h := small_product (baseProd_pos (hp _ hs)) ht (hb s hs)
        unfold f
        rw [ite_eq_left h.1, div_eq_mul_inv, mul_comm (fordMeasure _),
          baseProd, DisjointUnitSums.label, Nat.cast_prod, ← prod_inv_distrib]
        exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun p _ => hg p) (fun p _ => hle p))
          (fordMeasure_nonneg _)
    _ = ∑ a ∈ (S.image baseProd).subtype (· ∈ Nat.smoothNumbers z), f a := by
      rw [sum_subtype_eq_sum_filter f, filter_true_of_mem]
      intro a ha; obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
      exact (small_product (baseProd_pos (hp _ hs)) ht (hb s hs)).2
    _ ≤ _ := hsum.sum_le_tsum _ fun a _ => hf a

/-- **Lower bound for the smooth sum of `L(a)/a`.** For large `n`, the sum over the `a ≤ √n` whose
prime factors are at most `n^(1/4)` is at least a positive constant times
`(log n)^(2-α) (log log n)^(-3/2)`. -/
public lemma fordMeasure_tsum_ge : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * Real.log n ^ (2 - fordExponent) * Real.log (Real.log n) ^ (-(3 / 2 : ℝ)) ≤
      ∑' a : Nat.smoothNumbers (Nat.sqrt (Nat.sqrt n) + 1),
        (if (a : ℕ) * a ≤ n then fordMeasure a / (a : ℕ) else 0) := by
  obtain ⟨B, ε, hB, hε, hl⟩ := block_lower
  obtain ⟨C, _, hc⟩ := primeMass_bounds
  obtain ⟨a, ha, hb⟩ := ((eventually_ge_atTop 2).and
    (primeMass_top.eventually (eventually_ge_atTop (log (10 / ε) + C)))).exists
  obtain ⟨q, hq0, hq⟩ := partition_from ha
  obtain ⟨A, hA, hsize⟩ := hq.size
  obtain ⟨g, hg, hle, he⟩ := hq.weight
  let P := primeBlock q
  have hP := primeBlock_sep hq.incr
  have hp := primeBlock_prime q
  have hlow (i : ℕ) (p : ℕ) (hm : p ∈ P i) : 10 / ε * 2 ^ i ≤ log p := by
    have h1 := hq.large (by positivity : 0 < 10 / ε) (fun t ht => (hc t ht).2) (by rwa [hq0]) i
    exact h1.trans (log_le_log (by exact_mod_cast (show 0 < q i from lt_of_lt_of_le
      (by decide) (hq.basic i))) (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hm).1).1))
  let D := max 2 (4 * A * B)
  obtain ⟨K, hK, hk⟩ := lower_scale D (le_max_left _ _)
  refine ⟨log 2 / 4 / K, by positivity, ?_⟩
  filter_upwards [hk, eventually_gt_atTop 0] with t ht ht0
  obtain ⟨n,hn,hn'⟩ := ht
  obtain ⟨S, hS, hbound⟩ := hl P g (fun s => fordMeasure (baseProd s)) n hP hg
    (fun i => (he i).le) (by simpa [baseProd, DisjointUnitSums.label] using fordMeasure_one)
    (fun v b s hs => insertion_average s _ g ε v.length hε (prime_of_mem_parcel hp hs)
      (hp _) (hlow _) hg (fun p _ => hle p) (he _))
  have hpr (s : Finset ℕ) (hs : s ∈ S) : ∀ p ∈ s, Nat.Prime p := by
    obtain ⟨_,_,_,hm⟩ := hS s hs
    exact prime_of_mem_parcel hp hm
  have hs (s : Finset ℕ) (hs : s ∈ S) : 4 * log (baseProd s) ≤ log t := by
    obtain ⟨w,hw,hc,hm⟩ := hS s hs
    have ha0 : 0 < A := (log_pos one_lt_two).trans_le hA
    have hu := log_baseProd_le hP hp hsize hm
    rw [hw] at hu
    calc _ ≤ 4 * (A * 2 ^ n * B) := by gcongr; exact hu.trans (by gcongr)
      _ = 4 * A * B * 2 ^ n := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hn
  refine le_trans ?_ (hbound.trans (sum_baseProd_le t g S ht0 hg hle hpr hs))
  rw [mul_assoc]
  change log 2 / 4 / K * shape t ≤ _
  refine (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ log 2 / 4 / K)).trans_eq ?_
  field_simp

end

/-! ### Upper estimate -/

section

open Finset Real
open DivisorInDyadicIntervalErdosProblem446Wanted

def ratio := (2 : ℝ) ^ (1 / Real.log 3 - 1 : ℝ)

lemma ratio_pos : 0 < ratio := by unfold ratio; positivity

lemma ratio_lt_one : ratio < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
  have : 1 < log 3 := by linarith [log_three_gt_d9]
  exact sub_neg.mpr ((div_lt_one (by positivity)).mpr this)

lemma rankin_power {t p : ℕ} (ht : 3 ≤ t) (hp : p ∈ Nat.primesBelow t)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε * log t ≤ 1) :
    (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (ε - 1) ∧ (p : ℝ) ^ (ε - 1) ≤ ratio ∧
    (p : ℝ) ^ (ε - 1) - (p : ℝ)⁻¹ ≤ 3 * ε * (log p / p) ∧
    ((p : ℝ) ^ (ε - 1)) ^ 2 ≤ 9 * (1 / (p : ℝ) ^ 2) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have h1 : 1 < (p : ℝ) := by linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  have hl := log_pos h1
  have hlt : log p ≤ log t := log_le_log hp0 (Nat.cast_le.mpr (Nat.lt_of_mem_primesBelow hp).le)
  have hl3 : log 3 ≤ log t := log_le_log (by norm_num) (by exact_mod_cast ht)
  have he3 := (mul_le_mul_of_nonneg_left hl3 he).trans he'
  have he4 := (le_div_iff₀ (by positivity : 0 < log 3)).mpr he3
  have he5 : ε < 1 :=
    he4.trans_lt ((div_lt_one (by positivity)).mpr (by linarith [log_three_gt_d9]))
  have hx : log p * ε ≤ 1 := by nlinarith
  have hy := (exp_le_exp.mpr hx).trans exp_one_lt_three.le
  have hpow : (p : ℝ) ^ (ε - 1) = exp (log p * ε) / p := by
    rw [Real.rpow_sub_one hp0.ne', Real.rpow_def_of_pos hp0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (sub_nonpos.mpr he5.le)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  · have hz := add_one_le_exp (-(log p * ε))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at hz
    have hu := mul_le_mul_of_nonneg_left hy (mul_nonneg hl.le he)
    rw [hpow]; field_simp; linarith
  · rw [hpow, div_pow, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [exp_pos (log p * ε)]) (sq_nonneg _)

lemma mass_excess {q : ℕ → ℕ} (hq : Partition q) (h0 : q 0 = 2)
    (g : ℕ → ℝ) (hle : ∀ p, g p ≤ (p : ℝ)⁻¹) (hg : ∀ i, ∑ p ∈ primeBlock q i, g p = log 2)
    {t n : ℕ} (ht : t ≤ q n) :
    ∑ p ∈ Nat.primesBelow t, ((p : ℝ)⁻¹ - g p) ≤ 2 := by
  have hu (i : ℕ) : blocks (primeBlock q) i = Nat.primesBelow (q i) := by
    ext p
    rw [mem_blocks_iff hq.incr, Nat.mem_primesBelow, h0]
    exact ⟨And.right, fun h => ⟨h.2.two_le,h⟩⟩
  have H : ∑ p ∈ Nat.primesBelow (q n), g p = n * log 2 := by
    rw [← hu, blocks, sum_biUnion]
    · simp only [hg, sum_const, card_range, nsmul_eq_mul]
    · intro i _ j _ hne
      have hd {i j : ℕ} (hij : i < j) : Disjoint (primeBlock q i) (primeBlock q j) := by
        exact (primeBlock_sep hq.incr j).symm.mono_left (fun p hp =>
          mem_biUnion.mpr ⟨i, mem_range.mpr hij,hp⟩)
      rcases lt_or_gt_of_ne hne with h|h
      · exact hd h
      · exact (hd h).symm
  refine (sum_le_sum_of_subset_of_nonneg (Nat.primesBelow_mono ht)
    (fun p _ _ => sub_nonneg.mpr (hle p))).trans ?_
  rw [sum_sub_distrib, H]
  have h := (hq.bounds n).2
  rw [h0, show primeMass 2 = 0 by simp [primeMass, Nat.primesBelow_two]] at h
  change primeMass (q n) - _ ≤ _
  push_cast at h
  linarith [show 0 ≤ (3:ℝ) / q n by positivity]

def errorBound := 2 * (3 * 8 + 2) + tailConst ratio *
  (9 * ∑' p : ℕ, 1 / (p : ℝ) ^ 2)

lemma total_cost {t : ℕ} (ht : 3 ≤ t) {ε : ℝ} (he : 0 ≤ ε) (he' : ε * log t ≤ 1)
    (g : ℕ → ℝ) (h : ∑ p ∈ Nat.primesBelow t, ((p : ℝ)⁻¹ - g p) ≤ 2) :
    ∑ p ∈ Nat.primesBelow t, factorCost ratio ((p : ℝ) ^ (ε - 1)) (g p) ≤ errorBound := by
  let f (p : ℕ) := 1 / (p : ℝ) ^ 2
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have ht' := tailConst_nonneg ratio_pos.le ratio_lt_one
  calc _ ≤ ∑ p ∈ Nat.primesBelow t, (2 * (3 * ε * (log p / p) + ((p : ℝ)⁻¹ - g p)) +
            tailConst ratio * (9 * f p)) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨_,_,h₁,h₂⟩ := rankin_power ht hp he he'
          exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
            (mul_le_mul_of_nonneg_left h₂ ht')
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, errorBound]
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ h) (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hf.sum_le_tsum _ (fun p _ => by positivity)) (by norm_num)) ht')
      have hx : ∑ p ∈ Nat.primesBelow t, log p / p ≤ 8 * log t :=
        (sum_le_sum_of_subset_of_nonneg (Nat.primesBelow_mono t.le_succ)
          (fun p _ _ => by positivity)).trans (Nat.sum_primesLE_log_div_le t)
      linarith only [mul_le_mul_of_nonneg_left hx he, he']

/-- **Upper bound for the smooth sum of `L(a) a^(ε-1)`.** For `t ≥ 3`, the sum over the `t`-smooth
`a` is at most a constant times `(log t)^(2-α) (log log t)^(-3/2)`, uniformly in
`0 ≤ ε ≤ 1/log t`. -/
public theorem fordMeasure_tsum_le : ∃ C : ℝ, ∀ t : ℕ, 3 ≤ t → ∀ ε : ℝ, 0 ≤ ε → ε * Real.log t ≤ 1 →
    ∑' a : Nat.smoothNumbers t, fordMeasure a * ((a : ℕ) : ℝ) ^ (ε - 1) ≤
      C * Real.log t ^ (2 - fordExponent) * Real.log (Real.log t) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨q,h0,hq⟩ := partition_from (le_refl 2)
  obtain ⟨A,hA,hb⟩ := hq.size
  obtain ⟨g,hg,hle,hg'⟩ := hq.weight
  obtain ⟨K,hK,hk⟩ := primes_block_upper
  obtain ⟨D,hD,hd⟩ := upper_scale hq
  have ha : 0 < A := (log_pos one_lt_two).trans_le hA
  refine ⟨exp errorBound * (A * (K * D)), ?_⟩
  intro t ht ε he he'
  obtain ⟨n, hn, hscale⟩ := hd t ht
  have hx := total_cost ht he he' g (mass_excess hq h0 g hle hg' hn)
  have hs : squareSum (Nat.primesBelow t) g 1 ≤ A * (K * scale n * decay n) := by
    refine le_trans ?_ (hk (primeBlock q) g A n (primeBlock_sep hq.incr) (primeBlock_prime q)
      hb hA hg (fun i => (hg' i).le))
    simp only [squareSum, one_mul]
    refine sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr ?_)
      (fun s _ _ => mul_nonneg (prod_nonneg fun p _ => hg p) (fordMeasure_nonneg _))
    intro p hp
    have hpr := Nat.prime_of_mem_primesBelow hp
    exact (mem_blocks_iff hq.incr).mpr ⟨h0.symm ▸ hpr.two_le,
      (Nat.lt_of_mem_primesBelow hp).trans_le hn, hpr⟩
  rw [Nat.smoothNumbers_eq_factoredNumbers_primesBelow]
  refine Real.tsum_le_of_sum_le (fun a => mul_nonneg (fordMeasure_nonneg _) (by positivity)) ?_
  intro u
  have hm := factored_bound (Nat.primesBelow t) g hg (ε-1) ratio ratio_lt_one
    (fun _ hp => Nat.prime_of_mem_primesBelow hp)
    (fun p hp => ⟨(hle p).trans (rankin_power ht hp he he').1, (rankin_power ht hp he he').2.1⟩)
    u 1
  simp only [one_mul] at hm
  refine le_trans (le_trans (le_of_eq (sum_congr rfl fun a _ => mul_comm _ _)) hm) ?_
  refine (mul_le_mul (exp_le_exp.mpr hx) hs (squareSum_nonneg _ _ _ hg) (exp_pos _).le).trans ?_
  rw [mul_assoc K]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hscale hK.le) ha.le) (exp_pos errorBound).le).trans_eq ?_
  unfold shape; ring

end

end MathlibExt.NumberTheory.DivisorInDyadicInterval
