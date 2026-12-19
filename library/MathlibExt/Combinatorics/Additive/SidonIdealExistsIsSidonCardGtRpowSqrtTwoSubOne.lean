/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Constructions
public import MathlibExt.Combinatorics.Additive.SidonIdeal
public import MathlibExt.Combinatorics.Additive.SidonIdealExistsIsSidonNotMemAlmostThinIdeal
public import MathlibExt.Combinatorics.Additive.SidonIdealExistsMemVanDerWaerdenLacunaryDFinNotMemSidonIdeal
public import MathlibExt.Combinatorics.Additive.SidonIdealSidonIdealIsFSigma
public import MathlibExt.Combinatorics.Additive.SidonIdealNotSidonBlockSubsetIUnionIsSidon

import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Ruzsa's lower bound for an infinite Sidon set

We prove `MetaMathlibExt.exists_isSidon_card_gt_rpow_sqrt_two_sub_one` using the
discrete-logarithm construction of Javier Cilleruelo, *Infinite Sidon sequences*,
Adv. Math. 255 (2014), 474–486, §§2.1–2.4.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter

section Helpers

open Finset
open scoped BigOperators

/-- A prime in each of the disjoint intervals used for the radices. -/
private theorem exists_radix_primes :
    ∃ q : ℕ → ℕ, ∀ j, (q j).Prime ∧ 2 ^ (2 * j + 1) < q j ∧ q j ≤ 2 ^ (2 * j + 2) := by
  have h (j : ℕ) := Nat.exists_prime_lt_and_le_two_mul
    (2 ^ (2 * j + 1)) (by positivity)
  choose q hq using h
  exact ⟨q, fun j => ⟨(hq j).1, (hq j).2.1, by
    simpa [pow_succ, mul_comm] using (hq j).2.2⟩⟩

/-- The residue of a natural number coprime to a prime is a bounded power of a generator. -/
private theorem exists_digit_generator {q : ℕ} (hq : q.Prime) :
    ∃ g : ZMod q, ∀ p : ℕ, ¬q ∣ p →
      ∃ x : ℕ, 2 * (q - 1) ≤ x ∧ x < 3 * (q - 1) ∧ g ^ x = (p : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  let : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have ho : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card,
      ZMod.card]
  refine ⟨g, fun p hp => ?_⟩
  let u : (ZMod q)ˣ := Units.mk0 p (fun he => hp ((ZMod.natCast_eq_zero_iff p q).1 he))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, g ^ n = u := mem_powers_iff_mem_zpowers.mpr (hg u)
  have hmod : n % (q - 1) < q - 1 := Nat.mod_lt _ (by have := hq.one_lt; omega)
  have hone : g ^ (q - 1) = 1 := ho ▸ pow_orderOf_eq_one g
  refine ⟨2 * (q - 1) + n % (q - 1), by omega, by omega, ?_⟩
  have he : g ^ (2 * (q - 1) + n % (q - 1)) = u := by
    rw [pow_add, mul_comm 2, pow_mul, hone, one_pow, one_mul, ← ho, pow_mod_orderOf, hn]
  exact congrArg (Units.val : (ZMod q)ˣ → ZMod q) he

/-- The weight of a digit in mixed radix. -/
private def radixWeight (b : ℕ → ℕ) (k : ℕ) : ℕ := ∏ j ∈ range k, b j

/-- Encode the first `k` digits of a sequence, starting with the least significant digit. -/
private def encode (b x : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, radixWeight b j * x j

private theorem encode_succ (b x : ℕ → ℕ) (k : ℕ) :
    encode b x (k + 1) = encode b x k + radixWeight b k * x k :=
  sum_range_succ _ _

private theorem encode_lt_weight {b x : ℕ → ℕ} {k : ℕ}
    (hx : ∀ j < k, x j < b j) : encode b x k < radixWeight b k := by
  induction k with
  | zero => simp [encode, radixWeight]
  | succ k ih =>
    have hlow := ih fun j hj => hx j (Nat.lt_succ_of_lt hj)
    have htop := hx k (Nat.lt_succ_self k)
    rw [encode_succ, show radixWeight b (k + 1) = radixWeight b k * b k from prod_range_succ _ _]
    calc
      _ < radixWeight b k + radixWeight b k * x k := Nat.add_lt_add_right hlow _
      _ = radixWeight b k * (x k + 1) := by rw [Nat.mul_succ, add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ htop

private theorem encode_add (b x y : ℕ → ℕ) (k : ℕ) :
    encode b (fun j => x j + y j) k = encode b x k + encode b y k := by
  simp [encode, mul_add, sum_add_distrib]

private theorem encode_extend {b x : ℕ → ℕ} {k m : ℕ} (hkm : k ≤ m)
    (hx : ∀ j ≥ k, x j = 0) : encode b x m = encode b x k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => simp [encode_succ, hx m hm, ih]

private theorem digits_eq_of_encode_eq {b x y : ℕ → ℕ} {k : ℕ}
    (hx : ∀ j < k, x j < b j) (hy : ∀ j < k, y j < b j)
    (he : encode b x k = encode b y k) : ∀ j < k, x j = y j := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hx' : ∀ j < k, x j < b j := fun j hj => hx j (Nat.lt_succ_of_lt hj)
    have hy' : ∀ j < k, y j < b j := fun j hj => hy j (Nat.lt_succ_of_lt hj)
    have hxl := encode_lt_weight hx'
    have hyl := encode_lt_weight hy'
    rw [encode_succ, encode_succ] at he
    have htop : x k = y k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hm := Nat.mul_le_mul_left (radixWeight b k) (show x k + 1 ≤ y k from h)
        rw [Nat.mul_succ] at hm
        omega
      · have hm := Nat.mul_le_mul_left (radixWeight b k) (show y k + 1 ≤ x k from h)
        rw [Nat.mul_succ] at hm
        omega
    rw [htop, add_left_inj] at he
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · exact ih hx' hy' he j hj
    · exact htop

/-- Product of the prime moduli between two levels. -/
private def modulus (q : ℕ → ℕ) (l k : ℕ) : ℕ := ∏ j ∈ Ico l k, q j

private theorem modulus_lower {q : ℕ → ℕ} (hq : ∀ j, 2 ^ (2 * j + 1) ≤ q j)
    {l k : ℕ} (hlk : l ≤ k) : 2 ^ (k ^ 2 - l ^ 2) ≤ modulus q l k := by
  induction k, hlk using Nat.le_induction with
  | base => simp [modulus]
  | succ k hk ih =>
    have hsq : l ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    have he : (k + 1) ^ 2 - l ^ 2 = (k ^ 2 - l ^ 2) + (2 * k + 1) := by
      rw [show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring]
      omega
    rw [he, pow_add, modulus, Finset.prod_Ico_succ_top hk, ← modulus]
    exact Nat.mul_le_mul ih (hq k)

private theorem modulus_split (q : ℕ → ℕ) {l k : ℕ} (h : l ≤ k) :
    modulus q 0 l * modulus q l k = modulus q 0 k := by
  simpa [modulus, Nat.Ico_zero_eq_range] using Finset.prod_range_mul_prod_Ico q h

private theorem modulus_dvd_of_cast_eq {q : ℕ → ℕ} (hp : ∀ j, (q j).Prime)
    (hq : Function.Injective q) {l k a b : ℕ}
    (he : ∀ j ∈ Ico l k, (a : ZMod (q j)) = b) : (modulus q l k : ℤ) ∣ (a : ℤ) - b := by
  rw [modulus, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact (Nat.coprime_primes (hp i) (hp j)).2 (fun h => hij (hq h)) |>.isCoprime
  · intro j hj
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) (a : ℤ) (q j)).1
      (by simpa using (he j hj).symm)


/-- Primes available at a level, excluding the moduli used at that level. -/
private noncomputable def primeBand (q : ℕ → ℕ) (k : ℕ) (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊x / 16⌋₊) \ (range k).image q

private theorem mem_primeBand {q : ℕ → ℕ} {k p : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hp : p ∈ primeBand q k x) :
    p.Prime ∧ x / 16 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ ∀ j < k, p ≠ q j := by
  have ⟨hp', hq⟩ := mem_sdiff.1 hp
  have ⟨ha, hb⟩ := mem_sdiff.1 hp'
  have ⟨hpBound, hpPrime⟩ := Nat.mem_primesLE.1 ha
  exact ⟨hpPrime, lt_of_not_ge fun h =>
    hb (Nat.mem_primesLE.2 ⟨(Nat.le_floor_iff (by positivity)).2 h, hpPrime⟩),
    (Nat.le_floor_iff hx).1 hpBound, fun j hj he => hq (mem_image.2 ⟨j, mem_range.2 hj, he.symm⟩)⟩

private theorem eventually_theta_lower :
    ∀ᶠ x : ℝ in atTop, x / 3 < Chebyshev.theta x := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
    (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hlog
  filter_upwards [eventually_ge_atTop (max Y 10)] with x hx
  have hx₀ : 10 ≤ x := (le_max_right _ _).trans hx
  have hx₁ : Y ≤ x := (le_max_left _ _).trans hx
  have hlog_bound {t : ℝ} (ht : 1 ≤ t) (hYt : Y ≤ t) :
      Real.log t ≤ Real.sqrt t / 100 := by
    have h := hY t hYt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht),
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg t)] at h
    linarith
  have h₁ := hlog_bound (show 1 ≤ x by linarith) hx₁
  have h₂ := hlog_bound (show 1 ≤ x + 2 by linarith) (show Y ≤ x + 2 by linarith)
  have h₃ := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg x)
  have h₅ := Real.sq_sqrt (show 0 ≤ x by linarith)
  have h₆ := Real.sqrt_le_self_iff.2 (Or.inr (show 1 ≤ x + 2 by linarith))
  have h₇ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have h₈ := mul_le_mul_of_nonneg_left h₇ (show 0 ≤ x - 1 by linarith)
  nlinarith only [hx₀, h₂, h₃, h₄, h₅, h₆, h₈]

private theorem primeBand_card_lower (q : ℕ → ℕ) (k : ℕ) {x : ℝ} (hx : 3 ≤ x)
    (hθ : x / 3 < Chebyshev.theta x) :
    x / 8 < ((primeBand q k x).card + (k : ℝ)) * Real.log x := by
  let s := Nat.primesLE ⌊x⌋₊
  let t := Nat.primesLE ⌊x / 16⌋₊
  have hsub : t ⊆ s := Nat.primesBelow_mono (by gcongr; linarith)
  have ht := Chebyshev.theta_le_log4_mul_x (show 0 ≤ x / 16 by positivity)
  have hlog4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have hdiff : x / 8 < ∑ p ∈ s \ t, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE] at hθ ht
    have he := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
    change _ < ∑ p ∈ s, Real.log (p : ℝ) at hθ
    change ∑ p ∈ t, Real.log (p : ℝ) ≤ _ at ht
    nlinarith
  have hsum : (∑ p ∈ s \ t, Real.log (p : ℝ)) ≤ ((s \ t).card : ℝ) * Real.log x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => Real.log_le_log ?_ ?_
    · exact_mod_cast (Nat.mem_primesLE.1 (mem_sdiff.1 hp).1).2.pos
    · exact (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 (mem_sdiff.1 hp).1).1
  have hcard : (s \ t).card ≤ (primeBand q k x).card + k := by
    calc
      _ ≤ (primeBand q k x).card + ((range k).image q).card := card_le_card_sdiff_add_card
      _ ≤ _ := Nat.add_le_add_left (card_image_le.trans_eq (card_range _)) _
  exact hdiff.trans_le (hsum.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hcard) (Real.log_nonneg (by linarith))))

/-- A collection of moduli and an encoder for one prime residue at each position. -/
private structure SidonRadices where
  prime : ℕ → ℕ
  isPrime : ∀ j, (prime j).Prime
  lower : ∀ j, 2 ^ (2 * j + 1) < prime j
  upper : ∀ j, prime j ≤ 2 ^ (2 * j + 2)
  generator : ∀ j, ZMod (prime j)
  digit : ℕ → ℕ → ℕ
  digit_spec : ∀ j p, ¬prime j ∣ p →
    2 * (prime j - 1) ≤ digit j p ∧ digit j p < 3 * (prime j - 1) ∧
      generator j ^ digit j p = (p : ZMod (prime j))

private theorem exists_sidonRadices : Nonempty SidonRadices := by
  classical
  obtain ⟨q, hq⟩ := exists_radix_primes
  choose g hg using fun j => exists_digit_generator (hq j).1
  choose! d hd using fun j p => hg j p
  exact ⟨⟨q, fun j => (hq j).1, fun j => (hq j).2.1, fun j => (hq j).2.2,
    g, d, hd⟩⟩

private theorem SidonRadices.injective_prime (r : SidonRadices) : Function.Injective r.prime := by
  apply StrictMono.injective
  intro i j hij
  refine (r.upper i).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans_lt (r.lower j))
  omega

/-- The digit of a prime at position `j`, including leading zeros. -/
private def SidonRadices.digitAt (r : SidonRadices) (k p j : ℕ) : ℕ :=
  if j < k then r.digit j p else 0

/-- The integer encoding a prime at level `k`. -/
private def SidonRadices.word (r : SidonRadices) (k p : ℕ) : ℕ :=
  encode (fun j => 8 * r.prime j) (r.digitAt k p) k

private theorem SidonRadices.digitAt_spec (r : SidonRadices) {k p j : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hp : p ∈ primeBand r.prime k x) (hj : j < k) :
    2 * (r.prime j - 1) ≤ r.digitAt k p j ∧ r.digitAt k p j < 3 * (r.prime j - 1) ∧
      r.generator j ^ r.digitAt k p j = (p : ZMod (r.prime j)) := by
  rw [digitAt, ite_eq_left hj]
  exact r.digit_spec j p fun h =>
    (mem_primeBand hx hp).2.2.2 j hj
      ((Nat.prime_dvd_prime_iff_eq (r.isPrime j) (mem_primeBand hx hp).1).1 h).symm

private theorem SidonRadices.digitAt_lt (r : SidonRadices) {k p : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hp : p ∈ primeBand r.prime k x) (j : ℕ) :
    r.digitAt k p j < 3 * (r.prime j - 1) := by
  by_cases hj : j < k
  · exact (r.digitAt_spec hx hp hj).2.1
  · rw [digitAt, ite_eq_right hj]
    have := (r.isPrime j).one_lt
    omega

private theorem SidonRadices.word_pos (r : SidonRadices) {k p : ℕ} {x : ℝ}
    (hk : 0 < k) (hx : 0 ≤ x) (hp : p ∈ primeBand r.prime k x) : 0 < r.word k p := by
  have hd := (r.digitAt_spec hx hp hk).1
  have hq := (r.isPrime 0).one_lt
  have h := single_le_sum (f := fun j => radixWeight (fun j => 8 * r.prime j) j *
      r.digitAt k p j) (fun j _ => Nat.zero_le _) (mem_range.2 hk)
  simp only [radixWeight, range_zero, prod_empty, one_mul] at h
  change _ ≤ r.word k p at h
  omega

private theorem SidonRadices.word_lt (r : SidonRadices) {k p : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hp : p ∈ primeBand r.prime k x) :
    r.word k p < 2 ^ (k ^ 2 + 4 * k) := by
  refine (encode_lt_weight (fun j _ => ?_)).trans_le ?_
  · have := r.digitAt_lt hx hp j
    omega
  · change radixWeight (fun j => 8 * r.prime j) k ≤ _
    clear hp hx p
    induction k with
    | zero => simp [radixWeight]
    | succ k ih =>
      rw [radixWeight, prod_range_succ, ← radixWeight,
        show (k + 1) ^ 2 + 4 * (k + 1) = (k ^ 2 + 4 * k) + (2 * k) + 5 by ring]
      have ht : 8 * r.prime k ≤ 2 ^ (2 * k + 5) := by
        convert Nat.mul_le_mul_left 8 (r.upper k) using 1
        rw [show 2 * k + 5 = 3 + (2 * k + 2) by omega, pow_add]
        rfl
      rw [show k ^ 2 + 4 * k + 2 * k + 5 = (k ^ 2 + 4 * k) + (2 * k + 5) by omega, pow_add]
      exact Nat.mul_le_mul ih ht

private theorem SidonRadices.word_add_digits (r : SidonRadices) {X : ℕ → ℝ}
    (hX : ∀ k, 0 ≤ X k) {k l m n a b d e : ℕ}
    (ha : a ∈ primeBand r.prime k (X k)) (hb : b ∈ primeBand r.prime l (X l))
    (hd : d ∈ primeBand r.prime m (X m)) (he : e ∈ primeBand r.prime n (X n))
    (hs : r.word k a + r.word l b = r.word m d + r.word n e) :
    ∀ j, r.digitAt k a j + r.digitAt l b j = r.digitAt m d j + r.digitAt n e j := by
  let N := max (max k l) (max m n)
  have hex (i p : ℕ) (hi : i ≤ N) :
      encode (fun j => 8 * r.prime j) (r.digitAt i p) N = r.word i p :=
    encode_extend hi fun j hj => ite_eq_right (not_lt_of_ge hj)
  intro j
  by_cases hj : j < N
  · refine digits_eq_of_encode_eq (b := fun i => 8 * r.prime i)
      (x := fun i => r.digitAt k a i + r.digitAt l b i)
      (y := fun i => r.digitAt m d i + r.digitAt n e i) ?_ ?_ ?_ j hj
    · intro i _
      have := r.digitAt_lt (hX k) ha i
      have := r.digitAt_lt (hX l) hb i
      omega
    · intro i _
      have := r.digitAt_lt (hX m) hd i
      have := r.digitAt_lt (hX n) he i
      omega
    · rw [encode_add, encode_add, hex k a (by dsimp [N]; omega), hex l b (by dsimp [N]; omega),
        hex m d (by dsimp [N]; omega), hex n e (by dsimp [N]; omega)]
      exact hs
  · dsimp [N] at hj
    simp [digitAt, show ¬j < k by omega, show ¬j < l by omega, show ¬j < m by omega,
      show ¬j < n by omega]

private theorem SidonRadices.levels_eq (r : SidonRadices) {X : ℕ → ℝ}
    (hX : ∀ k, 0 ≤ X k) {k l m n a b d e : ℕ} (hlk : l ≤ k) (hnm : n ≤ m)
    (ha : a ∈ primeBand r.prime k (X k)) (hb : b ∈ primeBand r.prime l (X l))
    (hd : d ∈ primeBand r.prime m (X m)) (he : e ∈ primeBand r.prime n (X n))
    (hs : ∀ j, r.digitAt k a j + r.digitAt l b j = r.digitAt m d j + r.digitAt n e j) :
    k = m ∧ l = n := by
  have count (j : ℕ) : (if j < k then 1 else 0) + (if j < l then 1 else 0) =
      (if j < m then 1 else 0) + (if j < n then 1 else 0) := by
    have hpos {i p : ℕ} (hp : p ∈ primeBand r.prime i (X i)) (hj : j < i) :=
      (r.digitAt_spec (hX i) hp hj).1
    have hlt {i p : ℕ} (hp : p ∈ primeBand r.prime i (X i)) :=
      r.digitAt_lt (hX i) hp j
    have hz (i p : ℕ) (hj : ¬j < i) : r.digitAt i p j = 0 := ite_eq_right hj
    have hq := (r.isPrime j).one_lt
    have h := hs j
    by_cases hk : j < k <;> by_cases hl : j < l <;>
      by_cases hm : j < m <;> by_cases hn : j < n <;>
      simp only [hk, hl, hm, hn, ite_true, ite_false]
    all_goals
      have ha' := hlt ha
      have hb' := hlt hb
      have hd' := hlt hd
      have he' := hlt he
      first | have ha'' := hpos ha hk | have ha'' := hz k a hk
      first | have hb'' := hpos hb hl | have hb'' := hz l b hl
      first | have hd'' := hpos hd hm | have hd'' := hz m d hm
      first | have he'' := hpos he hn | have he'' := hz n e hn
      omega
  constructor
  · by_contra h
    have hk := count k
    have hm := count m
    rcases lt_or_gt_of_ne h with h | h
    · simp [show ¬k < l by omega, h] at hk
      split at hk <;> omega
    · simp [show ¬m < n by omega, h] at hm
  · by_contra h
    have hl := count l
    have hn := count n
    rcases lt_or_gt_of_ne h with h | h
    · simp [h, show l < m by omega] at hl
      split at hl <;> omega
    · simp [h, show n < k by omega] at hn
      split at hn <;> omega


private theorem SidonRadices.modulus_lower (r : SidonRadices) {l k : ℕ} (h : l ≤ k) :
    2 ^ (k ^ 2 - l ^ 2) ≤ modulus r.prime l k :=
  MetaMathlibExt.modulus_lower (fun j => (r.lower j).le) h

private theorem modulus_pos {q : ℕ → ℕ} (hq : ∀ j, 0 < q j) (l k : ℕ) :
    0 < modulus q l k :=
  Finset.prod_pos fun j _ => hq j

private theorem natAbs_natCast_sub_le {a b : ℕ} {x : ℝ}
    (ha : (a : ℝ) ≤ x) (hb : (b : ℝ) ≤ x) :
    ((Int.natAbs ((a : ℤ) - b) : ℕ) : ℝ) ≤ x := by
  by_cases h : b ≤ a
  · have he : Int.natAbs ((a : ℤ) - b) = a - b := by omega
    rw [he]
    exact (by exact_mod_cast Nat.sub_le a b : ((a - b : ℕ) : ℝ) ≤ a).trans ha
  · have he : Int.natAbs ((a : ℤ) - b) = b - a := by omega
    rw [he]
    exact (by exact_mod_cast Nat.sub_le b a : ((b - a : ℕ) : ℝ) ≤ b).trans hb

private theorem SidonRadices.word_injOn (r : SidonRadices) {k : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hsmall : x < (2 : ℝ) ^ (k ^ 2 : ℕ)) :
    Set.InjOn (r.word k) (primeBand r.prime k x) := by
  intro a ha b hb hab
  let X : ℕ → ℝ := fun _ => x
  have h := r.word_add_digits (X := X) (fun _ => hx) ha ha hb ha
    (congrArg (· + r.word k a) hab)
  have hdvd : (modulus r.prime 0 k : ℤ) ∣ (a : ℤ) - b := by
    refine modulus_dvd_of_cast_eq r.isPrime r.injective_prime fun j hj => ?_
    have hjk := (mem_Ico.1 hj).2
    have ha' := (r.digitAt_spec hx ha hjk).2.2
    have hb' := (r.digitAt_spec hx hb hjk).2.2
    rw [← ha', ← hb', Nat.add_right_cancel (h j)]
  by_contra hne
  have hpos : 0 < Int.natAbs ((a : ℤ) - b) := by omega
  have hm : modulus r.prime 0 k ≤ Int.natAbs ((a : ℤ) - b) :=
    Nat.le_of_dvd hpos (by simpa using Int.natAbs_dvd_natAbs.2 hdvd)
  have htwo : (2 : ℝ) ^ (k ^ 2 : ℕ) ≤ (modulus r.prime 0 k : ℝ) := by
    exact_mod_cast (by simpa using r.modulus_lower (Nat.zero_le k) :
      2 ^ (k ^ 2) ≤ modulus r.prime 0 k)
  have hm' : (modulus r.prime 0 k : ℝ) ≤ (Int.natAbs ((a : ℤ) - b) : ℝ) := by
    exact_mod_cast hm
  exact hsmall.not_ge (htwo.trans (hm'.trans
    (natAbs_natCast_sub_le (mem_primeBand hx ha).2.2.1 (mem_primeBand hx hb).2.2.1)))

/-- A divisibility condition used to remove primes involved in repeated sums. -/
private def collisionCertificate (r : SidonRadices) (X : ℕ → ℝ) (l k p : ℕ) : Prop :=
  ∃ u v : ℤ, ∃ z ∈ primeBand r.prime l (X l),
    0 < u.natAbs ∧ (u.natAbs : ℝ) * modulus r.prime 0 l ≤ X k * X l ∧
    0 < v.natAbs ∧ (v.natAbs : ℝ) * modulus r.prime l k ≤ X k ∧
    (u * (modulus r.prime 0 l : ℤ) + v * z * (modulus r.prime l k : ℤ)) ≠ 0 ∧
    p ∣ (u * (modulus r.prime 0 l : ℤ) + v * z * (modulus r.prime l k : ℤ)).natAbs

/-- The primes deleted at level `k`. -/
private noncomputable def badPrimes (r : SidonRadices) (X : ℕ → ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (primeBand r.prime k (X k)).filter fun p => ∃ l ≤ k,
    (2 : ℝ) ^ (l ^ 2 : ℕ) ≤ X k * X l ∧ collisionCertificate r X l k p

private theorem SidonRadices.bad_of_collision (r : SidonRadices) {X : ℕ → ℝ} (hX : ∀ k, 0 ≤ X k)
    {l k a b d e : ℕ} (hlk : l ≤ k)
    (ha : a ∈ primeBand r.prime k (X k)) (hb : b ∈ primeBand r.prime l (X l))
    (hd : d ∈ primeBand r.prime k (X k)) (he : e ∈ primeBand r.prime l (X l))
    (had : a ≠ d) (hbe : b ≠ e) (hprod : a * b ≠ d * e)
    (hs : ∀ j, r.digitAt k a j + r.digitAt l b j = r.digitAt k d j + r.digitAt l e j) :
    a ∈ badPrimes r X k := by
  classical
  -- The lower positions encode products, and the higher positions encode the larger primes.
  have hprodDvd : (modulus r.prime 0 l : ℤ) ∣ (↑(a * b) : ℤ) - ↑(d * e) := by
    refine modulus_dvd_of_cast_eq r.isPrime r.injective_prime fun j hj => ?_
    have hl := (mem_Ico.1 hj).2
    have hk := hl.trans_le hlk
    push_cast
    rw [← (r.digitAt_spec (hX k) ha hk).2.2, ← (r.digitAt_spec (hX l) hb hl).2.2,
      ← (r.digitAt_spec (hX k) hd hk).2.2, ← (r.digitAt_spec (hX l) he hl).2.2,
      ← pow_add, ← pow_add, hs j]
  have hdiffDvd : (modulus r.prime l k : ℤ) ∣ (a : ℤ) - d := by
    refine modulus_dvd_of_cast_eq r.isPrime r.injective_prime fun j hj => ?_
    obtain ⟨hl, hk⟩ := mem_Ico.1 hj
    have h := hs j
    rw [show r.digitAt l b j = 0 from ite_eq_right (not_lt_of_ge hl),
      show r.digitAt l e j = 0 from ite_eq_right (not_lt_of_ge hl), add_zero, add_zero] at h
    rw [← (r.digitAt_spec (hX k) ha hk).2.2, ← (r.digitAt_spec (hX k) hd hk).2.2, h]
  have hab : (↑(a * b) : ℝ) ≤ X k * X l := by
    push_cast
    exact mul_le_mul (mem_primeBand (hX k) ha).2.2.1 (mem_primeBand (hX l) hb).2.2.1
      (by positivity) (hX k)
  have hde : (↑(d * e) : ℝ) ≤ X k * X l := by
    push_cast
    exact mul_le_mul (mem_primeBand (hX k) hd).2.2.1 (mem_primeBand (hX l) he).2.2.1
      (by positivity) (hX k)
  have hpos : 0 < Int.natAbs ((↑(a * b) : ℤ) - ↑(d * e)) := by omega
  have hmod : modulus r.prime 0 l ≤ Int.natAbs ((↑(a * b) : ℤ) - ↑(d * e)) :=
    Nat.le_of_dvd hpos (by simpa using Int.natAbs_dvd_natAbs.2 hprodDvd)
  have hscale : (2 : ℝ) ^ (l ^ 2 : ℕ) ≤ X k * X l := by
    have hpow : 2 ^ (l ^ 2) ≤ Int.natAbs ((↑(a * b) : ℤ) - ↑(d * e)) :=
      (by simpa using r.modulus_lower (Nat.zero_le l) :
        2 ^ (l ^ 2) ≤ modulus r.prime 0 l).trans hmod
    exact (by exact_mod_cast hpow : (2 : ℝ) ^ (l ^ 2 : ℕ) ≤ _).trans
      (natAbs_natCast_sub_le hab hde)
  obtain ⟨u, hu⟩ := hprodDvd
  obtain ⟨v, hv⟩ := hdiffDvd
  have hune : 0 < u.natAbs := by
    by_contra h
    have hu0 : u = 0 := by omega
    simp [hu0] at hu
    omega
  have hvne : 0 < (-v).natAbs := by
    by_contra h
    have hv0 : v = 0 := by omega
    simp [hv0] at hv
    omega
  have hu' := natAbs_natCast_sub_le hab hde
  rw [hu, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, mul_comm] at hu'
  have hv' := natAbs_natCast_sub_le (mem_primeBand (hX k) ha).2.2.1
    (mem_primeBand (hX k) hd).2.2.1
  rw [hv, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, mul_comm] at hv'
  have hid : u * (modulus r.prime 0 l : ℤ) + (-v) * e * (modulus r.prime l k : ℤ) =
      a * ((b : ℤ) - e) := by
    push_cast at hu
    linear_combination -hu + (e : ℤ) * hv
  have hne : (a : ℤ) * ((b : ℤ) - e) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (mem_primeBand (hX k) ha).1.ne_zero) (by omega)
  refine mem_filter.2 ⟨ha, l, hlk, hscale, u, -v, e, he, hune, hu', hvne, ?_, ?_, ?_⟩
  · simpa using hv'
  · rwa [hid]
  · rw [hid, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _

/-- Each retained level contributes the words of its primes that survive deletion. -/
private noncomputable def retainedPrimes (r : SidonRadices) (X : ℕ → ℝ) (k : ℕ) : Finset ℕ :=
  primeBand r.prime k (X k) \ badPrimes r X k

/-- The union of the retained levels. -/
private def retainedWords (r : SidonRadices) (X : ℕ → ℝ) (K : ℕ) : Set ℕ :=
  {n | ∃ k ≥ K, ∃ p ∈ retainedPrimes r X k, r.word k p = n}

private theorem SidonRadices.retainedWords_isSidon (r : SidonRadices) {X : ℕ → ℝ} {K : ℕ}
    (hX : ∀ k, 0 ≤ X k)
    (hsep : ∀ {k l}, K ≤ l → l < k → X l ≤ X k / 16) :
    (retainedWords r X K).IsSidon := by
  classical
  have ordered {k l m n a b d e : ℕ} (hlk : l ≤ k) (hnm : n ≤ m)
      (hl : K ≤ l)
      (ha : a ∈ retainedPrimes r X k) (hb : b ∈ retainedPrimes r X l)
      (hd : d ∈ retainedPrimes r X m) (he : e ∈ retainedPrimes r X n)
      (hs : r.word k a + r.word l b = r.word m d + r.word n e) :
      (r.word k a = r.word m d ∧ r.word l b = r.word n e) ∨
        (r.word k a = r.word n e ∧ r.word l b = r.word m d) := by
    have ha' := (mem_sdiff.1 ha).1
    have hb' := (mem_sdiff.1 hb).1
    have hd' := (mem_sdiff.1 hd).1
    have he' := (mem_sdiff.1 he).1
    have hdigits := r.word_add_digits hX ha' hb' hd' he' hs
    obtain ⟨rfl, rfl⟩ := r.levels_eq hX hlk hnm ha' hb' hd' he' hdigits
    by_cases had : a = d
    · subst d
      exact Or.inl ⟨rfl, Nat.add_left_cancel hs⟩
    by_cases hbe : b = e
    · subst e
      exact Or.inl ⟨Nat.add_right_cancel hs, rfl⟩
    by_cases hp : a * b = d * e
    · have hpa := (mem_primeBand (hX k) ha').1
      have hdvd : a ∣ d * e := hp ▸ dvd_mul_right a b
      rcases hpa.dvd_mul.1 hdvd with hdvd | hdvd
      · exact False.elim (had ((Nat.prime_dvd_prime_iff_eq hpa
          (mem_primeBand (hX k) hd').1).1 hdvd))
      · have hae := (Nat.prime_dvd_prime_iff_eq hpa (mem_primeBand (hX l) he').1).1 hdvd
        have hkl : l = k := by
          by_contra hne
          have hlt := hsep hl (lt_of_le_of_ne hlk hne)
          have haBound := (mem_primeBand (hX k) ha').2.1
          have heBound := (mem_primeBand (hX l) he').2.2.1
          rw [hae] at haBound
          exact (heBound.trans hlt).not_gt haBound
        subst l e
        have hbd : b = d := Nat.eq_of_mul_eq_mul_left hpa.pos (hp.trans (Nat.mul_comm _ _))
        subst d
        exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim ((mem_sdiff.1 ha).2
        (r.bad_of_collision hX hlk ha' hb' hd' he' had hbe hp hdigits))
  rintro _ ⟨k, hk, a, ha, rfl⟩ _ ⟨l, hl, b, hb, rfl⟩
    _ ⟨m, _, d, hd, rfl⟩ _ ⟨n, _, e, he, rfl⟩ hs
  rcases le_total l k with h | h <;> rcases le_total n m with h' | h'
  · exact ordered h h' hl ha hb hd he hs
  · rcases ordered h h' hl ha hb he hd (hs.trans (Nat.add_comm _ _)) with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rcases ordered h h' hk hb ha hd he ((Nat.add_comm _ _).trans hs) with h | h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rcases ordered h h' hk hb ha he hd
        ((Nat.add_comm _ _).trans (hs.trans (Nat.add_comm _ _))) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm


private theorem primeBand_card_upper {q : ℕ → ℕ} {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ((primeBand q k x).card : ℝ) ≤ x := by
  have hs : primeBand q k x ⊆ Icc 1 ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hprime, _, hp, _⟩ := mem_primeBand hx hp
    exact mem_Icc.2 ⟨hprime.one_lt.le, (Nat.le_floor_iff hx).2 hp⟩
  have hc := card_le_card hs
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (by exact_mod_cast hc : ((primeBand q k x).card : ℝ) ≤ ⌊x⌋₊).trans
    (Nat.floor_le hx)

/-- The nonzero signed integers of absolute value at most `x`. -/
private noncomputable def signedInterval (x : ℝ) : Finset ℤ :=
  (Icc (-(⌊x⌋₊ : ℤ)) (⌊x⌋₊ : ℤ)).erase 0

private theorem mem_signedInterval {x : ℝ} (hx : 0 ≤ x) {u : ℤ}
    (hu : 0 < u.natAbs) (hub : (u.natAbs : ℝ) ≤ x) : u ∈ signedInterval x := by
  have hnat := (Nat.le_floor_iff hx).2 hub
  exact mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, by omega⟩⟩

private theorem signedInterval_card_le {x : ℝ} (hx : 0 ≤ x) :
    ((signedInterval x).card : ℝ) ≤ 2 * x := by
  have hzero : (0 : ℤ) ∈ Icc (-(⌊x⌋₊ : ℤ)) (⌊x⌋₊ : ℤ) :=
    mem_Icc.2 ⟨by omega, by omega⟩
  have hcard : (signedInterval x).card = 2 * ⌊x⌋₊ := by
    rw [signedInterval, card_erase_of_mem hzero, Int.card_Icc]
    omega
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num)

private theorem SidonRadices.badLevel_card (r : SidonRadices) {X : ℕ → ℝ}
    (hX : ∀ k, 0 ≤ X k) {l k : ℕ} (hlk : l ≤ k)
    (hsep : 512 * X l < X k) :
    letI := Classical.propDecidable
    (((primeBand r.prime k (X k)).filter (collisionCertificate r X l k)).card : ℝ) ≤
      4 * (X k) ^ 2 * (X l) ^ 2 / (2 : ℝ) ^ (k ^ 2 : ℕ) := by
  classical
  let D := (primeBand r.prime k (X k)).filter (collisionCertificate r X l k)
  let Q₁ : ℝ := modulus r.prime 0 l
  let Q₂ : ℝ := modulus r.prime l k
  have hQ₁ : 0 < Q₁ := by
    dsimp [Q₁]
    exact_mod_cast modulus_pos (fun j => (r.isPrime j).pos) 0 l
  have hQ₂ : 0 < Q₂ := by
    dsimp [Q₂]
    exact_mod_cast modulus_pos (fun j => (r.isPrime j).pos) l k
  have hX₁ := hX k
  have hX₂ := hX l
  let T := (signedInterval (X k * X l / Q₁) ×ˢ signedInterval (X k / Q₂)) ×ˢ
    primeBand r.prime l (X l)
  let value (t : (ℤ × ℤ) × ℕ) : ℤ :=
    t.1.1 * (modulus r.prime 0 l : ℤ) + t.1.2 * t.2 * (modulus r.prime l k : ℤ)
  have hchoose (p : D) : ∃ t : T, value t ≠ 0 ∧ p.val ∣ (value t).natAbs := by
    obtain ⟨u, v, z, hz, hup, hub, hvp, hvb, hne, hdvd⟩ := (mem_filter.1 p.2).2
    have hu := (le_div_iff₀ hQ₁).2 hub
    have hv := (le_div_iff₀ hQ₂).2 hvb
    refine ⟨⟨((u, v), z), mem_product.2 ⟨mem_product.2 ⟨?_, ?_⟩, hz⟩⟩, hne, hdvd⟩
    · exact mem_signedInterval (by positivity) hup hu
    · exact mem_signedInterval (by positivity) hvp hv
  choose f hf using hchoose
  -- The value of a certificate is too small to have two prime factors from the larger band.
  have hinj : Function.Injective f := by
    intro p p' he
    apply Subtype.ext
    have hnat := (hf p).2
    have hnat' := (hf p').2
    rw [← he] at hnat'
    by_contra hne
    have hp := mem_primeBand (hX k) (mem_filter.1 p.2).1
    have hp' := mem_primeBand (hX k) (mem_filter.1 p'.2).1
    have hdvd := Nat.Prime.dvd_mul_of_dvd_ne hne hp.1 hp'.1 hnat hnat'
    have hbound : (p.val : ℝ) * p'.val ≤ ((value (f p)).natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (show 0 < (value (f p)).natAbs from by
        have := (hf p).1
        omega) hdvd
    have hmem := (f p).2
    set u : ℤ := (f p).val.1.1
    set v : ℤ := (f p).val.1.2
    set z : ℕ := (f p).val.2
    obtain ⟨huv, hz⟩ := mem_product.1 hmem
    obtain ⟨hu, hv⟩ := mem_product.1 huv
    have half {t : ℤ} {y : ℝ} (hy : 0 ≤ y) (ht : t ∈ signedInterval y) :
        (t.natAbs : ℝ) ≤ y := by
      have ⟨h₁, h₂⟩ := mem_Icc.1 (mem_erase.1 ht).2
      have h : t.natAbs ≤ ⌊y⌋₊ := by omega
      exact (by exact_mod_cast h : (t.natAbs : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le hy)
    have hub := (le_div_iff₀ hQ₁).1 (half (by positivity) hu)
    have hvb := (le_div_iff₀ hQ₂).1 (half (by positivity) hv)
    have hzb := (mem_primeBand (hX l) hz).2.2.1
    have hsize : ((value (f p)).natAbs : ℝ) ≤ 2 * X k * X l := by
      change (Int.natAbs (u * (modulus r.prime 0 l : ℤ) + v * z *
        (modulus r.prime l k : ℤ)) : ℝ) ≤ _
      have htriangle := Int.natAbs_add_le (u * (modulus r.prime 0 l : ℤ))
        (v * z * (modulus r.prime l k : ℤ))
      refine (Nat.cast_le (α := ℝ)).2 htriangle |>.trans ?_
      push_cast [Int.natAbs_mul, Int.natAbs_natCast]
      change (u.natAbs : ℝ) * Q₁ + (v.natAbs : ℝ) * z * Q₂ ≤ _
      have hvz : (v.natAbs : ℝ) * z * Q₂ ≤ X k * X l := by
        rw [mul_right_comm]
        exact mul_le_mul hvb hzb (by positivity) (hX k)
      linarith
    have hpgt : (X k / 16) * (X k / 16) < (p.val : ℝ) * p'.val :=
      mul_lt_mul'' hp.2.1 hp'.2.1 (by positivity) (by positivity)
    have hmultiple := mul_lt_mul_of_pos_right hsep
      (lt_of_le_of_lt (by positivity : 0 ≤ 512 * X l) hsep)
    nlinarith
  have hcard : (D.card : ℝ) ≤ T.card := by
    exact_mod_cast (by simpa using Fintype.card_le_of_injective f hinj : D.card ≤ T.card)
  calc
    (D.card : ℝ) ≤ T.card := hcard
    _ ≤ (2 * (X k * X l / Q₁)) * (2 * (X k / Q₂)) * X l := by
      simp only [T, card_product, Nat.cast_mul]
      gcongr
      · exact signedInterval_card_le (by positivity)
      · exact signedInterval_card_le (by positivity)
      · exact primeBand_card_upper (hX l)
    _ = 4 * (X k) ^ 2 * (X l) ^ 2 / (Q₁ * Q₂) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      dsimp [Q₁, Q₂]
      rw [← Nat.cast_mul, modulus_split _ hlk]
      exact_mod_cast (by simpa using r.modulus_lower (Nat.zero_le k) :
        2 ^ (k ^ 2) ≤ modulus r.prime 0 k)

private theorem SidonRadices.badPrimes_card (r : SidonRadices) {X : ℕ → ℝ}
    (hX : ∀ k, 0 ≤ X k) {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ l ≤ k, (2 : ℝ) ^ (l ^ 2 : ℕ) ≤ X k * X l →
      512 * X l < X k ∧ 4 * (X k) ^ 2 * (X l) ^ 2 / (2 : ℝ) ^ (k ^ 2 : ℕ) ≤ B) :
    ((badPrimes r X k).card : ℝ) ≤ (k + 1 : ℝ) * B := by
  classical
  let S := (range (k + 1)).filter fun l => (2 : ℝ) ^ (l ^ 2 : ℕ) ≤ X k * X l
  let D (l : ℕ) := (primeBand r.prime k (X k)).filter (collisionCertificate r X l k)
  have hsub : badPrimes r X k ⊆ S.biUnion D := by
    intro p hp
    obtain ⟨hp, l, hl, hscale, hcert⟩ := mem_filter.1 hp
    exact mem_biUnion.2 ⟨l, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hl), hscale⟩,
      mem_filter.2 ⟨hp, hcert⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  calc
    ((badPrimes r X k).card : ℝ) ≤ ∑ l ∈ S, ((D l).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _l ∈ S, B := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨hl, hscale⟩ := mem_filter.1 hl
      have hlk := Nat.le_of_lt_succ (mem_range.1 hl)
      exact (r.badLevel_card hX hlk (hbound l hlk hscale).1).trans (hbound l hlk hscale).2
    _ = (S.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      gcongr
      exact_mod_cast (card_filter_le _ _).trans_eq (card_range (k + 1))

/-- Exponent in the upper bound for the primes at level `k`. -/
private noncomputable def primeExponent (k : ℕ) : ℝ :=
  (Real.sqrt 2 - 1) * (k : ℝ) ^ 2 - k

/-- The upper endpoint of the band at level `k`. -/
private noncomputable def primeScale (k : ℕ) : ℝ := (2 : ℝ) ^ primeExponent k

private theorem densityExponent_bounds :
    (2 / 5 : ℝ) < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 / 2 ∧
      (1 - (Real.sqrt 2 - 1)) ^ 2 = 2 * (Real.sqrt 2 - 1) ^ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlo : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  exact ⟨by linarith, by linarith, by nlinarith⟩

private theorem primeScale_pos (k : ℕ) : 0 < primeScale k := Real.rpow_pos_of_pos (by norm_num) _

private theorem primeScale_bad_bound {l k : ℕ} (hk : 40 ≤ k)
    (hscale : (2 : ℝ) ^ (l ^ 2 : ℕ) ≤ primeScale k * primeScale l) :
    512 * primeScale l < primeScale k ∧
      4 * (primeScale k) ^ 2 * (primeScale l) ^ 2 / (2 : ℝ) ^ (k ^ 2 : ℕ) ≤
        4 * primeScale k * (2 : ℝ) ^ (-(k : ℝ)) := by
  let c : ℝ := Real.sqrt 2 - 1
  obtain ⟨hc₀, hc₁, hc⟩ := densityExponent_bounds
  change (2 / 5 : ℝ) < c at hc₀
  change c < 1 / 2 at hc₁
  change (1 - c) ^ 2 = 2 * c ^ 2 at hc
  have h₀ : 0 < c := by linarith
  have h₁ : 0 < 1 - c := by linarith
  have ht : (l : ℝ) ^ 2 ≤ primeExponent k + primeExponent l := by
    rw [primeScale, primeScale, ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast] at hscale
    push_cast at hscale
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hscale
  change (l : ℝ) ^ 2 ≤ c * (k : ℝ) ^ 2 - k + (c * (l : ℝ) ^ 2 - l) at ht
  have hb : (1 - c) * (l : ℝ) ^ 2 ≤ c * (k : ℝ) ^ 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
  -- The admissible lower levels satisfy the bound that gives the exponent √2 - 1.
  have hkey : 2 * c * (l : ℝ) ^ 2 ≤ (1 - c) * (k : ℝ) ^ 2 := by
    apply le_of_mul_le_mul_right ?_ h₀
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 - c from h₁.le),
      congrArg (fun t : ℝ => t * (l : ℝ) ^ 2) hc]
  constructor
  · have hk' : (40 : ℝ) ≤ k := by exact_mod_cast hk
    have hs : 9 + primeExponent l < primeExponent k := by
      change 9 + (c * (l : ℝ) ^ 2 - l) < c * (k : ℝ) ^ 2 - k
      nlinarith only [hkey, Nat.cast_nonneg (α := ℝ) l,
        mul_nonneg (sub_nonneg.mpr hk') (show (0 : ℝ) ≤ k by positivity),
        mul_pos (sub_pos.mpr hc₀) (show 0 < (k : ℝ) ^ 2 by positivity), hk']
    rw [primeScale, primeScale, show (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
  · have hs : primeExponent k * 2 + primeExponent l * 2 - (k : ℝ) ^ 2 ≤
        primeExponent k - k := by
      change (c * (k : ℝ) ^ 2 - k) * 2 + (c * (l : ℝ) ^ 2 - l) * 2 -
        (k : ℝ) ^ 2 ≤ (c * (k : ℝ) ^ 2 - k) - k
      linarith only [hkey, Nat.cast_nonneg (α := ℝ) l]
    have hleft :
        4 * (primeScale k) ^ 2 * (primeScale l) ^ 2 / (2 : ℝ) ^ (k ^ 2 : ℕ) =
          4 * (2 : ℝ) ^ (primeExponent k * 2 + primeExponent l * 2 - (k : ℝ) ^ 2) := by
      rw [primeScale, primeScale, ← Real.rpow_natCast (2 : ℝ) (k ^ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ primeExponent k) 2,
        ← Real.rpow_natCast ((2 : ℝ) ^ primeExponent l) 2]
      push_cast
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num)]
      ring
    rw [hleft, primeScale, mul_assoc, ← Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa [sub_eq_add_neg] using hs))
      (by norm_num)

private theorem eventually_polynomial_le_two_pow :
    ∀ᶠ k : ℕ in atTop, 256 * ((k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ k := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 3 (Real.log_pos (one_lt_two : (1 : ℝ) < 2))).def
    (show (0 : ℝ) < 1 / 2048 by norm_num)
  have h' := tendsto_natCast_atTop_atTop (R := ℝ).eventually h
  filter_upwards [h', eventually_ge_atTop 1] with k hk hk₁
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3),
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)] at hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have h₁ : ((k : ℝ) + 1) ^ 3 ≤ (2 * k) ^ 3 := by gcongr; linarith
  nlinarith only [hk, h₁]

private theorem two_pow_le_primeScale {k : ℕ} (hk : 40 ≤ k) :
    (2 : ℝ) ^ k ≤ primeScale k := by
  have h := densityExponent_bounds.1
  have hk' : (40 : ℝ) ≤ k := by exact_mod_cast hk
  rw [primeScale, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold primeExponent
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk') (show (0 : ℝ) ≤ k by positivity),
    mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg (k : ℝ)), hk']

private theorem primeScale_separated {k l : ℕ} (hl : 40 ≤ l) (hlk : l < k) :
    primeScale l ≤ primeScale k / 16 := by
  have hl' : (40 : ℝ) ≤ l := by exact_mod_cast hl
  have hlk' : (l : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlk
  have hc := densityExponent_bounds.1
  have h : primeExponent l + 4 ≤ primeExponent k := by
    have h₁ : (4 : ℝ) ≤ (Real.sqrt 2 - 1) * ((k : ℝ) + l) - 1 := by
      nlinarith only [hl', hlk',
        mul_nonneg (sub_nonneg.mpr hc.le) (show 0 ≤ (k : ℝ) + l by positivity)]
    have h₂ := mul_le_mul h₁ (show (1 : ℝ) ≤ (k : ℝ) - l by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ (Real.sqrt 2 - 1) * ((k : ℝ) + l) - 1)
    unfold primeExponent
    nlinarith only [h₂]
  rw [le_div_iff₀ (by norm_num), primeScale, primeScale,
    show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem primeScale_lt {k : ℕ} (hk : 0 < k) :
    primeScale k < (2 : ℝ) ^ (k ^ 2 : ℕ) := by
  rw [primeScale, ← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have h := densityExponent_bounds.2.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  unfold primeExponent
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg (k : ℝ)), hk']

private theorem retainedPrimes_card_lower (r : SidonRadices) {k : ℕ} (hk : 40 ≤ k)
    (hpow : 256 * ((k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ k)
    (hθ : primeScale k / 3 < Chebyshev.theta (primeScale k)) :
    primeScale k / 16 < ((retainedPrimes r primeScale k).card : ℝ) * (k : ℝ) ^ 2 := by
  let x := primeScale k
  have hx := primeScale_pos k
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hthree : 3 ≤ x := by
    have htwo : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ k by omega))
    exact (by norm_num : (3 : ℝ) ≤ 4).trans (htwo.trans (two_pow_le_primeScale hk))
  have hlog : Real.log x ≤ (k : ℝ) ^ 2 := by
    rw [show x = primeScale k from rfl, primeScale, Real.log_rpow (by norm_num)]
    have hc := densityExponent_bounds.2.1
    have hz := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have ho := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have he : primeExponent k ≤ (k : ℝ) ^ 2 := by
      unfold primeExponent
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg (k : ℝ)), hk']
    nlinarith only [mul_le_mul_of_nonneg_right he hz.le,
      mul_le_mul_of_nonneg_left ho (sq_nonneg (k : ℝ))]
  have hcard : (primeBand r.prime k x).card ≤
      (retainedPrimes r primeScale k).card + (badPrimes r primeScale k).card :=
    card_le_card_sdiff_add_card
  have hbad : ((badPrimes r primeScale k).card : ℝ) ≤
      ((k : ℝ) + 1) * (4 * x * ((2 : ℝ) ^ k)⁻¹) := by
    have h := r.badPrimes_card (fun k => (primeScale_pos k).le)
      (k := k) (B := 4 * x * (2 : ℝ) ^ (-(k : ℝ))) (by positivity)
      (fun _ _ h => primeScale_bad_bound hk h)
    simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] using h
  have hpoly : ((k : ℝ) + 1) * (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
    calc
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hbad' : ((badPrimes r primeScale k).card : ℝ) * (k : ℝ) ^ 2 ≤ x / 32 := by
    have h := mul_le_mul_of_nonneg_right hbad (sq_nonneg (k : ℝ))
    have h₁ : (32 : ℝ) * (((k : ℝ) + 1) * (k : ℝ) ^ 2) * 4 ≤ (2 : ℝ) ^ k := by
      linarith only [hpow, hpoly, show 0 ≤ ((k : ℝ) + 1) ^ 3 by positivity]
    have h₂ := mul_le_mul_of_nonneg_right h₁ hx.le
    have h₃ : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc
      _ ≤ ((k : ℝ) + 1) * (4 * x * ((2 : ℝ) ^ k)⁻¹) * (k : ℝ) ^ 2 := h
      _ = ((32 : ℝ) * (((k : ℝ) + 1) * (k : ℝ) ^ 2) * 4 * x) /
          ((2 : ℝ) ^ k) / 32 := by ring
      _ ≤ x / 32 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact (div_le_iff₀ h₃).2 (by simpa [mul_comm x] using h₂)
  have hkSmall : (k : ℝ) * (k : ℝ) ^ 2 ≤ x / 32 := by
    have h := hpow.trans (two_pow_le_primeScale hk)
    nlinarith only [h, hpoly, sq_nonneg (k : ℝ), show 0 ≤ ((k : ℝ) + 1) ^ 3 by positivity]
  have h₁ := (primeBand_card_lower r.prime k hthree hθ).trans_le
    (mul_le_mul_of_nonneg_left hlog (by positivity))
  have h₂ : ((primeBand r.prime k x).card : ℝ) ≤ (retainedPrimes r primeScale k).card +
      (badPrimes r primeScale k).card := by exact_mod_cast hcard
  nlinarith only [h₁, hbad', hkSmall, mul_le_mul_of_nonneg_right h₂ (sq_nonneg (k : ℝ))]

/-- The word bound at level `k`, before passing to the next level. -/
private def wordBound (k : ℕ) : ℕ := 2 ^ (k ^ 2 + 4 * k)

private theorem exists_wordBound_interval {K n : ℕ} (hK : 0 < K) (hn : wordBound K ≤ n) :
    ∃ k ≥ K, wordBound k ≤ n ∧ n < wordBound (k + 1) := by
  have hmono : Monotone wordBound := by
    intro i j hij
    exact Nat.pow_le_pow_right (by decide) (by
      have := Nat.pow_le_pow_left hij 2
      omega)
  have hex : ∃ k, n < wordBound (k + 1) := by
    refine ⟨n, (Nat.lt_two_pow_self (n := n)).trans_le ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    have h : 0 ≤ (n + 1) ^ 2 := Nat.zero_le _
    omega
  let k := Nat.find hex
  have hnext : n < wordBound (k + 1) := Nat.find_spec hex
  have hk : K ≤ k := by
    by_contra h
    have hle : k + 1 ≤ K := by omega
    exact hnext.not_ge ((hmono hle).trans hn)
  refine ⟨k, hk, le_of_not_gt ?_, hnext⟩
  intro h
  have hprev : k - 1 + 1 = k := by omega
  exact (Nat.find_min hex (show k - 1 < k by omega)) (by simpa only [hprev] using h)

private theorem retainedWords_card_lower (r : SidonRadices) {K k n : ℕ}
    (hk : K ≤ k) (hk₀ : 0 < k) (hn : wordBound k ≤ n) :
    (retainedPrimes r primeScale k).card ≤
      (retainedWords r primeScale K ∩ Set.Icc 1 n).ncard := by
  have hpos := primeScale_pos k
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (r.word k) ?_
    ((r.word_injOn hpos.le (primeScale_lt hk₀)).mono (by
      intro p hp
      exact (mem_sdiff.1 hp).1)) ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
  intro p hp
  have hp' := (mem_sdiff.1 hp).1
  exact ⟨⟨k, hk, p, hp, rfl⟩,
    Nat.succ_le_of_lt (r.word_pos hk₀ hpos.le hp'), (r.word_lt hpos.le hp').le.trans hn⟩

private theorem retainedWords_growth (r : SidonRadices) {K : ℕ} (hK : 40 ≤ K)
    (hpow : ∀ k ≥ K, 256 * ((k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ k)
    (hθ : ∀ k ≥ K, primeScale k / 3 < Chebyshev.theta (primeScale k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (Real.sqrt 2 - 1 - ε) <
      (retainedWords r primeScale K ∩ Set.Icc 1 n).ncard := by
  let c := Real.sqrt 2 - 1
  let δ := min ε (c / 2)
  have hc : 0 < c := by
    have := densityExponent_bounds.1
    dsimp [c]
    linarith
  have hc' : c < 1 / 2 := densityExponent_bounds.2.1
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδc : δ ≤ c / 2 := min_le_right _ _
  have hδe : δ ≤ ε := min_le_left _ _
  have hce : 0 < c - δ := by linarith
  obtain ⟨M : ℕ, hM⟩ := exists_nat_ge (8 / δ)
  let L := max K M
  filter_upwards [eventually_ge_atTop (wordBound L)] with n hn
  obtain ⟨k, hk, hkn, hnk⟩ := exists_wordBound_interval (K := L)
    (by dsimp [L]; omega) hn
  have hkK : K ≤ k := (le_max_left _ _).trans hk
  have hk₀ : 0 < k := by omega
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hkM : M ≤ k := (le_max_right _ _).trans hk
  have hδk : 8 ≤ δ * (k : ℝ) := by
    have h := (div_le_iff₀ hδ).1 (hM.trans (by exact_mod_cast hkM : (M : ℝ) ≤ (k : ℝ)))
    simpa [mul_comm] using h
  have he : (((k + 1) ^ 2 + 4 * (k + 1) : ℕ) : ℝ) * (c - δ) + k ≤ primeExponent k := by
    push_cast
    have hquad : ((k : ℝ) + 1) ^ 2 + 4 * ((k : ℝ) + 1) ≤ (k : ℝ) ^ 2 + 11 * k := by
      nlinarith only [hk']
    have hlin : 11 * (c - δ) ≤ 6 := by linarith
    have hδk' := mul_le_mul_of_nonneg_right hδk (by positivity : (0 : ℝ) ≤ k)
    change _ ≤ c * (k : ℝ) ^ 2 - k
    nlinarith only [mul_le_mul_of_nonneg_right hquad hce.le,
      mul_le_mul_of_nonneg_right hlin (by positivity : (0 : ℝ) ≤ k), hδk']
  have hlinear : (16 : ℝ) * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
    have hb : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
      calc
        _ ≤ ((k : ℝ) + 1) ^ 2 := by gcongr; linarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith only [hpow k hkK, hb, sq_nonneg (k : ℝ)]
  have hwpos : 0 < wordBound k := by unfold wordBound; positivity
  have hn₀ : 1 ≤ n := hwpos.trans_le hkn
  have hnk' : (n : ℝ) ≤ (wordBound (k + 1) : ℝ) := by exact_mod_cast hnk.le
  have hsize : (n : ℝ) ^ (c - ε) * (16 * (k : ℝ) ^ 2) ≤ primeScale k := by
    calc
      _ ≤ ((wordBound (k + 1) : ℝ) ^ (c - δ)) * (2 : ℝ) ^ k := by
        refine mul_le_mul ?_ hlinear (by positivity) (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₀)
          (by linarith : c - ε ≤ c - δ)).trans
          (Real.rpow_le_rpow (by positivity) hnk' hce.le)
      _ ≤ _ := by
        rw [wordBound, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
          primeScale]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hcard := retainedPrimes_card_lower r (hK.trans hkK) (hpow k hkK) (hθ k hkK)
  refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 16 * (k : ℝ) ^ 2)
  calc
    _ ≤ primeScale k := hsize
    _ < ((retainedPrimes r primeScale k).card : ℝ) * (16 * (k : ℝ) ^ 2) := by linarith
    _ ≤ (↑(retainedWords r primeScale K ∩ Set.Icc 1 n).ncard : ℝ) *
        (16 * (k : ℝ) ^ 2) := by
      gcongr
      exact_mod_cast retainedWords_card_lower r hkK hk₀ hkn

end Helpers

/-- **Ruzsa's lower bound for an infinite Sidon set.** There is a Sidon set $A \subseteq \mathbb{N}$
such that for every real $\varepsilon > 0$, the inequality
$|A \cap \{1, \dots, n\}| > n^{\sqrt{2} - 1 - \varepsilon}$ holds for all sufficiently large
natural numbers $n$; that is, $|A \cap \{1, \dots, n\}| > n^{\sqrt{2} - 1 - o(1)}$.

Source: Andrzej Nowik, *On the Sidon Ideal*, INTEGERS 25 (2025), Article A91,
Theorem 3 (`integers-2025-A91-thm-3`), item 3, quoting I. Z. Ruzsa, *An infinite
Sidon sequence*, J. Number Theory 68 (1998). -/
public theorem exists_isSidon_card_gt_rpow_sqrt_two_sub_one :
    ∃ A : Set ℕ, A.IsSidon ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (Real.sqrt 2 - 1 - ε) < (A ∩ Set.Icc 1 n).ncard
    := by
  obtain ⟨r⟩ := exists_sidonRadices
  obtain ⟨M, hM⟩ := eventually_atTop.1 eventually_theta_lower
  have hscale : ∀ᶠ k : ℕ in atTop, M ≤ (2 : ℝ) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop M)
  have hev : ∀ᶠ k : ℕ in atTop, 40 ≤ k ∧
      256 * ((k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ k ∧
      primeScale k / 3 < Chebyshev.theta (primeScale k) := by
    filter_upwards [eventually_ge_atTop 40, eventually_polynomial_le_two_pow, hscale]
      with k hk hpow hks
    exact ⟨hk, hpow, hM _ (hks.trans (two_pow_le_primeScale hk))⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine ⟨retainedWords r primeScale K, ?_, fun ε hε => ?_⟩
  · exact r.retainedWords_isSidon (fun k => (primeScale_pos k).le)
      (fun hl hlk => primeScale_separated ((hK K le_rfl).1.trans hl) hlk)
  · exact retainedWords_growth r (hK K le_rfl).1
      (fun k hk => (hK k hk).2.1) (fun k hk => (hK k hk).2.2) hε

end

end MetaMathlibExt
