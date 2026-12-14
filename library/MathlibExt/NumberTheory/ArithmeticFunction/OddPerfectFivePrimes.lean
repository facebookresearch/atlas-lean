/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.ArithmeticFunction.AbundancyIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Five distinct prime factors of an odd perfect number

A prime power contributes `1 + 1/p + ⋯ + 1/p^a` to the abundancy index. We enclose
this contribution between its truncation at a known exponent and `p/(p-1)`. The product
for a perfect number must equal two. A finite binary subdivision separates it from two
for at most four odd primes. A lower bound on an exponent or on the next prime represents
its entire unbounded tail; the computation makes no size assumption on the number.

If the upper bounds for the known primes alone have product less than two, split on whether
there is a prime factor at the next candidate base. Otherwise refine an exponent `a` by
separating equality from `a + 1` or larger. We refine the prime with least `p^(a+1)` first:
its truncation has the largest relative deficit from the limiting value.
-/

namespace MetaMathlibExt

namespace SylvesterBound

/-- Nonnegative fractions without cancellation, for division-free comparisons. -/
private structure Frac where
  num : ℕ
  den : ℕ
  pos : 0 < den

private def Frac.val (x : Frac) : ℚ := x.num / (x.den : ℚ)
private def unit : Frac := ⟨1, 1, by decide⟩
private def two : Frac := ⟨2, 1, by decide⟩
private def times (x y : Frac) : Frac := ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩
private def power (x : Frac) (k : ℕ) : Frac := ⟨x.num ^ k, x.den ^ k, pow_pos x.pos k⟩
private def below (x y : Frac) : Bool := decide (x.num * y.den < y.num * x.den)

@[simp] private lemma unit_val : unit.val = 1 := by norm_num [unit, Frac.val]
@[simp] private lemma two_val : two.val = 2 := by norm_num [two, Frac.val]
@[simp] private lemma times_val (x y : Frac) : (times x y).val = x.val * y.val := by
  simp [times, Frac.val, div_mul_div_comm]
@[simp] private lemma power_val (x : Frac) (k : ℕ) : (power x k).val = x.val ^ k := by
  simp [power, Frac.val, div_pow]
private lemma val_nonneg (x : Frac) : 0 ≤ x.val := by unfold Frac.val; positivity
private lemma below_iff (x y : Frac) : below x y = true ↔ x.val < y.val := by
  rw [below, decide_eq_true_eq, Frac.val, Frac.val, div_lt_div_iff₀
    (by exact_mod_cast x.pos) (by exact_mod_cast y.pos)]
  norm_cast

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => p * geom p a + 1

private def truncation (p a : ℕ) : Frac := ⟨geom p a, (max 1 p) ^ a, pow_pos (by omega) a⟩
private def cap (p : ℕ) : Frac := ⟨p, max 1 (p - 1), by omega⟩

private lemma truncation_val {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (truncation p a).val = (p ^ a).abundancyIndex := by
  induction a with
  | zero => simp [truncation, Frac.val, geom, Nat.abundancyIndex]
  | succ a ih =>
    rw [Nat.abundancyIndex_prime_pow_succ hp, ← ih]
    simp only [truncation, Frac.val, geom, max_eq_right hp.one_le, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, pow_succ]
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp

private lemma cap_val {p : ℕ} (hp : 2 ≤ p) : (cap p).val = (p : ℚ) / (p - 1 : ℚ) := by
  simp [cap, Frac.val, max_eq_right (show 1 ≤ p - 1 by omega), Nat.cast_sub (show 1 ≤ p by omega)]

private lemma cap_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : (cap q).val ≤ (cap p).val := by
  have h₁ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h₂ : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [cap_val (hp.trans hpq), cap_val hp, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma one_le_cap {p : ℕ} (hp : 2 ≤ p) : 1 ≤ (cap p).val := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [cap_val hp, le_div_iff₀ (by linarith)]
  linarith

private lemma abundancy_le_cap {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).abundancyIndex ≤ (cap p).val := by
  rw [Nat.abundancyIndex_prime_pow_eq _ _ hp, ← cap_val hp.two_le]
  exact mul_le_of_le_one_right (val_nonneg _) (sub_le_self _ (by positivity))

/-- An open exponent: the prime is fixed and its exponent is at least `a`. -/
private structure Band where
  p : ℕ
  a : ℕ

private def insertBand (b : Band) : List Band → List Band
  | [] => [b]
  | c :: cs => if b.p ^ (b.a + 1) ≤ c.p ^ (c.a + 1) then b :: c :: cs
    else c :: insertBand b cs

private def prodFrac (g : Band → Frac) : List Band → Frac
  | [] => unit
  | b :: bs => times (g b) (prodFrac g bs)

private abbrev lower := prodFrac (fun b => truncation b.p b.a)
private abbrev upper := prodFrac (fun b => cap b.p)
private abbrev mass (f : ℕ → ℕ) (p : ℕ) := (p ^ f p).abundancyIndex

private def known (f : ℕ → ℕ) : List Band → ℚ
  | [] => 1
  | b :: bs => mass f b.p * known f bs

private lemma mem_insertBand (b c : Band) (bs : List Band) :
    c ∈ insertBand b bs ↔ c = b ∨ c ∈ bs := by
  induction bs with
  | nil => simp [insertBand]
  | cons d ds ih =>
    simp only [insertBand]
    split <;> simp [ih, or_left_comm]

private lemma known_insertBand (f : ℕ → ℕ) (b : Band) (bs : List Band) :
    known f (insertBand b bs) = mass f b.p * known f bs := by
  induction bs with
  | nil => simp [insertBand, known]
  | cons d ds ih =>
    simp only [insertBand]
    split <;> simp [known, ih, mul_left_comm]

private def Fits (f : ℕ → ℕ) (bs : List Band) := ∀ b ∈ bs, b.p.Prime ∧ b.a ≤ f b.p

private lemma fits_insert {f : ℕ → ℕ} {bs : List Band} (hs : Fits f bs) (b : Band)
    (hb : b.p.Prime ∧ b.a ≤ f b.p) : Fits f (insertBand b bs) := by
  intro c hc
  rcases (mem_insertBand b c bs).mp hc with rfl | hc
  · exact hb
  · exact hs c hc

private lemma known_bounds (f : ℕ → ℕ) (bs : List Band) (hs : Fits f bs) :
    (lower bs).val ≤ known f bs ∧ known f bs ≤ (upper bs).val := by
  induction bs with
  | nil => simp [lower, upper, prodFrac, known]
  | cons b bs ih =>
    obtain ⟨hp, ha⟩ := hs b (by simp)
    obtain ⟨hl, hh⟩ := ih (fun c hc => hs c (List.mem_cons_of_mem _ hc))
    have hle : (truncation b.p b.a).val ≤ mass f b.p := by
      rw [truncation_val hp]
      exact Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow _ ha)
    simp only [lower, upper, prodFrac, known, times_val]
    exact ⟨mul_le_mul hle hl (val_nonneg _) ((val_nonneg _).trans hle),
      mul_le_mul (abundancy_le_cap hp _) hh ((val_nonneg _).trans hl) (val_nonneg _)⟩

private lemma rest_bounds (f : ℕ → ℕ) {t k : ℕ} {u : Finset ℕ} (ht : 2 ≤ t)
    (hk : u.card ≤ k) (hu : ∀ p ∈ u, t ≤ p ∧ p.Prime ∧ 0 < f p) :
    1 ≤ ∏ p ∈ u, mass f p ∧ (∏ p ∈ u, mass f p) ≤ (cap t).val ^ k := by
  have h1 (p : ℕ) (hp : p ∈ u) : 1 ≤ mass f p :=
    Nat.one_le_abundancyIndex (pow_pos (hu p hp).2.1.pos _)
  constructor
  · calc
      1 = ∏ _p ∈ u, (1 : ℚ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h1
  · calc
      _ ≤ ∏ _p ∈ u, (cap t).val := Finset.prod_le_prod₀
        (fun p hp => zero_le_one.trans (h1 p hp)) (fun p hp =>
          (abundancy_le_cap (hu p hp).2.1 _).trans (cap_antitone ht (hu p hp).1))
      _ = (cap t).val ^ u.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (one_le_cap ht) hk

/-- `x` is the product of fixed contributions. `bs` bounds exponents of known primes;
there are at most `k` other primes, all at least `t`. An exhausted budget rejects nothing. -/
private def searchStep (recur : Frac → List Band → ℕ → ℕ → Bool) (x : Frac) (bs : List Band)
    (t k : ℕ) : Bool :=
  let hi := times x (upper bs)
  if below two (times x (lower bs)) || below (times hi (power (cap t) k)) two then true
  else if 0 < k ∧ below hi two = true then
    recur x bs (t + 1) k && (!decide t.Prime || recur x (insertBand ⟨t, 1⟩ bs) (t + 1) (k - 1))
  else match bs with
    | [] => false
    | b :: tail =>
      recur (times x (truncation b.p b.a)) tail t k && recur x (insertBand ⟨b.p, b.a + 1⟩ tail) t k

private def excludes : ℕ → Frac → List Band → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ => false
  | n + 1 => searchStep (excludes n)

private theorem excludes_sound (f : ℕ → ℕ) (n : ℕ) :
    ∀ (x : Frac) (bs : List Band) (t k : ℕ) (u : Finset ℕ), 2 ≤ t → u.card ≤ k →
    (∀ p ∈ u, t ≤ p ∧ p.Prime ∧ 0 < f p) → Fits f bs →
    x.val * known f bs * (∏ p ∈ u, mass f p) = 2 → excludes n x bs t k = true → False := by
  induction n with
  | zero => simp [excludes]
  | succ n ih =>
    intro x bs t k u ht hk hu hs heq hc
    change searchStep (excludes n) x bs t k = true at hc
    dsimp only [searchStep] at hc
    split at hc
    · rename_i h
      obtain ⟨hlo, hhi⟩ := known_bounds f bs hs
      obtain ⟨hmin, hmax⟩ := rest_bounds f ht hk hu
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have h' := (below_iff _ _).mp h
        simp only [two_val, times_val] at h'
        have h₁ := mul_le_mul_of_nonneg_left hlo (val_nonneg x)
        have h₂ := mul_le_mul_of_nonneg_left hmin
          (mul_nonneg (val_nonneg x) ((val_nonneg _).trans hlo))
        linarith only [h', h₁, h₂, heq]
      · have h' := (below_iff _ _).mp h
        simp only [two_val, times_val, power_val] at h'
        have h₁ := mul_le_mul_of_nonneg_left hhi (val_nonneg x)
        have h₂ := mul_le_mul h₁ hmax (zero_le_one.trans hmin)
          (mul_nonneg (val_nonneg x) (val_nonneg _))
        linarith only [h', h₂, heq]
    · split at hc
      · have hbranches := Bool.and_eq_true_iff.mp hc
        by_cases hmem : t ∈ u
        · obtain ⟨_, hp, ha⟩ := hu t hmem
          have hyes : excludes n x (insertBand ⟨t, 1⟩ bs) (t + 1) (k - 1) = true := by
            simpa [hp] using hbranches.2
          have hnext (p : ℕ) (h : p ∈ u.erase t) : t + 1 ≤ p ∧ p.Prime ∧ 0 < f p := by
            obtain ⟨hne, hpu⟩ := Finset.mem_erase.mp h
            obtain ⟨hle, hprime, hpos⟩ := hu p hpu
            exact ⟨by omega, hprime, hpos⟩
          apply ih _ _ _ _ (u.erase t) (by omega) (by rw [Finset.card_erase_of_mem hmem]; omega)
            hnext (fits_insert hs ⟨t, 1⟩ ⟨hp, ha⟩) ?_ hyes
          rw [known_insertBand]
          calc
            _ = x.val * known f bs * (mass f t * ∏ p ∈ u.erase t, mass f p) := by ring
            _ = 2 := by rw [Finset.mul_prod_erase u _ hmem]; exact heq
        · apply ih _ _ _ _ u (by omega) hk (fun p h => ?_) hs heq hbranches.1
          obtain ⟨hle, hprime, hpos⟩ := hu p h
          have hne : p ≠ t := fun he => hmem (he ▸ h)
          exact ⟨by omega, hprime, hpos⟩
      · cases bs with
        | nil => contradiction
        | cons b tail =>
          obtain ⟨hstop, hmore⟩ := Bool.and_eq_true_iff.mp hc
          obtain ⟨hp, ha⟩ := hs b (by simp)
          have htail : Fits f tail := fun c h => hs c (List.mem_cons_of_mem _ h)
          by_cases hend : b.a = f b.p
          · apply ih _ _ _ _ u ht hk hu htail ?_ hstop
            rw [times_val, truncation_val hp, hend, mul_assoc x.val]
            exact heq
          · have hinc : b.a + 1 ≤ f b.p := by omega
            apply ih _ _ _ _ u ht hk hu (fits_insert htail ⟨b.p, b.a + 1⟩ ⟨hp, hinc⟩) ?_ hmore
            simpa only [known_insertBand, known] using heq

-- Each positive result is checked by the kernel; increasing the fuel cannot conceal a leaf.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces the entire subdivision, including primality tests for the candidate bases.
private lemma four_excluded : excludes 400 unit [] 3 4 = true := by decide +kernel

end SylvesterBound

open SylvesterBound in
/-- **Sylvester's bound on the number of prime divisors of an odd perfect number.** Every odd
perfect number has at least five distinct prime divisors.

Source: Andrew Stone, *Improved Upper Bounds for Odd Perfect Numbers -- Part I*, INTEGERS 24
(2024), Article A114, Lemma 1 (ii) (`integers-2024-A114-lem-1`). -/
public theorem oddPerfect_five_le_card_primeFactors (N : ℕ) (hodd : Odd N)
    (hperf : N.Perfect) : 5 ≤ N.primeFactors.card := by
  by_contra! hcard
  let f := N.factorization
  have hfac (p : ℕ) (hp : p ∈ N.primeFactors) : 3 ≤ p ∧ p.Prime ∧ 0 < f p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hne : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ hd)
    exact ⟨by have := hpr.two_le; omega, hpr, hpr.factorization_pos_of_dvd hperf.2.ne' hd⟩
  apply excludes_sound f 400 unit [] 3 4 N.primeFactors (by decide) (by omega) hfac
    (by simp [Fits]) ?_ four_excluded
  simp only [unit_val, known, mul_one, one_mul]
  calc
    _ = (∏ p ∈ N.primeFactors, p ^ f p).abundancyIndex := by
      apply (Nat.abundancyIndex_prod _ _ ?_).symm
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (hfac p hp).2.1 (hfac q hq).2.1).mpr hpq).pow _ _
    _ = N.abundancyIndex := by rw [← Nat.prod_primeFactors_pow_factorization hperf.2.ne']
    _ = 2 := by
      rw [Nat.abundancyIndex, (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf]
      push_cast
      field_simp [hperf.2.ne']

end MetaMathlibExt
