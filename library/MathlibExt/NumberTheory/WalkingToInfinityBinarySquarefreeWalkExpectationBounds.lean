/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ExtendedCunninghamChain
public import MathlibExt.NumberTheory.PrimeWalkAppendingDigits
public import MathlibExt.NumberTheory.WalkingToInfinity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on the binary square-free walk expectation

The first forty digit lengths give the lower bound on the expected binary square-free walk
length. Two consecutive zero bits would make a prefix divisible by four. This bounds the
remaining contribution of each forty-digit prefix and gives the upper bound.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Counting right-truncatable square-free numbers.** For natural numbers $b$ and $k$,
$L_{b,k}$ is the number of right-truncatable square-free numbers with exactly $k$ digits in
base $b$: the number of natural numbers $x$ with $b^{k-1} \le x < b^k$ such that
$\lfloor x / b^{\ell} \rfloor$ is square-free for every $\ell \in \{0, \dots, k-1\}$. When
$k = 0$ the range is empty, so $L_{b,0} = 0$.

Source: Steven J. Miller, Fei Peng, Tudor Popescu, Joshua M. Siktar, and Nawapan
Wattanawanichkul, *Walking to Infinity Along Some Number Theory Sequences*, INTEGERS 24 (2024),
Article A78, Definition 3.6. -/
public def rightTruncSquarefreeCount (b k : ℕ) : ℕ :=
  ((Finset.Ico (b ^ (k - 1)) (b ^ k)).filter
    (fun x => ∀ l ∈ Finset.range k, Squarefree (x / b ^ l))).card

end

/-- The valid extensions of a prefix by exactly the given number of bits. -/
private def extensions (x : ℕ) : ℕ → Finset ℕ
  | 0 => {x}
  | d + 1 =>
    (if Squarefree (2 * x) then extensions (2 * x) d else ∅) ∪
      (if Squarefree (2 * x + 1) then extensions (2 * x + 1) d else ∅)

private theorem mem_extensions (x d y : ℕ) :
    y ∈ extensions x d ↔ y / 2 ^ d = x ∧ ∀ l < d, Squarefree (y / 2 ^ l) := by
  induction d generalizing x with
  | zero => simp [extensions]
  | succ d ih =>
    have hpow : y / 2 ^ (d + 1) = (y / 2 ^ d) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have mem_branch (a : ℕ) :
        y ∈ (if Squarefree a then extensions a d else ∅) ↔
          Squarefree a ∧ y / 2 ^ d = a ∧ ∀ l < d, Squarefree (y / 2 ^ l) := by
      by_cases h : Squarefree a <;> simp [h, ih]
    simp only [extensions, mem_union, mem_branch, hpow, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (⟨hs, he, ht⟩ | ⟨hs, he, ht⟩)
      all_goals
        refine ⟨by omega, fun l hl => ?_⟩
        rcases hl with hl | rfl
        · exact ht l hl
        · simpa only [he] using hs
    · rintro ⟨he, ht⟩
      have hd := ht d (Or.inr rfl)
      have hlt (l : ℕ) (hl : l < d) := ht l (Or.inl hl)
      rcases (by omega : y / 2 ^ d = 2 * x ∨ y / 2 ^ d = 2 * x + 1) with h | h
      · exact Or.inl ⟨h ▸ hd, h, hlt⟩
      · exact Or.inr ⟨h ▸ hd, h, hlt⟩

private theorem count_eq_card (d : ℕ) :
    rightTruncSquarefreeCount 2 (d + 1) = (extensions 1 d).card := by
  unfold rightTruncSquarefreeCount
  congr 1
  ext y
  have hp : 0 < (2 : ℕ) ^ d := by positivity
  have hd : y / 2 ^ d = 1 ↔ 2 ^ d ≤ y ∧ y < 2 ^ (d + 1) := by
    rw [Nat.div_eq_iff hp, pow_succ]
    omega
  simp only [mem_extensions, mem_filter, mem_Ico, mem_range, Nat.add_sub_cancel, hd]
  constructor
  · rintro ⟨hy, hs⟩
    exact ⟨hy, fun l hl => hs l (by omega)⟩
  · rintro ⟨hy, hs⟩
    refine ⟨hy, fun l hl => ?_⟩
    rcases (by omega : l < d ∨ l = d) with h | rfl
    · exact hs l h
    · rw [hd.mpr hy]
      exact squarefree_one

private theorem card_extensions_succ (x d : ℕ) :
    (extensions x (d + 1)).card =
      (if Squarefree (2 * x) then (extensions (2 * x) d).card else 0) +
      (if Squarefree (2 * x + 1) then (extensions (2 * x + 1) d).card else 0) := by
  have hdis : Disjoint (extensions (2 * x) d) (extensions (2 * x + 1) d) := by
    refine disjoint_left.mpr fun y h₀ h₁ => ?_
    have he := (mem_extensions _ _ _).mp h₀ |>.1
    have ho := (mem_extensions _ _ _).mp h₁ |>.1
    omega
  rw [extensions]
  split_ifs <;> simp [card_union_of_disjoint, hdis]

/-- The weighted sum of valid prefixes, with the given weight at the last level. -/
private noncomputable def walkMass (terminal : ℕ → ℝ) (x : ℕ) : ℕ → ℝ
  | 0 => terminal x
  | d + 1 => 1 + ((if Squarefree (2 * x) then walkMass terminal (2 * x) d else 0) +
      (if Squarefree (2 * x + 1) then walkMass terminal (2 * x + 1) d else 0)) / 2

private theorem walkMass_mono {f g : ℕ → ℝ} (h : ∀ x, f x ≤ g x) (x d : ℕ) :
    walkMass f x d ≤ walkMass g x d := by
  induction d generalizing x with
  | zero => exact h x
  | succ d ih =>
    simp only [walkMass]
    split_ifs <;> linarith [ih (2 * x), ih (2 * x + 1)]

private theorem walkMass_add (x d r : ℕ) :
    walkMass (fun y => walkMass (fun _ => 1) y r) x d =
      walkMass (fun _ => 1) x (r + d) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [Nat.add_succ, walkMass, ih]
    rfl

private theorem walkMass_eq_sum (x d : ℕ) :
    walkMass (fun _ => 1) x d =
      ∑ j ∈ range (d + 1), ((extensions x j).card : ℝ) / 2 ^ j := by
  induction d generalizing x with
  | zero => simp [walkMass, extensions]
  | succ d ih =>
    rw [walkMass, Finset.sum_range_succ']
    conv_rhs => rw [add_comm]
    simp only [extensions.eq_1, card_singleton, Nat.cast_one, pow_zero, div_one,
      card_extensions_succ, Nat.cast_add, pow_succ, div_mul_eq_div_div]
    by_cases h₀ : Squarefree (2 * x) <;> by_cases h₁ : Squarefree (2 * x + 1) <;>
      simp [h₀, h₁, ih, Finset.sum_add_distrib, add_div, Finset.sum_div]

private theorem walkMass_le (x d : ℕ) :
    walkMass (fun _ => 1) x d ≤ if x % 2 = 0 then 4 else 6 := by
  induction d generalizing x with
  | zero =>
    simp only [walkMass]
    split_ifs <;> norm_num
  | succ d ih =>
    have he : walkMass (fun _ => 1) (2 * x) d ≤ 4 := by
      simpa using ih (2 * x)
    have ho : walkMass (fun _ => 1) (2 * x + 1) d ≤ 6 := by
      simpa using ih (2 * x + 1)
    by_cases hx : x % 2 = 0
    · have hns : ¬ Squarefree (2 * x) := by
        intro hs
        have hdiv : 2 * 2 ∣ 2 * x := ⟨x / 2, by omega⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two hdiv
      simp only [walkMass, hx, ite_true, hns, ite_false, zero_add]
      split_ifs <;> linarith
    · simp only [walkMass, hx, ite_false]
      split_ifs <;> linarith

private theorem walkMass_le_six (x d : ℕ) : walkMass (fun _ => 1) x d ≤ 6 :=
  (walkMass_le x d).trans (by split_ifs <;> norm_num)

/-- The trial divisors through 127 packed into a single factorial. -/
private def trialProduct : ℕ :=
  [3012660018457659544809977077527059,
    692324164918673621799053346900596667207618480809067860692097,
    713761984609779945772783965563851033300772326297773087851869,
    982500270661791244122597621760000000000000000000000000000000].foldl
    (fun a b => a * 10 ^ 60 + b) 0

private theorem trialProduct_eq : trialProduct = Nat.factorial 127 := by
  decide +kernel

private theorem coprime_factorial_iff_prime {p b : ℕ}
    (hp : 1 < p) (hb : b < p) (hbound : p < (b + 1) ^ 2) :
    p.Coprime b.factorial ↔ p.Prime := by
  refine ⟨fun hc => ?_, fun h => h.coprime_factorial_of_lt hb⟩
  by_contra hn
  have hlo := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
  have hhi := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hh := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlo) 2
  exact (not_le_of_gt hbound) (hh.trans hhi)

/-- Trial division through 127 suffices on the range used in the prime product. -/
private def primeCandidate (p : ℕ) : Prop :=
  if p < 12 then p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11
  else p.Coprime (if p < 128 then 39916800 else trialProduct)

private instance instLocalAuto1 (p : ℕ) : Decidable (primeCandidate p) := by
  unfold primeCandidate
  infer_instance

private theorem primeCandidate_iff {p : ℕ} (hp : p < 2 ^ 14) :
    primeCandidate p ↔ p.Prime := by
  unfold primeCandidate
  split_ifs with hl hm
  · have h : ∀ q : Fin 12,
        (q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7 ∨ q.val = 11) ↔ q.val.Prime := by
      decide +kernel
    exact h ⟨p, hl⟩
  · exact coprime_factorial_iff_prime (b := 11) (by omega) (by omega) (by omega)
  · rw [trialProduct_eq]
    exact coprime_factorial_iff_prime (b := 127) (by omega) (by omega) (by omega)

/-- A balanced product of the primes in a block of length `2 ^ d`. -/
private def primeProductBlock (a : ℕ) : ℕ → ℕ
  | 0 => if primeCandidate a then a else 1
  | d + 1 => primeProductBlock a d * primeProductBlock (a + 2 ^ d) d

private theorem primeProductBlock_eq (a d : ℕ) (ha : a + 2 ^ d ≤ 2 ^ 14) :
    primeProductBlock a d = ∏ j ∈ range (2 ^ d), if (a + j).Prime then a + j else 1 := by
  induction d generalizing a with
  | zero =>
    have h : a < 2 ^ 14 := by simpa using ha
    simp [primeProductBlock, primeCandidate_iff h]
  | succ d ih =>
    rw [pow_succ, Nat.mul_two] at ha ⊢
    have hp : 0 < (2 : ℕ) ^ d := by positivity
    rw [primeProductBlock, ih a (by omega), ih (a + 2 ^ d) (by omega), prod_range_add]
    simp only [Nat.add_assoc]

/-- The product of the primes below the cube-root cutoff used in the finite count. -/
private def smallPrimeProduct : ℕ := primeProductBlock 0 14

private theorem smallPrimeProduct_eq : smallPrimeProduct = primorial (2 ^ 14 - 1) := by
  rw [smallPrimeProduct, primeProductBlock_eq _ _ (by decide), primorial, Finset.prod_filter]
  simp

/-- Integer square root obtained one bit at a time, with a bound of `4 ^ d` on the input. -/
private def boundedSqrt (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    let r := 2 * boundedSqrt (n / 4) d
    if (r + 1) * (r + 1) ≤ n then r + 1 else r

private theorem boundedSqrt_eq (n d : ℕ) (hn : n < 4 ^ d) :
    boundedSqrt n d = n.sqrt := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, boundedSqrt]
  | succ d ih =>
    rw [pow_succ] at hn
    have hq : n / 4 < 4 ^ d := by omega
    rw [boundedSqrt, ih _ hq]
    let a := (n / 4).sqrt
    change (if (2 * a + 1) * (2 * a + 1) ≤ n then 2 * a + 1 else 2 * a) = n.sqrt
    have hlo : a * a ≤ n / 4 := Nat.sqrt_le _
    have hhi : n / 4 < (a + 1) * (a + 1) := Nat.lt_succ_sqrt _
    have hnlo : 4 * (a * a) ≤ n := by omega
    have hnhi : n < 4 * ((a + 1) * (a + 1)) := by omega
    split_ifs with h
    · exact Nat.eq_sqrt.mpr ⟨h, by nlinarith⟩
    · exact Nat.eq_sqrt.mpr ⟨by nlinarith, by omega⟩

/-- Remove the small prime factors once, then check whether any remains or the quotient is a
nontrivial square. A square factor with a large prime base must exhaust the quotient. -/
private def fastSquarefree (P n : ℕ) : Bool :=
  let r := n / n.gcd P
  let s := boundedSqrt r 21
  (r.gcd P == 1) && ((decide (r < 2 ^ 28) || !(r % 8 == 1)) || !(s * s == r))

private theorem fastSquarefree_iff {n : ℕ} (hn : 0 < n) (hbound : n < 2 ^ 42) :
    fastSquarefree smallPrimeProduct n = true ↔ Squarefree n := by
  let P := smallPrimeProduct
  let g := n.gcd P
  let r := n / g
  have hg : g ∣ n := Nat.gcd_dvd_left n P
  have hgP : g ∣ P := Nat.gcd_dvd_right n P
  have hP : Squarefree P := by
    change Squarefree smallPrimeProduct
    rw [smallPrimeProduct_eq]
    exact squarefree_primorial _
  have hdP (p : ℕ) (hp : p.Prime) (hlt : p < 2 ^ 14) : p ∣ P := by
    change p ∣ smallPrimeProduct
    rw [smallPrimeProduct_eq]
    exact hp.dvd_primorial_iff.mpr (by omega)
  have hrn : r * g = n := Nat.div_mul_cancel hg
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Dvd.intro g hrn) hn
  have hrl : r < 2 ^ 42 := (Nat.div_le_self n g).trans_lt hbound
  have large (hc : r.Coprime P) (p : ℕ) (hp : p.Prime) (hd : p ∣ r) : 2 ^ 14 ≤ p := by
    by_contra! h
    have hpg : p ∣ r.gcd P := Nat.dvd_gcd hd (hdP p hp h)
    rw [hc.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  change ((r.gcd P == 1) &&
    ((decide (r < 2 ^ 28) || !(r % 8 == 1)) ||
      !(boundedSqrt r 21 * boundedSqrt r 21 == r))) = true ↔ _
  rw [boundedSqrt_eq r 21 hrl]
  simp only [Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, decide_eq_true_eq]
  change (r.Coprime P ∧ ((r < 2 ^ 28 ∨ r % 8 ≠ 1) ∨ r.sqrt * r.sqrt ≠ r)) ↔ Squarefree n
  have hmul : Squarefree n ↔ r.Coprime g ∧ Squarefree r ∧ Squarefree g := by
    convert (Nat.squarefree_mul_iff (m := r) (n := g)) using 1
    rw [hrn]
  rw [hmul]
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨hc.coprime_dvd_right hgP, ?_, hP.squarefree_of_dvd hgP⟩
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdiv => ?_
    obtain ⟨a, ha⟩ := hdiv
    have hpa : 2 ^ 14 ≤ p := large hc p hp (dvd_trans (dvd_mul_right p p) ⟨a, ha⟩)
    have ha1 : a = 1 := by
      by_contra h
      have hqa : Nat.minFac a ∣ a := Nat.minFac_dvd a
      have hqd : a.minFac ∣ r := by
        rw [ha]
        exact dvd_mul_of_dvd_right hqa _
      have hq : 2 ^ 14 ≤ a.minFac := large hc _ (Nat.minFac_prime h) hqd
      have hb : 2 ^ 42 ≤ p * p * a := by
        calc
          2 ^ 42 = (2 ^ 14 : ℕ) * 2 ^ 14 * 2 ^ 14 := by decide
          _ ≤ p * p * a := Nat.mul_le_mul (Nat.mul_le_mul hpa hpa)
            (hq.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
              intro he
              rw [he, mul_zero] at ha
              omega)) hqa))
      omega
    subst a
    rw [mul_one] at ha
    have hmod : r % 8 = 1 := by
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h <;> omega
      rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with
        h | h | h | h <;> simp [ha, Nat.mul_mod p p 8, h]
    rcases hs with (hs | hs) | hs
    · have hpp := Nat.mul_le_mul hpa hpa
      omega
    · exact hs hmod
    · exact hs (by rw [ha, Nat.sqrt_eq])
  · rintro ⟨hc, hs, _⟩
    have hsf : Squarefree n := hrn ▸ Nat.squarefree_mul_iff.mpr
      ⟨hc, hs, hP.squarefree_of_dvd hgP⟩
    refine ⟨Nat.coprime_div_gcd_of_squarefree hsf, ?_⟩
    by_cases h : r.sqrt * r.sqrt = r
    · have hu := Nat.isUnit_iff.mp (hs r.sqrt (dvd_of_eq h))
      have hr1 : r = 1 := by simpa [hu] using h.symm
      exact Or.inl (Or.inl (by rw [hr1]; decide))
    · exact Or.inr h

/-- The two weighted sums, with terminal weights one and six, scaled by the power of two
corresponding to the depth. -/
private def walkTotals (P x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 6)
  | d + 1 =>
    let (lo₀, hi₀) := if fastSquarefree P (2 * x) then walkTotals P (2 * x) d else (0, 0)
    let (lo₁, hi₁) := if fastSquarefree P (2 * x + 1) then walkTotals P (2 * x + 1) d else (0, 0)
    (2 ^ (d + 1) + lo₀ + lo₁, 2 ^ (d + 1) + hi₀ + hi₁)

private theorem walkTotals_spec (x d : ℕ) (hx : 0 < x)
    (hb : 2 ^ d * (x + 1) ≤ 2 ^ 42) :
    ((walkTotals smallPrimeProduct x d).1 : ℝ) / 2 ^ d = walkMass (fun _ => 1) x d ∧
      ((walkTotals smallPrimeProduct x d).2 : ℝ) / 2 ^ d = walkMass (fun _ => 6) x d := by
  induction d generalizing x with
  | zero => simp [walkTotals, walkMass]
  | succ d ih =>
    rw [pow_succ, Nat.mul_assoc] at hb
    have h₁ : 2 ^ d * (2 * x + 1 + 1) ≤ 2 ^ 42 := by
      convert hb using 1
    have h₀ : 2 ^ d * (2 * x + 1) ≤ 2 ^ 42 :=
      (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h₁
    have hp : 1 ≤ (2 : ℕ) ^ d := Nat.one_le_pow _ _ (by decide)
    have hy₀ : 2 * x < 2 ^ 42 := by
      have := (Nat.le_mul_of_pos_left (2 * x + 1) hp).trans h₀
      omega
    have hy₁ : 2 * x + 1 < 2 ^ 42 := by
      have := (Nat.le_mul_of_pos_left (2 * x + 1 + 1) hp).trans h₁
      omega
    have he := ih (2 * x) (by omega) h₀
    have ho := ih (2 * x + 1) (by omega) h₁
    have scale (a b : ℕ) :
        ((2 ^ (d + 1) + a + b : ℕ) : ℝ) / 2 ^ (d + 1) =
          1 + ((a : ℝ) / 2 ^ d + (b : ℝ) / 2 ^ d) / 2 := by
      push_cast
      rw [add_div, add_div, div_self (by positivity : (2 : ℝ) ^ (d + 1) ≠ 0)]
      simp only [pow_succ, div_mul_eq_div_div, add_div, add_assoc]
    simp only [walkTotals, walkMass, fastSquarefree_iff (by omega : 0 < 2 * x) hy₀,
      fastSquarefree_iff (by omega : 0 < 2 * x + 1) hy₁]
    split_ifs <;> constructor <;> rw [scale] <;> simp [he.1, he.2, ho.1, ho.2]

/-- A candidate numeral for the prime product, checked below by kernel reduction. -/
private def cachedPrimeProduct : ℕ := eval% smallPrimeProduct

set_option maxHeartbeats 4000000 in
-- The kernel checks the numeral against the full product over the prime candidates.
private theorem cachedPrimeProduct_eq : cachedPrimeProduct = smallPrimeProduct := by
  decide +kernel

/-- The prefixes of the chosen length, used to generate separate computation certificates. -/
private def walkPrefixes (P : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | d + 1 => (walkPrefixes P d).flatMap fun x => [2 * x, 2 * x + 1].filter (fastSquarefree P)

/-- Candidate totals for the subtrees rooted at twelve-digit prefixes. -/
private def subtreeTotals : List (ℕ × (ℕ × ℕ)) :=
  eval% (walkPrefixes cachedPrimeProduct 11).map
    fun x => (x, walkTotals cachedPrimeProduct x 28)

set_option maxHeartbeats 0 in
-- Each row is a separate kernel computation of a finite subtree.
private theorem subtreeTotals_correct :
    ∀ row ∈ subtreeTotals, walkTotals cachedPrimeProduct row.1 28 = row.2 := by
  simp only [subtreeTotals, List.forall_mem_cons, List.not_mem_nil,
    false_implies, forall_const, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- Combine certified totals through the intervening prefixes. A missing entry aborts the check. -/
private def combineTotals (P cutoff : ℕ) (lookup : ℕ → Option (ℕ × ℕ)) (x : ℕ) :
    ℕ → Option (ℕ × ℕ)
  | 0 => lookup x
  | d + 1 => do
    let (lo₀, hi₀) ← if fastSquarefree P (2 * x) then combineTotals P cutoff lookup (2 * x) d
      else some (0, 0)
    let (lo₁, hi₁) ← if fastSquarefree P (2 * x + 1) then
      combineTotals P cutoff lookup (2 * x + 1) d else some (0, 0)
    pure (2 ^ (cutoff + (d + 1)) + lo₀ + lo₁, 2 ^ (cutoff + (d + 1)) + hi₀ + hi₁)

private theorem combineTotals_correct {P cutoff : ℕ} {lookup : ℕ → Option (ℕ × ℕ)}
    (sound : ∀ x t, lookup x = some t → walkTotals P x cutoff = t)
    {x d : ℕ} {t : ℕ × ℕ}
    (h : combineTotals P cutoff lookup x d = some t) :
    walkTotals P x (cutoff + d) = t := by
  induction d generalizing x t with
  | zero => exact sound x t h
  | succ d ih =>
    simp only [combineTotals, ← Nat.add_assoc] at h
    rw [Nat.add_succ, walkTotals]
    by_cases he : fastSquarefree P (2 * x) = true <;>
      by_cases ho : fastSquarefree P (2 * x + 1) = true <;>
      simp only [he, ho, ite_true] at h ⊢
    · cases he' : combineTotals P cutoff lookup (2 * x) d with
      | none => simp [he'] at h
      | some e =>
        cases ho' : combineTotals P cutoff lookup (2 * x + 1) d with
        | none => simp [he', ho'] at h
        | some o => simpa [ih he', ih ho', he', ho'] using h
    · cases he' : combineTotals P cutoff lookup (2 * x) d with
      | none => simp [he'] at h
      | some e => simpa [ih he', he'] using h
    · cases ho' : combineTotals P cutoff lookup (2 * x + 1) d with
      | none => simp [ho'] at h
      | some o => simpa [ih ho', ho'] using h
    · simpa using h

private theorem table_lookup_sound (x : ℕ) (t : ℕ × ℕ)
    (h : (subtreeTotals.find? fun row => row.1 == x).map Prod.snd = some t) :
    walkTotals cachedPrimeProduct x 28 = t := by
  cases he : subtreeTotals.find? (fun row => row.1 == x) with
  | none => simp [he] at h
  | some row =>
    have hmem := List.mem_of_find?_eq_some he
    have hkey : row.1 = x :=
      beq_iff_eq.mp (List.find?_some (p := fun r : ℕ × (ℕ × ℕ) => r.1 == x) he)
    have ht : row.2 = t := by simpa [he] using h
    simpa only [hkey, ht] using subtreeTotals_correct row hmem

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
-- The kernel reduces the lookup at every valid prefix of the chosen length.
private theorem computed_totals :
    walkTotals smallPrimeProduct 1 39 = (2544654882008, 2544655723108) := by
  have h : combineTotals cachedPrimeProduct 28
      (fun x => (subtreeTotals.find? fun row => row.1 == x).map Prod.snd) 1 11 =
        some (2544654882008, 2544655723108) := by
    decide +kernel
  rw [← cachedPrimeProduct_eq]
  have ht := combineTotals_correct table_lookup_sound h
  simpa only [Nat.reduceAdd] using ht

private theorem sum_eq_mass (d : ℕ) :
    (∑ k ∈ range (d + 1), (rightTruncSquarefreeCount 2 (k + 1) : ℝ) / 2 ^ (k + 1)) =
      walkMass (fun _ => 1) 1 d / 2 := by
  simp only [walkMass_eq_sum, count_eq_card, pow_succ, div_mul_eq_div_div, Finset.sum_div]

public section

/-- **Small counts of right-truncatable square-free numbers.** Let $L_{b,k}$ denote the number of
right-truncatable square-free numbers with exactly $k$ digits in base $b$. Then $L_{2,1} = 1$,
$L_{2,2} = 2$, $L_{2,3} = 3$, $L_{2,4} = 5$ and $L_{10,1} = 6$.

Source: Miller, Peng, Popescu, Siktar, and Wattanawanichkul, *Walking to Infinity Along Some
Number Theory Sequences*, INTEGERS 24 (2024), Article A78, proofs of Theorems 3.8 and 3.9. -/
public theorem rightTruncSquarefreeCount_small :
    rightTruncSquarefreeCount 2 1 = 1 ∧ rightTruncSquarefreeCount 2 2 = 2 ∧
      rightTruncSquarefreeCount 2 3 = 3 ∧ rightTruncSquarefreeCount 2 4 = 5 ∧
      rightTruncSquarefreeCount 10 1 = 6 := by
  with_unfolding_all decide

/-- **Bounds on the binary expected square-free walk length.** Let $L_{2,k}$ denote the number of
right-truncatable square-free numbers with exactly $k$ digits in base $2$. The real series
$E_2 = \sum_{k \ge 1} L_{2,k} / 2^k$ satisfies
$636163720502 / 2^{38} \le E_2 \le 636163930777 / 2^{38}$.

This is the series the proof of Theorem 3.8 uses. The paper's Lemma 3.7 prints the denominators
$b^k - b^{k-1}$, which for $b = 2$ would double the sum.

Source: Steven J. Miller, Fei Peng, Tudor Popescu, Joshua M. Siktar, and Nawapan
Wattanawanichkul, *Walking to Infinity Along Some Number Theory Sequences*, INTEGERS 24 (2024),
Article A78, Theorem 3.8. -/
public theorem binary_squarefree_walk_expectation_bounds :
    (636163720502 : ℝ) / 2 ^ 38 ≤
        ∑' k : ℕ, (rightTruncSquarefreeCount 2 (k + 1) : ℝ) / 2 ^ (k + 1) ∧
      ∑' k : ℕ, (rightTruncSquarefreeCount 2 (k + 1) : ℝ) / 2 ^ (k + 1) ≤
        (636163930777 : ℝ) / 2 ^ 38 := by
  let term (k : ℕ) := (rightTruncSquarefreeCount 2 (k + 1) : ℝ) / 2 ^ (k + 1)
  change (636163720502 : ℝ) / 2 ^ 38 ≤ ∑' k, term k ∧
    (∑' k, term k) ≤ (636163930777 : ℝ) / 2 ^ 38
  have hnonneg (k : ℕ) : 0 ≤ term k := by dsimp [term]; positivity
  have hcomputed := walkTotals_spec 1 39 (by decide) (by decide)
  rw [computed_totals] at hcomputed
  have hlo : (∑ k ∈ range 40, term k) = (636163720502 : ℝ) / 2 ^ 38 := by
    change (∑ k ∈ range (39 + 1), term k) = _
    rw [sum_eq_mass 39, ← hcomputed.1]
    norm_num
  have hhi : walkMass (fun _ => 6) 1 39 / 2 = (636163930777 : ℝ) / 2 ^ 38 := by
    rw [← hcomputed.2]
    norm_num
  have hlarge (r : ℕ) : (∑ k ∈ range (r + 39 + 1), term k) ≤
      (636163930777 : ℝ) / 2 ^ 38 := by
    rw [sum_eq_mass (r + 39), ← hhi, ← walkMass_add]
    exact div_le_div_of_nonneg_right (walkMass_mono (fun x => walkMass_le_six x r) 1 39)
      (by norm_num)
  have hbound (n : ℕ) : (∑ k ∈ range n, term k) ≤ (636163930777 : ℝ) / 2 ^ 38 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ n + 39 + 1))
      (fun k _ _ => hnonneg k)).trans (hlarge n)
  exact ⟨hlo ▸ (summable_of_sum_range_le hnonneg hbound).sum_le_tsum _ (fun k _ => hnonneg k),
    Real.tsum_le_of_sum_range_le hnonneg hbound⟩

end

end MetaMathlibExt
