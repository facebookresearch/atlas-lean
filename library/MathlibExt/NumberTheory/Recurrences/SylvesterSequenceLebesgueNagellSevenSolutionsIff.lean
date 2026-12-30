/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SylvesterPerfectPowers
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.Recurrences.SylvesterModuloFour
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceAlternatingDivisibility
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequence
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceMersenneSylvesterValuesEq
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceModTen
public import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceSylvesterNotPerfect
import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
import MathlibExt.NumberTheory.RamanujanNagell
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coprime solutions of the discriminant-seven Lebesgue–Nagell equation

Factoring in the quadratic ring of discriminant −7 gives a root whose imaginary coefficient
is one and whose prime-index power has imaginary coefficient ±1. For prime indices above
thirteen, a sieve at nine split primes forces the positive sign and restricts the index
modulo six or seven. Lifting at seven excludes these indices. For the small indices a norm
bound reduces the possibilities to a finite check. The Ramanujan–Nagell theorem then gives
the three solutions at base two.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

open QuadraticAlgebra

private abbrev R := QuadraticAlgebra ℤ (-2) 1

private theorem norm_formula (z : R) :
    4 * z.norm = (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 := by
  simp only [norm_def]
  ring

private theorem norm_nonneg (z : R) : 0 ≤ z.norm := by
  nlinarith only [norm_formula z, sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

private theorem unit_sign (z : R) (hz : IsUnit z) : z = 1 ∨ z = -1 := by
  have hn := norm_nonneg z
  have hf := norm_formula z
  rcases Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hz) with h | h
  · have hi : z.im = 0 := by
      by_contra hne
      have hp : 1 ≤ z.im ^ 2 := by
        have := sq_pos_of_ne_zero hne
        omega
      nlinarith only [h, hf, hp, sq_nonneg (2 * z.re + z.im)]
    have hr : z.re ^ 2 = 1 := by simpa [norm_def, hi, ← pow_two] using h
    rcases sq_eq_one_iff.mp hr with hh | hh
    · left
      ext <;> simp [hh, hi]
    · right
      ext <;> simp [hh, hi]
  · omega

private theorem odd_x {n x y : ℕ} (h : x ^ 2 + 7 = 4 * y ^ n) : Odd x := by
  apply Nat.odd_iff.mpr
  have hs : x ^ 2 % 2 = 1 := by omega
  rw [Nat.pow_mod] at hs
  by_contra hn
  have he : x % 2 = 0 := by omega
  simp [he] at hs

private theorem seven_not_dvd_base {n x y : ℕ} (hn : n ≠ 0) (hc : x.Coprime y)
    (h : x ^ 2 + 7 = 4 * y ^ n) : ¬ 7 ∣ y := by
  intro hy
  have hd : 7 ∣ y ^ n := dvd_pow hy hn
  have hx : 7 ∣ x ^ 2 := by omega
  have hp : Nat.Prime 7 := by decide
  exact (by decide : (7 : ℕ) ≠ 1) (Nat.dvd_one.mp (hc.gcd_eq_one ▸
    Nat.dvd_gcd (hp.dvd_of_dvd_pow hx) hy))

private theorem root_of_norm_power {n x y : ℕ} (hn : Odd n) (hc : x.Coprime y)
    (h : x ^ 2 + 7 = 4 * y ^ n) :
    ∃ a : ℤ, (⟨a, 1⟩ : R).norm = y ∧
      (((⟨a, 1⟩ : R) ^ n).im = 1 ∨ ((⟨a, 1⟩ : R) ^ n).im = -1) := by
  let instNormEuclideanDomain : EuclideanDomain R :=
    QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by decide) (by decide)
  let instNormGCDMonoid : GCDMonoid R := EuclideanDomain.gcdMonoid R
  obtain ⟨k, hk⟩ := odd_x h
  let z : R := ⟨(k : ℤ), 1⟩
  have hx : (x : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  have he : (x : ℤ) ^ 2 + 7 = 4 * (y : ℤ) ^ n := by exact_mod_cast h
  have hnz : z.norm = (y : ℤ) ^ n := by
    have hf := norm_formula z
    change 4 * z.norm = (2 * (k : ℤ) + 1) ^ 2 + 7 * 1 ^ 2 at hf
    rw [← hx] at hf
    omega
  have hs : (z - star z).norm = 7 := by
    norm_num [z, norm_def, re_sub, im_sub, re_star, im_star]
  have hn0 : n ≠ 0 := by
    obtain ⟨j, hj⟩ := hn
    omega
  have hy7 := seven_not_dvd_base hn0 hc h
  have hcop : IsCoprime z.norm (7 : ℤ) := by
    rw [hnz]
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hy7 |>.symm
  have hg : IsUnit (gcd z (star z)) := by
    apply isUnit_iff_norm_isUnit.mpr
    apply hcop.isRelPrime
    · exact map_dvd QuadraticAlgebra.norm (gcd_dvd_left _ _)
    · rw [← hs]
      exact map_dvd QuadraticAlgebra.norm (dvd_sub (gcd_dvd_left _ _) (gcd_dvd_right _ _))
  have hp : z * star z = (y : R) ^ n := by
    rw [← algebraMap_norm_eq_mul_star, hnz]
    simp
  obtain ⟨g, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hg hp
  have hpow : ∃ g : R, g ^ n = z := by
    rcases unit_sign (u : R) u.isUnit with hunit | hunit
    · exact ⟨g, by simpa [hunit] using hu⟩
    · refine ⟨-g, ?_⟩
      rw [hn.neg_pow]
      simpa [hunit] using hu
  obtain ⟨g, hg⟩ := hpow
  have hnorm : g.norm = y := by
    apply (pow_left_inj₀ (norm_nonneg g) (Int.natCast_nonneg y) hn0).mp
    rw [← map_pow, hg, hnz]
  have him : ∀ j : ℕ, g.im ∣ (g ^ j).im := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨(g ^ j).re + q * (g.re + g.im), ?_⟩
      simp only [pow_succ, im_mul, hq]
      ring
  have hd := him n
  rw [hg] at hd
  change g.im ∣ 1 at hd
  obtain ⟨a, b⟩ := g
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with hb | hb
  · change b = 1 at hb
    subst b
    exact ⟨a, hnorm, Or.inl (by rw [hg])⟩
  · change b = -1 at hb
    subst b
    have hneg : (⟨-a, 1⟩ : R) = -(⟨a, -1⟩ : R) := by ext <;> simp
    refine ⟨-a, ?_, Or.inr ?_⟩
    · rw [hneg, QuadraticAlgebra.norm_neg]
      exact hnorm
    · rw [hneg, hn.neg_pow, hg, im_neg]

private theorem im_mul_scalar (u : ℤ) (z : R) : ((u : R) * z).im = u * z.im := by
  simp only [im_mul, re_intCast, im_intCast, Int.cast_id, zero_mul, mul_zero, add_zero]

private theorem im_pow_mod_norm (z : R) (m : ℕ) :
    (z ^ (m + 1)).im ≡ (2 * z.re + z.im) ^ m * z.im [ZMOD z.norm] := by
  let t := 2 * z.re + z.im
  have hs : z * z = (t : R) * z - (z.norm : R) := by
    ext <;> simp [t, norm_def, re_mul, im_mul, re_sub, im_sub] <;> ring
  have hrepr (j : ℕ) : ∃ w : R,
      z ^ (j + 1) = ((t ^ j : ℤ) : R) * z + (z.norm : R) * w := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w * z - ((t ^ j : ℤ) : R), ?_⟩
      rw [pow_succ z (j + 1), hw, pow_succ t j, Int.cast_mul]
      calc
        _ = ((t ^ j : ℤ) : R) * (z * z) + (z.norm : R) * (w * z) := by ring
        _ = _ := by rw [hs]; ring
  obtain ⟨w, hw⟩ := hrepr m
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-w.im, ?_⟩
  rw [hw, im_add, im_mul_scalar, im_mul_scalar]
  change t ^ m * z.im - (t ^ m * z.im + z.norm * w.im) = _
  ring

private theorem norm_dvd_im_sub (a : ℤ) (m : ℕ) :
    let z : R := ⟨a, 1⟩
    z.norm ∣ (-7 : ℤ) ^ m - (z ^ (2 * m + 1)).im := by
  let z : R := ⟨a, 1⟩
  have hmod : (2 * z.re + z.im) ^ 2 ≡ -7 [ZMOD z.norm] := by
    refine Int.modEq_iff_dvd.mpr ⟨-4, ?_⟩
    have h := norm_formula z
    change 4 * z.norm = (2 * z.re + z.im) ^ 2 + 7 at h
    omega
  have hi := im_pow_mod_norm z (2 * m)
  rw [pow_mul] at hi
  change (z ^ (2 * m + 1)).im ≡ ((2 * z.re + z.im) ^ 2) ^ m * 1 [ZMOD z.norm] at hi
  rw [mul_one] at hi
  exact (hi.trans (hmod.pow m)).dvd

private theorem norm_bound_of_unit_im (a : ℤ) (m : ℕ) (hm : m ≠ 0) :
    let z : R := ⟨a, 1⟩
    let b := (z ^ (2 * m + 1)).im
    b = 1 ∨ b = -1 → z.norm.natAbs ≤ 7 ^ m + 1 := by
  let z : R := ⟨a, 1⟩
  let b := (z ^ (2 * m + 1)).im
  change b = 1 ∨ b = -1 → z.norm.natAbs ≤ 7 ^ m + 1
  intro h
  have hb : b.natAbs = 1 := by rcases h with hh | hh <;> rw [hh] <;> decide
  have hs : ((-7 : ℤ) ^ m).natAbs = (7 : ℕ) ^ m := by simp [Int.natAbs_pow]
  have hne : (-7 : ℤ) ^ m - b ≠ 0 := by
    intro he
    have hh := congrArg Int.natAbs (sub_eq_zero.mp he)
    have hle := Nat.le_self_pow hm 7
    omega
  have hdiv : z.norm ∣ (-7 : ℤ) ^ m - b := norm_dvd_im_sub a m
  exact (Int.natAbs_le_of_dvd_ne_zero hdiv hne).trans
    (by simpa only [hs, hb] using Int.natAbs_sub_le ((-7 : ℤ) ^ m) b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- Kernel evaluation checks all coordinates in the bounded range for six odd exponents.
private theorem check_small_exponents :
    ∀ (i : Fin 688) (j : Fin 6),
      let a := (i.val : ℤ) - 344
      let z : R := ⟨a, 1⟩
      (z ^ (2 * j.val + 3)).im = 1 ∨ (z ^ (2 * j.val + 3)).im = -1 → z.norm = 2 := by
  decide +kernel

private theorem norm_two_of_small_exponent (a : ℤ) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 6)
    (h : ((⟨a, 1⟩ : R) ^ (2 * m + 1)).im = 1 ∨
      ((⟨a, 1⟩ : R) ^ (2 * m + 1)).im = -1) : (⟨a, 1⟩ : R).norm = 2 := by
  let z : R := ⟨a, 1⟩
  have hbound : z.norm.natAbs ≤ 117650 :=
    (norm_bound_of_unit_im a m (by omega) h).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 7) hm') 1)
  have hN : z.norm ≤ 117650 := by
    have he := Int.natAbs_of_nonneg (norm_nonneg z)
    omega
  have hf := norm_formula z
  change 4 * z.norm = (2 * a + 1) ^ 2 + 7 at hf
  have ha : -344 ≤ a ∧ a < 344 := by
    constructor <;> by_contra! hbad
    · have hlarge := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 688)
          (show (688 : ℤ) ≤ -(2 * a + 1) by omega) 2
      nlinarith only [hlarge, hf, hN]
    · have hlarge := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 688)
          (show (688 : ℤ) ≤ 2 * a + 1 by omega) 2
      nlinarith only [hlarge, hf, hN]
  let i : Fin 688 := ⟨(a + 344).toNat, by omega⟩
  let j : Fin 6 := ⟨m - 1, by omega⟩
  have hi : (i.val : ℤ) - 344 = a := by dsimp [i]; omega
  have hj : 2 * j.val + 3 = 2 * m + 1 := by dsimp [j]; omega
  simpa only [hi, hj] using check_small_exponents i j
    (by simpa only [hi, hj] using h)

-- Evaluating at the two roots of X² - X + 2 eliminates the real coefficient.
private theorem eval_power {q : ℕ} (z : R) (t : ZMod q) (ht : t ^ 2 = t - 2) (n : ℕ) :
    (z.re + t * z.im) ^ n = ((z ^ n).re : ZMod q) + t * (z ^ n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, re_mul, im_mul]
    push_cast
    linear_combination ((z ^ n).im : ZMod q) * z.im * ht

private theorem reduce_power {q : ℕ} [Fact q.Prime] (v : ZMod q) (m : ℕ) :
    v ^ (m + 1) = v ^ (m % (q - 1) + 1) := by
  by_cases hz : v = 0
  · simp [hz]
  · obtain h := congrArg (fun k : ℕ => v ^ (k + 1)) (Nat.div_add_mod m (q - 1))
    simpa [pow_succ, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hz] using h.symm

-- Each list records exponents ruled out by subtracting the two evaluations.
private structure SieveRow where
  q : ℕ
  r : ℕ
  s : ℕ
  plus : List ℕ
  minus : List ℕ

private def rows : List SieveRow :=
  [
    ⟨11, 5, 7, [], [1, 9]⟩,
    ⟨29, 8, 22, [], [1, 9, 11, 23, 25, 27]⟩,
    ⟨43, 19, 25, [5, 17, 41], [1, 19, 29, 31]⟩,
    ⟨53, 15, 39, [], [1, 17, 33, 37, 41, 45, 49]⟩,
    ⟨71, 32, 40, [23, 67], []⟩,
    ⟨79, 13, 67, [], [25]⟩,
    ⟨211, 21, 191, [11, 53, 107, 149, 179, 191], [17, 47, 143, 173]⟩,
    ⟨421, 177, 245, [], [293, 377]⟩,
    ⟨547, 88, 460, [], [55, 139, 265, 307]⟩]

private def excluded (row : SieveRow) (neg : Bool) : List ℕ :=
  if neg then row.minus else row.plus

private def offset (row : SieveRow) (neg : Bool) : ℕ :=
  if neg then row.r else row.s

private def soundRow (row : SieveRow) : Prop :=
  row.q.Prime ∧ row.q - 1 ∣ 5460 ∧
  (row.r : ZMod row.q) ^ 2 = row.r - 2 ∧ (row.s : ZMod row.q) ^ 2 = row.s - 2 ∧
  ∀ (neg : Bool), ∀ j ∈ excluded row neg, ∀ a : Fin row.q,
    ¬ (a.val + row.r) ^ j + offset row neg ≡
      (a.val + row.s) ^ j + offset row (!neg) [MOD row.q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Check the two roots and the excluded exponents at every residue of each split prime.
private theorem rows_sound : ∀ row ∈ rows, soundRow row := by
  unfold rows
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem passes_row (row : SieveRow) (hs : soundRow row) (a : ℤ) (m : ℕ) (b : Bool)
    (hu : ((⟨a, 1⟩ : R) ^ (m + 1)).im = if b then -1 else 1) :
    m % (row.q - 1) + 1 ∉ excluded row b := by
  obtain ⟨hp, -, hr, ht, hcert⟩ := hs
  let instPrime : Fact row.q.Prime := ⟨hp⟩
  let i : Fin row.q := ⟨(a : ZMod row.q).val, ZMod.val_lt _⟩
  have hi : (i.val : ZMod row.q) = a := ZMod.natCast_zmod_val _
  let z : R := ⟨a, 1⟩
  have he (t : ZMod row.q) (h : t ^ 2 = t - 2) :
      ((i.val : ZMod row.q) + t) ^ (m % (row.q - 1) + 1) =
        ((z ^ (m + 1)).re : ZMod row.q) + t * (z ^ (m + 1)).im := by
    rw [← reduce_power, hi]
    simpa [z] using eval_power z t h (m + 1)
  intro hj
  apply hcert b _ hj i
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [he _ hr, he _ ht]
  change (z ^ (m + 1)).im = _ at hu
  cases b <;> simp [offset, hu]
  ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
-- Enumerate both signs over one common period of the nine tests.
private theorem sieve_covers :
    ∀ (j : Fin 5460) (b : Bool), (j.val + 1).Coprime 5460 →
      (∀ row ∈ rows, j.val % (row.q - 1) + 1 ∉ excluded row b) →
      b = false ∧ (j.val % 6 = 0 ∨ j.val % 7 = 0) := by
  decide +kernel

private theorem sieve_exponent (a : ℤ) (m : ℕ) (hp : (m + 1).Prime) (hm : 13 ≤ m)
    (b : Bool) (hu : ((⟨a, 1⟩ : R) ^ (m + 1)).im = if b then -1 else 1) :
    b = false ∧ (m % 6 = 0 ∨ m % 7 = 0) := by
  let j : Fin 5460 := ⟨m % 5460, Nat.mod_lt _ (by decide)⟩
  have hc : (m + 1).Coprime 5460 := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [show 5460 = 2 * 2 * 3 * 5 * 7 * 13 by decide]
    simp only [hp.dvd_mul]
    intro h
    rcases h with ((((h | h) | h) | h) | h) | h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  have he : (j.val + 1) ≡ (m + 1) [MOD 5460] := (Nat.mod_modEq ..).add_right 1
  have hj : (j.val + 1).Coprime 5460 := by
    change Nat.gcd _ _ = 1
    rwa [Nat.gcd_comm, Nat.gcd_rec, he, ← Nat.gcd_rec, Nat.gcd_comm]
  obtain ⟨hb, hd⟩ := sieve_covers j b hj (by
    intro row hr
    rw [show j.val % (row.q - 1) = m % (row.q - 1) from
      Nat.mod_mod_of_dvd _ (rows_sound row hr).2.1]
    exact passes_row row (rows_sound row hr) a m b hu)
  refine ⟨hb, ?_⟩
  simpa only [j, Nat.mod_mod_of_dvd m (by decide : 6 ∣ 5460),
    Nat.mod_mod_of_dvd m (by decide : 7 ∣ 5460)] using hd

private abbrev Residues (q : ℕ) := QuadraticAlgebra (ZMod q) (-2) 1

private def reduce (q : ℕ) : R →+* Residues q where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp [re_add, im_add]
  map_mul' z w := by ext <;> simp [re_mul, im_mul]

private def rootMod (q : ℕ) (a : ℤ) : Residues q := ⟨a, 1⟩

private theorem im_reduce_pow (q : ℕ) (a : ℤ) (n : ℕ) :
    (rootMod q a ^ n).im = (((⟨a, 1⟩ : R) ^ n).im : ZMod q) := by
  simpa [reduce, rootMod] using
    congrArg QuadraticAlgebra.im (map_pow (reduce q) (⟨a, 1⟩ : R) n).symm

-- The powers starting at exponent two are periodic modulo seven, even at a nilpotent root.
private theorem period_seven (a : ℤ) (k : ℕ) :
    rootMod 7 a ^ (k + 2) = rootMod 7 a ^ (k % 42 + 2) := by
  let i : Fin 7 := ⟨(a : ZMod 7).val, ZMod.val_lt _⟩
  have hi : rootMod 7 i.val = rootMod 7 a := by
    ext <;> simp [rootMod, i]
  have step : ∀ j : Fin 7, rootMod 7 j.val ^ 44 = rootMod 7 j.val ^ 2 := by decide +kernel
  have h := step i
  rw [hi] at h
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 42
    · rw [Nat.mod_eq_of_lt hk]
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 42 ≤ k by omega)
      calc
        _ = rootMod 7 a ^ v * rootMod 7 a ^ 44 := by rw [← pow_add]; congr 1; omega
        _ = rootMod 7 a ^ (v + 2) := by rw [h, ← pow_add]
        _ = _ := by rw [ih v (by omega)]; congr 1; omega

private def startsLift (a : ℤ) (d : ℕ) : Prop :=
  rootMod 7 a ^ d = 1 ∧ (rootMod 49 a ^ (d + 1)).im ≠ 1

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem periods_at_seven :
    ∀ (i : Fin 49) (j : Fin 42), (j.val + 1) % 2 = 0 →
      ((j.val + 1) % 6 = 0 ∨ (j.val + 1) % 7 = 0) →
      (rootMod 7 i.val ^ (j.val + 2)).im = 1 →
      (14 ∣ j.val + 1 ∧ startsLift i.val 14) ∨
        (42 ∣ j.val + 1 ∧ startsLift i.val 42) := by
  unfold startsLift
  decide +kernel

private theorem lift_period (a : ℤ) (k : ℕ) (hodd : (k + 1) % 2 = 0)
    (hm : (k + 1) % 6 = 0 ∨ (k + 1) % 7 = 0)
    (hu : ((⟨a, 1⟩ : R) ^ (k + 2)).im = 1) :
    ∃ d : ℕ, d ∣ k + 1 ∧ startsLift a d := by
  let i : Fin 49 := ⟨(a % 49).toNat, by omega⟩
  let j : Fin 42 := ⟨k % 42, by omega⟩
  have hi : (i.val : ℤ) ≡ a [ZMOD 49] := by
    change (a % 49).toNat ≡ a [ZMOD 49]
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.mod_modEq ..
  have hr (q : ℕ) (hq : (q : ℤ) ∣ 49) : rootMod q i.val = rootMod q a := by
    ext
    · exact (ZMod.intCast_eq_intCast_iff ..).mpr (hi.of_dvd hq)
    · rfl
  have hu7 : (rootMod 7 i.val ^ (j.val + 2)).im = 1 := by
    rw [hr 7 (by decide)]
    change (rootMod 7 a ^ (k % 42 + 2)).im = 1
    rw [← period_seven, im_reduce_pow, hu, Int.cast_one]
  have hd := periods_at_seven i j (by dsimp [j]; omega) (by dsimp [j]; omega) hu7
  unfold startsLift at hd ⊢
  rw [hr 7 (by decide), hr 49 (by decide)] at hd
  rcases hd with ⟨hv, hs⟩ | ⟨hv, hs⟩
  · exact ⟨14, by dsimp [j] at hv; omega, hs⟩
  · exact ⟨42, by dsimp [j] at hv; omega, hs⟩

-- After taking a seventh power, the first nonzero coefficient moves up by one power of seven.
private theorem no_return_seven (z w : R) (c : ℤ) (hc : c ≠ 0)
    (hw : ¬ (7 : ℤ) ∣ (z * w).im) (k : ℕ) (hk : 0 < k) :
    (z * (1 + ((7 * c : ℤ) : R) * w) ^ k).im ≠ z.im := by
  induction k using Nat.strong_induction_on generalizing c w with
  | ind k ih =>
    by_cases h : 7 ∣ k
    · obtain ⟨t, rfl⟩ := h
      let v := (c : R) * w
      let g := (c : R) * w ^ 2 * (3 + v * (35 + v * (245 + v * (1029 + 2401 * v * (1 + v)))))
      have hstep : (1 + ((7 * c : ℤ) : R) * w) ^ 7 =
          1 + ((7 * (7 * c) : ℤ) : R) * (w + 7 * g) := by
        dsimp [g, v]; push_cast; ring
      rw [pow_mul, hstep]
      apply ih t (by omega) (w + 7 * g) (7 * c) (by omega) _ (by omega)
      have he : z * (w + 7 * g) = z * w + ((7 : ℤ) : R) * (z * g) := by push_cast; ring
      rw [he, im_add, im_mul_scalar]
      omega
    · have hbin (j : ℕ) : ∃ u : R, (1 + ((7 * c : ℤ) : R) * w) ^ j =
          1 + ((7 * c : ℤ) : R) * ((j : R) * w + 7 * u) := by
        induction j with
        | zero => exact ⟨0, by simp⟩
        | succ j ih =>
          obtain ⟨u, hu⟩ := ih
          exact ⟨u + (c : R) * w * ((j : R) * w + 7 * u), by
            rw [pow_succ, hu]; push_cast; ring⟩
      obtain ⟨u, hu⟩ := hbin k
      have he : z * (1 + ((7 * c : ℤ) : R) * w) ^ k = z + ((7 * c : ℤ) : R) *
          (((k : ℤ) : R) * (z * w) + ((7 : ℤ) : R) * (z * u)) := by
        rw [hu]; push_cast; ring
      rw [he, im_add, im_mul_scalar, im_add, im_mul_scalar, im_mul_scalar]
      intro hz
      have heq : 7 * c * ((k : ℤ) * (z * w).im + 7 * (z * u).im) = 0 := by omega
      have hzero := (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by decide) hc)
      have hdiv : (7 : ℤ) ∣ (k : ℤ) * (z * w).im := ⟨-(z * u).im, by omega⟩
      have hp : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
      exact hw ((hp.dvd_mul.mp hdiv).resolve_left (by exact_mod_cast h))

private theorem unit_im_impossible (a : ℤ) (k : ℕ) (hk : 0 < k) (d : ℕ)
    (hd : startsLift a d) : ((⟨a, 1⟩ : R) ^ (d * k + 1)).im ≠ 1 := by
  let z : R := ⟨a, 1⟩
  obtain ⟨h7, h49⟩ := hd
  have hred : reduce 7 (z ^ d - 1) = 0 := by
    rw [map_sub, map_pow, map_one]
    exact sub_eq_zero.mpr (by simpa [z, reduce, rootMod] using h7)
  let u := z ^ d - 1
  have hdvd (f : R → ℤ) (h : (f u : ZMod 7) = 0) : (7 : ℤ) ∣ f u :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  obtain ⟨r, hr⟩ := hdvd (·.re) (by simpa [reduce, u] using congrArg QuadraticAlgebra.re hred)
  obtain ⟨s, hs⟩ := hdvd (·.im) (by simpa [reduce, u] using congrArg QuadraticAlgebra.im hred)
  let w : R := ⟨r, s⟩
  have he : z ^ d = 1 + 7 * w := by
    have : u = 7 * w := by ext <;> simp [w, re_mul, im_mul, hr, hs]
    exact sub_eq_iff_eq_add'.mp this
  have hw : ¬ (7 : ℤ) ∣ (z * w).im := by
    rintro ⟨v, hv⟩
    have hh : z ^ (d + 1) = z + ((7 : ℤ) : R) * (z * w) := by
      rw [pow_succ', he]; push_cast; ring
    apply h49
    rw [im_reduce_pow]
    change ((z ^ (d + 1)).im : ZMod 49) = 1
    rw [hh, im_add, im_mul_scalar, hv]
    change ((1 + 7 * (7 * v) : ℤ) : ZMod 49) = 1
    rw [show (1 + 7 * (7 * v) : ℤ) = 1 + 49 * v by ring]
    push_cast
    rw [show (49 : ZMod 49) = 0 by decide, zero_mul, add_zero]
  have hh := no_return_seven z w 1 (by decide) hw k hk
  simpa [pow_succ', pow_mul, he, z] using hh

private theorem no_large_prime (a : ℤ) (p : ℕ) (hp : p.Prime) (hbig : 13 < p)
    (hu : ((⟨a, 1⟩ : R) ^ p).im = 1 ∨ ((⟨a, 1⟩ : R) ^ p).im = -1) : False := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
  obtain ⟨b, hb⟩ : ∃ b : Bool, ((⟨a, 1⟩ : R) ^ (k + 2)).im = if b then -1 else 1 := by
    rcases hu with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨rfl, hm⟩ := sieve_exponent a (k + 1) hp (by omega) b hb
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨d, ⟨t, ht⟩, hs⟩ := lift_period a k (by obtain ⟨v, hv⟩ := hodd; omega) hm hb
  have ht0 : 0 < t := by by_contra! hn; simp [show t = 0 by omega] at ht
  apply unit_im_impossible a t ht0 d hs
  rwa [← ht]

private theorem base_ge_two {n x y : ℕ} (hy : 1 ≤ y) (h : x ^ 2 + 7 = 4 * y ^ n) :
    2 ≤ y := by
  by_contra! hn
  have he : y = 1 := by omega
  rw [he, one_pow] at h
  omega

private theorem odd_exponent {n x y : ℕ} (hn : 3 ≤ n) (hy : 2 ≤ y)
    (h : x ^ 2 + 7 = 4 * y ^ n) : Odd n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · exfalso
    have hnk : n = k * 2 := by omega
    rw [hnk, pow_mul] at h
    let v := 2 * y ^ k
    have hs : x ^ 2 + 7 = v ^ 2 := by simpa [v, mul_pow] using h
    have hxv : x < v := by
      by_contra! hle
      have hu := Nat.pow_le_pow_left hle 2
      omega
    have hf : (v - x) * (v + x) = 7 := by
      have hh := congrArg (fun z : ℕ => z * (v + x)) (Nat.sub_add_cancel hxv.le)
      nlinarith only [hs, hh]
    have hv : v + x ≤ 7 := Nat.le_of_dvd (by decide) ⟨v - x, by rw [mul_comm, hf]⟩
    have hk2 : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hyk : 4 ≤ y ^ k := hk2.trans (Nat.pow_le_pow_left hy k)
    dsimp [v] at hv
    omega
  · exact ho

private theorem ramanujan_nagell_at_base_two {n x : ℕ} (hn : 3 ≤ n)
    (h : x ^ 2 + 7 = 4 * 2 ^ n) :
    (n = 3 ∧ x = 5) ∨ (n = 5 ∧ x = 11) ∨ (n = 13 ∧ x = 181) := by
  have he : (x : ℤ) ^ 2 + 7 = 4 * (2 : ℤ) ^ n := by exact_mod_cast h
  have hRam : (x : ℤ) ^ 2 + 7 = 2 ^ (n + 2) := by
    rw [pow_add]
    nlinarith only [he]
  have hcases := (Int.ramanujan_nagell_iff x (n + 2)).mp hRam
  simp only [Int.natAbs_natCast, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] at hcases
  omega

/-- **Coprime solutions of $x^2 + 7 = 4y^n$.** For natural numbers $n$, $x$ and $y$, the
conditions $n \ge 3$, $x \ge 1$, $y \ge 1$, $\gcd(x, y) = 1$ and $x^2 + 7 = 4y^n$ hold if and only
if $(n, x, y)$ is $(3, 5, 2)$, $(5, 11, 2)$ or $(13, 181, 2)$ (Luca–Tengely–Togbé).

Source: F. Luca, Sz. Tengely, and A. Togbé, "On the Diophantine equation x² + C = 4yⁿ",
Theorem 1.1, as quoted in Abderrahim Makki Naciri, "A Note on Sylvester's Sequence", Theorem 1,
equation with C = 7. -/
public theorem lebesgue_nagell_seven_solutions_iff
    (n x y : ℕ) :
    (3 ≤ n ∧ 1 ≤ x ∧ 1 ≤ y ∧ Nat.Coprime x y ∧
        x ^ 2 + 7 = 4 * y ^ n) ↔
      ((n = 3 ∧ x = 5 ∧ y = 2) ∨ (n = 5 ∧ x = 11 ∧ y = 2) ∨
        (n = 13 ∧ x = 181 ∧ y = 2))
    := by
  constructor
  · rintro ⟨hn, -, hy, hc, h⟩
    have hy2 := base_ge_two hy h
    have ho := odd_exponent hn hy2 h
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    change n = p * k at hk
    have hk0 : k ≠ 0 := by
      intro he
      simp [he] at hk
      omega
    have hop : Odd p := by
      rcases Nat.even_or_odd p with hep | hop
      · exact ((Nat.not_even_iff_odd.mpr ho) (hk ▸ hep.mul_right k)).elim
      · exact hop
    have hred : x ^ 2 + 7 = 4 * (y ^ k) ^ p := by
      rw [← pow_mul, mul_comm k, ← hk]
      exact h
    obtain ⟨a, ha, haim⟩ := root_of_norm_power hop (hc.pow_right k) hred
    obtain ⟨m, hm⟩ := hop
    have hm1 : 1 ≤ m := by have := hp.two_le; omega
    have hy_eq : y = 2 := by
      have hsmall : p ≤ 13 := by
        by_contra! hbig
        exact no_large_prime a p hp hbig haim
      have ht : (⟨a, 1⟩ : R).norm = 2 :=
        norm_two_of_small_exponent a m hm1 (by omega) (hm ▸ haim)
      have hY : y ^ k = 2 := by exact_mod_cast ha.symm.trans ht
      have hle := Nat.le_self_pow hk0 y
      omega
    subst y
    rcases ramanujan_nagell_at_base_two hn h with h3 | h5 | h13
    · exact Or.inl ⟨h3.1, h3.2, rfl⟩
    · exact Or.inr (Or.inl ⟨h5.1, h5.2, rfl⟩)
    · exact Or.inr (Or.inr ⟨h13.1, h13.2, rfl⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted
