/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Residual support and the last two prime divisors

After accounting for a list of known primes, keep lower and upper bounds
on the normalized abundance of those primes and any omitted Euler prime.
If only two places remain, tentatively adding the smaller prime can force
the last one into a short interval. The test below can reject that choice
without branching on exponents. All comparisons in the test use naturals.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Numerator of the abundance of a prime power, written as a geometric
quotient. We use it only for bases greater than one. -/
def geom (p k : ℕ) : ℕ := (p ^ (k + 1) - 1) / (p - 1)

/-- Necessary congruences for a positive exponent. The flag `evenOnly`
means an odd exponent has already been accounted for elsewhere. -/
def allowed (evenOnly : Bool) (p k : ℕ) : Bool :=
  (k % 2 == 0 || (!evenOnly && p % 12 == 1 && k % 4 == 1)) &&
    !(p % 3 == 1 && k % 3 == 2)

/-- Raise the lower bound `k` past at most three excluded exponents. -/
def raise (evenOnly : Bool) (p k : ℕ) : ℕ :=
  if allowed evenOnly p k then k
  else if allowed evenOnly p (k + 1) then k + 1
  else if allowed evenOnly p (k + 2) then k + 2 else k + 3

/-- Divide out common factors with `L`. At fuel exhaustion return one,
which cannot witness an unsupported prime. -/
def strip (L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, x =>
    let g := Nat.gcd x L
    if g == 1 then x else strip L fuel (x / g)

/-- Test whether stripping `x` with `L`, using `x` units of fuel, returns one. -/
def covered (L x : ℕ) := strip L x x == 1

/-- The Euler-prime or five-term geometric contribution needed to supply
a factor of five. Skip this test when the Euler prime is omitted. -/
def supply (omitEuler : Bool) (ps : List ℕ) : Bool :=
  omitEuler || ps.any fun p =>
    (p % 5 == 4 && p % 12 == 1 && covered (2 * ps.prod) (p + 1)) ||
    (p % 5 == 1 && covered (2 * ps.prod) (geom p 4))

/-- Bounds `v/d` and `u/b` on the partial abundance divided by two. -/
structure Bounds where
  /-- Lower numerator. -/
  v : ℕ
  /-- Lower denominator. -/
  d : ℕ
  /-- Upper numerator. -/
  u : ℕ
  /-- Upper denominator. -/
  b : ℕ

/-- Include a prime with lower exponent `k`, bounding its abundance
above by the infinite geometric series. -/
def Bounds.openAt (w : Bounds) (p k : ℕ) : Bounds :=
  ⟨w.v * geom p k, w.d * p ^ k, w.u * p, w.b * (p - 1)⟩

/-- Lower endpoint for a further prime, when `v < d`. -/
def Bounds.start (w : Bounds) := (w.d - 1) / (w.d - w.v)

/-- Upper endpoint for the least of at most `r` further primes, when `u < b`. -/
def Bounds.stop (w : Bounds) (r : ℕ) := r * w.b / (w.b - w.u)

/-- Test a proposed last prime using the lower abundance and support for five. -/
def lastTest (omitEuler evenOnly : Bool) (ps : List ℕ) (w : Bounds) (t : ℕ) : Bool :=
  let k := raise evenOnly t 1
  Nat.gcd t 30 == 1 && w.v * geom t k ≤ w.d * t ^ k && supply omitEuler (t :: ps)

/-- With at most two primes remaining, test a candidate `q` for the smaller one.
If one more prime is compulsory, check its interval and, when at most 101
integers remain, test each of them. Returning true allows further checks. -/
def pairTest (omitEuler evenOnly : Bool) (ps : List ℕ) (w : Bounds) (q : ℕ) : Bool :=
  let z := w.openAt q (raise evenOnly q 1)
  let a := max (q + 1) z.start
  let b := z.stop 1
  z.b ≤ z.u || (z.v < z.d && a ≤ b &&
    (a + 100 < b || (List.range' a (b + 1 - a)).any (lastTest omitEuler evenOnly (q :: ps) z)))

/-- With positive input and at least that much fuel, stripping leaves a
positive integer with exactly the prime divisors of `x` that do not divide `L`. -/
theorem strip_spec (L : ℕ) {x fuel : ℕ} (hx : 0 < x) (hf : x ≤ fuel) :
    0 < strip L fuel x ∧
      ∀ p : ℕ, p.Prime → (p ∣ strip L fuel x ↔ p ∣ x ∧ ¬p ∣ L) := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    rw [strip]
    by_cases h : Nat.gcd x L = 1
    · simp only [h, BEq.rfl, ↓reduceIte]
      refine ⟨hx, fun p hp => ⟨fun hd => ⟨hd, ?_⟩, And.left⟩⟩
      intro hl
      exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hd hl)
    simp only [beq_iff_eq, h, ↓reduceIte]
    have hg := Nat.gcd_pos_of_pos_left L hx
    have hd := Nat.gcd_dvd_left x L
    have hs := Nat.div_lt_self hx (show 1 < Nat.gcd x L by omega)
    obtain ⟨hpos, hi⟩ := ih (Nat.div_pos (Nat.le_of_dvd hx hd) hg) (by omega)
    refine ⟨hpos, fun p hp => (hi p hp).trans ?_⟩
    constructor
    · exact fun ⟨e, f⟩ => ⟨dvd_trans e (Nat.div_dvd_of_dvd hd), f⟩
    rintro ⟨e, f⟩
    rw [← Nat.div_mul_cancel hd] at e
    exact ⟨(hp.dvd_mul.mp e).resolve_right fun he => f (he.trans (Nat.gcd_dvd_right _ _)), f⟩

/-- An integer has all its prime divisors in the indicated support or equal to two. -/
def Supported (F : Finset ℕ) (x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x → p = 2 ∨ p ∈ F

/-- If the stripped value differs from one, it has a prime divisor
of the original integer outside the supplied list and different from two. -/
theorem outside {x : ℕ} {ps : List ℕ} (h : strip (2 * ps.prod) x x ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ≠ 2 ∧ p ∉ ps ∧ p ∣ strip (2 * ps.prod) x x := by
  have hx : 0 < x := by
    cases x
    · simp [strip] at h
    omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨he, hn⟩ := ((strip_spec _ hx le_rfl).2 p hp).mp hd
  refine ⟨p, hp, he, ?_, ?_, hd⟩
  · exact fun e => hn (e ▸ dvd_mul_right _ _)
  exact fun hm => hn (dvd_mul_of_dvd_right (List.dvd_prod hm) _)

/-- If all prime factors of `x` lie on the list or equal two, the coverage test succeeds. -/
theorem Supported.covered_eq {ps : List ℕ} {x : ℕ} (h : Supported ps.toFinset x) :
    covered (2 * ps.prod) x = true := by
  rw [covered, beq_iff_eq]
  by_contra hn
  obtain ⟨p, hp, hd, he, hm, _⟩ := outside hn
  exact hm (List.mem_toFinset.mp ((h p hp hd).resolve_left he))

/-- Either a possible Euler prime contributes via `p+1`, or a prime
congruent to one modulo five contributes via the five-term sum. In
each case require support of the indicated factor. -/
def Supplies (F : Finset ℕ) : Prop :=
  ∃ p ∈ F, (p % 5 = 4 ∧ p % 12 = 1 ∧ Supported F (p + 1)) ∨
    (p % 5 = 1 ∧ Supported F (geom p 4))

/-- The supply test succeeds if the Euler prime is omitted or the list
satisfies `Supplies`. -/
theorem supply_eq {omitEuler : Bool} {ps : List ℕ}
    (h : omitEuler = true ∨ Supplies ps.toFinset) : supply omitEuler ps = true := by
  rw [supply, Bool.or_eq_true]
  refine h.imp_right ?_
  rintro ⟨p, hp, e⟩
  refine List.any_eq_true.mpr ⟨p, List.mem_toFinset.mp hp, ?_⟩
  rcases e with ⟨h₁, h₂, hs⟩ | ⟨h₁, hs⟩
  · simp [h₁, h₂, hs.covered_eq]
  simp [h₁, hs.covered_eq]

/-- Information used about a remaining prime `p` and its actual abundance
`a`. The lower estimates come from exponent one and from raising that
exponent by the necessary congruences. -/
structure Factor (evenOnly : Bool) (p : ℕ) (a : ℚ) : Prop where
  prime : p.Prime
  size : 5 < p
  one : 1 ≤ a
  linear : (p : ℚ) + 1 ≤ a * p
  power : (geom p (raise evenOnly p 1) : ℚ) ≤ a * (p ^ raise evenOnly p 1 : ℕ)
  upper : a * (↑(p - 1 : ℕ) : ℚ) ≤ p

/-- A completion of the known list `ps` by remaining primes `R` with
abundances `A`. The bounds on the reciprocal of their product are
cross-multiplied, with only the lower denominator required to be positive.
When the Euler prime is omitted, the supply condition is waived. -/
structure Completion (omitEuler evenOnly : Bool) (ps : List ℕ) (w : Bounds)
    (R : Finset ℕ) (A : ℕ → ℚ) : Prop where
  five : omitEuler = true ∨ Supplies (ps.toFinset ∪ R)
  valid : ∀ p ∈ R, Factor evenOnly p (A p)
  denom : 0 < w.d
  lower : (w.v : ℚ) * ∏ p ∈ R, A p ≤ w.d
  upper : (w.b : ℚ) ≤ (w.u : ℚ) * ∏ p ∈ R, A p

variable {o s : Bool} {ps : List ℕ} {w : Bounds} {R : Finset ℕ} {A : ℕ → ℚ} {q : ℕ}

/-- A remaining prime larger than five survives the small-divisor test. -/
theorem Factor.gcd {a : ℚ} (h : Factor s q a) : Nat.gcd q 30 = 1 := by
  apply h.prime.coprime_iff_not_dvd.mpr
  rw [show 30 = 2 * 3 * 5 by decide, h.prime.dvd_mul, h.prime.dvd_mul]
  have := h.size
  exact fun hd => by
    rcases hd with (hd | hd) | hd <;> have := Nat.le_of_dvd (by decide) hd <;> omega

/-- Moving a remaining prime to the known list preserves completion
with the two corresponding bounds updated by `Bounds.openAt`. -/
theorem Completion.advance (h : Completion o s ps w R A) (hq : q ∈ R) :
    Completion o s (q :: ps) (w.openAt q (raise s q 1)) (R.erase q) A := by
  have hv := h.valid q hq
  have hp := hv.prime.pos
  have ht : 0 ≤ ∏ p ∈ R.erase q, A p :=
    Finset.prod_nonneg fun p e => zero_le_one.trans (h.valid p (Finset.mem_of_mem_erase e)).one
  refine ⟨?_, fun p e => h.valid p (Finset.mem_of_mem_erase e),
    Nat.mul_pos h.denom (pow_pos hp _), ?_, ?_⟩
  · have he : (q :: ps).toFinset ∪ R.erase q = ps.toFinset ∪ R := by
      ext p
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_erase]
      by_cases e : p = q
      · subst p
        simp [hq]
      simp [e]
    rw [he]
    exact h.five
  · have hl := h.lower
    rw [← Finset.mul_prod_erase _ _ hq] at hl
    simp only [Bounds.openAt, Nat.cast_mul]
    have le := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (q ^ raise s q 1))
    have he := mul_le_mul_of_nonneg_right hv.power
      (mul_nonneg (Nat.cast_nonneg w.v) ht)
    linarith only [le, he]
  have hu := h.upper
  rw [← Finset.mul_prod_erase _ _ hq] at hu
  simp only [Bounds.openAt, Nat.cast_mul]
  have le := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (q - 1))
  have he := mul_le_mul_of_nonneg_right hv.upper
    (mul_nonneg (Nat.cast_nonneg w.u) ht)
  linarith only [le, he]

/-- When the upper bound is below one, every completion has a remaining prime. -/
theorem Completion.nonempty (h : Completion o s ps w R A) (hu : w.u < w.b) :
    R.Nonempty := by
  by_contra he
  have := h.upper
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.prod_empty, mul_one] at this
  exact hu.not_ge (by exact_mod_cast this)

/-- For each remaining prime of a completion, the lower bound is
strictly below one and the prime is at least the lower endpoint. -/
theorem Completion.start_le (h : Completion o s ps w R A) (hq : q ∈ R) :
    w.v < w.d ∧ w.start ≤ q := by
  have hv := h.valid q hq
  have hh : A q ≤ ∏ p ∈ R, A p := by
    rw [← Finset.mul_prod_erase _ _ hq]
    exact le_mul_of_one_le_right (zero_le_one.trans hv.one)
      (Finset.one_le_prod₀ fun p e => (h.valid p (Finset.mem_of_mem_erase e)).one)
  have hi : w.v * (q + 1) ≤ w.d * q := by
    have e := mul_le_mul_of_nonneg_left (hv.linear.trans
      (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg q))) (Nat.cast_nonneg w.v)
    have f := mul_le_mul_of_nonneg_right h.lower (Nat.cast_nonneg q)
    have g : (w.v : ℚ) * (q + 1) ≤ (w.d : ℚ) * q := by linarith only [e, f]
    exact_mod_cast g
  have hl : w.v < w.d := by nlinarith [h.denom]
  refine ⟨hl, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < w.d - w.v)).mpr ?_)⟩
  rw [Nat.mul_sub, Nat.succ_mul, Nat.succ_mul, Nat.mul_comm q w.d, Nat.mul_comm q w.v]
  rw [Nat.mul_succ] at hi
  omega

private theorem product_bound (q : ℕ) (R : Finset ℕ)
    (hv : ∀ p ∈ R, Factor s p (A p)) (hm : ∀ p ∈ R, q ≤ p) :
    ((q : ℚ) - R.card) * ∏ p ∈ R, A p ≤ q := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    have hf := hv t (Finset.mem_insert_self ..)
    have he := hm t (Finset.mem_insert_self ..)
    have hx : (q : ℚ) ≤ t := by exact_mod_cast he
    have hu := hf.upper
    rw [Nat.cast_sub (by have := hf.size; omega), Nat.cast_one] at hu
    have hs : ∀ p ∈ T, Factor s p (A p) := fun p hp => hv p (Finset.mem_insert_of_mem hp)
    have hle : ((q : ℚ) - (T.card + 1)) * A t ≤ (q : ℚ) - T.card := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hf.one),
        mul_nonneg (Nat.cast_nonneg (α := ℚ) T.card) (sub_nonneg.mpr hf.one)]
    rw [Finset.card_insert_of_notMem ht, Finset.prod_insert ht, Nat.cast_add, Nat.cast_one,
      ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (hs p hp).one)).trans
      (ih hs fun p hp => hm p (Finset.mem_insert_of_mem hp))

/-- With upper numerator below denominator and at most `r` remaining primes,
a common lower bound `q` on them cannot exceed the upper endpoint. -/
theorem Completion.le_stop (h : Completion o s ps w R A) {r : ℕ}
    (hr : R.card ≤ r) (hu : w.u < w.b) (hm : ∀ p ∈ R, q ≤ p) : q ≤ w.stop r := by
  have hp := product_bound q R h.valid hm
  have hh : ((q : ℚ) - r) * ∏ p ∈ R, A p ≤ q :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr hr) _)
      (Finset.prod_nonneg fun p e => zero_le_one.trans (h.valid p e).one)).trans hp
  have he : ((q : ℚ) - r) * w.b ≤ (q : ℚ) * w.u := by
    rcases le_total (q : ℚ) r with hl | hl
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (Nat.cast_nonneg _))
        (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg w.u),
      mul_le_mul_of_nonneg_left h.upper (sub_nonneg.mpr hl)]
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hu)).mpr
  have hx : (q : ℚ) * ((w.b : ℚ) - w.u) ≤ (r : ℚ) * w.b := by linarith only [he]
  rw [← Nat.cast_sub hu.le] at hx
  exact_mod_cast hx

/-- A genuine last prime passes the abundance and support tests. -/
theorem Completion.last (h : Completion o s ps w {q} A) : lastTest o s ps w q = true := by
  have hq : q ∈ ({q} : Finset ℕ) := Finset.mem_singleton_self _
  have hv := h.valid q hq
  have he := (h.advance hq).lower
  rw [Finset.erase_singleton, Finset.prod_empty, mul_one] at he
  have he' : w.v * geom q (raise s q 1) ≤ w.d * q ^ raise s q 1 := Nat.cast_le.mp he
  have hs : supply o (q :: ps) = true := by
    apply supply_eq
    simpa [Finset.union_comm] using h.five
  simp [lastTest, hv.gcd, he', hs]

/-- If at most two prime divisors remain and `q` is their least element,
the two-slot interval test retains `q`. -/
theorem Completion.pair (h : Completion o s ps w R A)
    (hr : R.card ≤ 2) (hq : q ∈ R) (hm : ∀ p ∈ R, q ≤ p) :
    pairTest o s ps w q = true := by
  let z := w.openAt q (raise s q 1)
  have hz : Completion o s (q :: ps) z (R.erase q) A := h.advance hq
  unfold pairTest
  dsimp only
  rw [Bool.or_eq_true, decide_eq_true_eq]
  rcases le_or_gt z.b z.u with hu | hu
  · exact Or.inl hu
  have hn := Finset.card_pos.mpr (hz.nonempty hu)
  have hc := Finset.card_erase_of_mem hq
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show (R.erase q).card = 1 by omega)
  rw [ht] at hz
  have htq : q < t := by
    have he : t ∈ R.erase q := ht.symm ▸ Finset.mem_singleton_self _
    obtain ⟨hne, hin⟩ := Finset.mem_erase.mp he
    exact lt_of_le_of_ne (hm t hin) hne.symm
  obtain ⟨hd, hl⟩ := hz.start_le (Finset.mem_singleton_self t)
  have hu' : t ≤ z.stop 1 := hz.le_stop (by simp) hu (by simp)
  have ha : max (q + 1) z.start ≤ t := max_le htq hl
  right
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨⟨hd, ha.trans hu'⟩, Or.inr (List.any_eq_true.mpr ⟨t, ?_, hz.last⟩)⟩
  apply List.mem_range'.mpr
  change ∃ i < z.stop 1 + 1 - max (q + 1) z.start, t = max (q + 1) z.start + 1 * i
  exact ⟨t - max (q + 1) z.start, by omega, by omega⟩

end MetaMathlibExt.OddPerfectSupport
