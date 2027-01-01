/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
public import CSLibExt.Computability.Complexity.PolynomialEncoding.RatEncArith
public import CSLibExt.Computability.Complexity.QuantumGates.ExactGates
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Encoded rationals in lowest terms

A rational number is encoded by a triple $(s, p, q)$ of a sign bit and two natural numbers, read
as $\pm p/q$ (and as $0$ when $q = 0$). The canonical encoding of $x \in \mathbb{Q}$
(`Cslib.Complexity.Classes.QuantumGates.ratEncOfRat`) is its sign, $|n|$ and $d$ for the reduced
form $x = n/d$. This module proves:

* `ratEncReduce` brings any encoding to the canonical encoding of its value
  (`ratEncReduce_eq`), with numerator `x.num.natAbs` and denominator `x.den`
  (`ratEncReduce_num`, `ratEncReduce_den`), and it is raw polynomial-time
  (`polyRaw_ratEncReduce`), by the polynomial-time greatest common divisor;
* a rational-valued map $g$ is called raw polynomial-time on canonical encodings (`PolyRat`) when
  the map to the canonical encoding of $g$ is raw polynomial-time; such maps are closed under
  constants, casts of natural numbers, sums, differences, negation, products, inverses,
  quotients, absolute values, powers, case distinctions and minima, and they give
  polynomial-time sign and comparison tests (`PolyRat.add`, ..., `PolyRat.le`);
* sums over lists are raw polynomial-time (`PolyRat.sum`): the canonical encoding of a sum of
  $k$ encoded rationals has at most three times the total bit length of the summands, plus a
  constant (`length_encode_sum_le`), which bounds the accumulator of the fold.

Because every value is carried in lowest terms, the encoding of each intermediate value of a
program written with these closure properties is a function of the value alone, so equalities of
programs reduce to equalities of rationals.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.RatNormalize

set_option autoImplicit false

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatEncArith
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.Classes.QuantumGates (ratEncOfRat toRat_ratEncOfRat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Reduction to lowest terms -/

/-- **Reduced encoding.** For $(s, p, q)$ with zero denominators first normalized to
$(\mathrm{false}, 0, 1)$: the sign bit (cleared when $p = 0$), $p / \gcd(p, q)$ and
$q / \gcd(p, q)$. -/
def ratEncReduce (r : RatEnc) : RatEnc :=
  ((ratEncNorm r).1 && !decide ((ratEncNorm r).2.1 = 0),
    (ratEncNorm r).2.1 / Nat.gcd (ratEncNorm r).2.1 (ratEncNorm r).2.2,
    (ratEncNorm r).2.2 / Nat.gcd (ratEncNorm r).2.1 (ratEncNorm r).2.2)

-- Reduction of a triple with a nonzero denominator.
private theorem reduce_aux (s : Bool) (p q : ℕ) (hq : q ≠ 0) :
    ((s && !decide (p = 0)), p / Nat.gcd p q, q / Nat.gcd p q) =
      ratEncOfRat (toRat (s, p, q)) := by
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hq)
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  set P := p / Nat.gcd p q with hP
  set Q := q / Nat.gcd p q with hQ
  have hp : p = P * Nat.gcd p q := (Nat.div_mul_cancel (Nat.gcd_dvd_left p q)).symm
  have hq2 : q = Q * Nat.gcd p q := (Nat.div_mul_cancel (Nat.gcd_dvd_right p q)).symm
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · rw [h, zero_mul] at hq2; exact absurd hq2 hq
    · exact h
  have hP0 : P = 0 ↔ p = 0 := by
    constructor
    · intro h; rw [hp, h, zero_mul]
    · intro h; rw [hP, h, Nat.zero_div]
  set a : ℤ := (if s then -1 else 1) * (P : ℤ) with ha
  set b : ℤ := (Q : ℤ) with hb
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast hQ0
  have hab : a.natAbs.Coprime b.natAbs := by
    rw [ha, hb, Int.natAbs_mul, Int.natAbs_natCast]
    cases s <;> simpa using hcop
  have hval : toRat (s, p, q) = (a : ℚ) / (b : ℚ) := by
    rw [ha, hb, toRat]
    simp only
    have e1 : (p : ℚ) = (P : ℚ) * (Nat.gcd p q : ℚ) := by exact_mod_cast hp
    have e2 : (q : ℚ) = (Q : ℚ) * (Nat.gcd p q : ℚ) := by exact_mod_cast hq2
    rw [e1, e2]
    have hg' : (Nat.gcd p q : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ0.ne'
    push_cast
    field_simp
  have hnum := Rat.num_div_eq_of_coprime hb0 hab
  have hden := Rat.den_div_eq_of_coprime hb0 hab
  have hden' : ((a : ℚ) / (b : ℚ)).den = Q := by
    have := hden; rw [hb] at this; exact_mod_cast this
  rw [hval, ratEncOfRat, hnum, hden']
  have hlt : ((a : ℚ) / (b : ℚ) < 0) ↔ a < 0 := by
    have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb0
    rw [div_lt_iff₀ hbq, zero_mul]; exact_mod_cast Iff.rfl
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (s && !decide (p = 0)) = (if (a : ℚ) / (b : ℚ) < 0 then true else false)
    rw [if_congr hlt rfl rfl, ha]
    by_cases h0 : p = 0
    · have : P = 0 := hP0.mpr h0
      cases s <;> simp [h0, this]
    · have : 0 < P := Nat.pos_of_ne_zero (fun h => h0 (hP0.mp h))
      cases s
      · simp
      · simp [h0, this]
  · simp only [ha, Int.natAbs_mul]; cases s <;> simp

/-- **Reduction gives the canonical encoding.** For every encoding $r$, the reduced encoding is
the canonical encoding of the value of $r$. -/
theorem ratEncReduce_eq (r : RatEnc) : ratEncReduce r = ratEncOfRat (toRat r) := by
  have hq : (ratEncNorm r).2.2 ≠ 0 := ratEncNorm_den_ne_zero r
  rw [← toRat_ratEncNorm r]
  unfold ratEncReduce
  generalize ratEncNorm r = t at hq ⊢
  obtain ⟨s, p, q⟩ := t
  exact reduce_aux s p q hq

/-- **The reduced numerator.** For $x$ the value of $r$, the reduced encoding has numerator
$|n|$ for the reduced form $x = n/d$. -/
theorem ratEncReduce_num (r : RatEnc) : (ratEncReduce r).2.1 = (toRat r).num.natAbs := by
  rw [ratEncReduce_eq]; rfl

/-- **The reduced denominator.** For $x$ the value of $r$, the reduced encoding has denominator
$d$ for the reduced form $x = n/d$. -/
theorem ratEncReduce_den (r : RatEnc) : (ratEncReduce r).2.2 = (toRat r).den := by
  rw [ratEncReduce_eq]; rfl

/-- **The reduced sign.** The sign bit of the reduced encoding is set exactly when the value is
negative. -/
theorem ratEncReduce_sign (r : RatEnc) : (ratEncReduce r).1 = decide (toRat r < 0) := by
  rw [ratEncReduce_eq, ratEncOfRat]
  by_cases h : toRat r < 0 <;> simp [h]

theorem toRat_ratEncReduce (r : RatEnc) : toRat (ratEncReduce r) = toRat r := by
  rw [ratEncReduce_eq, toRat_ratEncOfRat]

/-! ### Raw polynomial-time arithmetic -/

/-- **Reduction is raw polynomial-time.** The map sending an encoding to the canonical encoding of
its value is computed on encodings by a polynomial-time map of bit strings.

Source: derived here. -/
theorem polyRaw_ratEncReduce : PolyRaw ratEncReduce := by
  have hs : PolyRaw (fun r : RatEnc => (ratEncNorm r).1) := pcomp raw_ratEncNorm PolyRaw.fst
  have hp : PolyRaw (fun r : RatEnc => (ratEncNorm r).2.1) :=
    pcomp raw_ratEncNorm (pcomp PolyRaw.snd PolyRaw.fst)
  have hq : PolyRaw (fun r : RatEnc => (ratEncNorm r).2.2) :=
    pcomp raw_ratEncNorm (pcomp PolyRaw.snd PolyRaw.snd)
  have hg : PolyRaw (fun r : RatEnc => Nat.gcd (ratEncNorm r).2.1 (ratEncNorm r).2.2) :=
    pcomp (PolyRaw.pair hp hq) polyRaw_natGcd
  exact PolyRaw.pair (PolyRaw.boolOp (fun a b => a && !b) hs (pcomp hp raw_natEqZero))
    (PolyRaw.pair (pcomp (PolyRaw.pair hp hg) raw_natDiv) (pcomp (PolyRaw.pair hq hg) raw_natDiv))

/-! ### Rational-valued maps on canonical encodings -/

/-- **Raw polynomial-time on canonical encodings.** A map $g : \alpha \to \mathbb{Q}$ is raw
polynomial-time on canonical encodings when the map sending $a$ to the canonical encoding of
$g(a)$ is raw polynomial-time. -/
def PolyRat {α : Type} [BitstringEncoding α] (g : α → ℚ) : Prop :=
  PolyRaw (fun a => ratEncOfRat (g a))

namespace PolyRat

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem congr {f g : α → ℚ} (hf : PolyRat f) (h : ∀ a, f a = g a) : PolyRat g :=
  PolyRaw.congr hf fun a => by rw [h]

/-- **Values of encodings.** If $f : \alpha \to$ encodings is raw polynomial-time, then so is the
map to the canonical encoding of the value of $f(a)$. -/
theorem of_enc {f : α → RatEnc} (hf : PolyRaw f) : PolyRat (fun a => toRat (f a)) :=
  (pcomp hf polyRaw_ratEncReduce).congr fun _ => ratEncReduce_eq _

theorem val : PolyRat (fun r : RatEnc => toRat r) :=
  of_enc PolyRaw.id

@[elab_without_expected_type]
theorem comp {f : α → β} {g : β → ℚ} (hf : PolyRaw f) (hg : PolyRat g) :
    PolyRat (fun a => g (f a)) := pcomp hf hg

theorem const (q : ℚ) : PolyRat (fun _ : α => q) := PolyRaw.const _

theorem num {g : α → ℚ} (hg : PolyRat g) : PolyRaw (fun a => (g a).num.natAbs) :=
  pcomp hg (pcomp PolyRaw.snd PolyRaw.fst)

theorem den {g : α → ℚ} (hg : PolyRat g) : PolyRaw (fun a => (g a).den) :=
  pcomp hg (pcomp PolyRaw.snd PolyRaw.snd)

theorem natCast {n : α → ℕ} (hn : PolyRaw n) : PolyRat (fun a => (n a : ℚ)) :=
  (of_enc (PolyRaw.pair (PolyRaw.const false) (PolyRaw.pair hn (PolyRaw.const 1)))).congr
    fun a => by simp [toRat]

theorem add {f g : α → ℚ} (hf : PolyRat f) (hg : PolyRat g) : PolyRat (fun a => f a + g a) :=
  (of_enc (pcomp (PolyRaw.pair hf hg) raw_ratEncAdd)).congr fun a => by
    simp only [toRat_ratEncAdd, toRat_ratEncOfRat]

theorem mul {f g : α → ℚ} (hf : PolyRat f) (hg : PolyRat g) : PolyRat (fun a => f a * g a) :=
  (of_enc (pcomp (PolyRaw.pair hf hg) raw_ratEncMul)).congr fun a => by
    simp only [toRat_ratEncMul, toRat_ratEncOfRat]

theorem neg {f : α → ℚ} (hf : PolyRat f) : PolyRat (fun a => -f a) :=
  (of_enc (PolyRaw.pair (pcomp (pcomp hf PolyRaw.fst) raw_not)
    (pcomp hf PolyRaw.snd))).congr fun a => by
      change toRat (ratEncNeg (ratEncOfRat (f a))) = -f a
      rw [toRat_ratEncNeg, toRat_ratEncOfRat]

theorem sub {f g : α → ℚ} (hf : PolyRat f) (hg : PolyRat g) : PolyRat (fun a => f a - g a) :=
  (add hf (neg hg)).congr fun _ => (sub_eq_add_neg _ _).symm

theorem inv {f : α → ℚ} (hf : PolyRat f) : PolyRat (fun a => (f a)⁻¹) :=
  (of_enc (PolyRaw.pair (pcomp hf PolyRaw.fst) (PolyRaw.pair (den hf) (num hf)))).congr
    fun a => by
      have h : ∀ r : RatEnc, toRat (r.1, r.2.2, r.2.1) =
          (toRat r)⁻¹ := by
        intro r
        obtain ⟨s, p, q⟩ := r
        cases s <;> simp [toRat, inv_div, neg_div]
      have := h (ratEncOfRat (f a))
      rw [toRat_ratEncOfRat] at this
      exact this

theorem div {f g : α → ℚ} (hf : PolyRat f) (hg : PolyRat g) : PolyRat (fun a => f a / g a) :=
  (mul hf (inv hg)).congr fun _ => (div_eq_mul_inv _ _).symm

theorem abs {f : α → ℚ} (hf : PolyRat f) : PolyRat (fun a => |f a|) :=
  (of_enc (PolyRaw.pair (PolyRaw.const false) (pcomp hf PolyRaw.snd))).congr fun a => by
    have h : ∀ r : RatEnc, toRat (false, r.2) =
        |toRat r| := by
      intro r
      obtain ⟨s, p, q⟩ := r
      cases s <;> simp [toRat, abs_div, neg_div]
    have := h (ratEncOfRat (f a))
    rw [toRat_ratEncOfRat] at this
    exact this

theorem pow {f : α → ℚ} (hf : PolyRat f) (n : ℕ) : PolyRat (fun a => f a ^ n) := by
  induction n with
  | zero => exact (const 1).congr fun a => (pow_zero _).symm
  | succ n ih => exact (mul ih hf).congr fun a => (pow_succ _ _).symm

theorem ite {p : α → Bool} {f g : α → ℚ} (hp : PolyRaw p) (hf : PolyRat f) (hg : PolyRat g) :
    PolyRat (fun a => if p a then f a else g a) :=
  (PolyRaw.ite hp hf hg).congr fun a => by by_cases h : p a <;> simp [h]

/-- **Sign test.** If $f$ is raw polynomial-time on canonical encodings, then the test
$0 \le f(a)$ is raw polynomial-time: it is the negated sign bit. -/
theorem nonneg {f : α → ℚ} (hf : PolyRat f) : PolyRaw (fun a => decide (0 ≤ f a)) :=
  (pcomp (pcomp hf PolyRaw.fst) raw_not).congr fun a => by
    by_cases h : f a < 0
    · simp [ratEncOfRat, h, not_le.mpr h]
    · simp [ratEncOfRat, h, not_lt.mp h]

/-- **Zero test.** If $f$ is raw polynomial-time on canonical encodings, then the test
$f(a) = 0$ is raw polynomial-time: it tests the numerator. -/
theorem eqZero {f : α → ℚ} (hf : PolyRat f) : PolyRaw (fun a => decide (f a = 0)) :=
  (pcomp (num hf) raw_natEqZero).congr fun a => by simp

theorem le {f g : α → ℚ} (hf : PolyRat f) (hg : PolyRat g) :
    PolyRaw (fun a => decide (f a ≤ g a)) :=
  (nonneg (sub hg hf)).congr fun a => by simp [sub_nonneg]

theorem ite_dec {P : α → Prop} [DecidablePred P] {f g : α → ℚ}
    (hp : PolyRaw (fun a => decide (P a))) (hf : PolyRat f) (hg : PolyRat g) :
    PolyRat (fun a => if P a then f a else g a) :=
  (ite hp hf hg).congr fun a => by by_cases h : P a <;> simp [h]

theorem min {f g : α → ℚ} (hf : PolyRat f) (hg : PolyRat g) :
    PolyRat (fun a => Min.min (f a) (g a)) :=
  (ite_dec (P := fun a => f a ≤ g a) (le hf hg) hf hg).congr fun _ => (min_def _ _).symm

end PolyRat

/-! ### Sums over lists -/

-- Bit lengths of sums and products.
private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have p1 : 2 ≤ 2 ^ a.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.mpr ha)
  have p2 : 2 ≤ 2 ^ b.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.mpr hb)
  rw [pow_add]; nlinarith

private theorem size_sum_le (l : List ℕ) : l.sum.size ≤ (l.map Nat.size).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (size_add_le _ _).trans (by omega)

private theorem size_prod_le (l : List ℕ) : l.prod.size ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (size_mul_le _ _).trans (by omega)

private theorem size_max_one_le (q : ℕ) : (max 1 q).size ≤ q.size + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [max_eq_right hq]; omega

private theorem abs_toRat_le (r : RatEnc) : |toRat r| ≤ r.2.1 := by
  obtain ⟨s, p, q⟩ := r
  simp only [toRat]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hp0 : (0 : ℚ) ≤ p := by positivity
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < q)]
    have : |(if s = true then (-1 : ℚ) else 1)| = 1 := by split_ifs <;> simp
    rw [this, one_mul, abs_of_nonneg hp0, div_le_iff₀ (by positivity)]
    nlinarith

private theorem den_toRat_le (r : RatEnc) : (toRat r).den ≤ max 1 r.2.2 := by
  rw [← ratEncReduce_den]
  unfold ratEncReduce ratEncNorm
  split_ifs with h
  · simp
  · exact (Nat.div_le_self _ _).trans (le_max_right _ _)

private theorem den_sum_le (L : List RatEnc) :
    (L.map toRat).sum.den ≤ (L.map fun r => max 1 r.2.2).prod := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have h1 := Nat.le_of_dvd (by positivity) (Rat.add_den_dvd (toRat r) (L.map toRat).sum)
    exact h1.trans (Nat.mul_le_mul (den_toRat_le r) ih)

private theorem abs_sum_le (L : List RatEnc) :
    |(L.map toRat).sum| ≤ ((L.map fun r => r.2.1).sum : ℕ) := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons, List.sum_cons]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (abs_toRat_le r) (by exact_mod_cast ih))

private theorem natAbs_num_le (x : ℚ) (P D : ℕ) (hP : |x| ≤ P) (hD : x.den ≤ D) :
    x.num.natAbs ≤ P * D := by
  have h : ((x.num.natAbs : ℕ) : ℚ) = |x| * x.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
      abs_of_pos (by positivity : (0 : ℚ) < x.den)]
  have : ((x.num.natAbs : ℕ) : ℚ) ≤ (P : ℚ) * D := by
    rw [h]; exact mul_le_mul hP (by exact_mod_cast hD) (by positivity) (by positivity)
  exact_mod_cast this

private theorem sum_size_bound (L : List RatEnc) :
    2 * (L.map toRat).sum.num.natAbs.size + (L.map toRat).sum.den.size ≤
      3 * (L.map fun r => r.2.1.size + r.2.2.size + 1).sum + 3 := by
  set D := (L.map fun r => max 1 r.2.2).prod
  set P := (L.map fun r => r.2.1).sum
  have hD : (L.map toRat).sum.den ≤ D := den_sum_le L
  have h1 := Nat.size_le_size (natAbs_num_le _ P D (abs_sum_le L) hD)
  have h2 := Nat.size_le_size hD
  have h3 := size_mul_le P D
  have h4 : D.size ≤ (L.map fun r => r.2.2.size + 1).sum + 1 := by
    refine (size_prod_le _).trans ?_
    rw [List.map_map]
    exact Nat.add_le_add_right (List.sum_le_sum (fun r _ => size_max_one_le r.2.2)) 1
  have h5 : P.size ≤ (L.map fun r => r.2.1.size).sum := by
    refine (size_sum_le _).trans ?_
    rw [List.map_map]; rfl
  have h6 : (L.map fun r => r.2.1.size + r.2.2.size + 1).sum =
      (L.map fun r => r.2.1.size).sum + (L.map fun r => r.2.2.size + 1).sum := by
    rw [← List.sum_map_add]; simp only [Nat.add_assoc]
  omega

private theorem length_encode_ratEnc (r : RatEnc) :
    (bitEncode r).length = 2 * r.2.1.size + r.2.2.size + 4 := by
  rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_bool,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  simp only [List.length_singleton]
  omega

private theorem weight_le_encode (L : List RatEnc) :
    (L.map fun r => r.2.1.size + r.2.2.size + 1).sum ≤ (bitEncode L).length := by
  induction L with
  | nil => simp
  | cons r L ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, length_encode_ratEnc]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Size of a canonical sum.** The canonical encoding of the sum of the values of a list of
encodings has length at most three times the total bit length of the list plus seven. -/
theorem length_encode_sum_le (L : List RatEnc) :
    (bitEncode (ratEncOfRat (L.map toRat).sum)).length ≤ 3 * (bitEncode L).length + 7 := by
  rw [length_encode_ratEnc]
  have h1 := sum_size_bound L
  have h2 := weight_le_encode L
  change 2 * (L.map toRat).sum.num.natAbs.size + (L.map toRat).sum.den.size + 4 ≤ _
  omega

-- The step of the summation fold.
private def sumStep (p : RatEnc × RatEnc) : RatEnc := ratEncReduce (ratEncAdd p.1 p.2)

private theorem toRat_sumStep (p : RatEnc × RatEnc) :
    toRat (sumStep p) = toRat p.1 + toRat p.2 := by
  rw [sumStep, toRat_ratEncReduce, toRat_ratEncAdd]

private theorem foldl_sumStep : ∀ (l : List RatEnc) (c : RatEnc), l ≠ [] →
    l.foldl (fun c a => sumStep (c, a)) c = ratEncOfRat (toRat c + (l.map toRat).sum) := by
  intro l
  induction l with
  | nil => intro c h; exact absurd rfl h
  | cons r l ih =>
    intro c _
    rw [List.foldl_cons]
    by_cases hl : l = []
    · subst hl
      simp [sumStep, ratEncReduce_eq, toRat_ratEncAdd]
    · rw [ih _ hl, toRat_sumStep, List.map_cons, List.sum_cons, add_assoc]

private theorem raw_sumFold :
    PolyRaw (fun p : RatEnc × List RatEnc => p.2.foldl (fun c a => sumStep (c, a)) p.1) := by
  have hS : PolyRaw sumStep := (pcomp raw_ratEncAdd polyRaw_ratEncReduce).congr fun _ => rfl
  refine PolyRaw.foldl hS
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) fun c l => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [PolyRaw.encode_pair c l, List.length_append, length_delimit]
  by_cases hl : l = []
  · subst hl
    simp only [List.foldl_nil]
    omega
  · rw [foldl_sumStep l c hl]
    have h := length_encode_sum_le (c :: l)
    rw [PolyRaw.encode_cons c l, List.length_append, length_delimit] at h
    simp only [List.map_cons, List.sum_cons] at h
    omega

/-- **Sums over lists are raw polynomial-time.** Let $h : \alpha \to \mathrm{List}\,\delta$ be raw
polynomial-time and let $(a, d) \mapsto g(a, d)$ be raw polynomial-time on canonical encodings.
Then $a \mapsto \sum_{d \in h(a)} g(a, d)$ is raw polynomial-time on canonical encodings.

Source: derived here. -/
theorem PolyRat.sum {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ] {h : α → List δ}
    {g : α → δ → ℚ} (hh : PolyRaw h) (hg : PolyRat (fun p : α × δ => g p.1 p.2)) :
    PolyRat (fun a => ((h a).map (g a)).sum) := by
  have hL : PolyRaw (fun a => (h a).map fun d => ratEncOfRat (g a d)) :=
    PolyRaw.listMap (f := fun a d => ratEncOfRat (g a d)) hh hg
  refine (pcomp (PolyRaw.pair (PolyRaw.const (ratEncOfRat 0)) hL) raw_sumFold).congr fun a => ?_
  simp only
  by_cases hl : h a = []
  · rw [hl]; simp
  · rw [foldl_sumStep _ _ (by simpa using hl), toRat_ratEncOfRat, zero_add, List.map_map]
    simp [Function.comp_def, toRat_ratEncOfRat]

end Cslib.Complexity.PolynomialEncoding.RatNormalize
