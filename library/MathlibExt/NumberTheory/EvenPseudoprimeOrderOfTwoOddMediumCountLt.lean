/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.SmoothNumbers
public import MathlibExt.NumberTheory.EvenPseudoprime
public import MathlibExt.NumberTheory.EvenPseudoprimeResidueSixteen
public import MathlibExt.NumberTheory.EvenPseudoprimeWieferich
public import MathlibExt.NumberTheory.EvenPseudoprimeModSixteenReciprocals
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Eval

/-!
# Primes with odd order of two of medium size

We count primes of odd order `d` satisfying `p^(2/5) < d ≤ p^(12/25)`.
Their product divides `2^d - 1`. For small orders we further restrict the product using
the candidates `p = 1 + 2*d*k`. Summing the resulting bounds gives the stated estimate.
-/

namespace MetaMathlibExt

open Finset

private noncomputable def order (p : ℕ) : ℕ := orderOf (2 : ZMod p)

open scoped Classical in
private noncomputable def medium (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ 2 < p ∧ Odd (order p) ∧
    (p : ℝ) ^ (2 / 5 : ℝ) < order p ∧ (order p : ℝ) ≤ (p : ℝ) ^ (12 / 25 : ℝ)

private theorem rpow_to_pow (p a b : ℕ) (hb : b ≠ 0) :
    ((p : ℝ) ^ ((a : ℝ) / b)) ^ b = (p : ℝ) ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀]
  · exact Real.rpow_natCast _ _
  · exact_mod_cast hb

private theorem mem_medium {x : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp : p ∈ medium x) :
    (p : ℝ) ≤ x ∧ p.Prime ∧ 2 < p ∧ Odd (order p) ∧
      p ^ 2 < order p ^ 5 ∧ order p ^ 25 ≤ p ^ 12 := by
  obtain ⟨hpI, hprime, hp2, ho, hlo, hhi⟩ := mem_filter.mp hp
  refine ⟨(Nat.le_floor_iff hx).mp (mem_Icc.mp hpI).2, hprime, hp2, ho, ?_, ?_⟩
  · have h := pow_lt_pow_left₀ hlo (by positivity) (by decide : 5 ≠ 0)
    have he := rpow_to_pow p 2 5 (by decide)
    norm_num only [Nat.cast_ofNat] at he
    rw [he] at h
    exact_mod_cast h
  · have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ order p) hhi 25
    have he := rpow_to_pow p 12 25 (by decide)
    norm_num only [Nat.cast_ofNat] at he
    rw [he] at h
    exact_mod_cast h

private theorem order_dvd_half {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ho : Odd (order p)) :
    2 * order p ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    exact ((ZMod.isUnit_iff_coprime 2 p).mpr
      ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.ne)).ne_zero
  have hdiv : order p ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one hn
  have htwo : 2 ∣ p - 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · omega
    · exact ⟨k, by omega⟩
  exact (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd htwo hdiv

-- Removing a proper Mersenne divisor saves a fixed fraction of the exponent for
-- orders divisible by one of the small odd primes.
private def part (d : ℕ) : ℕ :=
  if 3 ∣ d then d / 3 else if 5 ∣ d then d / 5 else if 7 ∣ d then d / 7 else 1

private theorem part_spec {d : ℕ} (hd : 1 < d) :
    0 < part d ∧ part d < d ∧ part d ∣ d := by
  unfold part
  split_ifs with h₃ h₅ h₇
  all_goals first
    | exact ⟨by omega, by omega, Nat.div_dvd_of_dvd ‹_ ∣ d›⟩
    | exact ⟨by decide, hd, one_dvd _⟩

private def mersenne (d : ℕ) := 2 ^ d - 1

private theorem dvd_mersenne_iff {p k : ℕ} : p ∣ mersenne k ↔ (2 : ZMod p) ^ k = 1 := by
  have h : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  rw [mersenne, ← Nat.modEq_iff_dvd' h, Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

private def cost (d : ℕ) := 12 * (d - part d + 1) / (d ^ 25).log2

private theorem card_of_product {s : Finset ℕ} {d R e : ℕ} (hd : 1 < d)
    (hs : ∀ p ∈ s, p.Prime ∧ d ^ 25 ≤ p ^ 12)
    (hpr : ∀ p ∈ s, p ∣ R) (hRpos : 0 < R) (hsmall : R < 2 ^ e) :
    s.card ≤ 12 * e / (d ^ 25).log2 := by
  have hprod : ∏ p ∈ s, p ∣ R :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨(hs p hp).1, hpr p hp, hRpos.ne'⟩)).trans
      (Nat.prod_primeFactors_dvd R)
  have hpow : (2 ^ (d ^ 25).log2) ^ s.card ≤ (∏ p ∈ s, p) ^ 12 := by
    rw [← prod_const, ← prod_pow]
    exact prod_le_prod fun p hp ↦
      ((Nat.le_log2 (pow_ne_zero _ (by omega : d ≠ 0))).mp le_rfl).trans (hs p hp).2
  have hlt := hpow.trans_lt (Nat.pow_lt_pow_left
    ((Nat.le_of_dvd hRpos hprod).trans_lt hsmall) (by decide : 12 ≠ 0))
  rw [← pow_mul, ← pow_mul] at hlt
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  apply (Nat.le_div_iff_mul_le ?_).mpr
  · nlinarith only [he]
  · apply Nat.pos_of_ne_zero
    intro hz
    have ht : 1 ≤ (d ^ 25).log2 := (Nat.le_log2 (by positivity)).mpr
      (by simpa using (show 2 ≤ d ^ 25 from hd.trans_le (Nat.le_self_pow (by decide) d)))
    omega

private theorem product_bound {s : Finset ℕ} {d : ℕ} (hd : 1 < d)
    (hs : ∀ p ∈ s, p.Prime ∧ order p = d ∧ d ^ 25 ≤ p ^ 12) :
    s.card ≤ cost d := by
  let v := part d
  obtain ⟨hv, hvd, hdiv⟩ := part_spec hd
  let R := mersenne d / mersenne v
  have hfac : mersenne v ∣ mersenne d := Nat.pow_sub_one_dvd_pow_sub_one _ hdiv
  have heq : mersenne v * R = mersenne d := Nat.mul_div_cancel' hfac
  have hMpos (k : ℕ) (hk : 0 < k) : 0 < mersenne k := by
    unfold mersenne
    have := Nat.one_lt_pow hk.ne' (by decide : 1 < 2)
    omega
  have hRpos : 0 < R := by
    have := hMpos d (by omega)
    rw [← heq] at this
    exact Nat.pos_of_mul_pos_left this
  have hsmall : R < 2 ^ (d - v + 1) := by
    have hlow : 2 ^ (v - 1) ≤ mersenne v := by
      have h : v = v - 1 + 1 := by dsimp [v]; omega
      unfold mersenne
      conv_rhs => rw [h, pow_succ]
      have := Nat.two_pow_pos (v - 1)
      omega
    have hlt : 2 ^ (v - 1) * R < 2 ^ d :=
      (Nat.mul_le_mul_right R hlow).trans_lt (heq ▸ by
        dsimp [mersenne]
        have := Nat.two_pow_pos d
        omega)
    rw [show 2 ^ d = 2 ^ (v - 1) * 2 ^ (d - v + 1) by
      rw [← pow_add]; congr 1; dsimp [v]; omega] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hpr (p : ℕ) (hp : p ∈ s) : p ∣ R := by
    obtain ⟨hprime, hord, _⟩ := hs p hp
    have h : p ∣ mersenne v * R := heq ▸ dvd_mersenne_iff.mpr (hord ▸ pow_orderOf_eq_one _)
    refine (hprime.dvd_mul.mp h).resolve_left fun h ↦ ?_
    have ht := orderOf_dvd_of_pow_eq_one (dvd_mersenne_iff.mp h)
    change order p ∣ v at ht
    rw [hord] at ht
    exact hvd.not_ge (Nat.le_of_dvd hv ht)
  exact card_of_product hd (fun p hp ↦ ⟨(hs p hp).1, (hs p hp).2.2⟩) hpr hRpos hsmall

-- For a block of consecutive candidates a + s*j, encode their product as a
-- polynomial evaluated at B. Reduction modulo B-a recovers its value at a.
private def blockPoly (s z : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => blockPoly s z n * (z + s * n)

private theorem block_congr (s a B n : ℕ) (ha : a ≤ B) :
    blockPoly s B n ≡ blockPoly s a n [MOD B - a] := by
  have h : B ≡ a [MOD B - a] := ((Nat.modEq_iff_dvd' ha).mpr dvd_rfl).symm
  induction n with
  | zero => rfl
  | succ n ih => exact ih.mul (h.add_right _)

private theorem dvd_block {s a j n : ℕ} (h : j < n) : a + s * j ∣ blockPoly s a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hj | rfl
    · exact dvd_mul_of_dvd_left (ih hj) _
    · exact dvd_mul_left _ _

private theorem block_le {s a u : ℕ} (n : ℕ) (h : a + s * n ≤ u) :
    blockPoly s a n ≤ u ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, blockPoly]
    rw [Nat.mul_succ] at h
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

-- A binary product keeps reduction depth logarithmic. Each leaf represents 32
-- possible cofactors. Each product is reduced modulo the Mersenne number.
private def blocks (s M enc B : ℕ) : ℕ → ℕ → ℕ
  | 0, a => (enc % (B - a)) % M
  | n + 1, a =>
    (blocks s M enc B n a * blocks s M enc B n (a + s * (32 * 2 ^ n))) % M

private theorem dvd_blocks {s M enc B p : ℕ}
    (henc : enc = blockPoly s B 32) (hpM : p ∣ M) (n a j : ℕ)
    (hj : j < 32 * 2 ^ n) (hp : p = a + s * j)
    (hsize : (a + s * (32 * 2 ^ n)) ^ 32 + (a + s * (32 * 2 ^ n)) < B) :
    p ∣ blocks s M enc B n a := by
  have hmod {x : ℕ} (h : p ∣ x) : p ∣ x % M := (Nat.dvd_mod_iff hpM).mpr h
  induction n generalizing a j with
  | zero =>
    simp only [pow_zero, mul_one] at hj hsize
    apply hmod
    have hb := block_le (s := s) (a := a) 32 le_rfl
    have hlt : blockPoly s a 32 < B - a := by omega
    have h := block_congr s a B 32 (by omega)
    change _ % _ = _ % _ at h
    rw [henc, h, Nat.mod_eq_of_lt hlt, hp]
    exact dvd_block hj
  | succ n ih =>
    let l := 32 * 2 ^ n
    have he : 32 * 2 ^ (n + 1) = l + l := by dsimp [l]; ring
    rw [he] at hj hsize
    rw [Nat.mul_add] at hsize
    apply hmod
    by_cases h : j < l
    · apply dvd_mul_of_dvd_left (ih a j h hp _) _
      change (a + s * l) ^ 32 + (a + s * l) < B
      have := Nat.pow_le_pow_left (show a + s * l ≤ a + (s * l + s * l) by omega) 32
      omega
    · apply dvd_mul_of_dvd_right (ih (a + s * l) (j - l) (by omega) _ _) _
      · rw [hp, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega : l ≤ j)]
      · simpa [Nat.add_assoc] using hsize

private def depth (d : ℕ) := ((Nat.sqrt (d ^ 5) / (2 * d)) / 32).log2 + 1

private def smallFactor (d : ℕ) : ℕ :=
  let s := 2 * d
  let u := 1 + s * (32 * 2 ^ depth d)
  let B := 2 ^ ((u.log2 + 1) * 32 + 2)
  (mersenne d).gcd (blocks s (mersenne d) (blockPoly s B 32) B (depth d) 1)

private theorem smallFactor_spec {p d : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hp2 : 2 < p) (ho : Odd (order p)) (he : order p = d) (hl : p ^ 2 < d ^ 5) :
    p ∣ smallFactor d := by
  obtain ⟨j, hj⟩ := order_dvd_half hp hp2 ho
  rw [he] at hj
  have heq : p = 1 + (2 * d) * j := by omega
  have hM : p ∣ mersenne d := dvd_mersenne_iff.mpr (he ▸ pow_orderOf_eq_one _)
  refine Nat.dvd_gcd hM (dvd_blocks rfl hM _ _ j ?_ heq ?_)
  · have hle := Nat.le_sqrt.mpr (by simpa [pow_two] using hl.le)
    have hj' : j ≤ Nat.sqrt (d ^ 5) / (2 * d) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm j]; omega)
    have h := Nat.lt_log2_self (n := (Nat.sqrt (d ^ 5) / (2 * d)) / 32)
    unfold depth
    omega
  · let u := 1 + 2 * d * (32 * 2 ^ depth d)
    change u ^ 32 + u < 2 ^ ((u.log2 + 1) * 32 + 2)
    have hu := Nat.lt_log2_self (n := u)
    have hpw := Nat.pow_le_pow_left hu.le 32
    rw [pow_add, pow_mul]
    have := Nat.le_self_pow (by decide : 32 ≠ 0) u
    have := Nat.two_pow_pos ((u.log2 + 1) * 32)
    rw [pow_mul] at this
    omega

private def smallCost (d : ℕ) := 12 * ((smallFactor d).log2 + 1) / (d ^ 25).log2

private def shortCount (d : ℕ) : ℕ :=
  ((range (Nat.sqrt (d ^ 5) / (2 * d) + 1)).filter fun k ↦
    let p := 1 + 2 * d * k
    2 < p ∧ d ^ 25 ≤ p ^ 12 ∧ p ∣ mersenne d).card

private def weight (i : ℕ) : ℕ :=
  let d := 2 * i + 1
  if i < 32 then shortCount d else if i < 1360 then smallCost d else cost d

private theorem fiber_bound (x : ℝ) (hx : 0 ≤ x) (i : ℕ) :
    ((medium x).filter fun p ↦ order p / 2 = i).card ≤ weight i := by
  classical
  let d := 2 * i + 1
  let s := (medium x).filter fun p ↦ order p / 2 = i
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 2 < p ∧ Odd (order p) ∧ order p = d ∧
      p ^ 2 < d ^ 5 ∧ d ^ 25 ≤ p ^ 12 := by
    obtain ⟨hm, hi⟩ := mem_filter.mp hp
    obtain ⟨_, hpr, hp2, ho, hl, hu⟩ := mem_medium hx hm
    have he : order p = d := by obtain ⟨k, hk⟩ := ho; dsimp [d]; omega
    exact ⟨hpr, hp2, ho, he, he ▸ hl, he ▸ hu⟩
  change s.card ≤ _
  unfold weight
  dsimp only
  split
  · apply card_le_card_of_injOn (fun p ↦ (p - 1) / (2 * d))
    · intro p h
      obtain ⟨hpr, hp2, ho, he, hl, hu⟩ := hs p h
      have hdiv := he ▸ order_dvd_half hpr hp2 ho
      have hrec := Nat.mul_div_cancel' hdiv
      have hle := Nat.le_sqrt.mpr (by simpa [pow_two] using hl.le)
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p - 1 ≤ Nat.sqrt (d ^ 5)))
      · change 2 < 1 + 2 * d * _ ∧ _
        rw [show 1 + 2 * d * ((p - 1) / (2 * d)) = p by omega]
        have hm : p ∣ mersenne d := dvd_mersenne_iff.mpr (he ▸ pow_orderOf_eq_one _)
        exact ⟨hp2, hu, hm⟩
    · intro p hp q hq hij
      obtain ⟨hpr, hp2, ho, he, _⟩ := hs p hp
      obtain ⟨hqr, hq2, hqo, hqe, _⟩ := hs q hq
      have h₁ := Nat.mul_div_cancel' (he ▸ order_dvd_half hpr hp2 ho)
      have h₂ := Nat.mul_div_cancel' (hqe ▸ order_dvd_half hqr hq2 hqo)
      change (p - 1) / (2 * d) = (q - 1) / (2 * d) at hij
      rw [hij] at h₁
      omega
  · have hd : 1 < d := by dsimp [d]; omega
    split
    · apply card_of_product (R := smallFactor d) hd
        (fun p hp ↦ ⟨(hs p hp).1, (hs p hp).2.2.2.2.2⟩)
      · intro p hp
        obtain ⟨hpr, hp2, ho, he, hl, _⟩ := hs p hp
        exact smallFactor_spec (by omega) hpr hp2 ho he hl
      · apply Nat.gcd_pos_of_pos_left
        change 0 < 2 ^ d - 1
        have := Nat.one_lt_pow (by omega : d ≠ 0) (by decide : 1 < 2)
        omega
      · exact Nat.lt_log2_self
    · exact product_bound hd fun p hp ↦
        ⟨(hs p hp).1, (hs p hp).2.2.2.1, (hs p hp).2.2.2.2.2⟩

-- For an interval of indices, record the total weight and the smallest slack at
-- any nonempty prefix, measured from the beginning of the interval.
private def audit (a : ℕ) : ℕ → ℕ × ℤ
  | 0 =>
    let w := weight a
    (w, (754 * max 266 ((2 * a + 1) ^ 2) : ℕ) - (100000 * w : ℤ))
  | n + 1 =>
    let l := audit a n
    let r := audit (a + 2 ^ n) n
    (l.1 + r.1, min l.2 (r.2 - 100000 * l.1))

private def weightSum (n : ℕ) := ∑ i ∈ range n, weight i

private theorem audit_total (a n : ℕ) :
    weightSum (a + 2 ^ n) = weightSum a + (audit a n).1 := by
  induction n generalizing a with
  | zero => simp [audit, weightSum, sum_range_succ]
  | succ n ih =>
    rw [show a + 2 ^ (n+1) = (a + 2 ^ n) + 2 ^ n by ring, ih, ih, audit, Nat.add_assoc]

private theorem audit_slack {a i : ℕ} (n : ℕ) (hl : a ≤ i) (hu : i < a + 2 ^ n) :
    (audit a n).2 ≤ (754 * max 266 ((2 * i + 1) ^ 2) : ℕ) -
      (100000 : ℤ) * (weightSum (i + 1) - (weightSum a : ℤ)) := by
  induction n generalizing a with
  | zero =>
    have he : a = i := by simp at hu; omega
    subst a
    simp [audit, weightSum, sum_range_succ, Nat.cast_add]
  | succ n ih =>
    change min _ _ ≤ _
    by_cases h : i < a + 2 ^ n
    · exact min_le_of_left_le (ih hl h)
    · apply min_le_of_right_le
      have h' := ih (a := a + 2 ^ n) (by omega)
        (by rw [pow_succ] at hu; omega)
      rw [audit_total, Nat.cast_add] at h'
      omega

private theorem audit_join {a n : ℕ} {l r : ℕ × ℤ} (hl : audit a n = l)
    (hr : audit (a + 2 ^ n) n = r) :
    audit a (n + 1) = (l.1 + r.1, min l.2 (r.2 - 100000 * l.1)) := by
  rw [audit, hl, hr]

-- Evaluate short intervals independently to bound the memory needed for kernel reduction.
-- The kernel checks the interval equalities against the numerals supplied by the evaluator.
local syntax "orderInterval%" num num : term

local macro_rules
  | `(orderInterval% $a:num $n:num) => do
    let start := a.getNat
    let level := n.getNat
    if (start < 1360 && level > 4) || level > 10 then
      let child := level - 1
      let k := Lean.Syntax.mkNumLit (toString child)
      let b := Lean.Syntax.mkNumLit (toString (start + 2 ^ child))
      `(audit_join (orderInterval% $a $k) (orderInterval% $b $k))
    else
      `((show audit $a $n = (eval% (audit $a $n)) from by
          as_aux_lemma => decide +kernel))

set_option maxHeartbeats 6000000 in
-- Each interval contributes a separate kernel-checked arithmetic proof.
private theorem calibrated : 0 < (audit 0 15).2 := by
  have h := orderInterval% 0 15
  rw [h]
  decide +kernel

private theorem large_step {i : ℕ} (hi : 32768 ≤ i) :
    100000 * weight i + 754 * (2 * i - 1) ^ 2 ≤ 754 * (2 * i + 1) ^ 2 := by
  let d := 2 * i + 1
  have hd : 65536 ≤ d := by dsimp [d]; omega
  have hlog : 400 ≤ (d ^ 25).log2 := (Nat.le_log2 (by positivity)).mpr <| calc
    2 ^ 400 = (65536 : ℕ) ^ 25 := by decide +kernel
    _ ≤ d ^ 25 := Nat.pow_le_pow_left hd _
  have h := Nat.div_mul_le_self (12 * (d - part d + 1)) (d ^ 25).log2
  have hv := (part_spec (d := d) (by omega)).1
  have hwt : weight i = cost d := by
    simp [weight, d, show ¬ i < 32 by omega, show ¬ i < 1360 by omega]
  rw [hwt]
  change cost d * (d ^ 25).log2 ≤ _ at h
  have hbd := (Nat.mul_le_mul_left (cost d) hlog).trans h
  have hwt' : 400 * cost d ≤ 12 * (2 * i + 1) := by
    dsimp [d] at hbd hv ⊢
    omega
  nlinarith only [hwt', hi, Nat.sub_add_cancel (by omega : 1 ≤ 2 * i)]

private theorem prefix_lt_of_small {i : ℕ} (hi : i < 32768) :
    100000 * weightSum (i + 1) < 754 * max 266 ((2 * i + 1) ^ 2) := by
  have h := calibrated.trans_le (audit_slack (a := 0) 15 (Nat.zero_le i) hi)
  have hz : weightSum 0 = 0 := by simp [weightSum]
  rw [hz, Nat.cast_zero, sub_zero] at h
  exact_mod_cast (sub_pos.mp h)

private theorem prefix_lt (i : ℕ) :
    100000 * weightSum (i + 1) < 754 * max 266 ((2 * i + 1) ^ 2) := by
  induction i with
  | zero => exact prefix_lt_of_small (by decide)
  | succ i ih =>
    by_cases h : i + 1 < 32768
    · exact prefix_lt_of_small h
    · have hs := large_step (i := i + 1) (by omega)
      have hl : 266 ≤ (2 * i + 1) ^ 2 := by nlinarith
      have hl' : 266 ≤ (2 * (i+1) + 1) ^ 2 := by nlinarith
      rw [max_eq_right hl] at ih
      rw [max_eq_right hl']
      rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] at hs
      have hsum : weightSum (i + 1 + 1) = weightSum (i + 1) + weight (i + 1) :=
        sum_range_succ _ _
      rw [hsum, Nat.mul_add]
      omega

open scoped Classical in
/-- **Primes with odd order of 2 of medium size.** Write $\ell_2(p)$ for the multiplicative
order of $2$ modulo a prime $p$. For every real $x \ge 337$, the number of primes $p$ with
$2 < p \le x$ such that $\ell_2(p)$ is odd and $p^{2/5} < \ell_2(p) \le p^{12/25}$ is less than
$0.00754\, x^{24/25}$.

Source: Cheng, Kinlaw and Nguyen, *The Reciprocal Sum of Even Pseudoprimes*, Journal of
Integer Sequences 29 (2026), Article 26.1.3, Lemma 10 (`jis-2026-26.1.3-lem-10`). -/
public theorem orderOfTwo_odd_medium_count_lt {x : ℝ} (hx : 337 ≤ x) :
    ((((Finset.Icc 1 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ 2 < p ∧
        Odd (orderOf (2 : ZMod p)) ∧ (p : ℝ) ^ (2 / 5 : ℝ) < orderOf (2 : ZMod p) ∧
        (orderOf (2 : ZMod p) : ℝ) ≤ (p : ℝ) ^ (12 / 25 : ℝ)).card : ℕ) : ℝ) <
      754 / 100000 * x ^ (24 / 25 : ℝ)
    := by
  classical
  change ((medium x).card : ℝ) < _
  have hx₀ : 0 ≤ x := by linarith
  have hbase : (266 : ℝ) ≤ x ^ (24 / 25 : ℝ) := by
    have hpow : (266 : ℝ) ^ 25 ≤ ((337 : ℝ) ^ (24 / 25 : ℝ)) ^ 25 := by
      have h := rpow_to_pow 337 24 25 (by decide)
      norm_num only [Nat.cast_ofNat] at h
      rw [h]
      exact_mod_cast (by decide : (266 : ℕ) ^ 25 ≤ 337 ^ 24)
    exact (le_of_not_gt fun hh ↦ (pow_lt_pow_left₀ hh (by positivity) (by decide : 25 ≠ 0)).not_ge
      hpow).trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
  rcases (medium x).eq_empty_or_nonempty with hs | hs
  · rw [hs, card_empty, Nat.cast_zero]
    positivity
  let t := (medium x).image fun p ↦ order p / 2
  let i := t.max' (hs.image _)
  obtain ⟨p, hp, hpi⟩ := mem_image.mp (max'_mem t (hs.image _))
  have hle : (medium x).card ≤ weightSum (i + 1) := by
    calc
      _ = ∑ j ∈ range (i + 1), ((medium x).filter fun q ↦ order q / 2 = j).card :=
        card_eq_sum_card_fiberwise fun q hq ↦ mem_range.mpr <|
          Nat.lt_succ_of_le (le_max' t _ (mem_image_of_mem _ hq))
      _ ≤ _ := sum_le_sum fun j _ ↦ fiber_bound x hx₀ j
  have hnat := (Nat.mul_le_mul_left 100000 hle).trans_lt (prefix_lt i)
  have hreal : 100000 * ((medium x).card : ℝ) < 754 * (max 266 ((2 * i+1)^2) : ℕ) := by
    exact_mod_cast hnat
  obtain ⟨hpx, _, _, ho, _, _⟩ := mem_medium hx₀ hp
  have heq : 2 * i + 1 = order p := by obtain ⟨k, hk⟩ := ho; omega
  have hu : (order p : ℝ) ≤ x ^ (12 / 25 : ℝ) :=
    (mem_filter.mp hp).2.2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hpx (by norm_num))
  have hsquare : (x ^ (12 / 25 : ℝ)) ^ 2 = x ^ (24 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀]
    norm_num
  have hmax : ((max 266 ((2 * i+1)^2) : ℕ) : ℝ) ≤ x ^ (24 / 25 : ℝ) := by
    rw [Nat.cast_max, max_le_iff, heq, Nat.cast_pow]
    exact ⟨hbase, hsquare ▸ pow_le_pow_left₀ (by positivity) hu 2⟩
  linarith

end MetaMathlibExt
