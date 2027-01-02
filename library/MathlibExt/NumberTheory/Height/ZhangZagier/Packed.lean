/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Packed polynomial bounds for Zhang–Zagier heights

Packing nonnegative coefficients in a natural number lets the kernel perform the arithmetic
for an entire polynomial at once. To compare two polynomials on the unit interval, it suffices
to compare all prefix sums of their coefficients, starting with the constant terms.
-/

namespace MathlibExt.NumberTheory.Height.ZhangZagier

/-- Compare successive prefix sums of `n` digits of width `w`, with initial totals `a` and `b`.
The least significant digit comes first. -/
@[expose] public def checkPrefixes (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n + 1, u, v, a, b =>
    let l := a + u % 2 ^ w
    let r := b + v % 2 ^ w
    Nat.ble l r && checkPrefixes w n (u >>> w) (v >>> w) l r

private lemma unpack {w c : ℕ} (p : List ℕ) (hc : c < 2 ^ w) :
    Nat.ofDigits (2 ^ w) (c :: p) % 2 ^ w = c ∧
    Nat.ofDigits (2 ^ w) (c :: p) >>> w = Nat.ofDigits (2 ^ w) p := by
  rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
    Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hc, zero_add]
  exact ⟨rfl, rfl⟩

/-- For equal-length digit lists, each with sum below `2^w`, the prefix test bounds the two
Horner evaluations on `[0,1]`. The initial totals are ordered extra constant terms. -/
public theorem checkPrefixes_le {w a b : ℕ} {p q : List ℕ} {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : p.sum < 2 ^ w) (hq : q.sum < 2 ^ w) (hl : p.length = q.length) (hab : a ≤ b)
    (h : checkPrefixes w p.length (Nat.ofDigits (2 ^ w) p) (Nat.ofDigits (2 ^ w) q) a b) :
    (a : ℝ) + Nat.ofDigits x p ≤ (b : ℝ) + Nat.ofDigits x q := by
  induction p generalizing q a b with
  | nil =>
    obtain rfl : q = [] := List.length_eq_zero_iff.mp hl.symm
    simpa [Nat.ofDigits] using hab
  | cons c p ih =>
    cases q with
    | nil => simp at hl
    | cons d q =>
      simp only [List.sum_cons] at hp hq
      obtain ⟨hc, hu⟩ := unpack (w := w) (c := c) p (by omega)
      obtain ⟨hd, hv⟩ := unpack (w := w) (c := d) q (by omega)
      simp only [List.length_cons, checkPrefixes, hc, hu, hd, hv, Bool.and_eq_true,
        Nat.ble_eq] at h
      have ht := ih (q := q) (by omega) (by omega) (by simpa using hl) h.1 h.2
      have hs : (a : ℝ) + c ≤ b + (d : ℝ) := by exact_mod_cast h.1
      push_cast at ht
      simp only [Nat.ofDigits]
      linarith only [mul_le_mul_of_nonneg_left ht hx,
        mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hx')]

-- A single nonnegative coefficient vector witnesses the packed value, the coefficient sum
-- and the real value. Only the first two have to be computed when checking a certificate.
private def Represents (B : ℕ) (x : ℝ) (n u m : ℕ) (y : ℝ) : Prop :=
  ∃ p : List ℕ, p.length = n ∧ Nat.ofDigits B p = u ∧ p.sum = m ∧ Nat.ofDigits x p = y

namespace Represents

variable {B n u v m k : ℕ} {x y z : ℝ}

private lemma zero (B : ℕ) (x : ℝ) (n : ℕ) : Represents B x n 0 0 0 := by
  induction n with
  | zero => exact ⟨[], rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, hl, hu, hm, hy⟩ := ih
    exact ⟨0 :: p, by simp [hl], by simp [Nat.ofDigits, hu], by simp [hm],
      by simp [Nat.ofDigits, hy]⟩

private lemma cons (h : Represents B x n u m y) (c : ℕ) :
    Represents B x (n + 1) (c + B * u) (c + m) (c + x * y) := by
  obtain ⟨p, hl, hu, hm, hy⟩ := h
  exact ⟨c :: p, by simp [hl], by simp [Nat.ofDigits, hu], by simp [hm],
    by simp [Nat.ofDigits, hy]⟩

private lemma pad (h : Represents B x n u m y) : Represents B x (n + 1) u m y := by
  obtain ⟨p, rfl, rfl, rfl, rfl⟩ := h
  refine ⟨p ++ [0], by simp, by simp, by simp, ?_⟩
  induction p <;> simp_all [Nat.ofDigits]

private lemma add (h : Represents B x n u m y) (h' : Represents B x n v k z) :
    Represents B x n (u + v) (m + k) (y + z) := by
  obtain ⟨p, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨q, hl, rfl, rfl, rfl⟩ := h'
  induction p generalizing q with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    simpa [Nat.ofDigits] using zero B x 0
  | cons a p ih =>
    cases q with
    | nil => simp at hl
    | cons b q =>
      have H := (ih q (by simpa using hl)).cons (a + b)
      simpa only [Nat.ofDigits, Nat.cast_id, Nat.cast_add, List.sum_cons, List.length_cons,
        mul_add, add_assoc, add_left_comm, add_comm] using H

private lemma scale (h : Represents B x n u m y) (c : ℕ) :
    Represents B x n (c * u) (c * m) (c * y) := by
  obtain ⟨p, rfl, rfl, rfl, rfl⟩ := h
  induction p with
  | nil => simpa [Nat.ofDigits] using zero B x 0
  | cons a p ih =>
    simpa only [Nat.ofDigits, Nat.cast_id, Nat.cast_mul, List.sum_cons, List.length_cons,
      mul_add, mul_assoc, mul_left_comm, mul_comm] using ih.cons (c * a)

end Represents

/-- For the polynomial `P` whose `n` coefficients are the low `n` base-`2^256` digits of `u`,
`affine v n u` computes `G^n P(v/G)` for `G = 2^19`. Taking `v = a + d * 2^1024` packs
the coefficients after the affine change of variable when they fit in 1024-bit slots. -/
@[expose] public def affine (v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, u => ((u % 2 ^ 256) <<< (19 * (n + 1))) + v * affine v n (u >>> 256)

private abbrev grid : ℕ := 524288

set_option exponentiation.threshold 1024

-- At one the substituted linear factor is `a + d ≤ grid`. Thus every Horner step increases
-- the mass by at most the corresponding power of the grid, including the new constant term.
private lemma affine_spec (a d : ℕ) (ha : a + d ≤ grid) (x : ℝ) (p : List ℕ)
    (hp : p.sum < 2 ^ 256) :
    ∃ m ≤ p.sum * grid ^ p.length, Represents (2 ^ 1024) x p.length
      (affine (a + d * 2 ^ 1024) p.length (Nat.ofDigits (2 ^ 256) p)) m
      ((grid : ℝ) ^ p.length * Nat.ofDigits ((a + d * x) / grid) p) := by
  induction p with
  | nil =>
    refine ⟨0, by simp, ?_⟩
    rw [List.length_nil, affine, Nat.ofDigits, mul_zero]
    exact Represents.zero _ _ _
  | cons c p ih =>
    rw [List.sum_cons] at hp
    obtain ⟨m, hm, h⟩ := ih (by omega)
    have hlin := ((h.scale a).pad.add ((h.scale d).cons 0))
    have hc := (Represents.zero (2 ^ 1024) x p.length).cons (c * grid ^ (p.length + 1))
    have hs := hc.add hlin
    simp only [mul_zero, add_zero, zero_add, Nat.cast_zero, Nat.cast_mul, Nat.cast_pow] at hs
    refine ⟨c * grid ^ (p.length + 1) + (a * m + d * m), ?_, ?_⟩
    · rw [List.sum_cons, List.length_cons, add_mul, ← add_mul]
      apply Nat.add_le_add_left
      exact (Nat.mul_le_mul ha hm).trans (by rw [pow_succ]; exact le_of_eq (by ring))
    · obtain ⟨hc', hu⟩ := unpack (w := 256) (c := c) p (by omega)
      rw [List.length_cons, affine, hc', hu, Nat.shiftLeft_eq, pow_mul, Nat.ofDigits]
      have hg : (2 : ℕ) ^ 19 = grid := by decide
      rw [hg]
      convert hs using 1
      · ring
      · have hg' : (grid : ℝ) ≠ 0 := by norm_num [grid]
        rw [pow_succ]
        field_simp

-- The second packing width covers the whole coefficient sum, not just individual digits.
private lemma rep_affine {t y x : ℝ} {u m a d : ℕ} (h : Represents (2 ^ 256) t 35 u m y)
    (hm : m < 2 ^ 256) (ha : a + d ≤ grid) (he : (a + d * x) / grid = t) :
    ∃ p : List ℕ, p.length = 35 ∧ p.sum < 2 ^ 1024 ∧
      Nat.ofDigits (2 ^ 1024) p = affine (a + d * 2 ^ 1024) 35 u ∧
      Nat.ofDigits x p = (grid : ℝ) ^ 35 * y := by
  obtain ⟨p, hl, rfl, rfl, rfl⟩ := h
  obtain ⟨k, hk, h'⟩ := affine_spec a d ha x p hm
  rw [hl] at hk
  rw [hl, he] at h'
  obtain ⟨q, hq, hu, rfl, hy⟩ := h'
  exact ⟨q, hq, hk.trans_lt ((Nat.mul_lt_mul_of_pos_right hm
    (show 0 < grid ^ 35 by decide)).trans (by decide +kernel)), hu, hy⟩

private lemma affine_le {t y z : ℝ} {u v m k a b : ℕ}
    (hu : Represents (2 ^ 256) t 35 u m y) (hv : Represents (2 ^ 256) t 35 v k z)
    (hm : m < 2 ^ 256) (hk : k < 2 ^ 256) (hab : a < b) (hb : b ≤ grid)
    (hl : a ≤ grid * t) (hr : grid * t ≤ b)
    (h : checkPrefixes 1024 35 (affine (a + ((b - a) <<< 1024)) 35 u)
      (affine (a + ((b - a) <<< 1024)) 35 v) 0 0) : y ≤ z := by
  let x := (grid * t - a) / (↑(b - a) : ℝ)
  have hd : (0 : ℝ) < ↑(b - a) := by exact_mod_cast Nat.sub_pos_of_lt hab
  have hg : (0 : ℝ) < grid := by norm_num [grid]
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hx' : x ≤ 1 := (div_le_one hd).mpr (by rw [Nat.cast_sub hab.le]; linarith)
  have he : (a + ↑(b - a) * x) / grid = t := by dsimp [x]; field_simp; ring
  have ha : a + (b - a) ≤ grid := by omega
  obtain ⟨p, hp, hp', hu', hy⟩ := rep_affine hu hm ha he
  obtain ⟨q, hq, hq', hv', hz⟩ := rep_affine hv hk ha he
  rw [Nat.shiftLeft_eq, ← hu', ← hv'] at h
  have H := checkPrefixes_le hx hx' hp' hq' (hp.trans hq.symm) (le_refl 0) (hp.symm ▸ h)
  rw [hy, hz, add_le_add_iff_left] at H
  exact le_of_mul_le_mul_left H (pow_pos hg _)

/-- Test `c + ∑ (r P(t) - s) ≤ 0` on the grid cell `[a,b]/2^19`, with each term given as
`(P,r,s)` and coefficients in increasing order. Evaluate at one as well as at the packing base
so the test rejects inputs that could cause carries. -/
@[expose] public def checkCell (a b c : ℕ) (ts : List (List ℤ × ℕ × ℕ)) : Bool :=
  let v := a + ((b - a) <<< 1024)
  a < b && b ≤ 524288 && ts.all (fun e => e.1.length ≤ 35) &&
    side 1 true c ts < 2 ^ 256 && side 1 false c ts < 2 ^ 256 &&
    checkPrefixes 1024 35 (affine v 35 (side (2 ^ 256) true c ts))
      (affine v 35 (side (2 ^ 256) false c ts)) 0 0
where
  side (B : ℕ) (pos : Bool) (c : ℕ) : List (List ℤ × ℕ × ℕ) → ℕ
    | [] => if pos then c else 0
    | (p, r, s) :: ps =>
      let coeffs := p.map fun a => if pos then a.toNat else (-a).toNat
      r * Nat.ofDigits B coeffs + (if pos then 0 else s) + side B pos c ps

private lemma represents_digits (t : ℝ) (n : ℕ) (p : List ℕ) (hp : p.length ≤ n) :
    Represents (2 ^ 256) t n (Nat.ofDigits (2 ^ 256) p) (Nat.ofDigits 1 p)
      (Nat.ofDigits t p) := by
  induction hp with
  | refl => exact ⟨p, rfl, rfl, (Nat.ofDigits_one p).symm, rfl⟩
  | step _ ih => exact ih.pad

private lemma represents_const (t : ℝ) (c : ℕ) : Represents (2 ^ 256) t 35 c c c := by
  simpa [Nat.ofDigits] using represents_digits t 35 [c] (by simp)

private noncomputable def realSide (t : ℝ) (pos : Bool) (c : ℕ) : List (List ℤ × ℕ × ℕ) → ℝ
  | [] => if pos then c else 0
  | (p, r, s) :: ps =>
    let coeffs := p.map fun a => if pos then a.toNat else (-a).toNat
    r * Nat.ofDigits t coeffs + (if pos then 0 else (s : ℝ)) + realSide t pos c ps

private lemma represents_side (t : ℝ) (pos : Bool) (c : ℕ) (ts : List (List ℤ × ℕ × ℕ))
    (hl : ∀ e ∈ ts, e.1.length ≤ 35) :
    Represents (2 ^ 256) t 35 (checkCell.side (2 ^ 256) pos c ts) (checkCell.side 1 pos c ts)
      (realSide t pos c ts) := by
  induction ts with
  | nil =>
    cases pos
    · exact Represents.zero _ _ _
    · exact represents_const t c
  | cons e ts ih =>
    obtain ⟨p, r, s⟩ := e
    have h := represents_digits t 35 (p.map fun a => if pos then a.toNat else (-a).toNat)
      (by rw [List.length_map]; exact hl _ (List.mem_cons_self ..))
    have ht := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    simpa only [checkCell.side, realSide, apply_ite Nat.cast, Nat.cast_zero] using
      ((h.scale r).add (represents_const t (if pos then 0 else s))).add ht

private lemma digits_sub (t : ℝ) (p : List ℤ) :
    Nat.ofDigits t (p.map Int.toNat) - Nat.ofDigits t (p.map fun a => (-a).toNat) =
      p.foldr (fun (a : ℤ) y => (a : ℝ) + t * y) 0 := by
  induction p with
  | nil => simp [Nat.ofDigits]
  | cons a p ih =>
    have ha : (a.toNat : ℝ) - ((-a).toNat : ℝ) = a := by
      exact_mod_cast (show (a.toNat : ℤ) - ((-a).toNat : ℤ) = a by omega)
    simp only [List.map_cons, Nat.ofDigits, List.foldr_cons, ← ih, ← ha]
    ring

private lemma side_sub (t : ℝ) (c : ℕ) (ts : List (List ℤ × ℕ × ℕ)) :
    realSide t true c ts - realSide t false c ts = c + (ts.map fun e =>
      (e.2.1 : ℝ) * e.1.foldr (fun (a : ℤ) y => (a : ℝ) + t * y) 0 - e.2.2).sum := by
  induction ts with
  | nil => simp [realSide]
  | cons e ts ih =>
    obtain ⟨p, r, s⟩ := e
    simp only [realSide, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.sum_cons]
    rw [← digits_sub t p]
    linarith only [ih]

/-- Soundness of the packed test, including both endpoints of the cell. -/
public theorem checkCell_le {a b c : ℕ} {ts : List (List ℤ × ℕ × ℕ)} (h : checkCell a b c ts)
    {t : ℝ} (hl : a ≤ 524288 * t) (hr : 524288 * t ≤ b) :
    c + (ts.map fun e =>
      (e.2.1 : ℝ) * e.1.foldr (fun (d : ℤ) y => (d : ℝ) + t * y) 0 - e.2.2).sum ≤ 0 := by
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hab, hb⟩, hlen⟩, hm⟩, hk⟩, h⟩ := h
  rw [← side_sub, sub_nonpos]
  exact affine_le (represents_side t true c ts hlen) (represents_side t false c ts hlen)
    hm hk hab hb (by simpa [grid] using hl) (by simpa [grid] using hr) h

end MathlibExt.NumberTheory.Height.ZhangZagier
