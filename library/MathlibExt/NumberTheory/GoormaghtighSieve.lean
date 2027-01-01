/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GoormaghtighRunge
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Residue sieves for two equal repunits

At modulus `q`, pack a table with one row per possible value of the repunit and one column
per possible residue of the negative polynomial approximation. A row tells us whether the
smaller base is possible. Rotating the same row by the approximation at the smaller base
and a fixed offset gives the possible shifted differences.
-/

namespace MetaMathlibExt.Goormaghtigh.Sieve

open Finset

/-- Union of the masks for `0, …, q - 1`. -/
@[expose] public def collect (q : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i v => Nat.lor v (f i)) q

private lemma collect_bit {q r i : ℕ} {f : ℕ → ℕ} (hr : r < q) (h : (f r).testBit i) :
    (collect q f).testBit i := by
  induction q with
  | zero => omega
  | succ q ih =>
    change (collect q f ||| f q).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hlt
    · exact Or.inr h
    · exact Or.inl (ih hlt)

/-- Value of the length-`m` geometric sum, using division away from `0` and `1`. -/
@[expose] public def rep (m x : ℕ) : ℕ :=
  if x = 0 then min m 1 else if x = 1 then m else (x ^ m - 1) / (x - 1)

private lemma rep_eq (m x : ℕ) : rep m x = ∑ i ∈ range m, x ^ i := by
  by_cases hx : x = 0
  · subst x
    cases m with
    | zero => simp [rep]
    | succ m => simp [rep, sum_range_succ']
  by_cases hx' : x = 1
  · simp [hx', rep]
  simp [rep, hx, hx', Nat.geomSum_eq (show 2 ≤ x by omega)]

private lemma rep_mod (m x q : ℕ) : rep m (x % q) % q = (∑ i ∈ range m, x ^ i) % q := by
  rw [rep_eq]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    exact Nat.ModEq.add ih ((Nat.mod_modEq x q).pow m)

/-- Row for the smaller base `r` in the table of residues attained at the larger base. -/
@[expose] public def row (m n q : ℕ) (B : List ℕ) (r : ℕ) : ℕ :=
  let table := collect q fun s => 1 <<< (q * (rep n s % q) + (q - Nat.ofDigits s B % q) % q)
  (table >>> (q * (rep m r % q))) % (2 ^ q)

private lemma row_bit {x y m n q : ℕ} (B : List ℕ) (hq : 0 < q)
    (heq : ∑ i ∈ range m, x ^ i = ∑ i ∈ range n, y ^ i) :
    (row m n q B (x % q)).testBit ((q - Nat.ofDigits y B % q) % q) := by
  rw [row, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [Nat.mod_lt _ hq, decide_true, Bool.true_and]
  apply collect_bit (Nat.mod_lt y hq)
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, rep_mod, rep_mod, heq,
    ← Nat.ofDigits_mod y q B]
  simp

/-- Base residues whose row is not empty. -/
@[expose] public def bases (m n : ℕ) (B : List ℕ) (q : ℕ) : ℕ :=
  collect q fun r => if row m n q B r = 0 then 0 else 1 <<< r

public theorem bases_bit {x y m n q : ℕ} (B : List ℕ) (hq : 0 < q)
    (heq : ∑ i ∈ range m, x ^ i = ∑ i ∈ range n, y ^ i) :
    (bases m n B q).testBit (x % q) := by
  have hne : row m n q B (x % q) ≠ 0 := by
    intro h
    have hbit := row_bit B hq heq
    simp [h] at hbit
  apply collect_bit (Nat.mod_lt x hq)
  simp [hne, Nat.one_shiftLeft]

/-- For `v < 2 ^ q` and `r < q`, rotate the `q`-bit mask `v` left by `r` positions. -/
@[expose] public def rotate (q v r : ℕ) : ℕ := ((v <<< r) ||| (v >>> (q - r))) % (2 ^ q)

private lemma rotate_bit {q v r j : ℕ} (hr : r < q) (hj : j < q) (hv : v.testBit j) :
    (rotate q v r).testBit ((r + j) % q) := by
  have hl := Nat.mod_lt (r + j) (show 0 < q by omega)
  simp only [rotate, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, hl, decide_true, Bool.true_and]
  by_cases he : r + j < q
  · rw [Nat.mod_eq_of_lt he]
    simp [hv]
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt he), Nat.mod_eq_of_lt (by omega : r + j - q < q)]
    simp [show q - r + (r + j - q) = j by omega, hv]

/-- Possible shifted differences, obtained by rotating each row before taking their union. -/
@[expose] public def gaps (m n Y : ℕ) (A B : List ℕ) (q : ℕ) : ℕ :=
  collect q fun r => rotate q (row m n q B r) ((Y + Nat.ofDigits r A) % q)

private lemma residue {q a b Y u : ℕ} (hq : 0 < q) (h : u + b = Y + a) :
    u % q = ((Y + a) % q + (q - b % q) % q) % q := by
  rw [← Nat.add_mod, ← h, add_assoc, show b + (q - b % q) = b / q * q + q by
    have ht := Nat.mod_add_div b q
    have := Nat.mod_lt b hq
    rw [mul_comm] at ht
    omega]
  simp [← add_assoc, Nat.add_mul_mod_self_right]

public theorem gaps_bit {x y m n q u Y : ℕ} {A B : List ℕ} (hq : 0 < q)
    (heq : ∑ i ∈ range m, x ^ i = ∑ i ∈ range n, y ^ i)
    (hu : u + Nat.ofDigits y B = Y + Nat.ofDigits x A) :
    (gaps m n Y A B q).testBit (u % q) := by
  apply collect_bit (Nat.mod_lt x hq)
  rw [residue hq hu, show (Y + Nat.ofDigits (x % q) A) % q = (Y + Nat.ofDigits x A) % q from
    (Nat.ofDigits_modEq x q A).symm.add_left Y]
  exact rotate_bit (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (row_bit B hq heq)

/-- Double the number of copies of a `q`-bit mask `s` times. -/
@[expose] public def spread : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | s + 1, q, v => spread s (2 * q) (v ||| (v <<< q))

private lemma spread_bit {v s q i : ℕ} (hq : 0 < q) (hi : i < 2 ^ s * q)
    (h : v.testBit (i % q)) : (spread s q v).testBit i := by
  induction s generalizing q v with
  | zero =>
    rw [pow_zero, one_mul] at hi
    simpa [spread, Nat.mod_eq_of_lt hi] using h
  | succ s ih =>
    rw [spread]
    apply ih (by omega) (by rw [pow_succ, mul_assoc] at hi; exact hi)
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have h₀ : i % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
    have h₁ : i % (2 * q) % q = i % q := Nat.mod_mul_left_mod _ _ _
    by_cases hh : i % (2 * q) < q
    · rw [Nat.mod_eq_of_lt hh] at h₁
      simp [h₁, h]
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt hh),
        Nat.mod_eq_of_lt (by omega : i % (2 * q) - q < q)] at h₁
      simp [h₁, h, le_of_not_gt hh]

/-- Intersect the current candidates with each periodic mask, stopping when none remain. -/
@[expose] public def filter (width : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], v => v
  | q :: qs, v =>
    if v = 0 then 0 else if q = 0 then filter width f qs v else
      filter width f qs (v &&& spread ((width / q).log2 + 1) q (f q))

private lemma filter_bit {i width : ℕ} {f : ℕ → ℕ} (qs : List ℕ) (hi : i < width)
    (hf : ∀ q, 0 < q → (f q).testBit (i % q)) {v : ℕ} (hv : v.testBit i) :
    (filter width f qs v).testBit i := by
  induction qs generalizing v with
  | nil => exact hv
  | cons q qs ih =>
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    rw [filter, ite_eq_right hv']
    split
    · exact ih hv
    next hq =>
      have hpos := Nat.pos_of_ne_zero hq
      apply ih
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hv, spread_bit hpos (hi.trans ((Nat.div_lt_iff_lt_mul hpos).mp Nat.lt_log2_self))
        (hf q hpos)⟩

/-- For `lo ≤ width`, sieve `[lo, width)` with the masks for the positive moduli in `qs`.
If the result is `true`, no `i` in that interval has bit `i % q` set in `f q` for every
positive `q`. A `false` result need not give such a witness. -/
@[expose] public def clear (lo width : ℕ) (f : ℕ → ℕ) (qs : List ℕ) : Bool :=
  filter width f qs (((1 <<< width) - 1) ^^^ ((1 <<< lo) - 1)) == 0

/-- A successful sieve rules out every integer in its interval satisfying the residue tests. -/
public theorem clear_excludes {lo width i : ℕ} {f : ℕ → ℕ} {qs : List ℕ}
    (hc : clear lo width f qs) (hl : lo ≤ i) (hi : i < width)
    (hf : ∀ q, 0 < q → (f q).testBit (i % q)) : False := by
  have h := filter_bit qs hi hf (v := ((1 <<< width) - 1) ^^^ ((1 <<< lo) - 1)) (by
    simp [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, not_lt.mpr hl])
  rw [clear, beq_iff_eq] at hc
  simp [hc] at h

end MetaMathlibExt.Goormaghtigh.Sieve
