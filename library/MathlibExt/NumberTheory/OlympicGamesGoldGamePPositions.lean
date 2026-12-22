/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BeattyOctalGame
public import Mathlib.NumberTheory.Real.GoldenRatio
import MathlibExt.NumberTheory.DiophantineApproximation.ThreeGap
import MathlibExt.NumberTheory.OddFibonacciGoldenRatio
import MathlibExt.NumberTheory.OddFibonacciRepresentation
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# P-positions of the gold game

For the Beatty octal game with ratios `φ` and `1 + φ`, where `φ` is the golden ratio, the empty
heap and the heaps of sizes `F_{2k+1}` with `k ≥ 1` form a stable and absorbing set, so they are
the P-positions. Here `F` denotes the Fibonacci numbers. The heap `F_1 = 1` is not one of them: it
is removed whole, since `1 = ⌊φ⌋`.

## Main results

* `goldGame_pPositions`: the set of the empty heap and the heaps `F_{2k+1}`, `k ≥ 1`, is stable and
  absorbing for the moves of the gold game.

## Implementation notes

The argument adapts the fractional-part argument of
`MathlibExt.NumberTheory.OlympicGamesNumerationSilverGamePPositions`, with `xφ` in place of
`x(√2 - 1)`. Since `1/φ = φ - 1`, a positive integer `x` is a term `⌊kφ⌋` with `k ≥ 1` exactly when
the fractional part of `xφ` exceeds `2 - φ`, and otherwise, by Rayleigh's theorem, it is a term
`⌊k(1 + φ)⌋` with `k ≥ 1`. The fractional part of `F_{2n+1} φ` is `(φ - 1)^{2n+1}`
(`fib_odd_mul_goldenRatio`), and Cassini's identity `F_{2n+1} F_{2n+3} - F_{2n+2}^2 = 1` shows that
it is smaller than the fractional part of `xφ` for every other positive integer `x < F_{2n+3}`.
-/

namespace MetaMathlibExt

open scoped goldenRatio

@[expose] public section

-- A positive integer `x` is a term `⌊kφ⌋` with `k ≥ 1` exactly when the fractional part of `xφ`
-- exceeds `2 - φ`: since `1/φ = φ - 1`, such a `k` lies in `[x(φ - 1), x(φ - 1) + φ - 1)`.
private theorem gold_beatty_iff {x : ℤ} (hx : 0 < x) :
    (∃ k : ℤ, 0 < k ∧ beattySeq φ k = x) ↔ 2 - φ < Int.fract ((x : ℝ) * φ) := by
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hinv : φ⁻¹ = φ - 1 := by rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring
  have hinterval (k : ℤ) : beattySeq φ k = x ↔
      (x : ℝ) * (φ - 1) ≤ k ∧ (k : ℝ) < (x : ℝ) * (φ - 1) + (φ - 1) := by
    rw [beattySeq, Int.floor_eq_iff, ← div_le_iff₀ hφ, ← lt_div_iff₀ hφ,
      div_eq_mul_inv _ φ, div_eq_mul_inv _ φ, hinv, add_mul, one_mul]
  have hfract : Int.fract ((x : ℝ) * φ) = Int.fract ((x : ℝ) * (φ - 1)) := by
    rw [mul_sub, mul_one, Int.fract_sub_intCast]
  have hr : 0 < Int.fract ((x : ℝ) * (φ - 1)) :=
    hfract ▸ Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational hx.ne'
  rw [hfract]
  let t : ℝ := (x : ℝ) * (φ - 1)
  have hpos : 0 < t := mul_pos (by exact_mod_cast hx) (by linarith [Real.one_lt_goldenRatio])
  change (∃ k : ℤ, 0 < k ∧ beattySeq φ k = x) ↔ 2 - φ < Int.fract t
  change 0 < Int.fract t at hr
  rw [← Int.self_sub_floor]
  constructor
  · rintro ⟨k, -, hk⟩
    obtain ⟨hle, hlt⟩ := (hinterval k).mp hk
    change t ≤ (k : ℝ) at hle
    change (k : ℝ) < t + (φ - 1) at hlt
    have hfk : ⌊t⌋ < k := by
      rw [← Int.cast_lt (R := ℝ)]
      linarith only [hr, hle, Int.self_sub_floor t]
    have hfk' : (⌊t⌋ : ℝ) + 1 ≤ k := by exact_mod_cast (Int.add_one_le_iff.mpr hfk)
    linarith only [hfk', hlt]
  · intro h
    refine ⟨⌊t⌋ + 1, by have := Int.floor_nonneg.mpr hpos.le; omega, (hinterval _).mpr ?_⟩
    change t ≤ ((⌊t⌋ + 1 : ℤ) : ℝ) ∧ ((⌊t⌋ + 1 : ℤ) : ℝ) < t + (φ - 1)
    push_cast
    exact ⟨(Int.lt_floor_add_one t).le, by linarith only [h]⟩

-- By Rayleigh's theorem for the complementary ratios `φ` and `1 + φ`, the other positive integers
-- are the terms `⌊k(1 + φ)⌋` with `k ≥ 1`.
private theorem gold_beatty_one_add_iff {x : ℤ} (hx : 0 < x) :
    (∃ k : ℤ, 0 < k ∧ beattySeq (1 + φ) k = x) ↔ Int.fract ((x : ℝ) * φ) ≤ 2 - φ := by
  have hconj : Real.HolderConjugate φ (1 + φ) := by
    refine Real.holderConjugate_iff.mpr ⟨Real.one_lt_goldenRatio, ?_⟩
    have hinv : φ⁻¹ = φ - 1 := by rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring
    have hinv' : (1 + φ)⁻¹ = 2 - φ := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -Real.goldenRatio_sq
    rw [hinv, hinv']
    ring
  have h := (Set.ext_iff.mp
    (Real.goldenRatio_irrational.beattySeq_symmDiff_beattySeq_pos hconj) x).mpr hx
  rw [Set.mem_symmDiff] at h
  change ((∃ k : ℤ, 0 < k ∧ beattySeq φ k = x) ∧ ¬(∃ k : ℤ, 0 < k ∧ beattySeq (1 + φ) k = x)) ∨
    ((∃ k : ℤ, 0 < k ∧ beattySeq (1 + φ) k = x) ∧ ¬(∃ k : ℤ, 0 < k ∧ beattySeq φ k = x)) at h
  rw [gold_beatty_iff hx] at h
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · simp [hb, ha.not_ge]
  · simp [hb, le_of_not_gt ha]

-- The fractional part of `F_{2n+1} φ` is `(φ - 1)^{2n+1}`.
private theorem gold_fract_fib_odd (n : ℕ) :
    Int.fract (((Nat.fib (2 * n + 1) : ℤ) : ℝ) * φ) = (φ - 1) ^ (2 * n + 1) := by
  have h := (fib_odd_mul_goldenRatio n).1
  rw [show (Real.sqrt 5 - 1) / 2 = φ - 1 by ring] at h
  have h0 : 0 < φ - 1 := by linarith [Real.one_lt_goldenRatio]
  have h1 : φ - 1 < 1 := by linarith [Real.goldenRatio_lt_two]
  refine Int.fract_eq_iff.mpr ⟨(pow_pos h0 _).le, pow_lt_one₀ h0.le h1 (by omega),
    Nat.fib (2 * n + 2), ?_⟩
  push_cast
  linear_combination h

-- Among the positive integers `x < F_{2n+3}`, the fractional part of `xφ` is smallest exactly at
-- `x = F_{2n+1}`. By Cassini's identity, `x = a F_{2n+1} + b F_{2n+2}` and
-- `⌊xφ⌋ = a F_{2n+2} + b F_{2n+3}` for integers `a` and `b`, and then the fractional part of `xφ`
-- is `(φ - 1)^{2n+1} (a - b(φ - 1))`.
private theorem gold_fract_fib_odd_lt (n : ℕ) {x : ℤ} (hx : 0 < x)
    (hlt : x < Nat.fib (2 * n + 3)) (hne : x ≠ Nat.fib (2 * n + 1)) :
    Int.fract (((Nat.fib (2 * n + 1) : ℤ) : ℝ) * φ) < Int.fract ((x : ℝ) * φ) := by
  let p : ℤ := Nat.fib (2 * n + 1)
  let q : ℤ := Nat.fib (2 * n + 2)
  let r : ℤ := Nat.fib (2 * n + 3)
  let e : ℝ := (φ - 1) ^ (2 * n + 1)
  rw [gold_fract_fib_odd n]
  change e < Int.fract ((x : ℝ) * φ)
  change x < r at hlt
  change x ≠ p at hne
  have hγ : 0 < φ - 1 := by linarith [Real.one_lt_goldenRatio]
  have he : 0 < e := pow_pos hγ _
  have hp : 0 < p := by
    dsimp only [p]
    exact_mod_cast Nat.fib_pos.mpr (show 0 < 2 * n + 1 by omega)
  have hq : 0 < q := by
    dsimp only [q]
    exact_mod_cast Nat.fib_pos.mpr (show 0 < 2 * n + 2 by omega)
  have hr : r = p + q := by
    have h := Nat.fib_add_two (n := 2 * n + 1)
    dsimp only [p, q, r]
    exact_mod_cast h
  have hpe : (p : ℝ) * φ - q = e := by
    have h := (fib_odd_mul_goldenRatio n).1
    rw [show (Real.sqrt 5 - 1) / 2 = φ - 1 by ring] at h
    dsimp only [p, q, e]
    push_cast
    linear_combination h
  have hqe : (q : ℝ) * φ - r = -e * (φ - 1) := by
    have hrR : (r : ℝ) = p + q := by exact_mod_cast hr
    rw [hrR]
    linear_combination (1 - φ) * hpe + (p : ℝ) * Real.goldenRatio_sq
  -- Cassini's identity gives determinant one.
  have hd : p * r - q * q = 1 := by
    have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((2 * n + 2 : ℕ) : ℤ)
    have e1 : ((2 * n + 2 : ℕ) : ℤ) + 1 = ((2 * n + 3 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((2 * n + 2 : ℕ) : ℤ) - 1 = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.natAbs_natCast,
      (show Even (2 * n + 2) from ⟨n + 1, by ring⟩).neg_one_pow] at h
    dsimp only [p, q, r]
    linear_combination h
  let z : ℤ := ⌊(x : ℝ) * φ⌋
  let a := r * x - q * z
  let b := p * z - q * x
  have hx' : x = a * p + b * q := by
    dsimp only [a, b]
    linear_combination -x * hd
  have hz' : z = a * q + b * r := by
    dsimp only [a, b]
    linear_combination -z * hd
  have herr : Int.fract ((x : ℝ) * φ) = e * (a - b * (φ - 1)) := by
    change (x : ℝ) * φ - z = _
    have hxR := congrArg (fun w : ℤ => (w : ℝ)) hx'
    have hzR := congrArg (fun w : ℤ => (w : ℝ)) hz'
    push_cast at hxR hzR
    linear_combination φ * hxR - hzR + (a : ℝ) * hpe + (b : ℝ) * hqe
  by_contra! hc
  rw [herr] at hc
  have hc' : (a : ℝ) - b * (φ - 1) ≤ 1 := by
    by_contra! h
    have := mul_lt_mul_of_pos_left h he
    linarith only [this, hc]
  have hpos : 0 < Int.fract ((x : ℝ) * φ) :=
    Int.fract_intCast_mul_pos_of_irrational Real.goldenRatio_irrational hx.ne'
  rw [herr, mul_pos_iff_of_pos_left he] at hpos
  have ha : 1 ≤ a := by
    by_contra! ha
    have ha₀ : a ≤ 0 := by omega
    have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha₀
    have hb : b < 0 := by
      have hbγ : (b : ℝ) * (φ - 1) < 0 := by linarith only [haR, hpos]
      exact_mod_cast (neg_of_mul_neg_left hbγ hγ.le)
    exact hx.not_ge (hx' ▸ add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha₀ hp.le)
      (mul_nonpos_of_nonpos_of_nonneg hb.le hq.le))
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb : 0 ≤ b := by
    by_contra! hb
    have hbR : (b : ℝ) < 0 := by exact_mod_cast hb
    linarith only [hc', haR, mul_neg_of_neg_of_pos hbR hγ]
  have hb' : 1 ≤ b := by
    by_contra! hb'
    have heq : b = 0 := by omega
    rw [heq] at hc'
    have ha' : (a : ℝ) ≤ 1 := by simpa using hc'
    have hae : a = 1 := le_antisymm (by exact_mod_cast ha') ha
    exact hne (by simpa only [hae, heq, one_mul, zero_mul, add_zero] using hx')
  have hbound := add_le_add (le_mul_of_one_le_left hp.le ha) (le_mul_of_one_le_left hq.le hb')
  rw [hr] at hlt
  linarith only [hbound, hx', hlt]

/-- **P-positions of the gold game.** Let $\varphi$ be the golden ratio and $F_n$ the Fibonacci
numbers ($F_1 = F_2 = 1$). In the gold game a heap of $n$ tokens may be removed entirely when
$n = \lfloor k\varphi \rfloor$ for some integer $k \ge 1$, and $i$ tokens may be removed from a
heap of $n > i$ tokens, leaving $n - i$, when $i = \lfloor k(1 + \varphi) \rfloor$ for some
integer $k \ge 1$ (the Beatty octal moves for $\varphi$ and $1 + \varphi$). Let $S$ be the set of
natural numbers consisting of $0$ and the $F_{2k+1}$ for $k \ge 1$, that is $0, 2, 5, 13, 34, \dots$
Then $S$ is stable: no move leads from a heap size in $S$ to a heap size in $S$. And $S$ is
absorbing: from every heap size outside $S$ some move leads to a heap size in $S$.

Since every move shrinks the heap, a stable and absorbing set is the set of P-positions, so the
P-positions of the gold game are exactly the heap sizes in $S$.

Source: Michael Fisher, Keith Hazen, and Craig Tennenhouse, *Olympic Games: Three Impartial
Games with Infinite Octal Codes*, INTEGERS 24 (2024), Article G3, Theorem 3. -/
public theorem goldGame_pPositions (P : Set ℕ)
    (hP : ∀ x, x ∈ P ↔ x = 0 ∨ ∃ k, 1 ≤ k ∧ x = Nat.fib (2 * k + 1)) :
    (∀ x y, x ∈ P → beattyOctalMove Real.goldenRatio (1 + Real.goldenRatio) x y → y ∉ P) ∧
      ∀ x, x ∉ P → ∃ y, beattyOctalMove Real.goldenRatio (1 + Real.goldenRatio) x y ∧ y ∈ P := by
  have hzero : 0 ∈ P := (hP 0).mpr (Or.inl rfl)
  have hγ0 : 0 < φ - 1 := by linarith [Real.one_lt_goldenRatio]
  have hγ1 : φ - 1 < 1 := by linarith [Real.goldenRatio_lt_two]
  have hsq : (φ - 1) ^ 2 = 2 - φ := by linear_combination Real.goldenRatio_sq
  constructor
  · intro x y hx hmove hy
    have hyx := beattyOctalMove_lt hmove
    obtain ⟨j, hj, rfl⟩ := ((hP x).mp hx).resolve_left (by omega)
    by_cases hyzero : y = 0
    · -- A heap of size `F_{2j+1}`, `j ≥ 1`, is no term `⌊kφ⌋`, so it cannot be removed whole.
      subst hyzero
      have hxpos : (0 : ℤ) < (Nat.fib (2 * j + 1) : ℕ) := by exact_mod_cast hyx
      have ha := (gold_beatty_iff hxpos).mp (beattyOctalMove_zero_iff.mp hmove).2
      rw [gold_fract_fib_odd j] at ha
      have hle : (φ - 1) ^ (2 * j + 1) ≤ (φ - 1) ^ 2 :=
        pow_le_pow_of_le_one hγ0.le hγ1.le (by omega)
      linarith only [ha, hle, hsq]
    · -- The fractional part of `(F_{2j+1} - F_{2k+1})φ` wraps around and exceeds `2 - φ`, so the
      -- number of tokens removed is no term `⌊k(1 + φ)⌋`.
      obtain ⟨k, hk, rfl⟩ := ((hP y).mp hy).resolve_left hyzero
      have hypos : 0 < Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
      have hb := ((beattyOctalMove_pos_iff hypos).mp hmove).2
      rw [Nat.cast_sub hyx.le] at hb
      have hsub : (0 : ℤ) < (Nat.fib (2 * j + 1) : ℤ) - Nat.fib (2 * k + 1) := by omega
      have hble := (gold_beatty_one_add_iff hsub).mp hb
      have hmono : Nat.fib (2 * j + 1) ≤ Nat.fib (2 * j + 3) := Nat.fib_mono (by omega)
      have hxy := gold_fract_fib_odd_lt j (x := (Nat.fib (2 * k + 1) : ℤ))
        (by exact_mod_cast hypos) (by omega) (by exact_mod_cast hyx.ne)
      have hwrap : Int.fract ((((Nat.fib (2 * j + 1) : ℤ) - Nat.fib (2 * k + 1) : ℤ) : ℝ) * φ) =
          1 + Int.fract (((Nat.fib (2 * j + 1) : ℤ) : ℝ) * φ) -
            Int.fract (((Nat.fib (2 * k + 1) : ℤ) : ℝ) * φ) := by
        rw [Int.cast_sub, sub_mul]
        exact Int.fract_sub_eq_one_add_sub_of_lt hxy
      rw [hwrap, gold_fract_fib_odd j, gold_fract_fib_odd k] at hble
      have hle : (φ - 1) ^ (2 * k + 1) ≤ φ - 1 := by
        simpa using pow_le_pow_of_le_one hγ0.le hγ1.le (show 1 ≤ 2 * k + 1 by omega)
      have hpos : 0 < (φ - 1) ^ (2 * j + 1) := pow_pos hγ0 _
      linarith only [hble, hle, hpos]
  · intro x hx
    have hxne : x ≠ 0 := fun h => hx (h.symm ▸ hzero)
    have hxpos : 0 < (x : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hxne
    by_cases ha : 2 - φ < Int.fract (((x : ℤ) : ℝ) * φ)
    · -- A term `⌊kφ⌋` is removed whole.
      exact ⟨0, beattyOctalMove_zero_iff.mpr ⟨Nat.pos_of_ne_zero hxne,
        (gold_beatty_iff hxpos).mpr ha⟩, hzero⟩
    · obtain ⟨n, _, hl, hu, -⟩ := exists_odd_fib_representation (Nat.pos_of_ne_zero hxne)
      rcases n with _ | n
      · -- The heap of size `1 = ⌊φ⌋` is a term `⌊kφ⌋`.
        have h1 : Nat.fib (2 * 0 + 1) = 1 := rfl
        have h3 : Nat.fib (2 * 0 + 3) = 2 := rfl
        have hx1 : x = 1 := by omega
        subst hx1
        refine (ha ((gold_beatty_iff hxpos).mp ⟨1, one_pos, ?_⟩)).elim
        rw [beattySeq, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
      · -- Otherwise `F_{2m+1} ≤ x < F_{2m+3}` with `m ≥ 1`: remove `x - F_{2m+1}` tokens, a term
        -- `⌊k(1 + φ)⌋`.
        have hzP : Nat.fib (2 * (n + 1) + 1) ∈ P := (hP _).mpr (Or.inr ⟨n + 1, by omega, rfl⟩)
        have hzx : Nat.fib (2 * (n + 1) + 1) < x := lt_of_le_of_ne hl (fun h => hx (h ▸ hzP))
        have hzpos : 0 < Nat.fib (2 * (n + 1) + 1) := Nat.fib_pos.mpr (by omega)
        refine ⟨Nat.fib (2 * (n + 1) + 1), (beattyOctalMove_pos_iff hzpos).mpr ⟨hzx, ?_⟩, hzP⟩
        rw [Nat.cast_sub hzx.le]
        have hsub : (0 : ℤ) < (x : ℤ) - Nat.fib (2 * (n + 1) + 1) := by omega
        apply (gold_beatty_one_add_iff hsub).mpr
        have hlt := gold_fract_fib_odd_lt (n + 1) hxpos (by exact_mod_cast hu)
          (by exact_mod_cast hzx.ne')
        have hfrac : Int.fract ((((x : ℤ) - Nat.fib (2 * (n + 1) + 1) : ℤ) : ℝ) * φ) =
            Int.fract (((x : ℤ) : ℝ) * φ) -
              Int.fract (((Nat.fib (2 * (n + 1) + 1) : ℤ) : ℝ) * φ) := by
          rw [Int.cast_sub, sub_mul]
          exact Int.fract_sub_eq_sub_of_le hlt.le
        rw [hfrac]
        have hz0 := Int.fract_nonneg (((Nat.fib (2 * (n + 1) + 1) : ℤ) : ℝ) * φ)
        linarith only [le_of_not_gt ha, hz0]

end

end MetaMathlibExt
