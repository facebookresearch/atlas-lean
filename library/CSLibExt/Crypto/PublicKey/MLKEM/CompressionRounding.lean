/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.MLKEM.Compression
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rounding properties of ML-KEM compression

For every nonzero modulus `q` and every width `d`, we bound how far the scalar maps
`coefficientCompression q d` move a residue:

* decompressing and then compressing gives back every residue modulo `2^d` when `2^d < q`;
* compressing and then decompressing moves a residue modulo `q` by at most the nearest integer
  to `q / 2^(d+1)`, measured by the absolute value of the centered representative
  (`ZMod.valMinAbs`) of the difference;
* at width one, compressing the decompression of a bit plus a residue `w` with
  `4 * |w.valMinAbs| + 2 < q` gives back the bit.

Both maps round a rational number to the nearest integer, so each property comes from the bound
`|t - round t| ≤ 1/2`, used once or twice. The proofs first show that, on the residue of any
integer, both maps may round with that integer in place of the least nonnegative representative.

## References

* [National Institute of Standards and Technology, *Module-Lattice-Based Key-Encapsulation
  Mechanism Standard* (§2.3, p. 6; §4.2.1, Eqs. (4.7)–(4.8), p. 21)][nist2024fips203]
-/

public section

namespace Cslib.Crypto.PublicKey.MLKEM

/-- Let $n > 0$ and $m$ be natural numbers. Replacing an integer $s$ by its least nonnegative
residue modulo $n$ changes the nearest integer to $ms/n$ (ties rounded up) by a multiple of $m$. -/
private lemma round_val_intCast {n : ℕ} [hn : NeZero n] (m : ℕ) (s : ℤ) :
    (round ((m : ℚ) * (s : ZMod n).val / n) : ZMod m) =
      (round ((m : ℚ) * s / n) : ZMod m) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.out
  have key : (m : ℚ) * (s : ZMod n).val / n =
      m * s / n - (((m : ℤ) * (s / n) : ℤ) : ℚ) := by
    rw [← Int.cast_natCast (s : ZMod n).val, ZMod.val_intCast, Int.emod_def]
    push_cast
    field_simp
  rw [key, round_sub_intCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, sub_zero]

/-- **Rounding properties of ML-KEM compression.** Let $q \ge 1$ and $d \ge 0$ be natural
numbers. For a natural number $m \ge 1$, let $\mathbb{Z}_m$ be the ring of integers modulo $m$.
For a rational number $t$, let $\lceil t \rfloor = \lfloor t + 1/2 \rfloor$ be the integer
nearest to $t$, with ties rounded up. For each natural number $k$, let
$\mathrm{Compress}_k : \mathbb{Z}_q \to \mathbb{Z}_{2^k}$ and
$\mathrm{Decompress}_k : \mathbb{Z}_{2^k} \to \mathbb{Z}_q$ be the ML-KEM compression and
decompression maps of width $k$: $\mathrm{Compress}_k(x)$ is the residue modulo $2^k$
of $\lceil 2^k x / q \rfloor$, and $\mathrm{Decompress}_k(y)$ is the residue modulo $q$ of
$\lceil q y / 2^k \rfloor$, where $x$ and $y$ stand for their least nonnegative representatives.
For $a \in \mathbb{Z}_q$, let $\langle a \rangle$ be the centered representative of $a$: the
integer in the interval $(-q/2, q/2]$ that is congruent to $a$ modulo $q$. Then:

(i) if $2^d < q$, then $\mathrm{Compress}_d(\mathrm{Decompress}_d(y)) = y$ for every
$y \in \mathbb{Z}_{2^d}$;

(ii) every $x \in \mathbb{Z}_q$ satisfies
$\lvert \langle \mathrm{Decompress}_d(\mathrm{Compress}_d(x)) - x \rangle \rvert
\le \lceil q / 2^{d+1} \rfloor$;

(iii) for every $w \in \mathbb{Z}_q$ with $4 \lvert \langle w \rangle \rvert + 2 < q$ and each of
the two elements $\mu$ of $\mathbb{Z}_2 = \{0, 1\}$,
$\mathrm{Compress}_1(\mathrm{Decompress}_1(\mu) + w) = \mu$.

Source: derived here, after [National Institute of Standards and Technology,
*Module-Lattice-Based Key-Encapsulation Mechanism Standard* (§2.3, p. 6, and §4.2.1,
Eqs. (4.7)–(4.8), p. 21)][nist2024fips203], which defines the two maps for $q = 3329$ and
$d < 12$ and states (i) for those parameters (§4.2.1, p. 21). -/
theorem coefficientCompression_rounding (q d : ℕ) [NeZero q] :
    (2 ^ d < q → ∀ y : ZMod (2 ^ d),
      (coefficientCompression q d).1 ((coefficientCompression q d).2 y) = y) ∧
    (∀ x : ZMod q,
      |((coefficientCompression q d).2 ((coefficientCompression q d).1 x) - x).valMinAbs| ≤
        round ((q : ℚ) / 2 ^ (d + 1))) ∧
    (∀ w : ZMod q, 4 * |w.valMinAbs| + 2 < q → ∀ μ : ZMod (2 ^ 1),
      (coefficientCompression q 1).1 ((coefficientCompression q 1).2 μ + w) = μ) := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have roundDiv {a b : ℚ} {k : ℤ} (hb : 0 < b) :
      round (a / b) = k ↔ ((k : ℚ) - 1 / 2) * b ≤ a ∧ a < (k + 1 / 2) * b := by
    rw [round_eq_iff, Set.mem_Ico, le_div_iff₀ hb, div_lt_iff₀ hb]
  -- The shift `c` and the decompression error together cost at most `|c| + 1/2` units.
  have roundTrip (e : ℕ) (c : ℤ) (hc : (2 : ℚ) ^ e * (2 * |(c : ℚ)| + 1) < q)
      (y : ZMod (2 ^ e)) :
      (coefficientCompression q e).1 ((coefficientCompression q e).2 y + (c : ZMod q)) = y := by
    set m : ℤ := round ((q : ℚ) * y.val / 2 ^ e) with hm
    have hP : (0 : ℚ) < 2 ^ e := by positivity
    obtain ⟨hl, hu⟩ := (roundDiv hP).mp hm.symm
    have hr : round ((2 : ℚ) ^ e * ((m + c : ℤ) : ℚ) / q) = (y.val : ℤ) := by
      rw [roundDiv hq0]
      push_cast
      constructor <;> linarith only [hl, hu, hc,
        mul_le_mul_of_nonneg_left (neg_abs_le (c : ℚ)) hP.le,
        mul_le_mul_of_nonneg_left (le_abs_self (c : ℚ)) hP.le]
    have h := round_val_intCast (n := q) (2 ^ e) (m + c)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    rw [decompress_eq_of_mem_Ico (round_eq_iff.mp hm.symm), ← Int.cast_add,
      compress_eq_of_mem_Ico (round_eq_iff.mp rfl), h, hr, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt y
    have hlt' : (2 : ℚ) ^ d < q := by exact_mod_cast hlt
    simpa using roundTrip d 0 (by simpa using hlt') y
  · intro x
    set k : ℤ := round ((2 : ℚ) ^ d * x.val / q) with hk
    have h := round_val_intCast (n := 2 ^ d) q k
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    rw [compress_eq_of_mem_Ico (round_eq_iff.mp hk.symm),
      decompress_eq_of_mem_Ico (round_eq_iff.mp rfl), h]
    set m : ℤ := round ((q : ℚ) * k / 2 ^ d) with hm
    -- The centered representative is the representative of least absolute value.
    have hsub : (m : ZMod q) - x = ((m - x.val : ℤ) : ZMod q) := by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hsub]
    refine le_trans (b := |m - x.val|) ?_ ?_
    · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast ZMod.natAbs_min_of_le_div_two q _ (m - x.val) (ZMod.coe_valMinAbs _)
        (ZMod.natAbs_valMinAbs_le _)
    -- At scale `2^d` the two rounding errors contribute at most `q/2` and `2^d/2`.
    have hP : (0 : ℚ) < 2 ^ d := by positivity
    obtain ⟨hkl, hku⟩ := (roundDiv hq0).mp hk.symm
    obtain ⟨hml, hmu⟩ := (roundDiv hP).mp hm.symm
    rw [round_eq, Int.le_floor, pow_succ]
    push_cast
    rw [abs_le]
    constructor <;> field_simp <;> linarith only [hkl, hku, hml, hmu]
  · intro w hw μ
    have hw' : (4 : ℚ) * |(w.valMinAbs : ℚ)| + 2 < q := by exact_mod_cast hw
    simpa only [ZMod.coe_valMinAbs] using roundTrip 1 w.valMinAbs (by linarith only [hw']) μ

end Cslib.Crypto.PublicKey.MLKEM
