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

-- The canonical representative of `s` differs from `s` by a multiple of `q`, which shifts the
-- rounded value by a multiple of `2^d`.
private theorem compress_intCast {q d : ℕ} [NeZero q] (s : ℤ) :
    (coefficientCompression q d).1 (s : ZMod q) =
      (round ((2 : ℚ) ^ d * s / q) : ZMod (2 ^ d)) := by
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hv : (((s : ZMod q).val : ℕ) : ℚ) = ((s % (q : ℤ) : ℤ) : ℚ) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  have key : (2 : ℚ) ^ d * (s : ZMod q).val / q =
      2 ^ d * s / q - ((((2 ^ d : ℕ) : ℤ) * (s / (q : ℤ)) : ℤ) : ℚ) := by
    rw [hv, Int.emod_def]; push_cast; field_simp
  rw [compress_eq_of_mem_Ico (k := round ((2 : ℚ) ^ d * s / q) - ((2 ^ d : ℕ) : ℤ) * (s / q))
      (by rw [key, ← round_eq_iff, round_sub_intCast]),
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]

-- The same for decompression, with the roles of `q` and `2^d` exchanged.
private theorem decompress_intCast {q d : ℕ} [NeZero q] (k : ℤ) :
    (coefficientCompression q d).2 (k : ZMod (2 ^ d)) =
      (round ((q : ℚ) * k / 2 ^ d) : ZMod q) := by
  have hv : (((k : ZMod (2 ^ d)).val : ℕ) : ℚ) = ((k % ((2 ^ d : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [← ZMod.val_intCast]; push_cast; rfl
  have key : (q : ℚ) * (k : ZMod (2 ^ d)).val / 2 ^ d =
      q * k / 2 ^ d - (((q : ℤ) * (k / ((2 ^ d : ℕ) : ℤ)) : ℤ) : ℚ) := by
    rw [hv, Int.emod_def]; push_cast; field_simp
  rw [decompress_eq_of_mem_Ico (k := round ((q : ℚ) * k / 2 ^ d) - (q : ℤ) * (k / (2 ^ d : ℕ)))
      (by rw [key, ← round_eq_iff, round_sub_intCast]),
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]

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
  have hP : (0 : ℚ) < 2 ^ d := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hlt y
    have hlt' : (2 : ℚ) ^ d < q := by exact_mod_cast hlt
    set k : ℕ := y.val with hk
    set m : ℤ := round ((q : ℚ) * k / 2 ^ d) with hm
    have hD : (coefficientCompression q d).2 y = (m : ZMod q) :=
      decompress_eq_of_mem_Ico (round_eq_iff.mp hm.symm)
    rw [hD, compress_intCast]
    -- `m` is within `1/2` of `q k / 2^d`, so `2^d m / q` is within `2^d / (2q) < 1/2` of `k`.
    have h1 := abs_sub_round ((q : ℚ) * k / 2 ^ d)
    rw [← hm] at h1
    have e1 : (q : ℚ) * k - 2 ^ d * m = 2 ^ d * ((q : ℚ) * k / 2 ^ d - m) := by
      field_simp
    have b1 : |(q : ℚ) * k - 2 ^ d * m| ≤ 2 ^ d / 2 := by
      rw [e1, abs_mul, abs_of_pos hP]
      calc (2 : ℚ) ^ d * |(q : ℚ) * k / 2 ^ d - m| ≤ 2 ^ d * (1 / 2) :=
            mul_le_mul_of_nonneg_left h1 hP.le
        _ = 2 ^ d / 2 := by ring
    obtain ⟨b1l, b1u⟩ := abs_le.mp b1
    have hr : round ((2 : ℚ) ^ d * m / q) = (k : ℤ) := by
      rw [round_eq_iff, Set.mem_Ico, le_div_iff₀ hq0, div_lt_iff₀ hq0]
      push_cast
      constructor <;> linarith
    rw [hr, Int.cast_natCast, hk, ZMod.natCast_zmod_val]
  · intro x
    set a : ℕ := x.val with ha
    set k : ℤ := round ((2 : ℚ) ^ d * a / q) with hk
    have hC : (coefficientCompression q d).1 x = (k : ZMod (2 ^ d)) :=
      compress_eq_of_mem_Ico (round_eq_iff.mp hk.symm)
    rw [hC, decompress_intCast]
    set m : ℤ := round ((q : ℚ) * k / 2 ^ d) with hm
    have hx : x = ((a : ℤ) : ZMod q) := by rw [Int.cast_natCast, ha, ZMod.natCast_zmod_val]
    have hsub : (m : ZMod q) - x = ((m - a : ℤ) : ZMod q) := by rw [Int.cast_sub, ← hx]
    rw [hsub]
    -- The centered representative is the representative of least absolute value.
    have hmin : |(((m - a : ℤ) : ZMod q)).valMinAbs| ≤ |m - a| := by
      have := ZMod.natAbs_min_of_le_div_two q _ (m - a) (ZMod.coe_valMinAbs _)
        (ZMod.natAbs_valMinAbs_le _)
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast this
    refine hmin.trans ?_
    -- `|m - a| ≤ 1/2 + q / 2^(d+1)`: decompression rounds by at most `1/2`, and compression by at
    -- most `1/2`, which decompression scales by `q / 2^d`.
    rw [round_eq, Int.le_floor]
    push_cast
    have h1 := abs_sub_round ((q : ℚ) * k / 2 ^ d)
    rw [← hm] at h1
    have h2 := abs_sub_round ((2 : ℚ) ^ d * a / q)
    rw [← hk] at h2
    have hc : (0 : ℚ) < q / 2 ^ d := div_pos hq0 hP
    set A : ℚ := (q : ℚ) * k / 2 ^ d - m with hA
    set C : ℚ := (q : ℚ) / 2 ^ d * ((2 : ℚ) ^ d * a / q - k) with hC'
    have hCb : |C| ≤ (q : ℚ) / 2 ^ d * (1 / 2) := by
      rw [hC', abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left h2 hc.le
    have e : (m : ℚ) - a = -A - C := by
      rw [hA, hC']; field_simp; ring
    have hhalf : (q : ℚ) / 2 ^ (d + 1) = (q : ℚ) / 2 ^ d * (1 / 2) := by
      rw [pow_succ]; field_simp
    rw [e, hhalf]
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1
    obtain ⟨hCl, hCu⟩ := abs_le.mp hCb
    rw [abs_le]
    constructor <;> linarith
  · intro w hw μ
    set c : ℤ := w.valMinAbs
    have hwc : w = (c : ZMod q) := (ZMod.coe_valMinAbs w).symm
    set v : ℕ := μ.val with hv
    set h : ℤ := round ((q : ℚ) * v / (2 : ℚ) ^ 1) with hh
    have hD : (coefficientCompression q 1).2 μ = (h : ZMod q) :=
      decompress_eq_of_mem_Ico (round_eq_iff.mp hh.symm)
    rw [hD, hwc, ← Int.cast_add, compress_intCast]
    -- `2 (h + c) / q` is within `(1 + 2 |c|) / q < 1/2` of the bit `v`.
    have h1 := abs_sub_round ((q : ℚ) * v / (2 : ℚ) ^ 1)
    rw [← hh] at h1
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1
    have hw' : (4 : ℚ) * |(c : ℚ)| + 2 < q := by exact_mod_cast hw
    have hcl : -|(c : ℚ)| ≤ c := neg_abs_le _
    have hcu : (c : ℚ) ≤ |(c : ℚ)| := le_abs_self _
    have hr : round ((2 : ℚ) ^ 1 * ((h + c : ℤ) : ℚ) / q) = (v : ℤ) := by
      rw [round_eq_iff, Set.mem_Ico, le_div_iff₀ hq0, div_lt_iff₀ hq0]
      push_cast
      constructor <;> linarith
    rw [hr, Int.cast_natCast, hv, ZMod.natCast_zmod_val]

end Cslib.Crypto.PublicKey.MLKEM
