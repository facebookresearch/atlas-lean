/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.AdmissibleFinsetSmallPrimes
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.Chebyshev

/-!
# Admissible tuples for Maynard's theorems

A finite set `H` of integers is admissible (`MetaMathlibExt.IsAdmissibleFinset`) when for every
prime `p` some residue class modulo `p` contains no element of `H`. This file supplies the three
facts about admissible sets used in J. Maynard, *Small gaps between primes*, Ann. of Math. 181
(2015), 383-413 (arXiv:1311.4600v3):

* `isAdmissibleFinset_engelsmaTuple`: Engelsma's admissible 105-tuple of diameter 600. Maynard uses
  it for `lim inf (p_{n+1} - p_n) ≤ 600` (Theorem 1.3, unconditional) and, under the
  Elliott–Halberstam conjecture, for `lim inf (p_{n+2} - p_n) ≤ 600` (Theorem 1.4); here it serves
  the latter. The admissibility check is done by the kernel (`decide +kernel`), over the 104
  moduli `2 ≤ m ≤ 105`.
* `exists_admissible_card_eq_le_mul_log`: for every `k ≥ 2` there is an admissible set of `k`
  natural numbers, all at most `C k log k` (Maynard, proof of Theorem 1.1, which takes the `k`
  primes following `k`).
* `exists_large_subset_admissible`: every finite set `A` of integers has a subset `A'` with
  `#A' ≥ c #A` (with `c > 0` depending only on `k`) all of whose subsets of size at most `k` are
  admissible, the step of the proof of Maynard's Theorem 1.2 that passes to such a subset. The
  proof here, with `c = 1/k!` and the most popular residue class modulo `k!`, is derived here;
  Maynard instead removes, for each prime `p ≤ k`, the elements in the least populated residue
  class modulo `p`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSmallGaps

open MetaMathlibExt

/-- **Engelsma's admissible 105-tuple of diameter 600.** The 105 natural numbers
`0 = h₁ < h₂ < ⋯ < h₁₀₅ = 600` found by Thomas Engelsma, the admissible 105-tuple of Maynard's
*Small gaps between primes*. Maynard applies his sieve to this tuple to show that
`p_{n+1} - p_n ≤ 600` for infinitely many `n` (Theorem 1.3) and, under the Elliott–Halberstam
conjecture, that `p_{n+2} - p_n ≤ 600` for infinitely many `n` (Theorem 1.4).

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Section 4 (proofs of Theorems 1.3 and 1.4) and
footnote 2, which lists the tuple. -/
def engelsmaTuple : Finset ℕ :=
  List.toFinset
    [0, 10, 12, 24, 28, 30, 34, 42, 48, 52, 54, 64, 70, 72, 78, 82, 90, 94, 100, 112, 114, 118,
      120, 124, 132, 138, 148, 154, 168, 174, 178, 180, 184, 190, 192, 202, 204, 208, 220, 222,
      232, 234, 250, 252, 258, 262, 264, 268, 280, 288, 294, 300, 310, 322, 324, 328, 330, 334,
      342, 352, 358, 360, 364, 372, 378, 384, 390, 394, 400, 402, 408, 412, 418, 420, 430, 432,
      442, 444, 450, 454, 462, 468, 472, 478, 484, 490, 492, 498, 504, 510, 528, 532, 534, 538,
      544, 558, 562, 570, 574, 580, 582, 588, 594, 598, 600]

/-- **Engelsma's tuple has 105 elements:** `engelsmaTuple.card = 105`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Section 4 (`k = 105` in the proof of Theorem 1.3)
and footnote 2; checked here by the kernel. -/
theorem card_engelsmaTuple : engelsmaTuple.card = 105 := by
  decide +kernel

/-- **Engelsma's tuple lies in `[0, 600]`.** Every element of `engelsmaTuple` is at most `600`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Section 4 (`0 ≤ h₁ < ⋯ < h₁₀₅` with
`h₁₀₅ - h₁ = 600`, proof of Theorem 1.3) and footnote 2; checked here by the kernel. -/
theorem le_600_of_mem_engelsmaTuple : ∀ h ∈ engelsmaTuple, h ≤ 600 := by
  decide +kernel

/-- For every modulus `2 ≤ m ≤ 105`, some residue class modulo `m` contains no element of
Engelsma's tuple. Checked by the kernel. -/
private lemma engelsmaTuple_misses_mod :
    ∀ m ∈ Finset.Icc 2 105, ∃ r ∈ Finset.range m, ∀ h ∈ engelsmaTuple, h % m ≠ r := by
  decide +kernel

/-- **Engelsma's tuple is admissible.** For every prime `p`, some residue class modulo `p` contains
no element of `engelsmaTuple`. Only the primes `p ≤ 105` need checking
(`isAdmissibleFinset_iff_forall_prime_le_card`).

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Section 4 (proofs of Theorems 1.3 and 1.4) and
footnote 2; the admissibility check is done here by the kernel. -/
theorem isAdmissibleFinset_engelsmaTuple :
    MetaMathlibExt.IsAdmissibleFinset (engelsmaTuple.image fun h : ℕ => (h : ℤ)) := by
  rw [isAdmissibleFinset_iff_forall_prime_le_card]
  intro p hp hpcard
  have hp105 : p ≤ 105 := hpcard.trans (Finset.card_image_le.trans card_engelsmaTuple.le)
  obtain ⟨r, hr, hmiss⟩ := engelsmaTuple_misses_mod p (Finset.mem_Icc.2 ⟨hp.two_le, hp105⟩)
  rw [Finset.mem_range] at hr
  refine ⟨r, fun z hz heq => ?_⟩
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hz
  rw [Int.cast_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr] at heq
  exact hmiss h hh heq

/-- A set of at most `k` primes, each larger than `k`, is admissible: modulo a prime `p ≤ k` none
of them is `0`, and primes `p > k` are automatic. -/
private lemma isAdmissibleFinset_of_prime_gt {k : ℕ} {H : Finset ℕ} (hcard : H.card ≤ k)
    (hH : ∀ q ∈ H, q.Prime ∧ k < q) :
    IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) := by
  rw [isAdmissibleFinset_iff_forall_prime_le_card]
  intro p hp hpcard
  refine ⟨0, fun z hz heq => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
  rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at heq
  obtain ⟨hqp, hkq⟩ := hH q hq
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hqp).1 heq
  have := (hpcard.trans Finset.card_image_le).trans hcard
  omega

/-- Chebyshev's lower bound `π(n) ≥ n log 2 / log n` gives `2k` primes up to
`16 k (⌊log₂ k⌋ + 1)`. -/
private lemma two_mul_le_primeCounting {k : ℕ} (hk : 2 ≤ k) :
    2 * k ≤ Nat.primeCounting (16 * k * (Nat.log 2 k + 1)) := by
  set L := Nat.log 2 k
  set N := 16 * k * (L + 1) with hN
  have hN4 : 4 ≤ N := by
    have : 1 ≤ L + 1 := Nat.le_add_left 1 L
    have : 16 * 2 * 1 ≤ 16 * k * (L + 1) := Nat.mul_le_mul (by omega) this
    omega
  have hkpow : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hLpow : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hNpow : N ≤ 2 ^ (2 * L + 5) := by
    calc N = 16 * k * (L + 1) := rfl
      _ ≤ 16 * 2 ^ (L + 1) * 2 ^ L := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hkpow.le) hLpow
      _ = 2 ^ (2 * L + 5) := by ring
  have hcheb := Chebyshev.pi_ge_of_four_le hN4
  have hlogNpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN : Real.log N ≤ (2 * L + 5 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hNpow)
  rw [div_le_iff₀ hlogNpos] at hcheb
  have h1 : (N : ℝ) * Real.log 2 ≤ (Nat.primeCounting N * (2 * L + 5) : ℕ) * Real.log 2 := by
    calc (N : ℝ) * Real.log 2 ≤ Nat.primeCounting N * Real.log N := hcheb
      _ ≤ Nat.primeCounting N * ((2 * L + 5 : ℕ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have h2 : N ≤ Nat.primeCounting N * (2 * L + 5) := by
    exact_mod_cast le_of_mul_le_mul_right h1 (Real.log_pos one_lt_two)
  by_contra hlt
  push Not at hlt
  have h3 : (Nat.primeCounting N + 1) * (2 * L + 5) ≤ 2 * k * (2 * L + 5) :=
    Nat.mul_le_mul_right _ hlt
  have h4 : 2 * k * (2 * L + 5) < N := by
    rw [hN]
    nlinarith
  nlinarith

/-- **Admissible `k`-sets of size `O(k log k)`.** There is a constant `C > 0` such that for every
`k ≥ 2` some admissible set of `k` natural numbers lies in `[0, C k log k]`. Following Maynard's
proof of Theorem 1.1, one takes `k` primes larger than `k`: none is divisible by a prime `p ≤ k`,
and primes `p > k` are automatic; by Chebyshev's bound `π(x) ≫ x / log x` such primes exist below
`C k log k`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Section 4, proof of Theorem 1.1, which takes the first
`k` primes greater than `k`; the explicit constant is derived here. -/
theorem exists_admissible_card_eq_le_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∃ H : Finset ℕ, H.card = k ∧
      MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) ∧
      ∀ h ∈ H, (h : ℝ) ≤ C * k * Real.log k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨32 / Real.log 2, by positivity, fun k hk => ?_⟩
  set L := Nat.log 2 k with hL
  set N := 16 * k * (L + 1) with hN
  set P := (Nat.primesLE N).filter (k < ·) with hP
  have hcardP : k ≤ P.card := by
    have hsplit : P.card + ((Nat.primesLE N).filter fun p => ¬ k < p).card =
        (Nat.primesLE N).card :=
      Finset.card_filter_add_card_filter_not _
    have hsmall : ((Nat.primesLE N).filter fun p => ¬ k < p).card ≤ k := by
      calc ((Nat.primesLE N).filter fun p => ¬ k < p).card ≤ (Finset.Icc 1 k).card := by
            refine Finset.card_le_card fun p hp => ?_
            rw [Finset.mem_filter, Nat.mem_primesLE] at hp
            have := hp.1.2.one_lt
            rw [Finset.mem_Icc]
            omega
        _ = k := by simp
    have hpi : 2 * k ≤ (Nat.primesLE N).card := by
      rw [Nat.primesLE_card_eq_primeCounting]
      exact two_mul_le_primeCounting hk
    omega
  obtain ⟨H, hHP, hHcard⟩ := Finset.exists_subset_card_eq hcardP
  have hmemH : ∀ q ∈ H, q.Prime ∧ k < q ∧ q ≤ N := fun q hq => by
    have := hHP hq
    rw [hP, Finset.mem_filter, Nat.mem_primesLE] at this
    exact ⟨this.1.2, this.2, this.1.1⟩
  refine ⟨H, hHcard, isAdmissibleFinset_of_prime_gt hHcard.le
    fun q hq => ⟨(hmemH q hq).1, (hmemH q hq).2.1⟩, fun q hq => ?_⟩
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast (hmemH q hq).2.2
  have hN' : N ≤ 32 * k * L := by
    rw [hN]
    nlinarith
  have hN'' : (N : ℝ) ≤ 32 * k * L := by exact_mod_cast hN'
  calc (q : ℝ) ≤ 32 * k * L := hqN.trans hN''
    _ = 32 / Real.log 2 * k * (L * Real.log 2) := by field_simp
    _ ≤ 32 / Real.log 2 * k * Real.log k :=
      mul_le_mul_of_nonneg_left hLlog (by positivity)

/-- **Large subsets all of whose small subsets are admissible.** For every `k` there is `c > 0`
such that every finite set `A` of integers contains a subset `A'` with `#A' ≥ c #A` all of whose
subsets of at most `k` elements are admissible. This is the step of Maynard's proof of
Theorem 1.2 that passes to such a subset. Here `c = 1 / k!`: the most popular residue class of `A`
modulo `k!` has at least `#A / k!` elements, and it lies in a single class modulo every prime
`p ≤ k`, so it misses the next class; primes `p > k` are automatic for sets of at most `k`
elements.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Section 4, proof of Theorem 1.2; the construction is
derived here and differs from Maynard's, which removes, for each prime `p ≤ k`, the
elements of the least populated residue class modulo `p`. -/
theorem exists_large_subset_admissible (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, ∃ A' ⊆ A, c * A.card ≤ A'.card ∧
      ∀ S ⊆ A', S.card ≤ k → MetaMathlibExt.IsAdmissibleFinset S := by
  set M := k.factorial with hM
  have hMpos : 0 < M := Nat.factorial_pos k
  have : NeZero M := ⟨hMpos.ne'⟩
  refine ⟨1 / M, by positivity, fun A => ?_⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A) (t := (Finset.univ : Finset (ZMod M))) (f := fun a : ℤ => (a : ZMod M))
    (b := (1 / M : ℝ) * A.card) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by
      rw [Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
      rfl)
  refine ⟨A.filter fun x => (x : ZMod M) = y, Finset.filter_subset _ _, hy, fun S hS hSk => ?_⟩
  rw [isAdmissibleFinset_iff_forall_prime_le_card]
  intro p hp hpS
  have := Fact.mk hp
  have hpM : p ∣ M := Nat.dvd_factorial hp.pos (hpS.trans hSk)
  refine ⟨ZMod.castHom hpM (ZMod p) y + 1, fun x hx heq => ?_⟩
  have hxy : (x : ZMod M) = y := (Finset.mem_filter.1 (hS hx)).2
  have hcast : (x : ZMod p) = ZMod.castHom hpM (ZMod p) y := by
    rw [← hxy, map_intCast]
  rw [hcast] at heq
  exact one_ne_zero (add_eq_left.1 heq.symm)

end MathlibExt.NumberTheory.MaynardSmallGaps
