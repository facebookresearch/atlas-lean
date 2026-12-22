/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DelannoyHarmonicCongruence

/-!
# The Skula–Dobson–Ichimura congruence

For an odd prime `p` and a positive integer `N` not divisible by `p`, the sum of reciprocals
in the even-numbered subintervals of `(0, p/2)` at level `2N` is `-(N+1)` times the Fermat
quotient of `2` modulo `p`. Multiplication by `N` permutes the nonzero residues, and reflection
about `p/2` exchanges the two halves. A binomial expansion at `1 + 1` gives Eisenstein's
half-harmonic congruence. The intervals may be empty: there is no restriction that `N < p`.

## References

* Shin-ichiro Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
  Level N*, INTEGERS 24 (2024), Article A22, pp. 1–14, Theorem 3.
* Ladislav Skula, *A note on some relations among special sums of reciprocals modulo p*,
  Mathematica Slovaca 58 (2008), pp. 5–10, Corollary 2.4.
* John Blythe Dobson, *On Lerch’s formula for the Fermat quotient*, arXiv:1103.3907v6 (2017),
  Theorem 2, equation (50a), with the level there equal to `2N`.
* Humio Ichimura, *Note on a congruence for the Fermat quotient with base 2*, Kyushu Journal
  of Mathematics 73 (2019), pp. 115–121, Theorem in Section 1, equation (3).
* Gotthold Eisenstein, *Eine neue Gattung zahlentheoretischer Funktionen, welche von zwei
  Elementen abhängen und durch gewisse lineare Funktional-Gleichungen definiert werden*,
  Ber. K. Preuss. Akad. Wiss. Berlin 15 (1850), pp. 36–42, p. 41.
* The binomial coefficient step uses `signed_binomialQuotient_mod` from
  `MathlibExt.NumberTheory.DelannoyHarmonicCongruence`.
-/

namespace MetaMathlibExt

open Finset

-- Multiplying by a nonzero residue cannot hit an interval endpoint.
private theorem mul_mod_mem_Ioo {p N m : ℕ} [Fact p.Prime] (hN : (N : ZMod p) ≠ 0)
    (hm : m ∈ Ioo 0 p) : N * m % p ∈ Ioo 0 p := by
  obtain ⟨hm0, hmp⟩ := mem_Ioo.mp hm
  have hp : p.Prime := Fact.out
  have hm' : (m : ZMod p) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hm0 hmp ((ZMod.natCast_eq_zero_iff m p).mp h)
  refine mem_Ioo.mpr ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ hp.pos⟩
  intro h
  apply mul_ne_zero hN hm'
  rw [← Nat.cast_mul, ← ZMod.natCast_mod (N * m) p, h, Nat.cast_zero]

-- Reindex the nonzero residues by multiplication by a nonzero field element.
private theorem sum_mul_residue {p N : ℕ} [Fact p.Prime] (hN : (N : ZMod p) ≠ 0)
    (f : ℕ → ZMod p) :
    ∑ m ∈ Ioo 0 p, f (N * m % p) = ∑ m ∈ Ioo 0 p, f m := by
  have hp : p.Prime := Fact.out
  have hcast (m : ℕ) : ((N * m % p : ℕ) : ZMod p) = (N : ZMod p) * m := by
    rw [ZMod.natCast_mod, Nat.cast_mul]
  refine sum_nbij' (fun m => N * m % p) (fun r => ((N : ZMod p)⁻¹ * r).val)
    (fun _ hm => mul_mod_mem_Ioo hN hm) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    obtain ⟨hr0, hrp⟩ := mem_Ioo.mp hr
    have hr' : (r : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hr0 hrp ((ZMod.natCast_eq_zero_iff r p).mp h)
    refine mem_Ioo.mpr ⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩
    intro h
    exact (mul_ne_zero (inv_ne_zero hN) hr') (by simpa [h] using
      (ZMod.natCast_zmod_val ((N : ZMod p)⁻¹ * (r : ZMod p))).symm)
  · intro m hm
    rw [hcast, inv_mul_cancel_left₀ hN, ZMod.val_natCast_of_lt (mem_Ioo.mp hm).2]
  · intro r hr
    have he := hcast (((N : ZMod p)⁻¹ * (r : ZMod p)).val)
    rw [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hN] at he
    simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos),
      ZMod.val_natCast_of_lt (mem_Ioo.mp hr).2] using congrArg ZMod.val he

-- Pair each residue in the lower half with its negative in the upper half.
private theorem sum_reflection_pairs {p : ℕ} (hp : Odd p) (f : ℕ → ZMod p) :
    ∑ m ∈ Ioo 0 p, f m =
      ∑ m ∈ (Ioo 0 p).filter (fun m => 2 * m < p), (f m + f (p - m)) := by
  obtain ⟨t, ht⟩ := hp
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (s := Ioo 0 p)
    (fun m => 2 * m < p) f]
  congr 1
  refine sum_nbij' (fun m => p - m) (fun m => p - m) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Ioo] at hm ⊢
    omega
  · intro m hm
    simp only [mem_filter, mem_Ioo] at hm ⊢
    omega
  · intro m hm
    simp only [mem_filter, mem_Ioo] at hm
    omega
  · intro m hm
    simp only [mem_filter, mem_Ioo] at hm
    omega
  · intro m hm
    simp only [mem_filter, mem_Ioo] at hm
    exact congrArg f (by omega)

private theorem cast_reflect {p m : ℕ} (hm : m ≤ p) :
    ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
  rw [Nat.cast_sub hm, ZMod.natCast_self, zero_sub]

-- The natural-number binomial expansion with the endpoints removed, divided by `p`.
private theorem sum_choose_div_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ j ∈ range (p - 1), p.choose (j + 1) / p = 2 * ((2 ^ (p - 1) - 1) / p) := by
  have hpred := Nat.sub_add_cancel hp.one_le
  have hbin := Nat.sum_range_choose p
  have hsplit := sum_range_succ' (p.choose) (p - 1)
  rw [hpred] at hsplit
  rw [sum_range_succ, hsplit, Nat.choose_zero_right, Nat.choose_self] at hbin
  have hpow : 2 ^ p = (2 : ℕ) ^ (p - 1) * 2 := by
    conv_lhs => rw [← hpred]
    exact pow_succ _ _
  have hmid : ∑ j ∈ range (p - 1), p.choose (j + 1) = 2 * (2 ^ (p - 1) - 1) := by
    omega
  have hdiv : p ∣ 2 ^ (p - 1) - 1 := by
    have htwo : ¬ p ∣ 2 :=
      Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.two_le hp2.symm)
    have hd : p ∣ ∑ j ∈ range (p - 1), p.choose (j + 1) := by
      apply dvd_sum
      intro j hj
      exact hp.dvd_choose_self (Nat.succ_ne_zero j) (by have := mem_range.mp hj; omega)
    rw [hmid] at hd
    exact (hp.dvd_mul.mp hd).resolve_left htwo
  apply Nat.mul_right_cancel hp.pos
  rw [sum_mul]
  calc
    _ = ∑ j ∈ range (p - 1), p.choose (j + 1) := by
      apply sum_congr rfl
      intro j hj
      exact Nat.div_mul_cancel (hp.dvd_choose_self (Nat.succ_ne_zero j)
        (by have := mem_range.mp hj; omega))
    _ = _ := by rw [hmid, Nat.mul_assoc, Nat.div_mul_cancel hdiv]

open MathlibExt.NumberTheory.DelannoyTriangleWanted in
-- Eisenstein's congruence: the signed reciprocal sum is the negative of the half sum.
private theorem half_harmonic_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ m ∈ (Ioo 0 p).filter (fun m => 2 * m < p), (m : ZMod p)⁻¹ =
      -(2 : ZMod p) * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two hp2
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.two_le hp2.symm)
  let f (m : ℕ) : ZMod p := if Even m then -(m : ZMod p)⁻¹ else (m : ZMod p)⁻¹
  have hbin : ∑ m ∈ Ioo 0 p, f m =
      (2 : ZMod p) * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) := by
    have hinterval : Ioo 0 p = Ico 1 p := by
      ext m
      simp only [mem_Ioo, mem_Ico]
      omega
    rw [hinterval, sum_Ico_eq_sum_range]
    have h := congrArg (fun k : ℕ => (k : ZMod p)) (sum_choose_div_prime hp hp2)
    push_cast at h
    rw [← h]
    apply sum_congr rfl
    intro j hj
    have hs := signed_binomialQuotient_mod p hp (mem_range.mp hj)
    by_cases he : Even j
    · have hn : ¬ Even (j + 1) := fun h => (Nat.even_add_one.mp h) he
      simpa only [f, ite_eq_right hn, he.neg_one_pow, one_mul, Nat.add_comm 1] using hs.symm
    · have hj' : Odd j := Nat.not_even_iff_odd.mp he
      have hn : Even (j + 1) := Nat.even_add_one.mpr he
      simpa only [f, ite_eq_left hn, hj'.neg_one_pow, neg_one_mul, neg_neg, Nat.add_comm 1]
        using congrArg Neg.neg hs.symm
  have hsum : ∑ m ∈ Ioo 0 p, f m =
      -(∑ m ∈ (Ioo 0 p).filter (fun m => 2 * m < p), (m : ZMod p)⁻¹) := by
    rw [← sum_mul_residue (N := 2) (by simpa using htwo) f,
      sum_reflection_pairs ho, ← sum_neg_distrib]
    apply sum_congr rfl
    intro m hm
    obtain ⟨hm, hlo⟩ := mem_filter.mp hm
    have hm0 := (mem_Ioo.mp hm).1
    have hr : 2 * (p - m) % p = p - 2 * m := by
      rw [Nat.mod_eq_sub_mod (show p ≤ 2 * (p - m) by omega),
        show 2 * (p - m) - p = p - 2 * m by omega, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨t, ht⟩ := ho
    have hodd : ¬ Even (p - 2 * m) := by
      rintro ⟨k, hk⟩
      omega
    have heven : Even (2 * m) := ⟨m, by omega⟩
    simp only [f, Nat.mod_eq_of_lt hlo, hr, ite_eq_left heven, ite_eq_right hodd,
      cast_reflect (show 2 * m ≤ p by omega), inv_neg, Nat.cast_mul, Nat.cast_ofNat,
      mul_inv_rev]
    rw [← two_mul, mul_neg, mul_left_comm, mul_inv_cancel₀ htwo, mul_one]
  rw [hbin] at hsum
  rw [neg_mul, hsum, neg_neg]

-- Swap the sums and identify the unique potentially contributing interval for each residue.
private theorem interval_sum_eq_filtered {p N : ℕ} [Fact p.Prime] (hN : 0 < N)
    (hpN : (N : ZMod p) ≠ 0) :
    (∑ j ∈ (range N).filter (fun j => 2 * j < N),
        ∑ m ∈ (Ioo 0 p).filter
          (fun m => 2 * j * p < 2 * N * m ∧ 2 * N * m < (2 * j + 1) * p),
          (m : ZMod p)⁻¹) =
      ∑ m ∈ ((Ioo 0 p).filter (fun m => 2 * m < p)).filter (fun m => 2 * (N * m % p) < p),
        (m : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  conv_lhs => enter [2, j]; rw [sum_filter]
  rw [sum_comm, filter_filter, sum_filter]
  apply sum_congr rfl
  intro m hm
  let q := N * m / p
  let r := N * m % p
  obtain ⟨hr0, hrp⟩ := mem_Ioo.mp (mul_mod_mem_Ioo hpN hm)
  have hs : q * p + r = N * m := by
    simpa only [q, r, Nat.mul_comm q p] using Nat.div_add_mod (N * m) p
  have hx : 2 * N * m = 2 * (q * p) + 2 * r := by
    rw [mul_assoc, ← hs]
    ring
  have hinterval (j : ℕ) :
      (2 * j * p < 2 * N * m ∧ 2 * N * m < (2 * j + 1) * p) ↔
        j = q ∧ 2 * r < p := by
    rw [Nat.add_mul, one_mul]
    constructor
    · rintro ⟨hl, hu⟩
      have hle : j * p ≤ N * m := by
        rw [mul_assoc] at hl
        omega
      have hlt : N * m < (j + 1) * p := by
        simp only [Nat.mul_assoc] at hu
        rw [Nat.add_mul, one_mul]
        omega
      have hj : j = q := by
        apply le_antisymm
        · exact (Nat.le_div_iff_mul_le hp.pos).2 hle
        · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.pos).2 hlt)
      subst j
      rw [hx, mul_assoc] at hu
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, hr⟩
      rw [hx, mul_assoc]
      omega
  have hJ (hr : 2 * r < p) :
      q ∈ (range N).filter (fun j => 2 * j < N) ↔ 2 * m < p := by
    simp only [mem_filter, mem_range]
    have hl : 2 * q * p < 2 * N * m := (hinterval q).2 ⟨rfl, hr⟩ |>.1
    have hu : 2 * N * m < (2 * q + 1) * p := (hinterval q).2 ⟨rfl, hr⟩ |>.2
    have hx' : 2 * N * m = 2 * m * N := by ring
    constructor
    · rintro ⟨_, hq⟩
      apply (Nat.mul_lt_mul_right hN).mp
      rw [← hx', Nat.mul_comm p N]
      exact hu.trans_le (Nat.mul_le_mul_right p (by omega))
    · intro hm
      have hq := (Nat.mul_lt_mul_right hp.pos).mp (hl.trans (by
        rw [hx', Nat.mul_comm N p]
        exact (Nat.mul_lt_mul_right hN).mpr hm))
      omega
  by_cases hr : 2 * r < p
  · simp [hinterval, r, hr, sum_ite_eq', hJ hr]
  · simp [hinterval, r, hr]

-- The full selected sum is `N` times the half sum. Reflection expresses the same
-- full sum as twice the selected lower-half sum minus the half sum.
private theorem twice_filtered_eq {p N : ℕ} [Fact p.Prime] (ho : Odd p)
    (hN : (N : ZMod p) ≠ 0) :
    (2 : ZMod p) * (∑ m ∈ ((Ioo 0 p).filter (fun m => 2 * m < p)).filter
        (fun m => 2 * (N * m % p) < p), (m : ZMod p)⁻¹) =
      ((N + 1 : ℕ) : ZMod p) * (∑ m ∈ (Ioo 0 p).filter (fun m => 2 * m < p),
        (m : ZMod p)⁻¹) := by
  have hp : p.Prime := Fact.out
  let f (m : ℕ) : ZMod p := if 2 * (N * m % p) < p then (m : ZMod p)⁻¹ else 0
  let g (r : ℕ) : ZMod p := if 2 * r < p then (r : ZMod p)⁻¹ else 0
  have hcast (m : ℕ) : ((N * m % p : ℕ) : ZMod p) = (N : ZMod p) * m := by
    rw [ZMod.natCast_mod, Nat.cast_mul]
  have hfull : ∑ m ∈ Ioo 0 p, f m =
      (N : ZMod p) * (∑ m ∈ (Ioo 0 p).filter (fun m => 2 * m < p), (m : ZMod p)⁻¹) := by
    rw [sum_filter]
    change _ = (N : ZMod p) * ∑ m ∈ Ioo 0 p, g m
    rw [← sum_mul_residue hN g, mul_sum]
    apply sum_congr rfl
    intro m hm
    by_cases hr : 2 * (N * m % p) < p
    · simp only [f, g, ite_eq_left hr, hcast, mul_inv_rev]
      rw [mul_left_comm, mul_inv_cancel₀ hN, mul_one]
    · simp [f, g, hr]
  have hpairs : ∑ m ∈ Ioo 0 p, f m =
      ∑ m ∈ (Ioo 0 p).filter (fun m => 2 * m < p),
        ((2 : ZMod p) * f m - (m : ZMod p)⁻¹) := by
    rw [sum_reflection_pairs ho]
    apply sum_congr rfl
    intro m hm
    have hmp := (mem_Ioo.mp (mem_filter.mp hm).1).2
    let r := N * m % p
    obtain ⟨hr0, hrp⟩ := mem_Ioo.mp (mul_mod_mem_Ioo hN (mem_filter.mp hm).1)
    have hreflect : N * (p - m) % p = p - r := by
      have he : ((N * (p - m) % p : ℕ) : ZMod p) = ((p - r : ℕ) : ZMod p) := by
        rw [hcast, cast_reflect hmp.le, cast_reflect hrp.le, hcast, mul_neg]
      simpa only [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos),
        ZMod.val_natCast_of_lt (show p - r < p by omega)] using congrArg ZMod.val he
    obtain ⟨t, ht⟩ := ho
    have hhalf : 2 * (p - r) < p ↔ ¬ 2 * r < p := by omega
    have hrdef : N * m % p = r := rfl
    simp only [f, hreflect, hhalf, cast_reflect hmp.le, inv_neg, hrdef]
    by_cases hr : 2 * r < p
    · simp only [ite_eq_left hr, ite_eq_right (not_not_intro hr), add_zero]
      ring
    · simp [hr]
  rw [sum_sub_distrib, ← mul_sum, hfull] at hpairs
  rw [sum_filter, Nat.cast_add, Nat.cast_one]
  change (2 : ZMod p) * (∑ m ∈ _, f m) = _
  rw [add_mul, one_mul, hpairs]
  ring

/-- **Skula–Dobson–Ichimura congruence for the Fermat quotient of $2$.** Let $p$ be an odd prime
and $N$ a positive integer with $p \nmid N$. Write $q_p(2) = (2^{p-1} - 1)/p$ for the Fermat
quotient of $2$, and for integers $i \ge 0$ and $M \ge 1$ let $s_p(i, M) \in \mathbb{Z}/p\mathbb{Z}$
be the sum of $m^{-1}$ over the integers $m$ with $0 < m < p$ and $ip/M < m < (i+1)p/M$. Then
$(N + 1)\, q_p(2) \equiv -\sum_{0 \le j < N/2} s_p(2j, 2N) \pmod{p}$.

Source: Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
Level N*, INTEGERS 24 (2024), Article A22, Theorem 3 (`integers-2024-A22-thm-3`). -/
public theorem fermatQuotient_two_mul_eq_neg_sum {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpN : ¬ p ∣ N) :
    ((N + 1 : ℕ) : ZMod p) * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) =
      -∑ j ∈ (Finset.range N).filter (fun j => 2 * j < N),
        ∑ m ∈ (Finset.Ioo 0 p).filter
            (fun m => 2 * j * p < 2 * N * m ∧ 2 * N * m < (2 * j + 1) * p),
          ((m : ZMod p)⁻¹) := by
  let : Fact p.Prime := ⟨hp⟩
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => hpN (h ▸ dvd_zero p)
  have hN' : (N : ZMod p) ≠ 0 := fun h => hpN ((ZMod.natCast_eq_zero_iff N p).mp h)
  have htwo : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (lt_of_le_of_ne hp.two_le hp2.symm)
  rw [interval_sum_eq_filtered hN hN']
  have h := twice_filtered_eq (hp.odd_of_ne_two hp2) hN'
  rw [half_harmonic_eq hp hp2] at h
  apply mul_left_cancel₀ htwo
  rw [mul_neg, h]
  ring

end MetaMathlibExt
