/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.Farey
public import MathlibExt.NumberTheory.FareyNumeratorFormula
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import MathlibExt.NumberTheory.FareyNumerator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

/-!
# Periodicity of the Farey rank at two over odd denominators

For odd `k > 2`, positive even `c`, and positive `p`, let `k' = k + p * lcm(1, …, c)`.
Corollary 8 relates the rank of `2/k` at order `c * k / 2` to the rank of `2/k'` at order
`c * k' / 2`. We group reduced fractions by numerator, then translate the denominator intervals
and count the additional complete coprime blocks. The first part of Corollary 8 gives the rank
at order `n ≥ k` using a Möbius sum: the half-unit corrections for numerators `1` and `2`
cancel. Here `φ` denotes Euler’s totient function and
`Φ(c) = ∑_{j ≤ c} φ(j)`, written as a finite sum in the statement.

For Corollary 7, the numerator $h>2$, odd $k>1$, and $(k+1)h<2n$ put the interval between
the cutoff $2/k$ and the unit fraction $2/(k+1)$ inside the range. Adding the half-interval
count of Lemma 1 to the unit-fraction count yields the result.

## References

* Rogelio Tomás García, [Farey Fractions with Equal Numerators and the Rank of Unit
  Fractions](https://math.colgate.edu/~integers/y63/y63.pdf), *INTEGERS* 24 (2024),
  Article A63, pp. 1–9, §1 (rank convention, pp. 1–2), Lemma 1 (p. 2), Corollary 5 (p. 7),
  Corollary 7 (p. 8) with the hypotheses required by Lemma 1, and Corollary 8 (pp. 8–9).
  The rank formula uses the coprime-denominator count from `FareyNumeratorFormula`
  (from the proof of Theorem 1) and the upper-half residue count from `FareyNumerator`
  (Lemma 1).
-/

namespace MathlibExt.NumberTheory.FareyNumeratorWanted

open Finset

@[expose] public section

/-- The paper's `I_n(x) = |F_n^x|`: the number of
fractions of the Farey sequence `F_n`, with `0/1`
excluded, strictly below `x`. For `x = 1/k` this is
the rank of `1/k` in `F_n`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Sections 1 and 2.1. -/
def fareyRank (n : ℕ) (x : ℚ) : ℕ :=
  ((Farey.fareyFinset n).filter (fun q => 0 < q ∧ q < x)).card

/-- **Farey rank as a sum over numerators.** For any natural order `n` and rational cutoff `x`,
the number of positive fractions of the Farey sequence strictly below `x` is the sum of
`fareyNumeratorCountBelow n j x` over the positive numerators `j ≤ n`. -/
theorem fareyRank_eq_sum_fareyNumeratorCountBelow (n : ℕ) (x : ℚ) :
    fareyRank n x = ∑ j ∈ Icc 1 n, fareyNumeratorCountBelow n j x := by
  have recover (q : ℚ) (hq : 0 ≤ q) : (q.num.natAbs : ℚ) / q.den = q := by
    rw [Rat.natCast_div_eq_divInt, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq), Rat.num_divInt_den]
  have parts (j b : ℕ) (hb : 0 < b) (hcop : j.Coprime b) :
      ((j : ℚ) / b).num.natAbs = j ∧ ((j : ℚ) / b).den = b := by
    have hbi : 0 < (b : ℤ) := by exact_mod_cast hb
    have hcopi : Nat.Coprime (j : ℤ).natAbs (b : ℤ).natAbs := by simpa using hcop
    exact ⟨by simpa using congrArg Int.natAbs (Rat.num_div_eq_of_coprime hbi hcopi),
      by simpa using congrArg Int.natAbs (Rat.den_div_eq_of_coprime hbi hcopi)⟩
  let D := fun j : ℕ => (Icc j n).filter (fun b => j.Coprime b ∧ (j : ℚ) / b < x)
  change ((Farey.fareyFinset n).filter (fun q => 0 < q ∧ q < x)).card =
    ∑ j ∈ Icc 1 n, (D j).card
  rw [← card_sigma (σ := fun _ => ℕ) (Icc 1 n) D]
  refine card_nbij' (fun q => ⟨q.num.natAbs, q.den⟩) (fun s => (s.1 : ℚ) / s.2) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqF, hq0, hqx⟩ := mem_filter.mp hq
    obtain ⟨_, hq1, hqd⟩ := (Farey.mem_fareyFinset_iff _ _).mp hqF
    have hj0 : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq0).ne'
    have hdq : 0 < (q.den : ℚ) := by exact_mod_cast q.pos
    have hfrac : (q.num.natAbs : ℚ) / q.den ≤ 1 := by rwa [recover q hq0.le]
    have hjd : q.num.natAbs ≤ q.den := by exact_mod_cast (div_le_one hdq).mp hfrac
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hj0, hjd.trans hqd⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hjd, hqd⟩, q.reduced, by rwa [recover q hq0.le]⟩⟩
  · intro s hs
    obtain ⟨hj, hb⟩ := mem_sigma.mp hs
    obtain ⟨⟨hjb, hbn⟩, hcop, hx⟩ := (mem_filter.mp hb).imp_left mem_Icc.mp
    have hj0 := (mem_Icc.mp hj).1
    have hb0 := hj0.trans hjb
    have hbq : (0 : ℚ) < s.2 := by exact_mod_cast hb0
    have hpos : (0 : ℚ) < (s.1 : ℚ) / s.2 := div_pos (by exact_mod_cast hj0) hbq
    have hle : (s.1 : ℚ) / s.2 ≤ 1 := (div_le_one hbq).2 (by exact_mod_cast hjb)
    have hden := (parts s.1 s.2 hb0 hcop).2
    exact mem_filter.mpr ⟨(Farey.mem_fareyFinset_iff _ _).2 ⟨hpos.le, hle, hden ▸ hbn⟩, hpos, hx⟩
  · intro q hq
    exact recover q (mem_filter.mp hq).2.1.le
  · rintro ⟨j, b⟩ hs
    obtain ⟨hj, hb⟩ := mem_sigma.mp hs
    obtain ⟨hib, hcop, _⟩ := mem_filter.mp hb
    obtain ⟨hn, hd⟩ := parts j b ((mem_Icc.mp hj).1.trans (mem_Icc.mp hib).1) hcop
    simp only [hn, hd]

/-- **Denominators below the cutoff $2/k$.** For a Farey order $n$, a positive numerator $j$,
and $k\ge 2$, the fractions with numerator $j$ strictly below $2/k$ are counted by the
integers $b$ with $\lfloor jk/2\rfloor < b \le n$ that are coprime to $j$. -/
public theorem fareyNumeratorCountBelow_two_div_eq_card_Ioc (n j k : ℕ) (hj : 0 < j) (hk : 2 ≤ k) :
    fareyNumeratorCountBelow n j (2 / (k : ℚ)) = ((Ioc (j * k / 2) n).filter j.Coprime).card := by
  have hjk : j ≤ j * k / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    (Nat.mul_le_mul_left j hk)
  have hkq : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have below (b : ℕ) (hb : 0 < b) : (j : ℚ) / b < 2 / (k : ℚ) ↔ j * k / 2 < b := by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    rw [div_lt_div_iff₀ hbq hkq, Nat.div_lt_iff_lt_mul (by decide : 0 < 2), mul_comm b 2]
    exact_mod_cast Iff.rfl
  unfold fareyNumeratorCountBelow
  congr 1
  ext b
  simp only [mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨hjb, hbn⟩, hcop, hx⟩
    exact ⟨⟨(below b (hj.trans_le hjb)).1 hx, hbn⟩, hcop⟩
  · rintro ⟨⟨hjb, hbn⟩, hcop⟩
    have hjb' := hjk.trans hjb.le
    exact ⟨⟨hjb', hbn⟩, hcop, (below b (hj.trans_le hjb')).2 hjb⟩

-- Only numerators at most `c` survive at order `c * k / 2`.
private theorem fareyRank_two_div_eq_sum_card_coprime (c k : ℕ) (hk : 2 ≤ k) :
    fareyRank (c * k / 2) (2 / (k : ℚ)) =
      ∑ j ∈ Icc 1 c, ((Ioc (j * k / 2) (c * k / 2)).filter j.Coprime).card := by
  rw [fareyRank_eq_sum_fareyNumeratorCountBelow]
  have hc : c ≤ c * k / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    (Nat.mul_le_mul_left c hk)
  calc
    _ = ∑ j ∈ Icc 1 (c * k / 2), ((Ioc (j * k / 2) (c * k / 2)).filter j.Coprime).card := by
      exact sum_congr rfl fun j hj => fareyNumeratorCountBelow_two_div_eq_card_Ioc _ j k
        (mem_Icc.mp hj).1 hk
    _ = _ := by
      symm
      apply sum_subset
      · exact Icc_subset_Icc_right hc
      · intro j hj hjc
        have hjc' : c ≤ j := by
          have hj' := (mem_Icc.mp hj).1
          by_contra! h
          exact hjc (mem_Icc.mpr ⟨hj', h.le⟩)
        simp [Ioc_eq_empty (not_lt_of_ge (Nat.div_le_div_right (Nat.mul_le_mul_right k hjc')))]

end

/- A translation by a multiple of `j` preserves coprimality to `j`. -/
private theorem card_coprime_Ioc_translate (j a b u : ℕ) :
    ((Ioc (a + j * u) (b + j * u)).filter j.Coprime).card =
      ((Ioc a b).filter j.Coprime).card := by
  rw [← Finset.map_add_right_Ioc, Finset.filter_map, Finset.card_map]
  simp [Nat.coprime_add_mul_left_right]

/-- Each complete block of length `j` contributes exactly `j.totient` terms. -/
public theorem card_coprime_Ioc_blocks (j b m : ℕ) :
    ((Ioc b (b + j * m)).filter j.Coprime).card = m * j.totient := by
  induction m with
  | zero => simp
  | succ m ih =>
    let a := b + j * m
    have hba : b ≤ a := Nat.le_add_right ..
    have hab : a ≤ a + j := Nat.le_add_right ..
    have hblock : ((Ioc a (a + j)).filter j.Coprime).card = j.totient := by
      rw [← Ico_add_one_add_one_eq_Ioc, show a + j + 1 = a + 1 + j by omega,
        Nat.filter_coprime_Ico_eq_totient]
    rw [Nat.mul_succ, ← add_assoc, ← Ioc_union_Ioc_eq_Ioc hba hab, filter_union,
      card_union_of_disjoint ((Ioc_disjoint_Ioc_of_le (le_refl a)).mono
        (filter_subset _ _) (filter_subset _ _)), ih, hblock, Nat.succ_mul]

/- Translate the old denominator interval with its lower endpoint, then count the extra blocks. -/
private theorem card_denoms_add_twice (c k u j : ℕ) (hj : 0 < j) (hjc : j ≤ c)
    (hdiv : j ∣ c * u) :
    (((Ioc (j * (k + 2 * u) / 2) (c * (k + 2 * u) / 2)).filter j.Coprime).card : ℚ) =
      ((Ioc (j * k / 2) (c * k / 2)).filter j.Coprime).card +
        (u : ℚ) * ((c : ℚ) * (j.totient : ℚ) / j - j.totient) := by
  have shift (i : ℕ) : i * (k + 2 * u) / 2 = i * k / 2 + i * u := by
    have h : i * (k + 2 * u) = i * k + 2 * (i * u) := by ring
    omega
  have hab := Nat.div_le_div_right (Nat.mul_le_mul_right k hjc) (c := 2)
  have hle := Nat.mul_le_mul_right u hjc
  obtain ⟨m, hm⟩ := Nat.dvd_sub hdiv (dvd_mul_right j u)
  have hsum : j * u + j * m = c * u := by omega
  let b := c * k / 2 + j * u
  have hnew : c * k / 2 + c * u = b + j * m := by dsimp [b]; omega
  have hfirst : j * k / 2 + j * u ≤ b := Nat.add_le_add_right hab _
  have hlast : b ≤ b + j * m := Nat.le_add_right ..
  rw [shift, shift, hnew, ← Ioc_union_Ioc_eq_Ioc hfirst hlast, filter_union,
    card_union_of_disjoint ((Ioc_disjoint_Ioc_of_le (le_refl b)).mono
      (filter_subset _ _) (filter_subset _ _)), Nat.cast_add,
    show b = c * k / 2 + j * u by rfl, card_coprime_Ioc_translate, card_coprime_Ioc_blocks,
    Nat.cast_mul]
  have hq : (j : ℚ) * u + j * m = c * u := by exact_mod_cast hsum
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
  field_simp
  linear_combination (j.totient : ℚ) * hq

/-- **Corollary 8**, second part: for odd `k > 2`,
positive even `c` and positive `p`, with
`L = lcm(1, …, c)`, `k' = k + p L`, `n = ck/2` and
`n' = ck'/2`,
`I_{n'}(2/k') = I_n(2/k) + ((k' - k)/2) A(c)`, where
`A(c) = c ∑_{j ≤ c} φ(j)/j - Φ(c)` (`k' - k` written
`p * L`).

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 8. -/
public theorem fareyRank_two_div_add_lcm (c k p : ℕ)
    (hk : Odd k) (hk2 : 2 < k) (hc : Even c) (hc0 : 0 < c)
    (hp : 0 < p) :
    let L := (Finset.Icc 1 c).lcm id
    (fareyRank (c * (k + p * L) / 2) (2 / ((k + p * L : ℕ) : ℚ)) : ℚ) =
      fareyRank (c * k / 2) (2 / (k : ℚ)) +
        ((p * L : ℕ) : ℚ) / 2 *
          ((c : ℚ) * ∑ j ∈ Finset.Icc 1 c, (Nat.totient j : ℚ) / j -
            ∑ j ∈ Finset.Icc 1 c, (Nat.totient j : ℚ)) := by
  -- Keep the hypotheses of Corollary 8; the interval argument needs neither oddness nor `0 < p`.
  have _ := hk
  have _ := hp
  intro L
  have hL {j : ℕ} (hj : j ∈ Icc 1 c) : j ∣ L := dvd_lcm (f := id) hj
  obtain ⟨d, hd⟩ := even_iff_two_dvd.mp hc
  obtain ⟨u, hu⟩ : 2 ∣ p * L :=
    (hL (j := 2) (mem_Icc.mpr ⟨by decide, by omega⟩)).trans (dvd_mul_left L p)
  have hcu : c * u = p * L * d := by rw [hd, hu]; ring
  rw [hu, fareyRank_two_div_eq_sum_card_coprime c _ (by omega),
    fareyRank_two_div_eq_sum_card_coprime c k hk2.le]
  push_cast
  have huq : (2 : ℚ) * u / 2 = u := by ring
  simp only [huq, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [card_denoms_add_twice c k u j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
    (hcu ▸ ((hL hj).trans (dvd_mul_left L p)).trans (dvd_mul_right (p * L) d))]
  ring

/-- **Corollary 7** (corrected reading): for odd
`k > 1`, `h > 2` and `k < 2n/h - 1` (written
`(k + 1) * h < 2 * n`),
`N_n^{2/k}(h) = n φ(h)/h - (k/2) φ(h) - ∑_{d ∣ h} μ(d) {n/d}`.
As printed (only `h < n`) the formula fails for `k = 1`
or `h ≤ 2`, e.g. `n = 3`, `h = 1`, `k = 3`:
`N_3^{2/3}(1) = 2 ≠ 3/2`; the proof applies Lemma 1,
which needs `k' > 1` and `h > 2`. The printed `h < n`
follows from the other hypotheses.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 7. -/
public theorem fareyNumeratorCountBelow_two_div_formula (h n k : ℕ)
    (hh : 2 < h) (hk : Odd k) (hk1 : 1 < k)
    (hkn : (k + 1) * h < 2 * n) :
    (fareyNumeratorCountBelow n h (2 / (k : ℚ)) : ℚ) =
      (n : ℚ) * Nat.totient h / h - (k : ℚ) / 2 * Nat.totient h -
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
  obtain ⟨t, rfl⟩ := hk
  have ht : 1 < t + 1 := by omega
  have hbig : (t + 1) * h < n := by
    rw [show (2 * t + 1 + 1) * h = 2 * ((t + 1) * h) by ring] at hkn
    omega
  have hhn : h < n := (by simpa using Nat.mul_le_mul_right h (Nat.one_le_of_lt ht) :
    h ≤ (t + 1) * h).trans_lt hbig
  let B := (Icc 1 n).filter fun b : ℕ => h.Coprime b ∧
    (1 : ℚ) / ((t + 1 : ℕ) : ℚ) < (h : ℚ) / b ∧
    (h : ℚ) / b < 2 / ((2 * t + 1 : ℕ) : ℚ)
  have hm : 2 * ((t + 1 : ℕ) : ℚ) - 1 = ((2 * t + 1 : ℕ) : ℚ) := by
    push_cast
    ring
  have hhalf : 2 * B.card = h.totient := by
    have hc := (farey_between_count (t + 1) n h ht (by omega) (by omega)).2 hh
    simpa only [B, hm] using hc
  have hcut : h * (2 * t + 1) / 2 ≤ (t + 1) * h := by
    have hp : h * (2 * t + 1) + h = 2 * ((t + 1) * h) := by ring
    omega
  have hB : B = (Ioc (h * (2 * t + 1) / 2) ((t + 1) * h)).filter h.Coprime := by
    have htq : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := by positivity
    have hkq : (0 : ℚ) < ((2 * t + 1 : ℕ) : ℚ) := by positivity
    ext b
    simp only [B, mem_filter, mem_Icc, mem_Ioc]
    by_cases hb : 0 < b
    · have hbq : (0 : ℚ) < b := by exact_mod_cast hb
      have hlo : (1 : ℚ) / ((t + 1 : ℕ) : ℚ) < (h : ℚ) / b ↔ b < (t + 1) * h := by
        rw [div_lt_div_iff₀ htq hbq, one_mul, mul_comm (h : ℚ)]
        exact_mod_cast Iff.rfl
      have hhi : (h : ℚ) / b < 2 / ((2 * t + 1 : ℕ) : ℚ) ↔ h * (2 * t + 1) / 2 < b := by
        rw [div_lt_div_iff₀ hbq hkq, Nat.div_lt_iff_lt_mul (by decide : 0 < 2), mul_comm b 2]
        exact_mod_cast Iff.rfl
      rw [hlo, hhi]
      constructor
      · rintro ⟨_, hc, hlt, hcut'⟩
        exact ⟨⟨hcut', hlt.le⟩, hc⟩
      · rintro ⟨⟨hcut', hle⟩, hc⟩
        have hne : b ≠ (t + 1) * h := by
          rintro rfl
          have h1 := hc.eq_one_of_dvd (dvd_mul_left h (t + 1))
          omega
        exact ⟨⟨hb, hle.trans hbig.le⟩, hc, lt_of_le_of_ne hle hne, hcut'⟩
    · omega
  have hrat : (2 : ℚ) / ((2 * (t + 1) : ℕ) : ℚ) = 1 / ((t + 1 : ℕ) : ℚ) := by
    push_cast
    have htq : ((t : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  have hcut' : h * (2 * (t + 1)) / 2 = (t + 1) * h := by
    rw [show h * (2 * (t + 1)) = 2 * ((t + 1) * h) by ring]
    omega
  have hinvCount : fareyNumeratorCountBelow n h (1 / ((t + 1 : ℕ) : ℚ)) =
      ((Ioc ((t + 1) * h) n).filter h.Coprime).card := by
    simpa only [hrat, hcut'] using
      fareyNumeratorCountBelow_two_div_eq_card_Ioc n h (2 * (t + 1)) (by omega) (by omega)
  have hsplit : fareyNumeratorCountBelow n h (2 / ((2 * t + 1 : ℕ) : ℚ)) =
      B.card + fareyNumeratorCountBelow n h (1 / ((t + 1 : ℕ) : ℚ)) := by
    rw [fareyNumeratorCountBelow_two_div_eq_card_Ioc n h _ (by omega) (by omega), hinvCount, hB,
      ← Ioc_union_Ioc_eq_Ioc hcut hbig.le, filter_union,
      card_union_of_disjoint ((Ioc_disjoint_Ioc_of_le (le_refl ((t + 1) * h))).mono
        (filter_subset _ _) (filter_subset _ _))]
  have hsplitq := congrArg (fun a : ℕ => (a : ℚ)) hsplit
  have hhalfq := congrArg (fun a : ℕ => (a : ℚ)) hhalf
  have hinv := fareyNumeratorCountBelow_inv_formula h n (t + 1) (by omega) hhn (by omega) hbig
  push_cast at hsplitq hhalfq hinv ⊢
  linear_combination hsplitq + hinv + (1 / 2 : ℚ) * hhalfq

-- Partition a coprime interval at a point between its endpoints.
private theorem card_coprime_Ioc_add (j : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Ioc a b).filter j.Coprime).card + ((Ioc b c).filter j.Coprime).card =
      ((Ioc a c).filter j.Coprime).card := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, filter_union,
    card_union_of_disjoint ((Ioc_disjoint_Ioc_of_le (le_refl b)).mono
      (filter_subset _ _) (filter_subset _ _))]

-- For j > 2 the complementary lower half also contains exactly half the reduced residues.
private theorem twice_card_coprime_half {j : ℕ} (hj : 2 < j) :
    2 * ((Ioc 0 (j / 2)).filter j.Coprime).card = j.totient := by
  have hset : (Ioc 0 (j / 2)).filter j.Coprime =
      ((range j).filter j.Coprime).filter (fun r => ¬j < 2 * r) := by
    ext b
    simp only [mem_filter, mem_Ioc, mem_range]
    have hpos (hc : j.Coprime b) : 0 < b := by
      by_contra! hb
      have he : b = 0 := by omega
      rw [he, Nat.coprime_zero_right] at hc
      omega
    constructor
    · rintro ⟨⟨_, hb⟩, hc⟩
      exact ⟨⟨by omega, hc⟩, by omega⟩
    · rintro ⟨⟨_, hc⟩, hb⟩
      exact ⟨⟨hpos hc, by omega⟩, hc⟩
  rw [hset]
  have hpartition := card_filter_add_card_filter_not (s := (range j).filter j.Coprime)
    (fun r => j < 2 * r)
  rw [← Nat.totient_eq_card_coprime] at hpartition
  have hupper := twice_card_upper_residues hj
  omega

-- Complete blocks contribute t φ(j). The last half block has exceptions at j = 1 and j = 2.
private theorem card_coprime_Ioc_odd_half (j t : ℕ) (hj : 0 < j) :
    (((Ioc 0 (j * (2 * t + 1) / 2)).filter j.Coprime).card : ℚ) =
      ((2 * t + 1 : ℕ) : ℚ) / 2 * j.totient +
        (if j = 2 then 1 / 2 else 0) - (if j = 1 then 1 / 2 else 0) := by
  have hcut : j * (2 * t + 1) / 2 = j / 2 + j * t := by
    rw [show j * (2 * t + 1) = j + 2 * (j * t) by ring]
    omega
  have hblocks : ((Ioc 0 (j * t)).filter j.Coprime).card = t * j.totient := by
    simpa using card_coprime_Ioc_blocks j 0 t
  have hsplit := card_coprime_Ioc_add j (Nat.zero_le (j * t))
    (Nat.le_add_left (j * t) (j / 2))
  have hshift : ((Ioc (j * t) (j / 2 + j * t)).filter j.Coprime).card =
      ((Ioc 0 (j / 2)).filter j.Coprime).card := by
    simpa only [zero_add] using card_coprime_Ioc_translate j 0 (j / 2) t
  rw [hblocks, hshift, ← hcut] at hsplit
  rw [← hsplit, Nat.cast_add, Nat.cast_mul]
  by_cases h1 : j = 1
  · subst j
    norm_num [Nat.totient_one]
    ring
  by_cases h2 : j = 2
  · subst j
    have hc : ((Ioc 0 (2 / 2)).filter (Nat.Coprime 2)).card = 1 := by decide
    rw [hc]
    norm_num [Nat.totient_two]
    ring
  have hh := twice_card_coprime_half (show 2 < j by omega)
  have hq : (2 : ℚ) * ((Ioc 0 (j / 2)).filter j.Coprime).card = j.totient := by exact_mod_cast hh
  simp only [ite_eq_right h1, ite_eq_right h2, add_zero, sub_zero]
  push_cast
  linear_combination hq / 2

/-- **Corollary 8**, first part: for odd `k` with
`n ≥ k > 2`, with `q = ⌊2n/k⌋`,
`I_n(2/k) = n ∑_{j ≤ q} φ(j)/j - (k/2) Φ(q)
  - ∑_{j ≤ q} ∑_{d ∣ j} μ(d) {n/d}`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 8. -/
public theorem fareyRank_two_div_formula (k n : ℕ)
    (hk : Odd k) (hk2 : 2 < k) (hkn : k ≤ n) :
    (fareyRank n (2 / (k : ℚ)) : ℚ) =
      (n : ℚ) * ∑ j ∈ Finset.Icc 1 (2 * n / k), (Nat.totient j : ℚ) / j -
        (k : ℚ) / 2 * ∑ j ∈ Finset.Icc 1 (2 * n / k), (Nat.totient j : ℚ) -
        ∑ j ∈ Finset.Icc 1 (2 * n / k), ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
  let q := 2 * n / k
  have hk0 : 0 < k := by omega
  have hq2 : 2 ≤ q := by
    exact (Nat.le_div_iff_mul_le hk0).2 (Nat.mul_le_mul_left 2 hkn)
  have hqn : q ≤ n := calc
    2 * n / k ≤ 2 * n / 2 := Nat.div_le_div_left hk2.le (by decide)
    _ = n := by omega
  have hsub : Icc 1 q ⊆ Icc 1 n := Icc_subset_Icc_right hqn
  rw [fareyRank_eq_sum_fareyNumeratorCountBelow, Nat.cast_sum,
    ← sum_subset hsub (f := fun j => (fareyNumeratorCountBelow n j (2 / (k : ℚ)) : ℚ))]
  swap
  · intro j hj hjq
    have hj1 := (mem_Icc.mp hj).1
    have hjq' : q < j := by
      by_contra! h
      exact hjq (mem_Icc.mpr ⟨hj1, h⟩)
    have hjk := (Nat.div_lt_iff_lt_mul hk0).mp hjq'
    have hcut : n ≤ j * k / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by omega)
    rw [fareyNumeratorCountBelow_two_div_eq_card_Ioc _ _ _ hj1 hk2.le,
      Ioc_eq_empty (not_lt.mpr hcut)]
    simp
  have hterm (j : ℕ) (hj : j ∈ Icc 1 q) :
      (fareyNumeratorCountBelow n j (2 / (k : ℚ)) : ℚ) =
        (n : ℚ) * ((j.totient : ℚ) / j) - (k : ℚ) / 2 * j.totient -
          (∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℚ) * ((n % d : ℚ) / d)) +
          (if j = 1 then 1 / 2 else 0) - (if j = 2 then 1 / 2 else 0) := by
    obtain ⟨hj1, hjq⟩ := mem_Icc.mp hj
    have hjk := (Nat.le_div_iff_mul_le hk0).mp hjq
    have hcut : j * k / 2 ≤ n := by omega
    have htotal := card_coprime_Ioc_mul_lower j n 0 hj1 (by simp)
    simp only [zero_mul, Nat.cast_zero, sub_zero] at htotal
    have hsplit := congrArg (fun x : ℕ => (x : ℚ))
      (card_coprime_Ioc_add j (Nat.zero_le (j * k / 2)) hcut)
    push_cast at hsplit
    obtain ⟨t, ht⟩ := hk
    have hprefix : (((Ioc 0 (j * k / 2)).filter j.Coprime).card : ℚ) =
        (k : ℚ) / 2 * j.totient +
          (if j = 2 then 1 / 2 else 0) - (if j = 1 then 1 / 2 else 0) := by
      rw [ht]
      exact card_coprime_Ioc_odd_half j t hj1
    rw [fareyNumeratorCountBelow_two_div_eq_card_Ioc _ _ _ hj1 hk2.le]
    rw [hprefix, htotal] at hsplit
    linear_combination hsplit
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum]
  have h1 : 1 ∈ Icc 1 q := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2 : 2 ∈ Icc 1 q := mem_Icc.mpr ⟨by decide, hq2⟩
  simp [h1, h2]
  rfl

end MathlibExt.NumberTheory.FareyNumeratorWanted
