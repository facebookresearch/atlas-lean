/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.HighlyComposite
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Counting highly composite numbers (Erdős Problem 381)

For large integers `B` we count the records up to `exp (B / 2)`. They miss at least one prime
up to `B`, so their prime factors are less than `B` and their exponents are at most
`D = Nat.log 2 (B ^ 2)`. Write the prime exponents as columns of a diagram, largest first.
The logarithm of the divisor count is linear in the row lengths, whereas the logarithm of the
number is strictly convex in them: extending a row costs the logarithm of the next prime.

Two records with matching row parities admit an integral midpoint diagram. If they differ,
the saving in its logarithmic cost forces their logarithms to differ by at least `1 / B`.
This gives at most `B ^ 2` bins for each of at most `2 ^ D ≤ B ^ 2` parity patterns.

Problem credit: UnsolvedMath record UM-30006847 (`EP-381`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0 (not read; unverified). The proof below is derived here.
-/

namespace MathlibExt.NumberTheory.HighlyCompositeCountErdosProblem381Wanted

@[expose] public section

/-- **Counting highly composite numbers.**
For a real $x$, $Q(x)$ counts the positive integers $n \le x$ with more divisors than every
smaller positive integer. -/
noncomputable def highlyCompositeCount (x : ℝ) : ℕ :=
  {n : ℕ | n.IsHighlyComposite ∧ (n : ℝ) ≤ x}.ncard

/-- **Erdős Problem 381 (counting highly composite numbers).**
The statement that for every integer $k \ge 1$ there is a real $c > 0$ such that
$Q(x) \ge c (\log x)^k$ for all sufficiently large real $x$, where $Q(x)$ counts the positive
integers $n \le x$ with more divisors than every smaller positive integer.

See [the refutation](highly-composite-count-beats-log-powers-2.md).

Source: T. F. Bloom, Erdős Problems, Problem #381, https://www.erdosproblems.com/381
(not read; unverified). -/
def highlyCompositeCountBeatsLogPowers : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop,
    c * Real.log x ^ k ≤ highlyCompositeCount x

end

open Finset Real Filter

/-! ## Bounding the diagram -/

-- Trading half a prime power for a missing prime cannot reduce the number of divisors.
private lemma exponent_bound {n q p : ℕ} (hn : n.IsHighlyComposite) (hq : q.Prime)
    (hmiss : ¬q ∣ n) (hp : p.Prime) : 2 ^ n.factorization p ≤ q ^ 2 := by
  by_contra! h
  let a := n.factorization p
  let r := ordCompl[p] n
  have hr : 0 < r := Nat.ordCompl_pos p hn.1.ne'
  have hqpos := hq.pos
  have hppos := hp.pos
  have hpq : p ^ (a / 2) * q < p ^ a := by
    have hlt : q < p ^ (a - a / 2) := by
      by_contra! hle
      apply h.not_ge
      calc
        2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le _
        _ ≤ p ^ ((a - a / 2) * 2) := Nat.pow_le_pow_right hppos (by omega)
        _ ≤ q ^ 2 := by rw [pow_mul]; exact Nat.pow_le_pow_left hle _
    simpa [← pow_add, Nat.add_sub_of_le (Nat.div_le_self a 2)] using
      Nat.mul_lt_mul_of_pos_left hlt (pow_pos hppos (a / 2))
  have hfac : p ^ a * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hdvd : p ^ (a / 2) * r ∣ n :=
    hfac ▸ mul_dvd_mul_right (pow_dvd_pow p (Nat.div_le_self a 2)) r
  have hcop := (hq.coprime_iff_not_dvd.mpr hmiss).coprime_dvd_right hdvd
  have hpr : p.Coprime r := Nat.coprime_ordCompl hp hn.1.ne'
  have hlt : q * (p ^ (a / 2) * r) < n := by
    rw [← mul_assoc, mul_comm q, ← hfac]
    exact Nat.mul_lt_mul_of_pos_right hpq hr
  have hcard := hn.2 _ (by positivity) hlt
  rw [hcop.card_divisors_mul, (hpr.pow_left _).card_divisors_mul, ← hfac,
    (hpr.pow_left _).card_divisors_mul] at hcard
  have hqcard : q.divisors.card = 2 := by
    simpa using congrArg Finset.card (Nat.divisors_prime_pow hq 1)
  simp only [Nat.divisors_prime_pow hp, card_map, card_range, hqcard] at hcard
  rw [← mul_assoc] at hcard
  exact hcard.not_ge (Nat.mul_le_mul_right _ (by omega))

private lemma missing_prime {n B : ℕ} (hn : 0 < n) (hlt : n < primorial B) :
    ∃ q : ℕ, q.Prime ∧ q ≤ B ∧ ¬q ∣ n := by
  by_contra! h
  have hsub : B.primesLE ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨hB, hp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hp, h q hp hB, hn.ne'⟩
  exact hlt.not_ge (Nat.le_of_dvd hn (dvd_trans (prod_dvd_prod_of_subset _ _ id hsub)
    (Nat.prod_primeFactors_dvd n)))

/-! ## Rows and columns -/

private noncomputable def primeAt := Nat.nth Nat.Prime

private lemma primeAt_mono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

-- In a diagram with `b` columns of heights `a j`, row `i` has this many cells.
private def widths (b : ℕ) (a : ℕ → ℕ) (i : ℕ) := #{j ∈ range b | i < a j}

private lemma widths_anti (b : ℕ) (a : ℕ → ℕ) : Antitone (widths b a) := by
  intro i k hik
  apply card_le_card
  intro j hj
  obtain ⟨hj, h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj, hik.trans_lt h⟩

private lemma widths_le (b : ℕ) (a : ℕ → ℕ) (i : ℕ) : widths b a i ≤ b :=
  (card_filter_le _ _).trans (card_range b).le

private lemma range_widths {b i : ℕ} {a : ℕ → ℕ} (ha : Antitone a) :
    range (widths b a i) = {j ∈ range b | i < a j} := by
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_range]; exact le_rfl)
  intro j hj
  obtain ⟨hjb, hj⟩ := mem_filter.mp hj
  have hsub : range (j + 1) ⊆ {k ∈ range b | i < a k} := by
    intro k hk
    have hkj := Nat.le_of_lt_succ (mem_range.mp hk)
    exact mem_filter.mpr ⟨mem_range.mpr (hkj.trans_lt (mem_range.mp hjb)), hj.trans_le (ha hkj)⟩
  exact mem_range.mpr ((card_range (j + 1)).symm.le.trans (card_le_card hsub))

private lemma sum_by_rows {b d : ℕ} {a : ℕ → ℕ} (ha : Antitone a) (hd : ∀ j, a j ≤ d)
    (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ range b, ∑ i ∈ range (a j), f j i =
      ∑ i ∈ range d, ∑ j ∈ range (widths b a i), f j i := by
  have he (j : ℕ) : range (a j) = {i ∈ range d | i < a j} := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun hi => ⟨hi.trans_le (hd j), hi⟩, And.right⟩
  simp_rw [range_widths ha, he, sum_filter]
  exact sum_comm

private noncomputable def number (b : ℕ) (a : ℕ → ℕ) := ∏ j ∈ range b, primeAt j ^ a j

private lemma number_pos (b : ℕ) (a : ℕ → ℕ) : 0 < number b a :=
  prod_pos fun j _ => pow_pos (Nat.prime_nth_prime j).pos _

private lemma card_number (b : ℕ) (a : ℕ → ℕ) :
    (number b a).divisors.card = ∏ j ∈ range b, (a j + 1) := by
  induction b with
  | zero => simp [number]
  | succ b ih =>
    have hc : (primeAt b ^ a b).Coprime (number b a) := by
      refine Nat.coprime_prod_right_iff.mpr fun j hj => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes (Nat.prime_nth_prime b) (Nat.prime_nth_prime j)).mpr
        (primeAt_mono (mem_range.mp hj)).ne'
    have hp : (primeAt b).Prime := Nat.prime_nth_prime b
    rw [show number (b + 1) a = number b a * primeAt b ^ a b from prod_range_succ _ _,
      hc.symm.card_divisors_mul, ih, prod_range_succ, Nat.divisors_prime_pow hp, card_map,
      card_range]

private noncomputable def exponents (n j : ℕ) := n.factorization (primeAt j)

private lemma exponents_anti {n : ℕ} (hn : n.IsHighlyComposite) : Antitone (exponents n) :=
  fun i j hij => hn.factorization_antitone (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)
    (primeAt_mono.monotone hij)

private lemma diagram_bounds {n B : ℕ} (hn : n.IsHighlyComposite) (hlt : n < primorial B) :
    number B (exponents n) = n ∧ (∀ j, exponents n j ≤ Nat.log 2 (B ^ 2)) ∧
      ∀ i j, j < widths B (exponents n) i → primeAt j ≤ B := by
  obtain ⟨q, hq, hB, hmiss⟩ := missing_prime hn.1 hlt
  have hsmall {p : ℕ} (hp : p.Prime) (h : p ∣ n) : p < B :=
    lt_of_lt_of_le (lt_of_not_ge fun hle => hmiss (hn.dvd_of_prime_le hq hp hle h)) hB
  refine ⟨?_, fun j => Nat.le_log_of_pow_le (by decide)
    ((exponent_bound hn hq hmiss (Nat.prime_nth_prime j)).trans (Nat.pow_le_pow_left hB _)), ?_⟩
  · have hsub : n.primeFactors ⊆ (range B).image primeAt := by
      intro p hp
      obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
      exact mem_image.mpr ⟨Nat.count Nat.Prime p,
        mem_range.mpr (Nat.count_le Nat.Prime |>.trans_lt (hsmall hp hd)), Nat.nth_count hp⟩
    symm
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.1.ne'
      _ = ∏ p ∈ (range B).image primeAt, p ^ n.factorization p := by
        apply prod_subset hsub
        intro p _ hp
        have hz : n.factorization p = 0 := by
          simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp
        rw [hz, pow_zero]
      _ = number B (exponents n) := prod_image primeAt_mono.injective.injOn
  · intro i j hj
    have hmem := mem_range.mpr hj
    rw [range_widths (exponents_anti hn)] at hmem
    have hp : (primeAt j).Prime := Nat.prime_nth_prime j
    exact (hsmall hp ((hp.dvd_iff_one_le_factorization hn.1.ne').mpr
      (Nat.zero_le i |>.trans_lt (mem_filter.mp hmem).2))).le

private lemma from_rows {B d : ℕ} {a : ℕ → ℕ} (ha : Antitone a) (hd : ∀ j, a j ≤ d) :
    number B (widths d (widths B a)) = number B a := by
  refine prod_congr rfl fun j hj => congrArg (primeAt j ^ ·) ?_
  have h : range (widths d (widths B a) j) = range (a j) := by
    rw [range_widths (widths_anti B a)]
    ext i
    rw [mem_filter, ← show j ∈ range (widths B a i) ↔ _ from mem_range,
      range_widths ha, mem_filter]
    simp only [mem_range]
    exact ⟨fun hi => hi.2.2, fun hi => ⟨hi.trans_le (hd j), mem_range.mp hj, hi⟩⟩
  simpa using congrArg Finset.card h

/-! ## Logarithmic cost and gain of the rows -/

private noncomputable def cost (B k : ℕ) := ∑ j ∈ range k, B * log (primeAt j)

private noncomputable def gain (i : ℕ) := log (↑(i + 1) + 1) - log (i + 1)

private lemma row_formulas {B d n : ℕ} {w : ℕ → ℕ} (hw : Antitone w) (hb : ∀ i, w i ≤ B)
    (hn : number B (widths d w) = n) :
    B * log n = ∑ i ∈ range d, cost B (w i) ∧
    log n.divisors.card = ∑ i ∈ range d, (w i : ℝ) * gain i := by
  subst n
  constructor
  · change _ = ∑ i ∈ range d, ∑ j ∈ range (w i), B * log (primeAt j)
    rw [sum_by_rows hw hb (fun _ j => B * log (primeAt j)), number, Nat.cast_prod,
      log_prod, mul_sum]
    · refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_pow, log_pow, sum_const, card_range, nsmul_eq_mul]
      ring
    · intro j _
      exact_mod_cast (pow_pos (Nat.prime_nth_prime j).pos _).ne'
  · rw [card_number, Nat.cast_prod, log_prod (by intros; positivity)]
    have hsum (i : ℕ) : (w i : ℝ) * gain i = ∑ _j ∈ range (w i), gain i := by
      rw [sum_const, card_range, nsmul_eq_mul]
    simp_rw [hsum]
    rw [sum_by_rows hw hb (fun i _ => gain i)]
    refine sum_congr rfl fun j _ => ?_
    simpa [gain] using
      (sum_range_sub (fun i : ℕ => log (i + 1)) (widths d w j)).symm

-- A strict increase between primes at most `B` costs at least one unit on the scaled log axis.
private lemma log_gap {B p q : ℕ} (hp : 0 < p) (hpq : p < q) (hq : q ≤ B) :
    1 ≤ B * log q - B * log p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hp.trans hpq
  have hdiff : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have h := log_le_sub_one_of_pos (div_pos hp' hq')
  rw [log_div hp'.ne' hq'.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h hq'.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hq'.ne', mul_one] at h1
  rw [← mul_sub]
  exact le_trans (b := (q : ℝ) * (log q - log p)) (by linarith)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq)
      (sub_nonneg.mpr (log_le_log hp' (by exact_mod_cast hpq.le))))

private lemma cost_gap_lt {B a b m : ℕ} (hab : a < b) (hm : m + m = a + b)
    (hb : ∀ j < b, primeAt j ≤ B) : 1 ≤ cost B a + cost B b - 2 * cost B m := by
  let k := m - a
  have hstep (j : ℕ) (hj : j ∈ range k) :
      1 ≤ B * log (primeAt (m + j)) - B * log (primeAt (a + j)) := by
    apply log_gap (Nat.prime_nth_prime _).pos (primeAt_mono (by omega))
    apply hb
    have := mem_range.mp hj
    omega
  have hsum := sum_le_sum hstep
  rw [sum_const, card_range, nsmul_eq_mul, mul_one, sum_sub_distrib] at hsum
  have hpos : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hm' : cost B m = cost B a + ∑ j ∈ range k, B * log (primeAt (a + j)) := by
    rw [show m = a + k by omega, cost, sum_range_add]; rfl
  have hb' : cost B b = cost B m + ∑ j ∈ range k, B * log (primeAt (m + j)) := by
    rw [show b = m + k by omega, cost, sum_range_add]; rfl
  linarith

private lemma cost_gap {B a b m : ℕ} (hm : m + m = a + b)
    (ha : ∀ j < a, primeAt j ≤ B) (hb : ∀ j < b, primeAt j ≤ B) :
    (if a = b then (0 : ℝ) else 1) ≤ cost B a + cost B b - 2 * cost B m := by
  split_ifs with h
  · rw [show m = a by omega, h]; linarith
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact cost_gap_lt hlt hm hb
  rw [add_comm]
  exact cost_gap_lt hgt (by omega) ha

/-! ## Separating records with the same row parities -/

private noncomputable def parities (B n : ℕ) (i : Fin (Nat.log 2 (B ^ 2))) : Fin 2 :=
  ⟨widths B (exponents n) i % 2, Nat.mod_lt _ (by decide)⟩

private lemma log_divisors_lt {n m : ℕ} (hn : 0 < n) (hm : m.IsHighlyComposite) (h : n < m) :
    log n.divisors.card < log m.divisors.card := by
  have hpos := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  exact log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hm.2 n hn h)

private lemma record_gap {n m B : ℕ} (hn : n.IsHighlyComposite) (hm : m.IsHighlyComposite)
    (hnm : n < m) (hlt : m < primorial B) (he : parities B n = parities B m) :
    B * log n + 1 ≤ B * log m := by
  let d := Nat.log 2 (B ^ 2)
  let u := widths B (exponents n)
  let v := widths B (exponents m)
  obtain ⟨en, hnD, hu⟩ := diagram_bounds hn (hnm.trans hlt)
  obtain ⟨em, hmD, hv⟩ := diagram_bounds hm hlt
  obtain ⟨cn, gn⟩ := row_formulas (widths_anti _ _) (widths_le _ _)
    ((from_rows (exponents_anti hn) hnD).trans en)
  obtain ⟨cm, gm⟩ := row_formulas (widths_anti _ _) (widths_le _ _)
    ((from_rows (exponents_anti hm) hmD).trans em)
  -- Average the rows, not the columns: the new diagram has integral row lengths.
  let w := fun i => (u i + v i) / 2
  have hav (i : ℕ) (hi : i ∈ range d) : w i + w i = u i + v i := by
    have hp : u i % 2 = v i % 2 := congrArg Fin.val (congrFun he ⟨i, mem_range.mp hi⟩)
    unfold w
    omega
  have hw : Antitone w := fun i j hij => Nat.div_le_div_right
    (Nat.add_le_add (widths_anti B (exponents n) hij) (widths_anti B (exponents m) hij))
  have hwB (i : ℕ) : w i ≤ B := by
    have hu' : u i ≤ B := widths_le _ _ _
    have hv' : v i ≤ B := widths_le _ _ _
    unfold w
    omega
  let r := number B (widths d w)
  have hr : 0 < r := number_pos _ _
  obtain ⟨cr, gr⟩ := row_formulas hw hwB (show number B (widths d w) = r from rfl)
  -- Its divisor count is the geometric mean, so the first record cannot exceed it in size.
  have havg : 2 * log r.divisors.card = log n.divisors.card + log m.divisors.card := by
    rw [gr, gn, gm, two_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_mul, ← add_mul, ← Nat.cast_add, hav i hi, Nat.cast_add]
  have hstrict := log_divisors_lt hn.1 hm hnm
  have hnr : n ≤ r := by
    by_contra! h
    linarith only [havg, hstrict, log_divisors_lt hr hn h]
  have hcost := mul_le_mul_of_nonneg_left
    (log_le_log (by exact_mod_cast hn.1 : (0 : ℝ) < n) (Nat.cast_le.mpr hnr))
    (Nat.cast_nonneg (α := ℝ) B)
  -- At least one row differs, saving at least one unit of scaled log cost in total.
  obtain ⟨k, hk, hne⟩ : ∃ k ∈ range d, u k ≠ v k := by
    by_contra! heq
    apply hstrict.ne
    rw [gn, gm]
    exact sum_congr rfl fun i hi => congrArg (fun x : ℕ => (x : ℝ) * gain i) (heq i hi)
  have hs : 1 ≤ ∑ i ∈ range d, (if u i = v i then (0 : ℝ) else 1) := by
    simpa only [ite_eq_right hne] using single_le_sum
      (f := fun i => if u i = v i then (0 : ℝ) else 1) (by intros; split <;> norm_num) hk
  have hsave := hs.trans (sum_le_sum fun i hi => cost_gap (hav i hi) (hu i) (hv i))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← cr] at hsave
  change 1 ≤ (∑ i ∈ range d, cost B (u i)) + (∑ i ∈ range d, cost B (v i)) -
    2 * (B * log r) at hsave
  linarith only [hcost, hsave, cn, cm]

private lemma count_le {B : ℕ} (hB : 0 < B) (hprim : exp (B / 2) < primorial B) :
    highlyCompositeCount (exp (B / 2)) ≤ B ^ 4 := by
  let code := fun n : ℕ => (⌊B * log n⌋₊, parities B n)
  let bins := range (B ^ 2) ×ˢ (univ : Finset (Fin (Nat.log 2 (B ^ 2)) → Fin 2))
  have inj {n m : ℕ} (hn : n.IsHighlyComposite) (hm : m.IsHighlyComposite)
      (h : (m : ℝ) ≤ exp (B / 2)) (he : code n = code m) : m ≤ n := by
    by_contra! hnm
    have hlt : m < primorial B := by exact_mod_cast h.trans_lt hprim
    have hg := record_gap hn hm hnm hlt (congrArg Prod.snd he)
    have hfloor : ⌊B * log n⌋₊ = ⌊B * log m⌋₊ := congrArg Prod.fst he
    have hn' := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (log_natCast_nonneg n))
    rw [hfloor] at hn'
    linarith only [hn', hg, Nat.lt_floor_add_one (B * log m)]
  calc
    highlyCompositeCount (exp (B / 2)) ≤ (bins : Set _).ncard := by
      unfold highlyCompositeCount
      refine Set.ncard_le_ncard_of_injOn (t := (bins : Set _)) code ?_ ?_
      · intro n hn
        refine mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩
        have hlog := (log_le_iff_le_exp (by exact_mod_cast hn.1.1 : (0 : ℝ) < n)).mpr hn.2
        apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg B) (log_natCast_nonneg n))).mpr
        rw [Nat.cast_pow, sq]
        exact mul_lt_mul_of_pos_left (hlog.trans_lt (half_lt_self (by positivity)))
          (by positivity)
      · intro n hn m hm he
        exact le_antisymm (inj hm.1 hn.1 hn.2 he.symm) (inj hn.1 hm.1 hm.2 he)
    _ = B ^ 2 * 2 ^ Nat.log 2 (B ^ 2) := by
      rw [Set.ncard_coe_finset]
      simp [bins]
    _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
    _ = B ^ 4 := by ring

/-- **The count of highly composite numbers does not dominate every power of log.**
It is not the case that for every integer $k \ge 1$ there is a real $c > 0$ such that
$Q(x) \ge c (\log x)^k$ for all sufficiently large real $x$, where $Q(x)$ counts the positive
integers $n \le x$ with more divisors than every smaller positive integer.

This refutes [Erdős Problem 381](highly-composite-count-beats-log-powers.md).

Source: T. F. Bloom, Erdős Problems, Problem #381, https://www.erdosproblems.com/381
(not read; unverified).

Source: Resolution via Problem #381: [J.-L. Nicolas, *Répartition des nombres hautement composés
de Ramanujan*, Canadian J. Math. (1971), pp. 116–130][nicolas1971repartition]
(not read; unverified). -/
public theorem highlyCompositeCountBeatsLogPowers_refuted :
    ¬ highlyCompositeCountBeatsLogPowers := by
  intro h
  obtain ⟨c, hc, hlower⟩ := h 5 (by decide)
  have ht : Tendsto (fun B : ℕ => exp (B / 2)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  obtain ⟨B, hB, hprim, hlarge, hlow⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((Nat.tendsto_log_primorial_div_atTop.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (32 / c))).and
        (ht.eventually hlower)))).exists
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hu : exp (B / 2) < primorial B := by
    apply lt_of_not_ge
    intro he
    have hlog := (log_le_iff_le_exp (by exact_mod_cast primorial_pos B)).mpr he
    linarith [(lt_div_iff₀ hB').mp hprim]
  have hub : (highlyCompositeCount (exp (B / 2)) : ℝ) ≤ (B : ℝ) ^ 4 := by
    exact_mod_cast count_le hB hu
  rw [log_exp] at hlow
  linarith only [hlow, hub, mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hlarge)
    (pow_pos hB' 4)]

end MathlibExt.NumberTheory.HighlyCompositeCountErdosProblem381Wanted
