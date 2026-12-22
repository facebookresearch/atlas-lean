/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexample
public import MathlibExt.NumberTheory.NormalNumber
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Campbell's decimal concatenation

At the end of a complete decade, the final zeros in the blocks of that decade alone
account for more digits than simple normality permits.
-/

namespace MetaMathlibExt

namespace CampbellNonnormality

private def blockPrefix (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => campbellBlock (i + 1)

private theorem blockPrefix_succ (n : ℕ) :
    blockPrefix (n + 1) = blockPrefix n ++ campbellBlock (n + 1) := by
  simp [blockPrefix, List.range_succ]

private theorem block_nonempty (n : ℕ) : campbellBlock n ≠ [] := by
  unfold campbellBlock
  split_ifs with h
  · simp
  · simpa using Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr h

private theorem blockPrefix_length (n : ℕ) : n ≤ (blockPrefix n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := List.length_pos_iff.mpr (block_nonempty (n + 1))
    simp only [blockPrefix_succ, List.length_append]
    omega

private theorem prefix_mono {n m : ℕ} (h : n ≤ m) : blockPrefix n <+: blockPrefix m := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m _ ih => rw [blockPrefix_succ]; exact ih.trans (List.prefix_append _ _)

private theorem digit_at {n i : ℕ} (hi : i < (blockPrefix n).length) :
    campbellConcatDigit i = (blockPrefix n)[i] := by
  have hj : i < (blockPrefix (i + 1)).length := Nat.lt_of_lt_of_le (by omega) (blockPrefix_length _)
  change (blockPrefix (i + 1)).getD i 0 = _
  rw [← List.getElem_eq_getD (h := hj)]
  rcases le_total (i + 1) n with h | h
  · exact (prefix_mono h).getElem hj
  · exact ((prefix_mono h).getElem hi).symm

private theorem digit_lt (i : ℕ) : campbellConcatDigit i < 10 := by
  have hi : i < (blockPrefix (i + 1)).length := Nat.lt_of_lt_of_le (by omega) (blockPrefix_length _)
  rw [digit_at hi]
  have hmem : (blockPrefix (i + 1))[i] ∈ blockPrefix (i + 1) := List.getElem_mem hi
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hmem
  unfold campbellBlock at hj
  split_ifs at hj with h
  · simp only [List.mem_singleton] at hj
    omega
  · exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hj)

private theorem h2_le_sq {n : ℕ} (hn : 0 < n) : campbellH2 n ≤ n ^ 2 := by
  set p := 10 ^ Nat.log 10 n
  have hp : p ≤ n := Nat.pow_log_le_self 10 hn.ne'
  have hb {i : ℕ} (hi : i ≤ n) : campbellH1 i ≤ n := by
    unfold campbellH1
    split_ifs with h
    · omega
    · exact (Nat.pow_log_le_self 10 (by omega)).trans hi
  have h₁ : (∑ i ∈ Finset.Icc 1 p, campbellH1 i) ≤ p * n := by
    simpa using Finset.sum_le_sum (s := Finset.Icc 1 p) (g := fun _ => n)
      (fun i hi => hb ((Finset.mem_Icc.mp hi).2.trans hp))
  have h₂ : (∑ i ∈ Finset.Icc (p + 1) n, campbellH1 i) ≤ (n - p) * n := by
    simpa using Finset.sum_le_sum (s := Finset.Icc (p + 1) n) (g := fun _ => n)
      (fun i hi => hb (Finset.mem_Icc.mp hi).2)
  exact (Nat.add_le_add ((Nat.mul_div_le _ p).trans h₁) h₂).trans_eq (by
    rw [← Nat.add_mul, Nat.add_sub_of_le hp, pow_two])

private theorem factor_block {k n : ℕ} (hk : 1 ≤ k) (hlo : 10 ^ k ≤ n)
    (hhi : n < 10 ^ (k + 1)) : ∃ q : ℕ, 0 < q ∧ campbellH2 n = 10 ^ k * q := by
  set p := 10 ^ k with hpow
  have h10 : 10 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have h1p : campbellH1 p = p := by
    rw [campbellH1, ite_eq_right h10.not_gt, hpow, Nat.log_pow (by decide)]
  have hsum : p ≤ ∑ i ∈ Finset.Icc 1 p, campbellH1 i := by
    calc p = campbellH1 p := h1p.symm
         _ ≤ _ := Finset.single_le_sum_of_canonicallyOrdered (f := campbellH1)
           (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hlast : ∑ i ∈ Finset.Icc (p + 1) n, campbellH1 i = (n - p) * p := by
    rw [Finset.sum_const_nat (m := p) (by
      intro i hi
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
      simp [campbellH1, show ¬ i < 10 by omega,
        Nat.log_eq_of_pow_le_of_lt_pow (b := 10) (by omega : p ≤ i) (h₂.trans_lt hhi), hpow])]
    simp
  refine ⟨(∑ i ∈ Finset.Icc 1 p, campbellH1 i) / p + (n - p), ?_, ?_⟩
  · have := Nat.div_pos hsum (by omega)
    omega
  · simp only [campbellH2, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi, ← hpow, hlast, Nat.mul_add]
    rw [Nat.mul_comm (n - p)]

private theorem block_suffix {k n : ℕ} (hk : 1 ≤ k) (hlo : 10 ^ k ≤ n)
    (hhi : n < 10 ^ (k + 1)) : ∃ ds, campbellBlock n = ds ++ List.replicate k 0 := by
  obtain ⟨q, hq, heq⟩ := factor_block hk hlo hhi
  have hpos : 0 < 10 ^ k * q := by positivity
  simp only [campbellBlock, heq, ite_eq_right hpos.ne',
    Nat.digits_base_pow_mul (by decide : 1 < 10) hq, List.reverse_append, List.reverse_replicate]
  exact ⟨_, rfl⟩

private theorem future_zero (i : ℕ) : ∃ j ≥ i, campbellConcatDigit j = 0 := by
  let p := 10 ^ (i + 1)
  have hp : i + 1 < p := Nat.lt_pow_self (by decide : 1 < 10)
  obtain ⟨ds, hds⟩ := block_suffix (k := i + 1) (n := p) (by omega) le_rfl
    (Nat.pow_lt_pow_right (by decide : 1 < 10) (Nat.lt_succ_self _))
  let l := blockPrefix (p - 1) ++ ds
  have heq : blockPrefix p = l ++ List.replicate (i + 1) 0 := by
    have h : p - 1 + 1 = p := by omega
    calc blockPrefix p = blockPrefix (p - 1) ++ campbellBlock p := by
           simpa only [h] using blockPrefix_succ (p - 1)
         _ = _ := by rw [hds, ← List.append_assoc]
  have hj : l.length < (blockPrefix p).length := by simp [heq]
  refine ⟨l.length, ?_, ?_⟩
  · have := blockPrefix_length (p - 1)
    dsimp [l]
    simp only [List.length_append]
    omega
  · rw [digit_at hj]
    simp [heq]

private theorem block_length_le {n k : ℕ} (hn : 0 < n) (hlt : n < 10 ^ (k + 1)) :
    (campbellBlock n).length ≤ 2 * (k + 1) + 1 := by
  unfold campbellBlock
  split_ifs with h
  · simp
  · rw [List.length_reverse, Nat.digits_length_le_iff (by decide)]
    have hsq : n ^ 2 < (10 ^ (k + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    rw [← pow_mul, Nat.mul_comm (k + 1) 2] at hsq
    exact (h2_le_sq hn).trans_lt (hsq.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

private def stream (j : ℕ) : Fin 10 := ⟨campbellConcatDigit j, digit_lt j⟩

private noncomputable def tailValue (n : ℕ) : ℝ := Real.ofDigits (fun j => stream (j + n))

-- A zero in every tail rules out the alternate decimal expansion ending in nines.
private theorem tail_lt_one (n : ℕ) : tailValue n < 1 := by
  obtain ⟨j, hj, hzero⟩ := future_zero n
  let top : ℕ → Fin 10 := fun _ => 9
  have htop : Real.ofDigits top = 1 := Real.ofDigits_const_last_eq_one 9
  rw [← htop]
  apply Real.summable_ofDigitsTerm.tsum_lt_tsum (i := j - n) _ _ Real.summable_ofDigitsTerm
  · intro i
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hi := (stream (i + n)).isLt
    exact_mod_cast (show (stream (i + n)).val ≤ (top i).val by dsimp [top]; omega)
  · have hzn : campbellConcatDigit (j - n + n) = 0 := by rwa [Nat.sub_add_cancel hj]
    simp [Real.ofDigitsTerm, stream, hzn, top]

private theorem tail_step (n : ℕ) :
    10 * tailValue n = (campbellConcatDigit n : ℝ) + tailValue (n + 1) := by
  change 10 * Real.ofDigits (fun j => stream (j + n)) = _
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun j => stream (j + n)) 1]
  simp [Real.ofDigitsTerm, stream, tailValue, Nat.add_assoc, Nat.add_comm 1 n]
  ring

private def prefixValue : ℕ → ℕ
  | 0 => 0
  | n + 1 => 10 * prefixValue n + campbellConcatDigit n

private theorem scaled_value (n : ℕ) :
    (10 : ℝ) ^ n * campbellConstant = (prefixValue n : ℝ) + tailValue n := by
  induction n with
  | zero => simp [prefixValue, tailValue, Real.ofDigits, Real.ofDigitsTerm, stream,
      campbellConstant, div_eq_mul_inv]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, tail_step, prefixValue]
    push_cast
    ring

private theorem real_digit (i : ℕ) :
    NormalNumber.digitSeq 10 campbellConstant i = campbellConcatDigit i := by
  have h := scaled_value 0
  simp only [pow_zero, one_mul, prefixValue, Nat.cast_zero, zero_add] at h
  have hx : campbellConstant ∈ Set.Ico 0 1 := h ▸ ⟨Real.ofDigits_nonneg _, tail_lt_one 0⟩
  rw [NormalNumber.digitSeq, Int.fract_eq_self.mpr hx]
  have hfloor : ⌊(10 : ℝ) ^ (i + 1) * campbellConstant⌋₊ = prefixValue (i + 1) := by
    have hnonneg : 0 ≤ tailValue (i + 1) := Real.ofDigits_nonneg _
    rw [scaled_value, Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hnonneg)]
    exact ⟨le_add_of_nonneg_right hnonneg, by linarith [tail_lt_one (i + 1)]⟩
  simp [hfloor, prefixValue, Nat.mod_eq_of_lt (digit_lt i)]

private theorem count_real_digits (n : ℕ) :
    ((Finset.range (blockPrefix n).length).filter (fun i =>
      NormalNumber.digitSeq 10 campbellConstant i = 0)).card = (blockPrefix n).count 0 := by
  classical
  let l := blockPrefix n
  have heq : (List.range l.length).map campbellConcatDigit = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simpa using digit_at (n := n) hj
  simp only [real_digit]
  change ((Finset.range l.length).filter (fun i => campbellConcatDigit i = 0)).card = l.count 0
  have h := (List.nodup_range (n := l.length)).card_eq_countP
    (P := fun i => campbellConcatDigit i = 0)
  rw [← heq, List.count_eq_countP, List.countP_map] at ⊢
  have hrange : (List.range l.length).toFinset = Finset.range l.length := by ext i; simp
  have hb (a : ℕ) : (a == 0) = decide (a = 0) := by by_cases h₀ : a = 0 <;> simp [h₀]
  simpa [Function.comp_def, heq, hrange, hb] using h

private theorem prefix_upper (k n : ℕ) (hn : n < 10 ^ (k + 1)) :
    (blockPrefix n).length ≤ n * (2 * (k + 1) + 1) := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih =>
    rw [blockPrefix_succ, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (block_length_le (by omega) hn)

-- The final decade alone supplies `9 * 10^k` disjoint blocks with `k` trailing zeros each.
private theorem prefix_lower {k : ℕ} (hk : 1 ≤ k) :
    9 * 10 ^ k * k ≤ (blockPrefix (10 ^ (k + 1) - 1)).count 0 := by
  let p := 10 ^ k
  have hp : 0 < p := by dsimp [p]; positivity
  have bound (r : ℕ) (hr : r ≤ 9 * p) : r * k ≤ (blockPrefix (p - 1 + r)).count 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hlo : p ≤ p - 1 + r + 1 := by omega
      have hhi : p - 1 + r + 1 < 10 ^ (k + 1) := by rw [pow_succ]; dsimp [p] at *; omega
      obtain ⟨ds, hds⟩ := block_suffix hk hlo hhi
      rw [← Nat.add_assoc, blockPrefix_succ, hds, List.count_append, List.count_append,
        List.count_replicate_self, Nat.succ_mul]
      have := ih (by omega)
      omega
  have heq : 10 ^ (k + 1) - 1 = p - 1 + 9 * p := by rw [pow_succ]; dsimp [p] at *; omega
  rw [heq]
  exact bound (9 * p) le_rfl

private def endpoint (k : ℕ) : ℕ := (blockPrefix (10 ^ (k + 1) - 1)).length

private theorem endpoint_tendsto : Filter.Tendsto endpoint Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono (f := id) _ Filter.tendsto_id
  intro k
  have h : k + 1 < 10 ^ (k + 1) := Nat.lt_pow_self (by decide : 1 < 10)
  exact (show k ≤ 10 ^ (k + 1) - 1 by omega).trans (blockPrefix_length _)

-- Along the complete-decade prefixes this lower bound tends to 9/20. No limit for the
-- observed frequency is needed.
private theorem frequency_bound {k : ℕ} (hk : 1 ≤ k) :
    (9 : ℝ) / (20 + 30 / k) ≤
      (((Finset.range (endpoint k)).filter (fun i =>
        NormalNumber.digitSeq 10 campbellConstant i = 0)).card : ℝ) / endpoint k := by
  let p := 10 ^ k
  let m := 10 ^ (k + 1) - 1
  have hp : 0 < p := by dsimp [p]; positivity
  have hm : m < 10 ^ (k + 1) := by dsimp [m]; exact Nat.sub_lt (by positivity) (by decide)
  have hmle : m ≤ 10 * p := by dsimp [p, m]; rw [pow_succ']; omega
  have hu : endpoint k ≤ 10 * p * (2 * (k + 1) + 1) :=
    (prefix_upper k m hm).trans (Nat.mul_le_mul_right _ hmle)
  have hl : 9 * p * k ≤ (blockPrefix m).count 0 := prefix_lower hk
  have hmpos : 0 < m := by dsimp [m]; rw [pow_succ']; dsimp [p] at hp; omega
  have he : 0 < endpoint k := hmpos.trans_le (blockPrefix_length _)
  have hu' : (endpoint k : ℝ) ≤ 10 * (p : ℝ) * (2 * ((k : ℝ) + 1) + 1) := by exact_mod_cast hu
  have hl' : 9 * (p : ℝ) * k ≤ ((blockPrefix m).count 0 : ℝ) := by exact_mod_cast hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he' : (0 : ℝ) < endpoint k := by exact_mod_cast he
  rw [show ((Finset.range (endpoint k)).filter _).card = (blockPrefix m).count 0 from
    count_real_digits m]
  have hrewrite : (9 : ℝ) / (20 + 30 / k) =
      (9 * (p : ℝ) * k) / (10 * p * (2 * ((k : ℝ) + 1) + 1)) := by
    field_simp
    ring
  rw [hrewrite]
  exact div_le_div₀ (by positivity) hl' he' hu'

end CampbellNonnormality

open CampbellNonnormality in
/-- **Campbell's concatenation of $h_2$ is not normal in base $10$.** Let $h_2$ be Campbell's
sequence and let $c_0, c_1, c_2, \ldots$ be the base-$10$ digits of $h_2(1), h_2(2), \ldots$,
each number written most significant digit first and the numbers written one after another (with
$h_2(n) = 0$ written as the single digit $0$). The real number
$\sum_{j \ge 0} c_j 10^{-(j+1)} = 0.c_0c_1c_2\ldots$ is not normal in base $10$.

Source: John M. Campbell, *A Counterexample to a Purported Construction of Normal Numbers*,
Journal of Integer Sequences 29 (2026), Article 26.3.4, Theorem 8
(`jis-2026-26.3.4-thm-8`). -/
public theorem not_isNormalInBase_campbellConstant :
    ¬ NormalNumber.IsNormalInBase 10 campbellConstant := by
  intro h
  have hfreq := (h.isSimplyNormalInBase 0 (by decide)).comp endpoint_tendsto
  have hsmall : Filter.Tendsto (fun k : ℕ => (30 : ℝ) / k) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop tendsto_natCast_atTop_atTop _
  have hbound : Filter.Tendsto (fun k : ℕ => (9 : ℝ) / (20 + 30 / k)) Filter.atTop
      (nhds (9 / 20)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (9 : ℝ))).div
      ((tendsto_const_nhds (x := (20 : ℝ))).add hsmall) (by norm_num)
  have habs := le_of_tendsto_of_tendsto hbound hfreq
    (Filter.eventually_atTop.mpr ⟨1, fun _ hk => frequency_bound hk⟩)
  norm_num at habs

end MetaMathlibExt
