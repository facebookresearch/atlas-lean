/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import MathlibExt.NumberTheory.LurothDiophantineApproximation
public import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup
public import MathlibExt.NumberTheory.MetricDiophantineApproximation
import MathlibExt.NumberTheory.LurothBorelBernstein
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension bounds for Lüroth well approximable sets

`MetaMathlibExt.dimH_lurothWellApproximableSet_bounds` bounds the dimension in terms of the
upper and lower orders of the approximation function.
-/

namespace MetaMathlibExt

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

@[expose] public section

section Helpers

-- Store the last digit separately. Each stored digit is shifted down by two.
private abbrev Word := Σ n : ℕ, ℕ × (Fin n → ℕ)

private def digits (w : Word) (k : ℕ) : ℕ :=
  if hk : k < w.1 then w.2.2 ⟨k, hk⟩ + 2 else w.2.1 + 2

private noncomputable def wordOf (x : ℝ) (n : ℕ) : Word :=
  ⟨n, lurothDigitSeq x n - 2, fun k => lurothDigitSeq x k - 2⟩

private theorem digit_ge_two {x : ℝ} (hx : x ∈ Ioc 0 1) (n : ℕ) :
    2 ≤ lurothDigitSeq x n := by
  have he := lurothConvergent_lt_le x hx n
  have hp := one_div_pos.mp (he.1.trans_le he.2)
  have hd := pos_of_mul_pos_left hp (Nat.cast_nonneg _)
  have hd' : (1 : ℝ) < lurothDigitSeq x n := sub_pos.mp hd
  exact_mod_cast hd'

private theorem digits_wordOf {x : ℝ} (hx : x ∈ Ioc 0 1) {n k : ℕ} (hk : k ≤ n) :
    digits (wordOf x n) k = lurothDigitSeq x k := by
  by_cases h : k < n
  · simpa [digits, wordOf, h] using Nat.sub_add_cancel (digit_ge_two hx k)
  · have he : k = n := by omega
    subst k
    simpa [digits, wordOf] using Nat.sub_add_cancel (digit_ge_two hx n)

private def den (w : Word) : ℕ := lurothDenominator (digits w) w.1

private noncomputable def left (w : Word) : ℝ := lurothConvergent (digits w) w.1

private def triple (w : Word) : ℚ × ℕ × ℕ :=
  (lurothConvergent (digits w) w.1, den w, w.2.1 + 2)

private theorem den_wordOf {x : ℝ} (hx : x ∈ Ioc 0 1) {n k : ℕ} (hk : k ≤ n) :
    lurothDenominator (digits (wordOf x n)) k = lurothDenominator (lurothDigitSeq x) k := by
  unfold lurothDenominator
  rw [digits_wordOf hx hk]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [digits_wordOf hx ((Finset.mem_range.mp hj).le.trans hk)]

private theorem triple_wordOf {x : ℝ} (hx : x ∈ Ioc 0 1) (n : ℕ) :
    triple (wordOf x n) =
      (lurothConvergent (lurothDigitSeq x) n, lurothDenominator (lurothDigitSeq x) n,
        lurothDigitSeq x n) := by
  have hc : lurothConvergent (digits (wordOf x n)) n =
      lurothConvergent (lurothDigitSeq x) n := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [den_wordOf hx (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  exact Prod.ext hc (Prod.ext (den_wordOf hx le_rfl) (Nat.sub_add_cancel (digit_ge_two hx n)))

private def block (j : ℕ) : ℝ := (j + 2) * (j + 1)

private theorem block_ge_two (j : ℕ) : 2 ≤ block j := by
  unfold block
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem den_eq (w : Word) :
    (den w : ℝ) = ((w.2.1 : ℝ) + 2) * ∏ j : Fin w.1, block (w.2.2 j) := by
  rw [den, lurothDenominator, Nat.cast_mul, Nat.cast_prod, ← Fin.prod_univ_eq_prod_range]
  simp [block, digits, Fin.is_lt, Nat.cast_add, Nat.cast_ofNat]

private theorem den_ge (w : Word) : (2 : ℝ) ^ w.1 ≤ den w := by
  rw [den_eq]
  calc
    (2 : ℝ) ^ w.1 = ∏ _ : Fin w.1, (2 : ℝ) := by simp
    _ ≤ ∏ j : Fin w.1, block (w.2.2 j) :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => block_ge_two (w.2.2 j)
    _ ≤ _ := le_mul_of_one_le_left
      (Finset.prod_nonneg fun j _ => (block_ge_two (w.2.2 j)).trans' (by norm_num)) (by
        linarith [Nat.cast_nonneg (α := ℝ) w.2.1])

private theorem den_pos (w : Word) : 0 < (den w : ℝ) :=
  (pow_pos (by norm_num) _).trans_le (den_ge w)

private theorem tendsto_den_wordOf (x : ℝ) :
    Tendsto (fun n => (den (wordOf x n) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => den_ge (wordOf x n))
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private noncomputable def cost (p : ℝ) (w : Word) : ℝ≥0∞ :=
  ENNReal.ofReal ((den w : ℝ) ^ (-p))

private theorem block_mass : (∑' j : ℕ, ENNReal.ofReal (block j)⁻¹) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have hb (j : ℕ) : 0 ≤ (block j)⁻¹ :=
    inv_nonneg.mpr ((block_ge_two j).trans' (by norm_num))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hb j), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h (j : ℕ) : (block j)⁻¹ = ((j : ℝ) + 1)⁻¹ - (((j + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    push_cast
    unfold block
    field_simp
    ring
  simp_rw [h]
  rw [Finset.sum_range_sub' (fun j => ((j : ℝ) + 1)⁻¹)]
  push_cast
  rw [zero_add, inv_one, sub_le_self_iff]
  positivity

private theorem sum_word_prod (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' d : Fin n → ℕ, ∏ j, f (d j)) = (∑' j, f j) ^ n := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq]
    let g (j : ℕ) (d : Fin n → ℕ) := ∏ k, f ((Fin.cons j d : Fin (n + 1) → ℕ) k)
    change (∑' p : ℕ × (Fin n → ℕ), g p.1 p.2) = _
    rw [tsum_prod (f := g)]
    simp_rw [g, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, pow_succ']

private theorem cost_eq (p : ℝ) (w : Word) :
    cost p w = ENNReal.ofReal (((w.2.1 : ℝ) + 2) ^ (-p)) *
      ∏ j : Fin w.1, ENNReal.ofReal (block (w.2.2 j) ^ (-p)) := by
  rw [cost, den_eq, Real.mul_rpow (by positivity)
    (Finset.prod_nonneg fun j _ => (block_ge_two (w.2.2 j)).trans' (by norm_num)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  congr 1
  induction (Finset.univ : Finset (Fin w.1)) using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      Real.mul_rpow ((block_ge_two _).trans' (by norm_num))
        (Finset.prod_nonneg fun k _ => (block_ge_two (w.2.2 k)).trans' (by norm_num)),
      ENNReal.ofReal_mul (Real.rpow_nonneg ((block_ge_two _).trans' (by norm_num)) _), ih]

-- The sum over the preceding digits decreases geometrically with the word length.
private theorem cost_sum_ne_top {p : ℝ} (hp : 1 < p) : (∑' w, cost p w) ≠ ∞ := by
  have hs : (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 2) ^ (-p))) ≠ ∞ := by
    have h := (summable_nat_add_iff 2).2 (Real.summable_nat_rpow.mpr (by linarith : -p < -1))
    push_cast at h
    exact h.tsum_ofReal_ne_top
  have hlt : (∑' j : ℕ, ENNReal.ofReal (block j ^ (-p))) < 1 := by
    calc
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (1 - p)) * ENNReal.ofReal (block j)⁻¹ := by
        apply tsum_le_tsum
        intro j
        have hj : 0 < block j := (by norm_num : (0 : ℝ) < 2).trans_le (block_ge_two j)
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        apply ENNReal.ofReal_le_ofReal
        rw [show -p = (1 - p) + (-1) by ring, Real.rpow_add hj, Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) (block_ge_two j) (by linarith))
          (inv_nonneg.mpr hj.le)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 - p)) := by
        rw [ENNReal.tsum_mul_left]
        simpa using mul_le_mul_right block_mass (ENNReal.ofReal ((2 : ℝ) ^ (1 - p)))
      _ < 1 := ENNReal.ofReal_lt_one.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  rw [tsum_sigma']
  have hrow (n : ℕ) : (∑' d : ℕ × (Fin n → ℕ), cost p ⟨n, d⟩) =
      (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 2) ^ (-p))) *
        (∑' j : ℕ, ENNReal.ofReal (block j ^ (-p))) ^ n := by
    rw [tsum_prod (f := fun (j : ℕ) (d : Fin n → ℕ) => cost p ⟨n, j, d⟩)]
    calc
      _ = ∑' j : ℕ, ∑' d : Fin n → ℕ, ENNReal.ofReal (((j : ℝ) + 2) ^ (-p)) *
          ∏ k, ENNReal.ofReal (block (d k) ^ (-p)) := by
        simp only [cost_eq]
      _ = _ := by
        have hprod := sum_word_prod (fun k => ENNReal.ofReal (block k ^ (-p))) n
        simp_rw [ENNReal.tsum_mul_left, hprod]
        rw [ENNReal.tsum_mul_right]
  simp_rw [hrow, ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hs ((tsum_geometric_lt_top.mpr hlt).ne)

private theorem power_upper {a : ℝ} (ha : 1 ≤ a) :
    dimH (lurothWellApproximableSet (fun q => (q : ℝ) ^ (1 - a))) ≤ ENNReal.ofReal a⁻¹ := by
  apply dimH_le
  intro s hs
  by_contra! h
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hsa : a⁻¹ < (s : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (inv_nonneg.mpr ha0.le)] at h
  have hp : 1 < a * (s : ℝ) := by
    rw [inv_eq_one_div, div_lt_iff₀ ha0] at hsa
    simpa [mul_comm] using hsa
  let D (N : ℕ) := ENNReal.ofReal (((2 : ℝ) ^ N) ^ (-a))
  let T (N : ℕ) (w : Word) : Set ℝ :=
    if N ≤ w.1 then Icc (left w) (left w + (den w : ℝ) ^ (-a)) else ∅
  have hlim : Tendsto D atTop (𝓝 0) := by
    have ht := (tendsto_rpow_atTop ha0).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa [D, Function.comp_def, Real.rpow_neg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
      using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp ht)
  have hdiam (N : ℕ) (w : Word) (hw : N ≤ w.1) :
      ediam (T N w) = ENNReal.ofReal ((den w : ℝ) ^ (-a)) := by
    simp [T, hw, Real.ediam_Icc]
  have hbound (N : ℕ) (w : Word) : ediam (T N w) ≤ D N := by
    by_cases hw : N ≤ w.1
    · rw [hdiam N w hw]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hw).trans (den_ge w)) (by linarith))
    · simp [T, hw]
  have hcov (N : ℕ) : lurothWellApproximableSet (fun q => (q : ℝ) ^ (1 - a)) ⊆ ⋃ w, T N w := by
    intro x hx
    obtain ⟨n, hn, he⟩ := frequently_atTop.mp hx.2 N
    have hc : left (wordOf x n) = (lurothConvergent (lurothDigitSeq x) n : ℝ) :=
      congrArg (fun t : ℚ × ℕ × ℕ => (t.1 : ℝ)) (triple_wordOf hx.1 n)
    have hq : den (wordOf x n) = lurothDenominator (lurothDigitSeq x) n :=
      den_wordOf hx.1 le_rfl
    have hpos := (lurothConvergent_lt_le x hx.1 n).1
    rw [← hc] at hpos
    rw [← hq, ← hc, abs_of_pos hpos] at he
    have hr : (den (wordOf x n) : ℝ) ^ (1 - a) / den (wordOf x n) =
        (den (wordOf x n) : ℝ) ^ (-a) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (den (wordOf x n) : ℝ)]
      rw [← Real.rpow_sub (den_pos _)]
      congr 1
      ring
    rw [hr] at he
    exact mem_iUnion.mpr ⟨wordOf x n, by
      rw [show T N (wordOf x n) = _ from ite_eq_left hn]
      exact ⟨(sub_pos.mp hpos).le, (sub_lt_iff_lt_add'.mp he).le⟩⟩
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) _ D hlim T
    (.of_forall hbound) (.of_forall hcov)
  apply cost_sum_ne_top hp (top_unique ?_)
  rw [← hs]
  apply hμ.trans (liminf_le_of_frequently_le' (.of_forall fun N => tsum_le_tsum fun w => ?_))
  by_cases hw : N ≤ w.1
  · rw [hdiam N w hw]
    calc
      _ = ENNReal.ofReal (((den w : ℝ) ^ (-a)) ^ (s : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (den_pos w).le _) s.2
      _ ≤ cost (a * (s : ℝ)) w := by rw [← Real.rpow_mul (den_pos w).le, cost, neg_mul]
  · have hs0 : 0 < (s : ℝ) := (inv_pos.mpr ha0).trans hsa
    simp [T, hw, ENNReal.zero_rpow_of_pos hs0]

private noncomputable def window (a : ℝ) (w : Word) : ℝ := (den w : ℝ) ^ (-a)

private noncomputable def cylinderLength (w : Word) : ℝ :=
  1 / (((w.2.1 : ℝ) + 1) * den w)

private def eligible (a : ℝ) (w : Word) : Prop :=
  triple w ∈ lurothTripleSet ∧ window a w ≤ cylinderLength w

private theorem window_pos (a : ℝ) (w : Word) : 0 < window a w :=
  Real.rpow_pos_of_pos (den_pos w) _

private theorem window_le {a : ℝ} (ha : 1 ≤ a) (w : Word) :
    window a w ≤ 1 / (den w : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (den_ge w)
  · linarith

-- Almost surely the last digit is small enough that the power window fits its cylinder.
private theorem ae_eligible {a : ℝ} (ha : 1 < a) :
    ∀ᵐ x : ℝ, x ∈ Ioc 0 1 → ∀ᶠ n in atTop, eligible a (wordOf x n) := by
  let b : ℝ := (2 : ℝ) ^ (a - 1)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (sub_pos.mpr ha)
  have hsum : Summable fun n : ℕ => (b ^ n)⁻¹ := by
    simpa only [inv_pow] using
      (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hb).le)
        (inv_lt_one_of_one_lt₀ hb))
  have hnull := (volume_lurothDigit_ge_zero_one (fun n => b ^ n) (fun n =>
    pow_pos (zero_lt_one.trans hb) n)).1 hsum
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxI
  have hd : ∀ᶠ n in atTop, (lurothDigitSeq x n : ℝ) < b ^ n :=
    not_frequently.mp (fun h => hx ⟨hxI, h⟩) |>.mono fun _ h => lt_of_not_ge h
  filter_upwards [hd] with n hn
  let w := wordOf x n
  have hden := den_pos w
  have hd' : (lurothDigitSeq x n : ℝ) ≤ (den w : ℝ) ^ (a - 1) := hn.le.trans (by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (a - 1), Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) (den_ge w) (sub_nonneg.mpr ha.le))
  refine ⟨mem_lurothTripleSet_iff.mpr ⟨x, hxI, n, triple_wordOf hxI n⟩, ?_⟩
  have hlast : ((w.2.1 : ℝ) + 2) = lurothDigitSeq x n := by
    exact_mod_cast congrArg (fun t : ℚ × ℕ × ℕ => t.2.2) (triple_wordOf hxI n)
  calc
    window a w = ((den w : ℝ) ^ (a - 1) * den w)⁻¹ := by
      rw [window, Real.rpow_neg hden.le]
      conv_rhs => arg 1; arg 2; rw [← Real.rpow_one (den w : ℝ)]
      rw [← Real.rpow_add hden]
      congr 2
      ring
    _ ≤ cylinderLength w := by
      rw [cylinderLength, one_div]
      have hfactor : ((w.2.1 : ℝ) + 1) ≤ (den w : ℝ) ^ (a - 1) := by linarith
      have hp : 0 < (den w : ℝ) ^ (a - 1) * den w :=
        mul_pos (Real.rpow_pos_of_pos hden _) hden
      have hp' : 0 < ((w.2.1 : ℝ) + 1) * den w := by positivity
      exact (inv_le_inv₀ hp hp').mpr (mul_le_mul_of_nonneg_right hfactor hden.le)

private theorem big_den_eventually (code : Word → ℕ) (B : ℝ) :
    ∀ᶠ k in atTop, ∀ w, code w = k → B < (den w : ℝ) := by
  have hpos : 0 < (max 1 B) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _
  have ht := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top
    (cost_sum_ne_top (show (1 : ℝ) < 2 by norm_num))
  have he := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hpos))
  have hf : {w | ¬ cost 2 w < ENNReal.ofReal ((max 1 B) ^ (-2 : ℝ))}.Finite :=
    Filter.eventually_cofinite.mp he
  obtain ⟨K, hK⟩ := (hf.image code).bddAbove
  filter_upwards [eventually_gt_atTop K] with k hk w hw
  by_contra! h
  apply hk.not_ge (hK ⟨w, ?_, hw⟩)
  exact not_lt.mpr (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (den_pos w) (h.trans (le_max_right _ _)) (by norm_num)))

private theorem power_lower_at {a s : ℝ} (ha : 1 < a) (hs : 0 < s) (hsa : s < a⁻¹) :
    ENNReal.ofReal s ≤ dimH (lurothWellApproximableSet (fun q => (q : ℝ) ^ (1 - a))) := by
  classical
  let : Encodable Word := Encodable.ofCountable Word
  let code : Word → ℕ := Encodable.encode
  let data (k : ℕ) : Option Word :=
    if h : ∃ w, code w = k ∧ eligible a w then some (Classical.choose h) else none
  have data_spec {k : ℕ} {w : Word} (h : data k = some w) : code w = k ∧ eligible a w := by
    unfold data at h
    split at h
    · next he =>
      have heq := Option.some.inj h
      exact heq ▸ Classical.choose_spec he
    · simp at h
  have data_code (w : Word) (hw : eligible a w) : data (code w) = some w := by
    have he : ∃ v, code v = code w ∧ eligible a v := ⟨w, rfl, hw⟩
    have hchoose := (Classical.choose_spec he).1
    dsimp only [data]
    rw [dite_eq_left he, Encodable.encode_injective hchoose]
  -- Put a closed ball strictly inside each eligible window.
  let r (k : ℕ) : ℝ := ((data k).map fun w => window a w / 4).getD 0
  let c (k : ℕ) : ℝ := ((data k).map fun w => left w + window a w / 2).getD 0
  have hr {k : ℕ} {w : Word} (h : data k = some w) : r k = window a w / 4 := by simp [r, h]
  have hc {k : ℕ} {w : Word} (h : data k = some w) : c k = left w + window a w / 2 := by
    simp [c, h]
  have hr0 (k : ℕ) : 0 ≤ r k := by
    cases h : data k with
    | none => simp [r, h]
    | some w => rw [hr h]; exact div_nonneg (window_pos a w).le (by norm_num)
  have hsmall {k : ℕ} {w : Word} (h : data k = some w) :
      closedBall (c k) (r k) ⊆ Ioo (left w) (left w + window a w) := by
    intro x hx
    rw [mem_closedBall, hc h, hr h, Real.dist_eq, abs_le] at hx
    have hp := window_pos a w
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub (k : ℕ) : closedBall (c k) (r k) ⊆ Icc 0 1 := by
    cases h : data k with
    | none => simp [r, c, h]
    | some w =>
      refine (hsmall h).trans ?_
      intro x hx
      exact Ioo_subset_Icc_self (Ioo_subset_Ioo_of_mem_lurothTripleSet (data_spec h).2.1
        ⟨hx.1, hx.2.trans_le (add_le_add_right (window_le ha.le w) _)⟩)
  have hlim : Tendsto r atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun b hb => .of_forall fun k => hb.trans_le (hr0 k), fun b hb => ?_⟩
    filter_upwards [big_den_eventually code b⁻¹] with k hk
    cases h : data k with
    | none => simpa [r, h] using hb
    | some w =>
      have hq' : 1 / (den w : ℝ) < b := by
        rw [one_div, inv_lt_comm₀ (den_pos w) hb]
        exact hk w (data_spec h).1
      rw [hr h]
      linarith [window_le ha.le w]
  have hinflate (x : ℝ) : ∀ᶠ n in atTop,
      2 / (den (wordOf x n) : ℝ) ≤ (window a (wordOf x n) / 4) ^ s := by
    have he : 0 < 1 - a * s := by
      have h := (lt_div_iff₀ (zero_lt_one.trans ha)).mp (show s < 1 / a by rwa [one_div])
      linarith
    have ht := ((tendsto_rpow_atTop he).comp (tendsto_den_wordOf x)).eventually_ge_atTop
      (2 * (4 : ℝ) ^ s)
    filter_upwards [ht] with n hn
    let w := wordOf x n
    have hq := den_pos w
    change 2 * (4 : ℝ) ^ s ≤ (den w : ℝ) ^ (1 - a * s) at hn
    change 2 / (den w : ℝ) ≤ (window a w / 4) ^ s
    rw [window, Real.div_rpow (Real.rpow_nonneg hq.le _) (by norm_num), ← Real.rpow_mul hq.le,
      div_le_div_iff₀ hq (by positivity)]
    rw [Real.rpow_sub hq, Real.rpow_one, div_eq_mul_inv] at hn
    rwa [neg_mul, Real.rpow_neg hq.le, mul_comm ((↑(den w) : ℝ) ^ (a * s))⁻¹]
  have hfull : volume (Icc (0 : ℝ) 1 ∩
      limsup (fun k => closedBall (c k) (r k ^ s)) atTop) = 1 := by
    apply le_antisymm ((measure_mono inter_subset_left).trans_eq (by simp [Real.volume_Icc]))
    rw [← show volume (Ioc (0 : ℝ) 1) = 1 by simp [Real.volume_Ioc]]
    apply measure_mono_ae
    filter_upwards [ae_eligible ha] with x hx hxI
    refine ⟨Ioc_subset_Icc_self hxI, mem_limsup_iff_frequently_mem.mpr
      (frequently_atTop.mpr fun K => ?_)⟩
    have hfinite : {n : ℕ | code (wordOf x n) < K}.Finite :=
      (finite_lt_nat K).preimage (show Function.Injective (fun n => code (wordOf x n)) from
        fun m n h => congrArg Sigma.fst (Encodable.encode_injective h)).injOn
    obtain ⟨M, hM⟩ := hfinite.bddAbove
    obtain ⟨n, hn, hbig, hnM⟩ :=
      ((hx hxI).and ((hinflate x).and (eventually_gt_atTop M))).exists
    let w := wordOf x n
    have hw := data_code w hn
    refine ⟨code w, le_of_not_gt (fun h => hnM.not_ge (hM h)), ?_⟩
    rw [mem_closedBall, hr hw, hc hw]
    apply le_trans _ hbig
    have he := lurothConvergent_lt_le x hxI n
    have hc' : left w = (lurothConvergent (lurothDigitSeq x) n : ℝ) :=
      congrArg (fun t : ℚ × ℕ × ℕ => (t.1 : ℝ)) (triple_wordOf hxI n)
    have hq : den w = lurothDenominator (lurothDigitSeq x) n := den_wordOf hxI le_rfl
    have hd : (1 : ℝ) ≤ (lurothDigitSeq x n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ lurothDigitSeq x n := by exact_mod_cast digit_ge_two hxI n
      linarith
    have hxle : x - left w ≤ 1 / (den w : ℝ) := by
      rw [hc']
      exact he.2.trans (one_div_le_one_div_of_le (den_pos w)
        (by rw [← hq]; exact le_mul_of_one_le_left (den_pos w).le hd))
    rw [Real.dist_eq, abs_le]
    rw [← hc'] at he
    have hqpos : 0 ≤ 1 / (den w : ℝ) := by positivity
    have hwle := window_le ha.le w
    have hwpos := window_pos a w
    rw [show (2 : ℝ) / den w = 2 * (1 / den w) by ring]
    constructor <;> linarith [he.1]
  have hs1 : s < 1 := hsa.trans_le (inv_le_one_of_one_le₀ ha.le)
  have hdim := (hausdorffMeasure_limsup_closedBall_of_volume c r s hs hs1 hr0 hsub hlim hfull).2
  let L := lurothWellApproximableSet (fun q => (q : ℝ) ^ (1 - a))
  have hin : limsup (fun k => closedBall (c k) (r k)) atTop ⊆ L ∪ {0} := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    left
    have hfreq := mem_limsup_iff_frequently_mem.mp hx
    have ha' : 0 ≤ a - 1 := sub_nonneg.mpr ha.le
    have hp : (fun q : ℕ => (q : ℝ) ^ (1 - a)) =
        fun q : ℕ => ((q : ℝ) ^ (a - 1))⁻¹ := by
      funext q
      rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
    change x ∈ lurothWellApproximableSet _
    rw [hp, lurothWellApproximableSet_rpow_eq_limsup _ ha']
    change Set.Infinite _
    rw [← Set.not_finite]
    intro hfinite
    have hf := (hfinite.image (fun t : ℚ × ℕ × ℕ => (t.2.1 : ℝ))).bddAbove
    obtain ⟨B, hB⟩ := hf
    obtain ⟨k, hk, hlarge⟩ := (hfreq.and_eventually (big_den_eventually code B)).exists
    cases he : data k with
    | none => exact hx0 (by simpa [c, r, he] using hk)
    | some w =>
      obtain ⟨hcode, hw⟩ := data_spec he
      have hm := hsmall he hk
      apply (hlarge w hcode).not_ge (hB ⟨triple w, ?_, rfl⟩)
      have hw' : window a w ≤ (((w.2.1 : ℝ) + 1) * den w)⁻¹ := by
        simpa [cylinderLength, one_div] using hw.2
      refine ⟨hw.1, ⟨hm.1, ?_⟩, ⟨hm.1, ?_⟩⟩
      · simpa [triple, left, window, Real.rpow_neg (den_pos w).le,
          show 1 + (a - 1) = a by ring] using hm.2
      · have hle := hm.2.le.trans (add_le_add_right hw' (left w))
        simpa [triple, left, Nat.cast_add, show ∀ y : ℝ, y + 2 - 1 = y + 1 from
          fun y => by ring] using hle
  have hbound := dimH_mono hin
  rw [dimH_union, dimH_singleton, max_eq_left (show (0 : ℝ≥0∞) ≤ dimH L from zero_le)] at hbound
  exact hdim.trans hbound

private theorem power_lower {a : ℝ} (ha : 1 < a) :
    ENNReal.ofReal a⁻¹ ≤ dimH (lurothWellApproximableSet (fun q => (q : ℝ) ^ (1 - a))) := by
  by_contra! h
  obtain ⟨d, hd, hd'⟩ := exists_between h
  have hd0 : 0 < d := zero_le.trans_lt hd
  have hdt : d ≠ ∞ := ne_top_of_lt hd'
  have hs0 : 0 < d.toReal := ENNReal.toReal_pos hd0.ne' hdt
  have hs : d.toReal < a⁻¹ := ENNReal.toReal_lt_of_lt_ofReal hd'
  exact hd.not_ge (by simpa [ENNReal.ofReal_toReal hdt] using power_lower_at ha hs0 hs)

private theorem eventually_mono_set {ψ χ : ℕ → ℝ} (h : ∀ᶠ q in atTop, ψ q ≤ χ q) :
    lurothWellApproximableSet ψ ⊆ lurothWellApproximableSet χ := by
  intro x hx
  have hq := (tendsto_den_wordOf x).eventually_ge_atTop
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp h
  have he : ∀ᶠ n in atTop, Q ≤ lurothDenominator (lurothDigitSeq x) n := by
    filter_upwards [hq (Q : ℝ)] with n hn
    have hn' : Q ≤ den (wordOf x n) := by exact_mod_cast hn
    rwa [show den (wordOf x n) = _ from den_wordOf hx.1 le_rfl] at hn'
  exact ⟨hx.1, (hx.2.and_eventually he).mono fun n ⟨hn, hn'⟩ =>
    hn.trans_le (div_le_div_of_nonneg_right (hQ _ hn') (Nat.cast_nonneg _))⟩

private theorem power_le_of_ratio_lt {q : ℕ} {z a : ℝ} (hq : 1 < (q : ℝ))
    (hz : 0 < z) (hz1 : z ≤ 1)
    (h : ENNReal.ofReal (-Real.log z / Real.log q) < ENNReal.ofReal (a - 1)) :
    (q : ℝ) ^ (1 - a) ≤ z := by
  have hq0 := zero_lt_one.trans hq
  have hr : 0 ≤ -Real.log z / Real.log q :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hz.le hz1)) (Real.log_pos hq).le
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr] at h
  apply ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hq0 _) hz).mp ?_).le
  rw [Real.log_rpow hq0]
  have := (div_lt_iff₀ (Real.log_pos hq)).mp h
  linarith

private theorem le_power_of_lt_ratio {q : ℕ} {z a : ℝ} (hq : 1 < (q : ℝ))
    (hz : 0 < z) (ha : 1 < a)
    (h : ENNReal.ofReal (a - 1) < ENNReal.ofReal (-Real.log z / Real.log q)) :
    z ≤ (q : ℝ) ^ (1 - a) := by
  have hq0 := zero_lt_one.trans hq
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr ha.le)] at h
  apply ((Real.log_lt_log_iff hz (Real.rpow_pos_of_pos hq0 _)).mp ?_).le
  rw [Real.log_rpow hq0]
  have := (lt_div_iff₀ (Real.log_pos hq)).mp h
  linarith

private theorem real_scale {d : ℝ≥0∞} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ a : ℝ, 1 < a ∧ ENNReal.ofReal a⁻¹ = d ∧
      1 + ENNReal.ofReal (a - 1) = d⁻¹ := by
  have hdf : d ≠ ∞ := ne_top_of_lt hd1
  have hr0 : 0 < d.toReal := ENNReal.toReal_pos hd0.ne' hdf
  have hr1 : d.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hd1
  let a := d.toReal⁻¹
  have ha : 1 < a := by
    dsimp [a]
    rw [lt_inv_comm₀ zero_lt_one hr0, inv_one]
    exact hr1
  refine ⟨a, ha, by simp [a, ENNReal.ofReal_toReal hdf], ?_⟩
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr ha.le),
    show 1 + (a - 1) = a by ring, ENNReal.ofReal_inv_of_pos hr0, ENNReal.ofReal_toReal hdf]

end Helpers

/-- **Dimension bounds for Lüroth well approximable sets.** Let $\psi$ be a function from the
natural numbers to $(0, 1]$. Let $L(\psi)$ be the set of $x \in (0, 1]$ such that
$|x - P_n(x)/Q_n(x)| < \psi(Q_n(x))/Q_n(x)$ for infinitely many $n$, where $P_n(x)/Q_n(x)$ is the
$n$-th Lüroth convergent of $x$ and $Q_n(x)$ its Lüroth denominator. Let
$\tau_\psi = \liminf_{q \to \infty} (-\log \psi(q) / \log q)$ and
$\bar\tau_\psi = \limsup_{q \to \infty} (-\log \psi(q) / \log q)$, taken in $[0, \infty]$, be the
lower and upper orders at infinity of $1/\psi$. Then
$1/(1 + \bar\tau_\psi) \le \dim_H L(\psi) \le 1/(1 + \tau_\psi)$, where $1/\infty = 0$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 7. -/
public theorem dimH_lurothWellApproximableSet_bounds (ψ : ℕ → ℝ)
    (hψ0 : ∀ q, 0 < ψ q) (hψ1 : ∀ q, ψ q ≤ 1) :
    (1 + upperOrderAtInfinity ψ)⁻¹ ≤ dimH (lurothWellApproximableSet ψ) ∧
      dimH (lurothWellApproximableSet ψ) ≤ (1 + lowerOrderAtInfinity ψ)⁻¹ := by
  have hdim : dimH (lurothWellApproximableSet ψ) ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  have hb (t : ℝ≥0∞) : (1 + t)⁻¹ ≤ 1 := by
    simp
  constructor
  · by_contra! h
    obtain ⟨d, hd, hd'⟩ := exists_between h
    obtain ⟨a, ha, hea, had⟩ := real_scale (zero_le.trans_lt hd) (hd'.trans_le (hb _))
    have ht : upperOrderAtInfinity ψ < ENNReal.ofReal (a - 1) := by
      have hi := ENNReal.inv_lt_inv.mpr hd'
      rw [inv_inv, ← had] at hi
      exact lt_of_add_lt_add_left hi
    have hc : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (1 - a) ≤ ψ q := by
      filter_upwards [eventually_lt_of_limsup_lt ht, eventually_ge_atTop 2] with q hq hq'
      exact power_le_of_ratio_lt (by exact_mod_cast hq') (hψ0 q) (hψ1 q) hq
    exact hd.not_ge (hea ▸ (power_lower ha).trans (dimH_mono (eventually_mono_set hc)))
  · by_contra! h
    obtain ⟨d, hd, hd'⟩ := exists_between h
    obtain ⟨a, ha, hea, had⟩ := real_scale (zero_le.trans_lt hd) (hd'.trans_le hdim)
    have ht : ENNReal.ofReal (a - 1) < lowerOrderAtInfinity ψ := by
      have hi := ENNReal.inv_lt_inv.mpr hd
      rw [inv_inv, ← had] at hi
      exact lt_of_add_lt_add_left hi
    have hc : ∀ᶠ q : ℕ in atTop, ψ q ≤ (q : ℝ) ^ (1 - a) := by
      filter_upwards [eventually_lt_of_lt_liminf ht, eventually_ge_atTop 2] with q hq hq'
      exact le_power_of_lt_ratio (by exact_mod_cast hq') (hψ0 q) ha hq
    exact hd'.not_ge (hea ▸ (dimH_mono (eventually_mono_set hc)).trans (power_upper ha.le))

end

end MetaMathlibExt
