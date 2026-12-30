/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Dynamics.ScottishBook116b

/-!
# Random two-sided binary digits

For independent fair digits `d n`, `n ∈ ℤ`, the number `pos k d = ∑_{n < k} d n 2ⁿ` is the position
of a point in a random dyadic interval of length `2 ^ k`, the intervals for different `k` being
nested. The number `pos k d` is uniformly distributed on `[0, 2 ^ k]` and independent of the digits
`d n`, `n ≥ k` (`map_pos_trunc`), and
`pos (k + p) (shiftBy p d) = 2 ^ p * pos k d` (`pos_shiftBy`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DyadicDigits

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Dynamics.ScottishBook116bWanted (coinFlip)

/-- The law of independent fair digits indexed by `ℤ`: the product of fair coins. -/
noncomputable def digitMeasure : Measure (ℤ → Bool) := Measure.infinitePi fun _ ↦ coinFlip

/-- The law of the digits is a probability measure. -/
instance instIsProbabilityMeasureDigitMeasure : IsProbabilityMeasure digitMeasure := by
  unfold digitMeasure
  infer_instance

/-- A binary digit as a real number: `1` for `true` and `0` for `false`. -/
def dig (b : Bool) : ℝ := if b then 1 else 0

/-- Digits are nonnegative. -/
private theorem dig_nonneg (b : Bool) : 0 ≤ dig b := by cases b <;> simp [dig]

/-- Digits are at most one. -/
private theorem dig_le_one (b : Bool) : dig b ≤ 1 := by cases b <;> simp [dig]

/-- The position `∑_{n < k} d n 2ⁿ` in the dyadic interval of length `2 ^ k`. -/
noncomputable def pos (k : ℤ) (d : ℤ → Bool) : ℝ :=
  ∑' n : ℕ, dig (d (k - 1 - n)) * (2 : ℝ) ^ (k - 1 - n)

private theorem zpow_sub_nat (k : ℤ) (n : ℕ) :
    (2 : ℝ) ^ (k - 1 - n) = (2 : ℝ) ^ k * ((1 / 2) * (1 / 2) ^ n) := by
  rw [sub_sub, zpow_sub₀ two_ne_zero, show (1 : ℤ) + n = ((1 + n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_add, pow_one, one_div, inv_pow, div_eq_mul_inv, mul_inv]

private theorem summable_geom (k : ℤ) : Summable fun n : ℕ ↦ (2 : ℝ) ^ (k - 1 - n) := by
  simp only [zpow_sub_nat]
  exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _

private theorem tsum_geom (k : ℤ) : ∑' n : ℕ, (2 : ℝ) ^ (k - 1 - n) = (2 : ℝ) ^ k := by
  simp only [zpow_sub_nat]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem summable_pos (k : ℤ) (d : ℤ → Bool) :
    Summable fun n : ℕ ↦ dig (d (k - 1 - n)) * (2 : ℝ) ^ (k - 1 - n) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (dig_nonneg _) (by positivity))
    (fun n ↦ mul_le_of_le_one_left (by positivity) (dig_le_one _)) (summable_geom k)

/-- Positions are nonnegative. -/
theorem pos_nonneg (k : ℤ) (d : ℤ → Bool) : 0 ≤ pos k d :=
  tsum_nonneg fun n ↦ mul_nonneg (dig_nonneg _) (by positivity)

/-- The position `pos k d` is at most the length `2 ^ k` of the interval. -/
theorem pos_le (k : ℤ) (d : ℤ → Bool) : pos k d ≤ (2 : ℝ) ^ k := by
  rw [← tsum_geom k]
  exact (summable_pos k d).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_left (by positivity) (dig_le_one _)) (summable_geom k)

/-- The position in the next larger dyadic interval is `pos k d`, plus `2 ^ k` when the digit of
index `k` is one. -/
theorem pos_succ (k : ℤ) (d : ℤ → Bool) : pos (k + 1) d = dig (d k) * (2 : ℝ) ^ k + pos k d := by
  rw [pos, (summable_pos (k + 1) d).tsum_eq_zero_add, pos]
  congr 1
  · simp
  · refine tsum_congr fun n ↦ ?_
    have : k + 1 - 1 - ((n + 1 : ℕ) : ℤ) = k - 1 - n := by push_cast; ring
    rw [this]

/-- The value of a digit is a measurable function. -/
theorem measurable_dig : Measurable dig := measurable_from_top

/-- The position is a measurable function of the digits. -/
theorem measurable_pos (k : ℤ) : Measurable (pos k) :=
  Measurable.tsum fun n ↦
    (measurable_dig.comp (measurable_pi_apply (k - 1 - (n : ℤ)))).mul_const _

/-! ### Shifting and truncating digits -/

/-- The digits shifted by `p`: the digit of index `n` of `shiftBy p d` is that of index `n - p` of
`d` (`shiftBy_apply`). This is `SymbolicDynamics.FullShift.shift` of Mathlib by `-p`. -/
def shiftBy (p : ℤ) : (ℤ → Bool) → ℤ → Bool := SymbolicDynamics.FullShift.shift (-p)

/-- The digit of index `n` of `shiftBy p d` is the digit of index `n - p` of `d`. -/
theorem shiftBy_apply (p : ℤ) (d : ℤ → Bool) (n : ℤ) : shiftBy p d n = d (n - p) :=
  congrArg d (neg_add_eq_sub p n)

/-- The digits of index at least `k`, all others being replaced by zero. -/
def trunc (k : ℤ) (d : ℤ → Bool) : ℤ → Bool := fun n ↦ if k ≤ n then d n else false

/-- Shifting the digits is measurable. -/
theorem measurable_shiftBy (p : ℤ) : Measurable (shiftBy p) :=
  (SymbolicDynamics.FullShift.continuous_shift (-p)).measurable

/-- Truncating the digits is measurable. -/
theorem measurable_trunc (k : ℤ) : Measurable (trunc k) :=
  measurable_pi_iff.2 fun n ↦ by
    by_cases h : k ≤ n
    · simpa [trunc, h] using measurable_pi_apply n
    · simp [trunc, h]

/-- Shifting the digits preserves their law. -/
theorem measurePreserving_shiftBy (p : ℤ) :
    MeasurePreserving (shiftBy p) digitMeasure digitMeasure :=
  ⟨measurable_shiftBy p, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ coinFlip)
    (f := fun n ↦ -p + n) (add_right_injective (-p))⟩

/-- Shifting by `q` and then by `p` is shifting by `p + q`. -/
theorem shiftBy_shiftBy (p q : ℤ) (d : ℤ → Bool) :
    shiftBy p (shiftBy q d) = shiftBy (p + q) d := by
  simp only [shiftBy, neg_add_rev, SymbolicDynamics.FullShift.shift_add]

/-- Shifting by zero is the identity. -/
theorem shiftBy_zero (d : ℤ → Bool) : shiftBy 0 d = d := by
  simp only [shiftBy, neg_zero, SymbolicDynamics.FullShift.shift_zero]

/-- Shifting the digits by `p` multiplies the position by `2 ^ p`, the scale going from `k` to
`k + p`. -/
theorem pos_shiftBy (k p : ℤ) (d : ℤ → Bool) :
    pos (k + p) (shiftBy p d) = (2 : ℝ) ^ p * pos k d := by
  rw [pos, pos, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [shiftBy_apply]
  have h1 : k + p - 1 - (n : ℤ) - p = k - 1 - n := by ring
  have h2 : k + p - 1 - (n : ℤ) = p + (k - 1 - n) := by ring
  rw [h1, h2, zpow_add₀ two_ne_zero]
  ring

/-- Truncating at `k + p` after a shift by `p` is shifting by `p` after truncating at `k`. -/
theorem trunc_shiftBy (k p : ℤ) (d : ℤ → Bool) :
    trunc (k + p) (shiftBy p d) = shiftBy p (trunc k d) := by
  funext n
  simp only [trunc, shiftBy_apply]
  by_cases h : k + p ≤ n
  · rw [ite_eq_left_iff.2 fun h' ↦ absurd h h', ite_eq_left_iff.2 fun h' ↦ absurd (by linarith) h']
  · rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h, ite_eq_right_iff.2 fun h' ↦ absurd (by linarith) h]

/-- Truncating at `k` and then at `l ≥ k` is truncating at `l`. -/
theorem trunc_trunc_of_le {k l : ℤ} (h : k ≤ l) (d : ℤ → Bool) :
    trunc l (trunc k d) = trunc l d := by
  funext n
  simp only [trunc]
  by_cases hl : l ≤ n
  · simp [hl, h.trans hl]
  · simp [hl]

/-- The integer whose binary digits are the `j` digits `d (k - 1), …, d (k - j)`, in this order. -/
def val (k : ℤ) : ℕ → (ℤ → Bool) → ℤ
  | 0, _ => 0
  | j + 1, d => 2 * val k j d + if d (k - 1 - j) then 1 else 0

/-- The position `pos k d` is `2 ^ (k - j)` times the integer formed by the `j` digits below `k`,
plus the position at the scale `k - j`. -/
theorem pos_eq_val (k : ℤ) (j : ℕ) (d : ℤ → Bool) :
    pos k d = (2 : ℝ) ^ (k - j) * val k j d + pos (k - j) d := by
  induction j with
  | zero => simp [val]
  | succ j ih =>
    have h := pos_succ (k - 1 - j) d
    have e1 : k - 1 - (j : ℤ) + 1 = k - j := by ring
    have e2 : k - ((j + 1 : ℕ) : ℤ) = k - 1 - j := by push_cast; ring
    have e3 : (2 : ℝ) ^ (k - (j : ℤ)) = 2 * (2 : ℝ) ^ (k - 1 - (j : ℤ)) := by
      rw [← e1, zpow_add_one₀ two_ne_zero, mul_comm]
    rw [e1] at h
    rw [ih, h, e2, val, e3]
    push_cast
    cases d (k - 1 - j) <;> simp [dig] <;> ring

/-- The integer formed by the `j` digits below `k` determines these digits. -/
theorem eq_of_val_eq {k : ℤ} {j : ℕ} {d d' : ℤ → Bool} (h : val k j d = val k j d') :
    ∀ i < j, d (k - 1 - i) = d' (k - 1 - i) := by
  induction j with
  | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    simp only [val] at h
    have hb : d (k - 1 - j) = d' (k - 1 - j) := by
      cases h1 : d (k - 1 - j) <;> cases h2 : d' (k - 1 - j) <;> simp only [h1, h2] at h ⊢ <;>
        (simp at h; omega)
    have hv : val k j d = val k j d' := by
      rw [hb] at h
      omega
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact ih hv i h'
    · exact hb

/-! ### The law of the positions -/

private theorem measurePreserving_flip (i : ℤ) :
    MeasurePreserving (fun d : ℤ → Bool ↦ Function.update d i (!(d i))) digitMeasure
      digitMeasure := by
  have hf : ∀ j : ℤ, Measurable (if j = i then Bool.not else id : Bool → Bool) :=
    fun _ ↦ measurable_from_top
  have hcoin : ∀ j : ℤ,
      coinFlip.map (if j = i then Bool.not else id : Bool → Bool) = coinFlip := by
    intro j
    split_ifs
    · rw [coinFlip, Measure.map_add _ _ measurable_from_top,
        Measure.map_smul _ measurable_from_top.aemeasurable,
        Measure.map_smul _ measurable_from_top.aemeasurable, Measure.map_dirac' measurable_from_top,
        Measure.map_dirac' measurable_from_top, add_comm]
      rfl
    · exact Measure.map_id
  have hfun : (fun d : ℤ → Bool ↦ Function.update d i (!(d i))) =
      fun d j ↦ (if j = i then Bool.not else id : Bool → Bool) (d j) := by
    funext d j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [hfun]
  refine ⟨measurable_pi_iff.2 fun j ↦ (hf j).comp (measurable_pi_apply j), ?_⟩
  rw [digitMeasure, Measure.infinitePi_map_pi _ hf]
  congr 1
  funext j
  exact hcoin j

/-- The unit interval is the union of its two halves. -/
private theorem lintegral_halves {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u in Icc (0 : ℝ) 1, g ((0 + u) / 2)) + (∫⁻ u in Icc (0 : ℝ) 1, g ((1 + u) / 2)) =
      2 * ∫⁻ u in Icc (0 : ℝ) 1, g u := by
  have key : ∀ b : ℝ, ∫⁻ u in Icc (0 : ℝ) 1, g ((b + u) / 2) =
      2 * ∫⁻ v in Icc (b / 2) ((b + 1) / 2), g v := by
    intro b
    have hm : Measurable fun u : ℝ ↦ (b + u) / 2 := (measurable_const.add measurable_id).div_const _
    have hvol : (volume : Measure ℝ).map (fun u ↦ (b + u) / 2) = (2 : ℝ≥0∞) • volume := by
      have h1 : (fun u : ℝ ↦ (b + u) / 2) = (fun u ↦ b / 2 + u) ∘ fun u ↦ (2 : ℝ)⁻¹ * u := by
        funext u
        simp only [Function.comp_apply]
        ring
      rw [h1, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
        Real.map_volume_mul_left (by norm_num), Measure.map_smul _
          (measurable_const_add _).aemeasurable, map_add_left_eq_self]
      norm_num
    have hset : Icc (0 : ℝ) 1 = (fun u : ℝ ↦ (b + u) / 2) ⁻¹' Icc (b / 2) ((b + 1) / 2) := by
      ext u
      simp only [mem_Icc, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
    calc ∫⁻ u in Icc (0 : ℝ) 1, g ((b + u) / 2)
        = ∫⁻ v in Icc (b / 2) ((b + 1) / 2), g v ∂(volume.map fun u ↦ (b + u) / 2) := by
          rw [setLIntegral_map measurableSet_Icc hg hm, ← hset]
      _ = _ := by rw [hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have e0 : Icc ((0 : ℝ) / 2) ((0 + 1) / 2) = Icc 0 (1 / 2) := by norm_num
  have e1 : Icc ((1 : ℝ) / 2) ((1 + 1) / 2) = Icc (1 / 2) 1 := by norm_num
  have h1 : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  have hd : Disjoint (Icc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
    Set.disjoint_left.2 fun u hu hu' ↦ absurd hu'.1 (not_lt.2 hu.2)
  have h2 : ∫⁻ u in Ioc (1 / 2 : ℝ) 1, g u = ∫⁻ u in Icc (1 / 2 : ℝ) 1, g u :=
    setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume) (a := (1 / 2 : ℝ)) (b := 1))
  rw [key 0, key 1, ← mul_add, e0, e1, h1, lintegral_union measurableSet_Ioc hd, h2]

/-- The position with the digits below `k - m` replaced by a uniform variable. -/
private noncomputable def approx (k : ℤ) (m : ℕ) (d : ℤ → Bool) (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.range m, dig (d (k - 1 - n)) * (2 : ℝ) ^ (k - 1 - n) + (2 : ℝ) ^ (k - m) * u

private theorem measurable_approx (k : ℤ) (m : ℕ) :
    Measurable fun z : (ℤ → Bool) × ℝ ↦ approx k m z.1 z.2 := by
  have h : ∀ i : ℤ, Measurable fun z : (ℤ → Bool) × ℝ ↦ dig (z.1 i) := fun i ↦
    measurable_dig.comp ((measurable_pi_apply i).comp measurable_fst)
  have h1 : Measurable fun z : (ℤ → Bool) × ℝ ↦
      ∑ n ∈ Finset.range m, dig (z.1 (k - 1 - n)) * (2 : ℝ) ^ (k - 1 - n) :=
    Finset.measurable_sum _ fun n _ ↦ (h (k - 1 - (n : ℤ))).mul_const _
  have h2 : Measurable fun z : (ℤ → Bool) × ℝ ↦ (2 : ℝ) ^ (k - m) * z.2 :=
    measurable_snd.const_mul _
  have h3 : (fun z : (ℤ → Bool) × ℝ ↦ approx k m z.1 z.2) =
      (fun z ↦ ∑ n ∈ Finset.range m, dig (z.1 (k - 1 - n)) * (2 : ℝ) ^ (k - 1 - n)) +
        fun z ↦ (2 : ℝ) ^ (k - m) * z.2 := by
    funext z
    rfl
  rw [h3]
  exact h1.add h2

private theorem approx_succ (k : ℤ) (m : ℕ) (d : ℤ → Bool) (u : ℝ) :
    approx k (m + 1) d u = approx k m d ((dig (d (k - 1 - m)) + u) / 2) := by
  rw [approx, approx, Finset.sum_range_succ, add_assoc]
  congr 1
  have h1 : (2 : ℝ) ^ (k - m) = 2 * (2 : ℝ) ^ (k - 1 - m) := by
    rw [show k - (m : ℤ) = 1 + (k - 1 - m) by ring, zpow_add₀ two_ne_zero, zpow_one]
  have h2 : (2 : ℝ) ^ (k - ((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (k - 1 - m) := by
    congr 1
    push_cast
    ring
  rw [h1, h2]
  ring

private theorem lintegral_approx_succ (k : ℤ) (m : ℕ) {F : ℝ × (ℤ → Bool) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ d, (∫⁻ u in Icc (0 : ℝ) 1, F (approx k (m + 1) d u, trunc k d)) ∂digitMeasure =
      ∫⁻ d, (∫⁻ u in Icc (0 : ℝ) 1, F (approx k m d u, trunc k d)) ∂digitMeasure := by
  set i : ℤ := k - 1 - m with hi
  set f : (ℤ → Bool) → (ℤ → Bool) := fun d ↦ Function.update d i (!(d i)) with hf
  have hGm : Measurable fun z : (ℤ → Bool) × ℝ ↦ F (approx k m z.1 z.2, trunc k z.1) :=
    hF.comp ((measurable_approx k m).prodMk ((measurable_trunc k).comp measurable_fst))
  -- flipping the digit `i` changes neither the higher digits nor the truncation
  have hflip1 : ∀ d u, approx k m (f d) u = approx k m d u := by
    intro d u
    rw [approx, approx]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have : k - 1 - (n : ℤ) ≠ i := by
      have := Finset.mem_range.1 hn
      omega
    simp only [hf, Function.update_of_ne this]
  have hflip2 : ∀ d, trunc k (f d) = trunc k d := by
    intro d
    funext n
    simp only [trunc, hf]
    split_ifs with h
    · exact Function.update_of_ne (by omega) _ _
    · rfl
  set H : (ℤ → Bool) → ℝ≥0∞ := fun d ↦
    ∫⁻ u in Icc (0 : ℝ) 1, F (approx k m d ((dig (d i) + u) / 2), trunc k d) with hH
  have hHm : Measurable H := by
    have h1 : Measurable fun z : (ℤ → Bool) × ℝ ↦
        F (approx k m z.1 ((dig (z.1 i) + z.2) / 2), trunc k z.1) :=
      hGm.comp (measurable_fst.prodMk (((measurable_dig.comp
        ((measurable_pi_apply i).comp measurable_fst)).add measurable_snd).div_const _))
    exact h1.lintegral_prod_right'
  have hsum : ∀ d, H d + H (f d) =
      2 * ∫⁻ u in Icc (0 : ℝ) 1, F (approx k m d u, trunc k d) := by
    intro d
    have hg : Measurable fun v ↦ F (approx k m d v, trunc k d) :=
      hGm.comp measurable_prodMk_left
    rw [← lintegral_halves hg]
    have hfi : f d i = !(d i) := by simp [hf]
    simp only [hH, hflip1, hflip2, hfi]
    cases d i
    · simp [dig]
    · rw [add_comm]
      simp [dig]
  have h2 : 2 * ∫⁻ d, H d ∂digitMeasure =
      2 * ∫⁻ d, (∫⁻ u in Icc (0 : ℝ) 1, F (approx k m d u, trunc k d)) ∂digitMeasure := by
    rw [← lintegral_const_mul _ hGm.lintegral_prod_right', ← lintegral_congr hsum,
      lintegral_add_left hHm, (measurePreserving_flip i).lintegral_comp hHm, two_mul]
  have h3 := (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h2
  rw [← h3]
  refine lintegral_congr fun d ↦ lintegral_congr fun u ↦ ?_
  rw [approx_succ]

/-- **The law of the positions.** The position `pos k d` is uniform on `[0, 2 ^ k]` and independent
of the digits of index at least `k`. -/
theorem map_pos_trunc (k : ℤ) :
    digitMeasure.map (fun d ↦ (pos k d, trunc k d)) =
      (digitMeasure.prod (volume.restrict (Icc (0 : ℝ) 1))).map
        fun z ↦ ((2 : ℝ) ^ k * z.2, trunc k z.1) := by
  set ν : Measure ((ℤ → Bool) × ℝ) := digitMeasure.prod (volume.restrict (Icc (0 : ℝ) 1)) with hν
  have hνp : IsProbabilityMeasure ν := by
    constructor
    rw [hν, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  set Φ : ℕ → (ℤ → Bool) × ℝ → ℝ × (ℤ → Bool) :=
    fun m z ↦ (approx k m z.1 z.2, trunc k z.1) with hΦ
  have hΦm : ∀ m, Measurable (Φ m) := fun m ↦
    (measurable_approx k m).prodMk ((measurable_trunc k).comp measurable_fst)
  have hconst : ∀ m, ν.map (Φ m) = ν.map (Φ 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih]
      ext A hA
      have hF : Measurable (A.indicator (1 : ℝ × (ℤ → Bool) → ℝ≥0∞)) := measurable_one.indicator hA
      have hval : ∀ m, ν.map (Φ m) A = ∫⁻ d, (∫⁻ u in Icc (0 : ℝ) 1,
          A.indicator (1 : ℝ × (ℤ → Bool) → ℝ≥0∞) (approx k m d u, trunc k d)) ∂digitMeasure := by
        intro m
        rw [← lintegral_indicator_one hA, lintegral_map hF (hΦm m), hν]
        exact lintegral_prod _ (hF.comp (hΦm m)).aemeasurable
      rw [hval, hval]
      exact lintegral_approx_succ k m hF
  have h0 : Φ 0 = fun z ↦ ((2 : ℝ) ^ k * z.2, trunc k z.1) := by
    funext z
    simp [hΦ, approx]
  rw [← h0]
  have hpos : Measurable fun z : (ℤ → Bool) × ℝ ↦ (pos k z.1, trunc k z.1) :=
    ((measurable_pos k).comp measurable_fst).prodMk ((measurable_trunc k).comp measurable_fst)
  have hfst : digitMeasure.map (fun d ↦ (pos k d, trunc k d)) =
      ν.map fun z ↦ (pos k z.1, trunc k z.1) := by
    have : digitMeasure = ν.map Prod.fst := by
      rw [hν, Measure.map_fst_prod, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    conv_lhs => rw [this]
    rw [Measure.map_map ((measurable_pos k).prodMk (measurable_trunc k)) measurable_fst]
    rfl
  rw [hfst]
  have hp1 : IsProbabilityMeasure (ν.map fun z ↦ (pos k z.1, trunc k z.1)) :=
    (Measure.isProbabilityMeasure_map_iff hpos.aemeasurable).2 hνp
  have hp2 : IsProbabilityMeasure (ν.map (Φ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hΦm 0).aemeasurable).2 hνp
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
  rw [integral_map hpos.aemeasurable F.continuous.aestronglyMeasurable]
  -- the approximations converge, and their laws do not depend on `m`
  have hlim : Tendsto (fun m ↦ ∫ z, F (Φ m z) ∂ν) atTop
      (𝓝 (∫ z, F (pos k z.1, trunc k z.1) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
      (fun m ↦ (F.continuous.measurable.comp (hΦm m)).aestronglyMeasurable) (integrable_const _)
      (fun m ↦ Eventually.of_forall fun z ↦ F.norm_coe_le_norm _) (Eventually.of_forall fun z ↦ ?_)
    refine (F.continuous.tendsto _).comp (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
    have h1 := (summable_pos k z.1).hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (k - m) * z.2) atTop (𝓝 0) := by
      have h3 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ k * (1 / 2) ^ m * z.2) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul ((2 : ℝ) ^ k)).mul_const z.2
      refine h3.congr fun m ↦ ?_
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    simpa [approx, pos] using h1.add h2
  have hconst' : ∀ m, ∫ z, F (Φ m z) ∂ν = ∫ y, F y ∂(ν.map (Φ 0)) := by
    intro m
    rw [← hconst m, integral_map (hΦm m).aemeasurable F.continuous.aestronglyMeasurable]
  simp only [hconst'] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds |>.symm ▸ rfl

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.DyadicDigits
