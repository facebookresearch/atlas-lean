/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmallestDenominator.IntervalCompletion
public import MathlibExt.NumberTheory.SmallestDenominator.FareyGrid
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor

/-!
# Local weights on the Farey triangle

For `Q : ℕ`, `δ ≥ 0`, and `0 ≤ a ≤ b ≤ 1`, weight each gap of the order-`Q` Farey sequence
by the smaller of `δ` and its length. The sum over gaps with left endpoint in `[a, b)` differs
from `b - a` times the sum over all gaps by at most `δ * totalRowError Q`, where
`totalRowError Q / Q² → 0` as `Q → ∞`.
-/

open Finset Filter Topology

namespace Farey

/-- The uniform error bound for the rectangular inverse counts in a row. -/
@[expose] public noncomputable def rowError (q : ℕ) : ℝ :=
  4 * (q : ℝ) ^ (3 / 4 : ℝ) * (q.divisors.card : ℝ) ^ 2 *
    (3 + 2 * Real.log q) * (1 + Real.log q)

private lemma sum_inverse_units {q : ℕ} [NeZero q] (y : ZMod q) (f : ZMod q → ℝ) :
    (∑ u : (ZMod q)ˣ, if y = (↑u⁻¹ : ZMod q) then f (-(u : ZMod q)) else 0) =
      if IsUnit y then f (-y⁻¹) else 0 := by
  classical
  by_cases hy : IsUnit y
  · obtain ⟨v, rfl⟩ := hy
    have he (u : (ZMod q)ˣ) : (v : ZMod q) = ↑u⁻¹ ↔ u = v⁻¹ := by
      rw [Units.val_inj]; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
    simp [he, ZMod.inv_coe_unit]
  · rw [ite_eq_right hy]
    apply sum_eq_zero
    intro u _
    exact ite_eq_right (fun h : y = (↑u⁻¹ : ZMod q) => hy (h.symm ▸ u⁻¹.isUnit))

private lemma inverseRow_eq {q : ℕ} [NeZero q] (r x : ZMod q) (n : ℕ) :
    inverseRow r n x = ∑ j ∈ range n,
      if IsUnit (r + j) ∧ x = -(r + j)⁻¹ then (1 : ℝ) else 0 := by
  unfold inverseRow
  apply sum_congr rfl
  intro j _
  simpa only [ite_and] using sum_inverse_units (r + (j : ZMod q)) (fun z => if x = z then 1 else 0)

private lemma total_inverseRow {q : ℕ} [NeZero q] (r : ZMod q) (n : ℕ) :
    ∑ x, inverseRow r n x = ∑ j ∈ range n, if IsUnit (r + j) then (1 : ℝ) else 0 := by
  simp_rw [inverseRow_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hu : IsUnit (r + j) <;> simp [hu]

private lemma block_test {q : ℕ} [NeZero q] {l k : ℕ} (hk : l + k ≤ q) (v : ZMod q) :
    (∑ j ∈ range k, if (l : ZMod q) + j = v then (1 : ℝ) else 0) =
      if l ≤ v.val ∧ v.val < l + k then 1 else 0 := by
  have H {j : ℕ} (hj : j ∈ range k) : (l : ZMod q) + j = v ↔ l + j = v.val := by
    have ht : l + j < q := (Nat.add_lt_add_left (mem_range.mp hj) l).trans_le hk
    rw [← Nat.cast_add, ← (ZMod.val_injective q).eq_iff, ZMod.val_natCast_of_lt ht]
  by_cases h : l ≤ v.val ∧ v.val < l + k
  · rw [ite_eq_left h]
    calc
      _ = ∑ j ∈ range k, if j = v.val - l then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro j hj
        simp only [H hj, show l + j = v.val ↔ j = v.val - l by omega]
      _ = _ := by simp [show v.val - l < k by omega]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (fun h' => h (by have := (H hj).mp h'; have := mem_range.mp hj; omega))

private lemma block_inverseRow {q : ℕ} [NeZero q] (r : ZMod q) (n l k : ℕ) (hk : l + k ≤ q) :
    (∑ j ∈ range k, inverseRow r n (l + j)) = ∑ i ∈ range n,
      if IsUnit (r + i) ∧ (l ≤ (-(r + i)⁻¹).val ∧ (-(r + i)⁻¹).val < l + k) then 1 else 0 := by
  simp_rw [inverseRow_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hu : IsUnit (r + i)
  · simp only [hu, true_and]
    exact block_test hk _
  · simp [hu]

/-- The left endpoint belonging to a denominator pair, expressed by the negative inverse of
the second denominator modulo the first. The function is used on coprime positive pairs. -/
@[expose] public noncomputable def leftPosition (q d : ℕ) : ℝ :=
  ((-(d : ZMod q)⁻¹).val : ℝ) / q

private noncomputable def rowDifference (a b : ℝ) (q d : ℕ) : ℝ :=
  (if d.Coprime q ∧ leftPosition q d ∈ Set.Ico a b then 1 else 0) -
    (b - a) * (if d.Coprime q then 1 else 0)

private lemma prefix_difference {q : ℕ} [NeZero q] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (D : ℕ) {n : ℕ} (hn : n ≤ q) :
    |∑ j ∈ range n, rowDifference a b q (D + j)| ≤ rowError q + 2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  let l := ⌈a * q⌉₊
  let t := ⌈b * q⌉₊
  let k := t - l
  have hlt : l ≤ t := Nat.ceil_mono (mul_le_mul_of_nonneg_right hab hq.le)
  have htq : t ≤ q := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hb hq.le)
  have hkl : l + k = t := Nat.add_sub_of_le hlt
  have hp (d : ℕ) : leftPosition q d ∈ Set.Ico a b ↔
      l ≤ (-(d : ZMod q)⁻¹).val ∧ (-(d : ZMod q)⁻¹).val < l + k := by
    rw [hkl]
    unfold leftPosition
    exact and_congr ((le_div_iff₀ hq).trans Nat.ceil_le.symm)
      ((div_lt_iff₀ hq).trans Nat.lt_ceil.symm)
  let v (j : ℕ) : ℝ := if (D + j).Coprime q then 1 else 0
  let w (j : ℕ) : ℝ := if (D + j).Coprime q ∧ leftPosition q (D + j) ∈ Set.Ico a b then 1 else 0
  have HR := inverseRow_discrepancy (D : ZMod q) (l : ZMod q) hn k
  rw [block_inverseRow _ _ _ _ (hkl ▸ htq), total_inverseRow] at HR
  have H : |(∑ j ∈ range n, w j) - k / (q : ℝ) * ∑ j ∈ range n, v j| ≤ rowError q := by
    simpa only [rowError, w, v, hp, ← ZMod.isUnit_iff_coprime, Nat.cast_add] using HR
  have hv (j : ℕ) : 0 ≤ v j ∧ v j ≤ 1 := by dsimp [v]; split <;> norm_num
  have hsum : |∑ j ∈ range n, v j| ≤ q := by
    rw [abs_of_nonneg (sum_nonneg fun j _ => (hv j).1)]
    exact (sum_le_sum (s := range n) (fun j _ => (hv j).2)).trans (by simpa using hn)
  have hround : |(k : ℝ) - (b - a) * q| ≤ 2 := by
    have hl := Nat.le_ceil (a * q)
    have hl' := Nat.ceil_lt_add_one (mul_nonneg ha hq.le)
    have ht := Nat.le_ceil (b * q)
    have ht' := Nat.ceil_lt_add_one (mul_nonneg (ha.trans hab) hq.le)
    dsimp [k, l, t]
    rw [Nat.cast_sub hlt, abs_le]
    constructor <;> linarith
  have her : |(k / (q : ℝ) - (b - a)) * ∑ j ∈ range n, v j| ≤ 2 := by
    rw [abs_mul, div_sub' hq.ne', mul_comm (q : ℝ) (b - a), abs_div, abs_of_pos hq]
    calc
      _ ≤ (2 / (q : ℝ)) * q := mul_le_mul
        (div_le_div_of_nonneg_right hround hq.le) hsum (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  change |∑ j ∈ range n, (w j - (b - a) * v j)| ≤ _
  rw [sum_sub_distrib, ← mul_sum]
  have he : (∑ j ∈ range n, w j) - (b - a) * ∑ j ∈ range n, v j =
      ((∑ j ∈ range n, w j) - k / (q : ℝ) * ∑ j ∈ range n, v j) +
        (k / (q : ℝ) - (b - a)) * ∑ j ∈ range n, v j := by ring
  rw [he]
  exact (abs_add_le ..).trans (add_le_add H her)

private lemma weighted_prefix (g w : ℕ → ℝ) (n : ℕ) {B : ℝ} (hw : Antitone w)
    (hpos : ∀ j, 0 ≤ w j) (h : ∀ m ≤ n, |∑ j ∈ range m, g j| ≤ B) :
    |∑ j ∈ range n, w j * g j| ≤ w 0 * B := by
  let S (m : ℕ) := ∑ j ∈ range m, g j
  have H (m : ℕ) : ∑ j ∈ range m, w j * g j =
      (∑ j ∈ range m, (w j - w (j + 1)) * S (j + 1)) + w m * S m := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ (f := fun j => (w j - w (j + 1)) * S (j + 1)),
        show S (m + 1) = S m + g m from sum_range_succ ..]
      ring
  rw [H]
  apply (abs_add_le ..).trans
  have hb : |∑ j ∈ range n, (w j - w (j + 1)) * S (j + 1)| ≤
      ∑ j ∈ range n, (w j - w (j + 1)) * B := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro j hj
    have hd := sub_nonneg.mpr (hw (Nat.le_succ j))
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (h _ (mem_range.mp hj)) hd
  have ht : (∑ j ∈ range n, (w j - w (j + 1))) = w 0 - w n := by
    simpa only [← sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_range_sub w n)
  rw [← sum_mul, ht] at hb
  rw [abs_mul, abs_of_nonneg (hpos n)]
  linarith only [hb, mul_le_mul_of_nonneg_left (h n le_rfl) (hpos n)]

private lemma weighted_row {q Q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q) {a b δ : ℝ} (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∑ d ∈ Finset.Ioc (Q - q) Q, min δ (1 / ((q : ℝ) * d)) * rowDifference a b q d| ≤
      δ * (rowError q + 2) := by
  let nz : NeZero q := ⟨hq.ne'⟩
  let D := Q - q + 1
  let w (j : ℕ) := min δ (1 / ((q : ℝ) * (D + j : ℕ)))
  have hm : Antitone w := by
    intro i j hij
    apply min_le_min_left
    apply one_div_le_one_div_of_le
    · have hd : 0 < D + i := by dsimp [D]; omega
      positivity
    · gcongr
  have he : 0 ≤ rowError q + 2 := by
    have hl := Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)
    unfold rowError
    positivity
  have H := weighted_prefix (fun j => rowDifference a b q (D + j)) w q hm
    (fun j => le_min hδ (by positivity)) (fun m hmq => prefix_difference ha hab hb D hmq)
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  have hlen : Q + 1 - (Q - q + 1) = q := by omega
  rw [hlen]
  exact H.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) he)

private lemma leftPosition_eq {Q : ℕ} {r t : ℚ} (h : IsFareyNeighbor Q r t) :
    leftPosition r.den t.den = r := by
  let q := r.den
  let nz : NeZero q := ⟨r.den_ne_zero⟩
  have hr := (mem_fareyFinset_iff Q r).mp h.1
  have ht := (mem_fareyFinset_iff Q t).mp h.2.1
  have h₀ := Rat.num_nonneg.mpr hr.1
  have h₁ := Rat.num_lt_denom_iff.mpr (h.2.2.1.trans_le ht.2.1)
  have ha : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg h₀
  have hlt : r.num.natAbs < q := by exact_mod_cast (ha ▸ h₁)
  have hd := congrArg (fun z : ℤ => (z : ZMod q)) h.det_eq_one
  have he : (r.num : ZMod q) * (t.den : ZMod q) = -1 := by
    push_cast at hd
    change t.num * ((q : ℕ) : ZMod q) = r.num * (t.den : ZMod q) + 1 at hd
    rw [ZMod.natCast_self, mul_zero] at hd
    linear_combination -hd
  have hu : IsUnit (t.den : ZMod q) := by
    have hm : (t.den : ZMod q) * -(r.num : ZMod q) = 1 := by linear_combination -he
    exact ⟨⟨t.den, -(r.num : ZMod q), hm, (mul_comm ..).trans hm⟩, rfl⟩
  have hinv : -((t.den : ZMod q)⁻¹) = (r.num : ZMod q) := by
    calc
      _ = ((r.num : ZMod q) * t.den) * (t.den : ZMod q)⁻¹ := by rw [he]; ring
      _ = _ := by rw [mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one]
  have hc : (r.num : ZMod q) = (r.num.natAbs : ZMod q) := by rw [← Int.cast_natCast, ha]
  unfold leftPosition
  rw [hinv, hc, ZMod.val_natCast_of_lt hlt, Rat.cast_def]
  rw [← Int.cast_natCast, ha]

/-- Sum of row discrepancy bounds for the Farey triangle of order `Q`. -/
@[expose] public noncomputable def totalRowError (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ioc 0 Q, (rowError q + 2)

/-- The first endpoints select the expected proportion of the covered gap lengths, with
error controlled by a summable family of row discrepancies. -/
public theorem abs_sum_leftCovered_sub {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hδ : 0 ≤ δ) (Q : ℕ) :
    |(∑ e ∈ edges Q, if (e.1 : ℝ) ∈ Set.Ico a b then min δ (1 / ((e.1.den : ℝ) * e.2.den)) else 0) -
      (b - a) * ∑ e ∈ edges Q, min δ (1 / ((e.1.den : ℝ) * e.2.den))| ≤ δ * totalRowError Q := by
  classical
  let w (q d : ℕ) := min δ (1 / ((q : ℝ) * d))
  let f (q d : ℕ) := (if leftPosition q d ∈ Set.Ico a b then w q d else 0) - (b - a) * w q d
  rw [mul_sum, ← sum_sub_distrib]
  have heq : (∑ e ∈ edges Q, ((if (e.1 : ℝ) ∈ Set.Ico a b then w e.1.den e.2.den else 0) -
      (b - a) * w e.1.den e.2.den)) = ∑ q ∈ Finset.Ioc 0 Q, ∑ d ∈ Finset.Ioc (Q - q) Q,
        w q d * rowDifference a b q d := by
    calc
      _ = ∑ e ∈ edges Q, f e.1.den e.2.den := sum_congr rfl fun e he => by
        have h := (mem_filter.mp he).2
        change IsFareyNeighbor Q e.1 e.2 at h
        simp only [f, leftPosition_eq h]
      _ = _ := by
        rw [sum_edges_den]
        apply sum_congr rfl
        intro q hq
        have hs : (Finset.Ioc 0 Q).filter (fun d => Q < q + d) = Finset.Ioc (Q - q) Q := by
          ext d
          simp only [mem_filter, mem_Ioc]
          have := (mem_Ioc.mp hq).2
          omega
        rw [← hs, sum_filter]
        apply sum_congr rfl
        intro d _
        dsimp only [f, rowDifference]
        have hc : d.Coprime q ↔ q.Coprime d := Nat.coprime_comm
        split_ifs <;> grind
  rw [heq]
  apply (abs_sum_le_sum_abs ..).trans
  rw [totalRowError, mul_sum]
  exact sum_le_sum fun q hq => weighted_row (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2 hδ ha hab hb

private lemma sum_row_error_bound {Q : ℕ} (hQ : 0 < Q) :
    totalRowError Q ≤ 4 * (Q : ℝ) ^ (3 / 4 : ℝ) * (3 + 2 * Real.log Q) * (1 + Real.log Q) *
      (Q * (1 + Real.log Q) ^ 4) + 2 * Q := by
  let T := 1 + Real.log Q
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hl : 0 ≤ Real.log Q := Real.log_nonneg hQ₁
  have H := MetaMathlibExt.DirichletPolynomial.sum_divisor_pow_div_le 2 Q
  rw [show Finset.Icc 1 Q = Finset.Ioc 0 Q from Finset.Icc_add_one_left_eq_Ioc 0 Q] at H
  norm_num at H
  have ht : (∑ q ∈ Finset.Ioc 0 Q, (q.divisors.card : ℝ) ^ 2) ≤ Q * T ^ 4 := by
    calc
      _ ≤ ∑ q ∈ Finset.Ioc 0 Q, (Q : ℝ) * ((q.divisors.card : ℝ) ^ 2 / q) := by
        apply sum_le_sum
        intro q hq
        have hp : 0 < (q : ℝ) := by exact_mod_cast (mem_Ioc.mp hq).1
        have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast (mem_Ioc.mp hq).2
        rw [← mul_div_assoc, le_div_iff₀ hp]
        nlinarith only [mul_nonneg (sq_nonneg (q.divisors.card : ℝ)) (sub_nonneg.mpr hqQ)]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left H (by positivity)
  rw [totalRowError, sum_add_distrib]
  simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_comm (Q : ℝ) 2]
  apply add_le_add_left
  let c := 4 * (Q : ℝ) ^ (3 / 4 : ℝ) * (3 + 2 * Real.log Q) * T
  calc
    _ ≤ ∑ q ∈ Finset.Ioc 0 Q, c * (q.divisors.card : ℝ) ^ 2 := by
      apply sum_le_sum
      intro q hq
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Ioc.mp hq).1
      have hlq := Real.log_nonneg hq₁
      have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast (mem_Ioc.mp hq).2
      dsimp only [rowError, c, T]
      rw [show 4 * (q : ℝ) ^ (3 / 4 : ℝ) * (q.divisors.card : ℝ) ^ 2 * (3 + 2 * Real.log q) *
        (1 + Real.log q) = (4 * (q : ℝ) ^ (3 / 4 : ℝ) * (3 + 2 * Real.log q) * (1 + Real.log q)) *
        (q.divisors.card : ℝ) ^ 2 by ring]
      gcongr
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ht (by dsimp [c, T]; positivity)

/-- The total row discrepancy is negligible on the scale `Q²`. -/
public theorem tendsto_totalRowError_div_sq :
    Tendsto (fun Q : ℕ => totalRowError Q / (Q : ℝ) ^ 2) atTop (𝓝 0) := by
  let r : ℝ := 1 / 24
  have hr : 0 < r := by norm_num [r]
  have hi : Tendsto (fun x : ℝ => 1 / x ^ r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr)
  have hl := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have H : Tendsto (fun Q : ℕ => (1 + Real.log Q) / (Q : ℝ) ^ r) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← add_div, zero_add] using
      ((hi.add hl).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hb : Tendsto (fun Q : ℕ => 12 * (((1 + Real.log Q) / (Q : ℝ) ^ r) ^ 6) + 2 / Q)
      atTop (𝓝 0) := by
    simpa using ((H.pow 6).const_mul 12).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero' _ _ hb
  · filter_upwards [eventually_ge_atTop 1] with Q hQ
    apply div_nonneg _ (sq_nonneg _)
    apply sum_nonneg
    intro q hq
    have hlq := Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp hq).1 : (1 : ℝ) ≤ q)
    dsimp only [rowError]
    positivity
  · filter_upwards [eventually_ge_atTop 1] with Q hQ
    have hp : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hn := Real.log_nonneg (by exact_mod_cast hQ : (1 : ℝ) ≤ Q)
    have hw : (Q : ℝ) ^ (3 / 4 : ℝ) * ((Q : ℝ) ^ r) ^ 6 = Q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      norm_num [r]
    apply (div_le_div_of_nonneg_right (sum_row_error_bound (by omega : 0 < Q)) (sq_nonneg _)).trans
    let t := 1 + Real.log Q
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have he : 3 + 2 * Real.log Q ≤ 3 * t := by dsimp [t]; linarith
    calc
      _ ≤ (4 * (Q : ℝ) ^ (3 / 4 : ℝ) * (3 * t) * t * (Q * t ^ 4) + 2 * Q) / (Q : ℝ) ^ 2 := by
        gcongr
      _ = 12 * (t / (Q : ℝ) ^ r) ^ 6 + 2 / Q := by
        field_simp [hp.ne', (Real.rpow_pos_of_pos hp r).ne']
        linear_combination 12 * t ^ 6 * hw

end Farey
