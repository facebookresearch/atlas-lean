/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440LcmCountSqrtBoundHolds

/-!
# The largest liminf of the consecutive least common multiple count

`MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted.maxLiminfLcmCountRatioEqOne_holds`
gives the sharp liminf by comparing capped reciprocal gaps at successive squares.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted

/-- Erdős Problem 440, second question: the largest possible value of `liminf A(x) / x^(1/2)` is
`1`: the liminf is at most `1` for every `A`, and equals `1` for some `A`. -/
def maxLiminfLcmCountRatioEqOne : Prop :=
  (∀ a : ℕ → ℕ, StrictMono a → (∀ i, 0 < a i) → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ x : ℕ in Filter.atTop, (lcmCount a x : ℝ) ≤ (1 + ε) * Real.sqrt x) ∧
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℕ in Filter.atTop, (1 - ε) * Real.sqrt x ≤ lcmCount a x

section Helpers

open Finset

variable {a : ℕ → ℕ}

private theorem count_filter (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    {x B : ℕ} (hx : x ≤ B) :
    lcmCount a x = ((range B).filter fun i => Nat.lcm (a i) (a (i + 1)) ≤ x).card := by
  rw [lcmCount, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  exact (ha.id_le (i + 1)).trans ((Nat.le_lcm_right _ (hp i)).trans (h.trans hx))

private noncomputable def gap (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  1 / (a i : ℝ) - 1 / (a (i + 1) : ℝ)

private theorem gap_lower (ha : StrictMono a) (hp : ∀ i, 0 < a i) {i n : ℕ}
    (hn : 0 < n) (h : Nat.lcm (a i) (a (i + 1)) ≤ n ^ 2) :
    1 / (n : ℝ) ^ 2 ≤ gap a i := by
  have hi := ha (Nat.lt_succ_self i)
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right (a i) (a (i + 1)))
    (Nat.gcd_dvd_left (a i) (a (i + 1)))
  have hm := Nat.mul_le_mul (Nat.le_of_dvd (Nat.sub_pos_of_lt hi) hd) h
  rw [Nat.gcd_mul_lcm] at hm
  have hr : (a i : ℝ) * a (i + 1) ≤ ((a (i + 1) : ℝ) - a i) * (n : ℝ) ^ 2 := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast hm
  have hu := hp i
  have hv := hp (i + 1)
  unfold gap
  field_simp
  nlinarith

private noncomputable def capped (a : ℕ → ℕ) (B n : ℕ) : ℝ :=
  ∑ i ∈ range B, min (1 / (n : ℝ) ^ 2) (gap a i)

private theorem capped_nonneg (ha : StrictMono a) (hp : ∀ i, 0 < a i) (B n : ℕ) :
    0 ≤ capped a B n := by
  refine sum_nonneg fun i _ => le_min (by positivity) (sub_nonneg.mpr ?_)
  exact one_div_le_one_div_of_le (by exact_mod_cast hp i)
    (by exact_mod_cast ha.monotone (Nat.le_succ i))

-- Cap the first m terms individually, then telescope the remaining gaps.
private theorem capped_upper (ha : StrictMono a)
    {m B : ℕ} (hm : 0 < m) (hB : m ≤ B) : capped a B m ≤ 2 / (m : ℝ) := by
  unfold capped
  rw [← sum_range_add_sum_Ico _ hB]
  calc
    _ ≤ (∑ _i ∈ range m, 1 / (m : ℝ) ^ 2) + ∑ i ∈ Ico m B, gap a i :=
      add_le_add (sum_le_sum fun _ _ => min_le_left ..)
        (sum_le_sum fun _ _ => min_le_right ..)
    _ = (m : ℝ) * (1 / (m : ℝ) ^ 2) + (1 / (a m : ℝ) - 1 / (a B : ℝ)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      congr 1
      simpa only [gap, neg_sub_neg] using sum_Ico_sub (fun i => -(1 / (a i : ℝ))) hB
    _ ≤ (m : ℝ) * (1 / (m : ℝ) ^ 2) + 1 / (m : ℝ) := by
      have h : (m : ℝ) ≤ a m := by exact_mod_cast ha.id_le m
      have := one_div_le_one_div_of_le (by positivity) h
      linarith [show (0 : ℝ) ≤ 1 / (a B : ℝ) by positivity]
    _ = _ := by field_simp; ring

-- Each pair counted at n² contributes the full decrease in the cap.
private theorem capped_drop (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    {n B : ℕ} (hn : 0 < n) (hB : n ^ 2 ≤ B) {ε : ℝ} (he : 1 ≤ ε * n)
    (hc : (1 + ε) * n ≤ (lcmCount a (n ^ 2) : ℝ)) :
    (2 + ε) / (n : ℝ) - (2 + ε) / ((n : ℝ) + 1) ≤
      capped a B n - capped a B (n + 1) := by
  let u := 1 / (n : ℝ) ^ 2
  let v := 1 / ((n : ℝ) + 1) ^ 2
  have hv : v ≤ u := one_div_le_one_div_of_le (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  let s := (range B).filter fun i => Nat.lcm (a i) (a (i + 1)) ≤ n ^ 2
  rw [count_filter ha hp hB] at hc
  unfold capped
  rw [Nat.cast_add, Nat.cast_one, ← sum_sub_distrib]
  calc
    _ ≤ (1 + ε) * n * (u - v) := by
      dsimp [u, v]
      field_simp
      linarith
    _ ≤ (s.card : ℝ) * (u - v) := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv)
    _ = ∑ _i ∈ s, (u - v) := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ s, (min u (gap a i) - min v (gap a i)) := by
      refine sum_congr rfl fun i hi => ?_
      have hg := gap_lower ha hp hn (mem_filter.mp hi).2
      rw [min_eq_left hg, min_eq_left (hv.trans hg)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sub_nonneg.mpr (min_le_min hv le_rfl)

private theorem frequent_upper (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (ε : ℝ) (he : 0 < ε) :
    ∃ᶠ x : ℕ in Filter.atTop, (lcmCount a x : ℝ) ≤ (1 + ε) * Real.sqrt x := by
  by_contra h
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.mp h)
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  let m := k + j + 1
  have hm : 0 < m := by omega
  obtain ⟨l, hl⟩ := exists_nat_gt ((2 + ε) * m / ε)
  let N := l + m
  have hN : m ≤ N := by omega
  have hB : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
  -- Summing the drops up to N would force the initial sum above 2/m.
  have step (n : ℕ) (hn : n ∈ Ico m N) :
      (2 + ε) / (n : ℝ) - (2 + ε) / (↑(n + 1) : ℝ) ≤
        capped a (N ^ 2) n - capped a (N ^ 2) (n + 1) := by
    obtain ⟨h1, h2⟩ := mem_Ico.mp hn
    have hkn : k ≤ n := by omega
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have hc := not_le.mp (hk (n ^ 2) (hkn.trans (Nat.le_self_pow (by decide) n)))
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)] at hc
    rw [Nat.cast_add, Nat.cast_one]
    exact capped_drop ha hp (hm.trans_le h1) (Nat.pow_le_pow_left h2.le 2)
      (by rw [mul_comm]; exact (div_le_iff₀ he).mp (hj.le.trans hjn)) hc.le
  have hs := sum_le_sum step
  have tel (f : ℕ → ℝ) : ∑ i ∈ Ico m N, (f i - f (i + 1)) = f m - f N := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun i => -f i) hN
  rw [tel (fun i => (2 + ε) / (i : ℝ)), tel (capped a (N ^ 2))] at hs
  have hlarge : (2 + ε) / (N : ℝ) < ε / m := by
    have hlN : (l : ℝ) ≤ N := by exact_mod_cast (show l ≤ N by omega)
    exact (div_lt_div_iff₀ (by exact_mod_cast hm.trans_le hN) (by positivity)).mpr
      (by linarith [(div_lt_iff₀ he).mp (hl.trans_le hlN)])
  rw [add_div] at hs
  linarith [capped_nonneg ha hp (N ^ 2) N, capped_upper ha hm (hN.trans hB)]

private theorem eventual_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in Filter.atTop, (1 - ε) * Real.sqrt x ≤ lcmCount (fun i => i + 1) x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  refine Filter.eventually_atTop.2 ⟨k ^ 2, fun x hx => ?_⟩
  let r := ⌊Real.sqrt x⌋₊
  have hr : (r : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg _)
  have hrx : r ^ 2 ≤ x := by
    have hs := (pow_le_pow_left₀ (Nat.cast_nonneg r) hr 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg x))
    exact_mod_cast hs
  have ha : StrictMono (fun i : ℕ => i + 1) := fun _ _ h => Nat.succ_lt_succ h
  rw [count_filter ha (fun i => Nat.succ_pos i) (le_refl x)]
  have hsub : range (r - 1) ⊆ (range x).filter fun i => Nat.lcm (i + 1) (i + 1 + 1) ≤ x := by
    intro i hi
    have hi' := mem_range.mp hi
    have hle := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans hrx
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    exact (Nat.lcm_le_mul (Nat.succ_pos _) (Nat.succ_pos _)).trans
      ((Nat.mul_le_mul (show i + 1 ≤ r by omega)
      (show i + 1 + 1 ≤ r by omega)).trans (by simpa only [sq] using hrx))
  have hroot : (k : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by exact_mod_cast hx)
  have hround : Real.sqrt x < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpred : (r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show r ≤ r - 1 + 1 by omega)
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  exact le_trans (b := ((r - 1 : ℕ) : ℝ))
    (by linarith [(div_lt_iff₀ he).mp (hk.trans_le hroot)]) (by exact_mod_cast hcard)

end Helpers

/--
**The largest liminf of the consecutive least common multiple count.**
(i) for every strictly increasing sequence $a$ of positive integers and every $\varepsilon > 0$,
$A(x) \le (1 + \varepsilon)\sqrt{x}$ for infinitely many $x$, and (ii) some strictly increasing
sequence $a$ of positive integers has, for every $\varepsilon > 0$,
$A(x) \ge (1 - \varepsilon)\sqrt{x}$ for all sufficiently large $x$; here for a strictly increasing
sequence $a_0 < a_1 < \cdots$ of positive integers and $x \in \mathbb{N}$, $A(x)$ is the number of
indices $i$ with $\operatorname{lcm}(a_i, a_{i+1}) \le x$. So the largest possible value of
$\liminf_x A(x)/\sqrt{x}$ is $1$.

It asserts the proposition [Erdős Problem 440, second
question](max-liminf-lcm-count-ratio-eq-one.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #440, https://www.erdosproblems.com/440 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "Taking $A=\mathbb{N}$ shows that
  [...] is possible. Erdős and Szemerédi [ErSz80] proved that it is always $\leq 1$.").
- P. Erdős and E. Szemerédi, Remarks on a problem of the American Mathematical Monthly, Mat.
  Lapok (1980), 121–124.
-/
public theorem maxLiminfLcmCountRatioEqOne_holds : maxLiminfLcmCountRatioEqOne
    := by
  exact ⟨fun _ ha hp => frequent_upper ha hp, fun i => i + 1,
    fun _ _ h => Nat.succ_lt_succ h, Nat.succ_pos, eventual_lower⟩

end MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted
