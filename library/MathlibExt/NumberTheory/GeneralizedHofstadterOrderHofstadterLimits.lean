/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
public import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion
public import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLSuccComparison
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFLeSucc
public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofCountEqWitnesses

/-!
# Limits of Hofstadter iterates and letter frequencies

This module proves `MetaMathlibExt.hofstadter_limits`: the growth rates of iterated
Hofstadter functions and substitution lengths, and the frequencies of all letters.
-/

open Filter Topology

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma window_shift (u : ℕ → ℝ) (d n : ℕ) :
    (∑ i ∈ Finset.range d, u (n + 1 + i)) =
      (∑ i ∈ Finset.range d, u (n + i)) + u (n + d) - u n := by
  have h := Finset.sum_range_succ' (fun i => u (n + i)) d
  rw [Finset.sum_range_succ] at h
  simp only [Nat.add_zero] at h
  simp only [Nat.add_left_comm, Nat.add_comm] at h ⊢
  linarith

private lemma convex_recurrence_tendsto (u : ℕ → ℝ) (d : ℕ) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1)
    (hupos : ∀ n, 0 < u n)
    (hu : ∀ n, u (n + d + 1) = a * u (n + d) + (1 - a) * u n) :
    ∃ c, 0 < c ∧ Tendsto u atTop (𝓝 c) := by
  let V := fun n => u (n + d) + (1 - a) * ∑ i ∈ Finset.range d, u (n + i)
  let E := fun n => u (n + d) ^ 2 + (1 - a) * ∑ i ∈ Finset.range d, u (n + i) ^ 2
  have hV (n : ℕ) : V (n + 1) = V n := by
    dsimp [V]
    rw [window_shift]
    rw [show n + 1 + d = n + d + 1 by omega, hu]
    ring
  have hE (n : ℕ) : E (n + 1) = E n - a * (1 - a) * (u (n + d) - u n) ^ 2 := by
    dsimp [E]
    rw [window_shift (fun n => u n ^ 2)]
    rw [show n + 1 + d = n + d + 1 by omega, hu]
    ring
  have hEanti : Antitone E := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hE]
    have hp : 0 ≤ a * (1 - a) * (u (n + d) - u n) ^ 2 := by positivity
    linarith
  have hEbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [E]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hEt := tendsto_atTop_ciInf hEanti hEbdd
  have hdiff : Tendsto (fun n => a * (1 - a) * (u (n + d) - u n) ^ 2)
      atTop (𝓝 0) := by
    have h := hEt.sub (hEt.comp (tendsto_add_atTop_nat 1))
    simp only [sub_self] at h
    convert h using 1
    ext n
    simp only [Function.comp_apply]
    rw [hE]
    ring
  have hsq : Tendsto (fun n => (u (n + d) - u n) ^ 2) atTop (𝓝 0) := by
    have h := hdiff.div_const (a * (1 - a))
    simp only [zero_div] at h
    convert h using 1
    ext n
    exact (mul_div_cancel_left₀ _ (by positivity : a * (1 - a) ≠ 0)).symm
  have hgap : Tendsto (fun n => u (n + d) - u n) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  have hstep : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat d).mp
    have h := hgap.const_mul (-(1 - a))
    simp only [mul_zero] at h
    convert h using 1
    ext n
    rw [hu]
    ring
  have hshift (i : ℕ) : Tendsto (fun n => u (n + i) - u n) atTop (𝓝 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := (hstep.comp (tendsto_add_atTop_nat i)).add ih
      simp only [add_zero] at h
      convert h using 1
      ext n
      simp only [Function.comp_apply]
      rw [Nat.add_succ]
      ring
  have hVconst (n : ℕ) : V n = V 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hV, ih]
  have hvdiff : Tendsto (fun n => V 0 - (1 + (1 - a) * d) * u n) atTop (𝓝 0) := by
    have h := (hshift d).add ((tendsto_finsetSum (Finset.range d)
      (fun i _ => hshift i)).const_mul (1 - a))
    simp only [Finset.sum_const_zero, mul_zero, add_zero] at h
    convert h using 1
    ext n
    rw [← hVconst n]
    dsimp [V]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hVpos : 0 < V 0 := by
    dsimp [V]
    exact add_pos_of_pos_of_nonneg (hupos _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => (hupos _).le))
  refine ⟨V 0 / (1 + (1 - a) * d), div_pos hVpos (by positivity), ?_⟩
  have hden : (1 + (1 - a) * (d : ℝ)) ≠ 0 := by positivity
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => V 0) atTop (𝓝 (V 0))).sub
    hvdiff).div_const (1 + (1 - a) * d)
  simp only [sub_zero] at h
  convert h using 1
  ext n
  field_simp [hden]
  ring

private lemma length_iterate_rec {k : ℕ} (hk : 1 ≤ k) (r n : ℕ) :
    (hofL k)^[r + (k - 1) + 1] n =
      (hofL k)^[r + (k - 1)] n + (hofL k)^[r] n := by
  rw [Function.iterate_succ_apply', (hofL_eq_add_hofCount hk _).2]
  congr 1
  rw [Nat.add_comm r (k - 1), Function.iterate_add_apply]
  exact (hofstadterF_hofL_galoisInsertion hk (k - 1)).2 _

private lemma length_increment_ratio {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (n : ℕ) :
    Tendsto (fun r =>
      (((hofL k)^[r + 1] (n + 1) : ℝ) - (hofL k)^[r + 1] n) /
        (((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n)) atTop (𝓝 a⁻¹) := by
  have ha1 : a < 1 := by
    have hpow := pow_pos ha.1 k
    linarith [ha.2]
  let b := fun r => ((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n
  have hb (r : ℕ) : 0 < b r := by
    dsimp only [b]
    exact sub_pos.mpr (by exact_mod_cast (hofL_iterate_basic hk r).2.2.2.2.2.1 (Nat.lt_succ_self n))
  have hrec (r : ℕ) : b (r + (k - 1) + 1) = b (r + (k - 1)) + b r := by
    dsimp only [b]
    rw [length_iterate_rec hk, length_iterate_rec hk]
    push_cast
    ring
  let u := fun r => a ^ r * b r
  have hurec (r : ℕ) : u (r + (k - 1) + 1) =
      a * u (r + (k - 1)) + (1 - a) * u r := by
    dsimp only [u]
    rw [hrec, pow_add, pow_add]
    have hp : a ^ (k - 1) * a = 1 - a := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
      linarith [ha.2]
    rw [pow_one]
    linear_combination a ^ r * b r * hp
  obtain ⟨c, hc, ht⟩ := convex_recurrence_tendsto u (k - 1) ha.1 ha1
    (fun r => mul_pos (pow_pos ha.1 r) (hb r)) hurec
  have h := ((ht.comp (tendsto_add_atTop_nat 1)).div ht hc.ne').div_const a
  simp only [div_self hc.ne', one_div] at h
  convert h using 1
  ext r
  change b (r + 1) / b r = (a ^ (r + 1) * b (r + 1) / (a ^ r * b r)) / a
  rw [pow_succ]
  field_simp [ha.1.ne', (hb r).ne']

open scoped Classical in
private lemma length_endpoint_bounds {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) {e : ℝ} (he : 0 < e) :
    ∃ r, ∀ n,
      (a⁻¹ - e) * (hofL k)^[r] n ≤ ((hofL k)^[r + 1] n : ℝ) ∧
      ((hofL k)^[r + 1] n : ℝ) ≤ (a⁻¹ + e) * (hofL k)^[r] n := by
  have hrepr : ∀ i : Fin (k + 1), ∃ m,
      (∃ n, hofWord k n = i) → hofWord k m = i := by
    intro i
    by_cases h : ∃ n, hofWord k n = i
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose p hp using hrepr
  have hi (i : Fin (k + 1)) : ∀ᶠ r in atTop,
      a⁻¹ - e <
        (((hofL k)^[r + 1] (p i + 1) : ℝ) - (hofL k)^[r + 1] (p i)) /
          (((hofL k)^[r] (p i + 1) : ℝ) - (hofL k)^[r] (p i)) ∧
      (((hofL k)^[r + 1] (p i + 1) : ℝ) - (hofL k)^[r + 1] (p i)) /
        (((hofL k)^[r] (p i + 1) : ℝ) - (hofL k)^[r] (p i)) < a⁻¹ + e := by
    have ht := length_increment_ratio hk ha (p i)
    exact (ht.eventually_const_lt (by linarith)).and (ht.eventually_lt_const (by linarith))
  obtain ⟨r, hr⟩ := (eventually_all.mpr hi).exists
  have hstep (n : ℕ) :
      (a⁻¹ - e) * (((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n) ≤
        ((hofL k)^[r + 1] (n + 1) : ℝ) - (hofL k)^[r + 1] n ∧
      ((hofL k)^[r + 1] (n + 1) : ℝ) - (hofL k)^[r + 1] n ≤
        (a⁻¹ + e) * (((hofL k)^[r] (n + 1) : ℝ) - (hofL k)^[r] n) := by
    let i : Fin (k + 1) :=
      ⟨hofWord k n, by have h := hofCount_one_succ_le.letter_bounds hk n; omega⟩
    have hw : hofWord k n = hofWord k (p i) := (hp i ⟨n, rfl⟩).symm
    have hsame (t : ℕ) :
        ((hofL k)^[t] (n + 1) : ℝ) - (hofL k)^[t] n =
          ((hofL k)^[t] (p i + 1) : ℝ) - (hofL k)^[t] (p i) := by
      rw [(hofL_iterate_basic hk t).2.2.1 n, (hofL_iterate_basic hk t).2.2.1 (p i)]
      push_cast
      rw [hw]
      ring
    rw [hsame r, hsame (r + 1)]
    have hpos : 0 < ((hofL k)^[r] (p i + 1) : ℝ) - (hofL k)^[r] (p i) := by
      exact sub_pos.mpr (by exact_mod_cast
        (hofL_iterate_basic hk r).2.2.2.2.2.1 (Nat.lt_succ_self (p i)))
    exact ⟨(lt_div_iff₀ hpos).mp (hr i).1 |>.le,
      (div_lt_iff₀ hpos).mp (hr i).2 |>.le⟩
  refine ⟨r, ?_⟩
  intro n
  induction n with
  | zero => simp only [(hofL_iterate_basic hk r).2.1,
      (hofL_iterate_basic hk (r + 1)).2.1, Nat.cast_zero, mul_zero, le_refl, and_self]
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := hstep n
    constructor <;> nlinarith [ih.1, ih.2]

private lemma length_increment_bound {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∃ B, ∀ n, (hofL k)^[r] (n + 1) ≤ (hofL k)^[r] n + B := by
  let B := ∑ i ∈ Finset.range (k + 1), ((hofTauList k)^[r] [i]).length
  refine ⟨B, fun n => ?_⟩
  rw [(hofL_iterate_basic hk r).2.2.1 n]
  have hlen : ((hofTauList k)^[r] [hofWord k n]).length ≤ B := by
    exact Finset.single_le_sum (a := hofWord k n) (s := Finset.range (k + 1))
      (f := fun i => ((hofTauList k)^[r] [i]).length) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by have h := hofCount_one_succ_le.letter_bounds hk n; omega))
  exact Nat.add_le_add_left hlen _

private lemma length_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) :
    Tendsto (fun n => (hofL k n : ℝ) / n) atTop (𝓝 a⁻¹) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hai : 0 < a⁻¹ := inv_pos.mpr ha.1
  let e := min (ε / 2) (a⁻¹ / 2)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heb : e < a⁻¹ := (min_le_right _ _).trans_lt (by linarith)
  have heε : e ≤ ε / 2 := min_le_left _ _
  obtain ⟨r, hr⟩ := length_endpoint_bounds hk ha he
  obtain ⟨B, hB⟩ := length_increment_bound hk r
  obtain ⟨N, hN⟩ := exists_nat_gt ((a⁻¹ + e) * B / (ε / 2))
  refine ⟨N + 1, fun m hm => ?_⟩
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have herr : (a⁻¹ + e) * B < (ε / 2) * m := by
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    have h := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (hN.trans_le hNm)
    nlinarith
  let n := (hofstadterF k)^[r] m
  have hgc := (hofstadterF_hofL_galoisInsertion hk r).1
  have hupper : m ≤ (hofL k)^[r] n := (hgc m n).mp le_rfl
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0, (hofL_iterate_basic hk r).2.1] at hupper
    omega
  have hlower : (hofL k)^[r] (n - 1) < m := by
    by_contra h
    have hle := (hgc m (n - 1)).mpr (by omega)
    change n ≤ n - 1 at hle
    omega
  have hwidth : (hofL k)^[r] n ≤ (hofL k)^[r] (n - 1) + B := by
    simpa only [Nat.sub_add_cancel hn] using hB (n - 1)
  have hmono : Monotone (hofL k) := by
    simpa only [Function.iterate_one] using
      (hofL_iterate_basic hk 1).2.2.2.2.2.1.monotone
  have huL : hofL k m ≤ (hofL k)^[r + 1] n := by
    simpa only [Function.iterate_succ_apply'] using hmono hupper
  have hlL : (hofL k)^[r + 1] (n - 1) ≤ hofL k m := by
    simpa only [Function.iterate_succ_apply'] using hmono hlower.le
  have hu : (hofL k m : ℝ) ≤ (a⁻¹ + e) * ((m : ℝ) + B) := by
    have hm' : ((hofL k)^[r] n : ℝ) ≤ (m : ℝ) + B := by exact_mod_cast (show
      (hofL k)^[r] n ≤ m + B by omega)
    have huL' : (hofL k m : ℝ) ≤ (hofL k)^[r + 1] n := by exact_mod_cast huL
    have hbpos : 0 < a⁻¹ + e := by positivity
    nlinarith [(hr n).2]
  have hl : (a⁻¹ - e) * ((m : ℝ) - B) ≤ (hofL k m : ℝ) := by
    have hm' : (m : ℝ) - B ≤ ((hofL k)^[r] (n - 1) : ℝ) := by
      have h : m ≤ (hofL k)^[r] (n - 1) + B := by omega
      have h' : (m : ℝ) ≤ ((hofL k)^[r] (n - 1) : ℝ) + B := by exact_mod_cast h
      linarith
    have hlL' : ((hofL k)^[r + 1] (n - 1) : ℝ) ≤ hofL k m := by exact_mod_cast hlL
    nlinarith [(hr (n - 1)).1]
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hmpos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hmpos]
    nlinarith

private lemma function_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) :
    Tendsto (fun n => (hofstadterF k n : ℝ) / n) atTop (𝓝 a) := by
  have hb := hofstadterF_iterate_basic (j := 1) le_rfl hk
  simp only [Function.iterate_one] at hb
  obtain ⟨_, _, hpos, _, _, _, hmono, hsurj, _⟩ := hb
  have htop : Tendsto (hofstadterF k) atTop atTop :=
    hmono.tendsto_atTop_atTop fun b => by obtain ⟨n, hn⟩ := hsurj b; exact ⟨n, hn.ge⟩
  have hstep (n : ℕ) : hofL k (n + 1) ≤ hofL k n + 2 := by
    have h := (hofL_iterate_basic hk 1).2.2.1 n
    simp only [Function.iterate_one] at h
    rw [h]
    apply Nat.add_le_add_left
    simp only [hofTauList, hofTau, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split_ifs <;> simp
  have hnear : ∀ᶠ m in atTop, m ≤ hofL k (hofstadterF k m) ∧
      hofL k (hofstadterF k m) ≤ m + 2 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hgc := (hofstadterF_hofL_galoisInsertion hk 1).1
    simp only [Function.iterate_one] at hgc
    have hu := (hgc m (hofstadterF k m)).mp le_rfl
    have hn := hpos m hm
    have hl : hofL k (hofstadterF k m - 1) < m := by
      by_contra h
      have h' := (hgc m (hofstadterF k m - 1)).mpr (by omega)
      omega
    have h' := hstep (hofstadterF k m - 1)
    rw [Nat.sub_add_cancel hn] at h'
    exact ⟨hu, by omega⟩
  have hzero : Tendsto (fun m => (hofL k (hofstadterF k m) : ℝ) / m - 1)
      atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun m : ℕ => (2 : ℝ) / m)
    · filter_upwards [hnear, eventually_ge_atTop 1] with m hm hmp
      have hp : 0 < (m : ℝ) := by exact_mod_cast hmp
      have hu : (m : ℝ) ≤ hofL k (hofstadterF k m) := by exact_mod_cast hm.1
      rw [sub_nonneg, le_div_iff₀ hp]
      simpa only [one_mul] using hu
    · filter_upwards [hnear, eventually_ge_atTop 1] with m hm hmp
      have hp : 0 < (m : ℝ) := by exact_mod_cast hmp
      have hu : (hofL k (hofstadterF k m) : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hm.2
      rw [sub_le_iff_le_add, div_le_iff₀ hp]
      rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
      linarith
    · exact tendsto_const_div_atTop_nhds_zero_nat 2
  have hunit : Tendsto (fun m => (hofL k (hofstadterF k m) : ℝ) / m) atTop (𝓝 1) := by
    have h := hzero.add_const 1
    simpa only [zero_add, sub_add_cancel] using h
  have h := hunit.div ((length_limit hk ha).comp htop) (inv_ne_zero ha.1.ne')
  simp only [one_div, inv_inv] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp : (hofstadterF k m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans_le (hpos m hm)).ne'
  have hl : (hofL k (hofstadterF k m) : ℝ) ≠ 0 := by
    have hl := (hofL_iterate_basic hk 1).2.2.2.2.2.2.1 (hofstadterF k m)
    simp only [Function.iterate_one] at hl
    have hpositive : 0 < hofL k (hofstadterF k m) :=
      (Nat.zero_lt_one.trans_le (hpos m hm)).trans_le hl.1
    exact_mod_cast hpositive.ne'
  change (hofL k (hofstadterF k m) : ℝ) / m /
    ((hofL k (hofstadterF k m) : ℝ) / hofstadterF k m) = (hofstadterF k m : ℝ) / m
  field_simp [hl, hp]

private lemma iterate_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (j : ℕ) :
    Tendsto (fun n => ((hofstadterF k)^[j] n : ℝ) / n) atTop (𝓝 (a ^ j)) := by
  have hb := hofstadterF_iterate_basic (j := 1) le_rfl hk
  simp only [Function.iterate_one] at hb
  have ht : Tendsto (hofstadterF k) atTop atTop :=
    hb.2.2.2.2.2.2.1.tendsto_atTop_atTop fun b => by
      obtain ⟨n, hn⟩ := hb.2.2.2.2.2.2.2.1 b
      exact ⟨n, hn.ge⟩
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne' : (n : ℝ) ≠ 0)).symm
  | succ j ih =>
    have h := (ih.comp ht).mul (function_limit hk ha)
    rw [pow_succ]
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (hofstadterF k n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans_le (hb.2.2.1 n hn)).ne'
    simp only [Function.comp_apply, Function.iterate_succ_apply]
    field_simp [hp]

private theorem hofstadter_root_inv {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hpa : a ^ k + a - 1 = 0)
    (hb : 0 < b) (hpb : b ^ k - b ^ (k - 1) - 1 = 0) : b = a⁻¹ := by
  have hpow : b ^ k = b ^ (k - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hroot : (b⁻¹) ^ k = 1 - b⁻¹ := by
    rw [inv_pow, inv_eq_one_div (b ^ k), div_eq_iff (pow_ne_zero _ hb.ne')]
    calc
      1 = b ^ k - b ^ (k - 1) := by linarith
      _ = (1 - b⁻¹) * b ^ k := by
        rw [hpow]
        field_simp
  have hmono : StrictMonoOn (fun x : ℝ => x ^ k + x) (Set.Ici 0) := by
    intro x hx y _ hxy
    exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ hx hxy.le _) hxy
  have he : a = b⁻¹ := hmono.injOn ha.le (inv_pos.mpr hb).le (by linarith)
  rw [he, inv_inv]

private lemma identity_ratio_limit :
    Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (div_self (by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne' :
    (n : ℝ) ≠ 0)).symm

private lemma length_iterate_limit {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) (j : ℕ) :
    Tendsto (fun n => ((hofL k)^[j] n : ℝ) / n) atTop (𝓝 ((a⁻¹) ^ j)) := by
  have hmono : Monotone (hofL k) := by
    simpa only [Function.iterate_one] using
      (hofL_iterate_basic hk 1).2.2.2.2.2.1.monotone
  have hle (n : ℕ) : n ≤ hofL k n := by
    simpa only [Function.iterate_one] using (hofL_iterate_basic hk 1).2.2.2.2.2.2.1 n |>.1
  have ht : Tendsto (hofL k) atTop atTop :=
    hmono.tendsto_atTop_atTop fun b => ⟨b, hle b⟩
  induction j with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero] using identity_ratio_limit
  | succ j ih =>
    have h := (ih.comp ht).mul (length_limit hk ha)
    rw [pow_succ]
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (hofL k n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans_le (hn.trans (hle n))).ne'
    simp only [Function.comp_apply, Function.iterate_succ_apply]
    field_simp [hp]

private lemma remove_count_shift (f : ℕ → ℕ) (i : ℕ) {c : ℝ}
    (h : Tendsto (fun n : ℕ => (f (n + i) : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / (n + i)) atTop (𝓝 1) := by
    have ht := ((tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).const_add 1).inv₀
      (by norm_num : (1 + 0 : ℝ) ≠ 0)
    simp only [add_zero, inv_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne'
    field_simp [hp]
  apply (tendsto_add_atTop_iff_nat i).mp
  have ht := h.mul hr
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans_le hn).ne'
  simp only [Nat.cast_add]
  field_simp [hp]

end Helpers

/-- **Limits of Hofstadter iterates and letter frequencies.** Let $k \ge 1$ and $j \ge 0$, let
$\alpha > 0$ satisfy $\alpha^k + \alpha - 1 = 0$ and let $\beta > 0$ satisfy
$\beta^k - \beta^{k-1} - 1 = 0$. Write $f^j$ for the $j$-fold iterate of a function $f$ and let
$F_k$ be the generalized Hofstadter function. Let $\tau_k$ be the substitution on letters with
$\tau_k(k) = k\,1$ and $\tau_k(i) = i + 1$ for $1 \le i < k$, let $x_k$ be the infinite word fixed
by $\tau_k$ that is the limit of the words $\tau_k^m(k)$, write $x_k[m]$ for its letter at index
$m$ (counting from $0$) and $x_k[0:n)$ for its prefix of length $n$, let
$L_k(n) = |\tau_k(x_k[0:n))|$, and for a letter $i$ let $C_k^{(=i)}(n)$ be the number of indices
$m < n$ with $x_k[m] = i$. Then, as $n \to \infty$: $F_k^j(n)/n \to \alpha^j$;
$L_k^j(n)/n \to \beta^j$; $C_k^{(=i)}(n)/n \to \alpha^{k+i-1}$ for every $i$ with $1 \le i < k$;
and $C_k^{(=k)}(n)/n \to \alpha^{k-1}$. Moreover $\alpha^{k-1} = \beta - 1$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 14 (`jis-2026-26.3.3-thm-14`). -/
public theorem hofstadter_limits {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    Tendsto (fun n : ℕ => ((hofstadterF k)^[j] n : ℝ) / n) atTop (𝓝 (α ^ j)) ∧
      Tendsto (fun n : ℕ => ((hofL k)^[j] n : ℝ) / n) atTop (𝓝 (β ^ j)) ∧
      (∀ i, 1 ≤ i → i < k →
        Tendsto (fun n : ℕ => (hofCount k (· = i) n : ℝ) / n) atTop (𝓝 (α ^ (k + i - 1)))) ∧
      Tendsto (fun n : ℕ => (hofCount k (· = k) n : ℝ) / n) atTop (𝓝 (α ^ (k - 1))) ∧
      α ^ (k - 1) = β - 1
    := by
  have hroot : β = α⁻¹ := hofstadter_root_inv hk hα.1 hα.2 hβ.1 hβ.2
  have hsum : Tendsto (fun n : ℕ => (hofL k n : ℝ) / n)
      atTop (𝓝 (1 + α ^ (k - 1))) := by
    have h := identity_ratio_limit.add (iterate_limit hk hα (k - 1))
    convert h using 1
    ext n
    rw [(hofL_eq_add_hofCount hk n).2, Nat.cast_add, add_div]
  have hrel := tendsto_nhds_unique (length_limit hk hα) hsum
  refine ⟨iterate_limit hk hα j, ?_, ?_, ?_, ?_⟩
  · simpa only [hroot] using length_iterate_limit hk hα j
  · intro i hi hik
    apply remove_count_shift (hofCount k (· = i)) i
    simpa only [← (hofstadterF_iterate_eq_hofCount hk _).2.2 i hi hik] using
      iterate_limit hk hα (k + i - 1)
  · simpa only [← (hofstadterF_iterate_eq_hofCount hk _).1] using
      iterate_limit hk hα (k - 1)
  · rw [hroot]
    linarith

end

end MetaMathlibExt
