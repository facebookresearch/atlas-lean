/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.AlmostPrimeIndex
public import MathlibExt.NumberTheory.PrimeCounting.LandauAlmostPrimeAsymptotic
public import MathlibExt.NumberTheory.PrimeCounting.AlmostPrimeUniformUpperBound
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Size of the nth element of an iterated almost prime index set

`MetaMathlibExt.nth_almostPrimeIndexSet_asymptotic` inverts the counting estimate
by comparing logarithms at the index and at the element.
-/

namespace MetaMathlibExt

open Filter Asymptotics Topology

@[expose] public section

section Helpers

open Real

private lemma infiniteFactors {k : ℕ} (hk : 1 ≤ k) :
    (Set.ofPred (Nat.IsAlmostPrime k)).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 1)
  have hpow : p ≤ p ^ k := by simpa using Nat.pow_le_pow_right hprime.pos hk
  exact ⟨p ^ k, ⟨pow_ne_zero _ hprime.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime_pow hprime⟩, lt_of_lt_of_le hp hpow⟩

private lemma infiniteIndices {k : ℕ} {ks : List ℕ} (h : ∀ i ∈ k :: ks, 1 ≤ i) :
    (almostPrimeIndexSet k ks).Infinite := by
  induction ks generalizing k with
  | nil => exact infiniteFactors (h k List.mem_cons_self)
  | cons j js ih =>
    obtain ⟨hk, ht⟩ := List.forall_mem_cons.mp h
    have hi := infiniteFactors hk
    apply Set.infinite_iff_exists_gt.mpr
    intro n
    obtain ⟨i, hi', hn⟩ := Set.infinite_iff_exists_gt.mp (ih ht) (n + 1)
    exact ⟨_, ⟨i, hi', by omega, rfl⟩,
      lt_of_lt_of_le (by omega : n < i - 1) ((Nat.nth_strictMono hi).id_le _)⟩

private lemma rank {s : Set ℕ} (hs : s.Infinite) {n : ℕ} (hn : 0 < n) :
    Set.ncard {i | i ∈ s ∧ (i : ℝ) ≤ (Nat.nth (· ∈ s) (n - 1) : ℝ)} = n := by
  classical
  let p := fun i => i ∈ s
  let a := Nat.nth p (n - 1)
  have he : {i | i ∈ s ∧ (i : ℝ) ≤ (a : ℝ)} =
      ↑((Finset.range (a + 1)).filter p) := by
    ext i
    simp [p, and_comm]
  rw [he, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  exact (Nat.count_nth_succ_of_infinite (p := p) hs (n - 1)).trans (by omega)

private lemma logControl {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 ≤ e) (hs : e ≤ 1 / 2) (h : |a - b| ≤ e * b) :
    |log a - log b| ≤ 2 * e := by
  have hu := log_le_sub_one_of_pos (div_pos ha hb)
  have hl := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at hu
  rw [log_div hb.ne' ha.ne'] at hl
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hhalf : b ≤ 2 * a := by nlinarith
  have h₃ : b / a ≤ 1 + 2 * e := by
    rw [div_le_iff₀ ha]
    nlinarith
  have h₄ : a / b ≤ 1 + e := by rw [div_le_iff₀ hb]; linarith
  rw [abs_le]
  constructor <;> linarith

private lemma undoLog {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 ≤ e) (hs : e ≤ 1 / 2) (h : |log a - log b| ≤ e) :
    |a - b| ≤ 2 * e * b := by
  have hu := log_le_sub_one_of_pos (div_pos ha hb)
  have hl := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at hu
  rw [log_div hb.ne' ha.ne'] at hl
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have h₃ := (le_div_iff₀ ha).mp (show 1 - e ≤ b / a by linarith)
  have h₄ := (le_div_iff₀ hb).mp (show 1 - e ≤ a / b by linarith)
  have hhalf : a ≤ 2 * b := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private noncomputable def coeff (l : List ℕ) : ℝ :=
  (l.map fun i => ((i - 1).factorial : ℝ)).prod

private def degree (l : List ℕ) := (l.map fun i => i - 1).sum

private lemma products (l : List ℕ) (t : ℝ) :
    0 < coeff l ∧
    (l.map fun i => t ^ (i - 1) / (i - 1).factorial).prod = t ^ degree l / coeff l ∧
    (l.map fun i => ((i - 1).factorial : ℝ) / t ^ (i - 1)).prod = coeff l / t ^ degree l := by
  induction l with
  | nil => simp [coeff, degree]
  | cons i l ih =>
    have hp := ih.1
    simp only [List.map_cons, List.prod_cons, ih.2.1, ih.2.2,
      show coeff (i :: l) = (i - 1).factorial * coeff l by simp [coeff],
      show degree (i :: l) = i - 1 + degree l by simp [degree], pow_add, div_mul_div_comm]
    simp only [and_true]
    positivity

private lemma shiftLogs {x y D : ℝ} (hx : 0 < log x) (hy : 0 < log y)
    (hl : 1 ≤ log (log x)) (hl' : 1 ≤ log (log y))
    (hd : 0 < D) (hlarge : 4 * D ≤ log (log x)) (hs : log (log x) ^ 2 ≤ log x)
    (h : |log y - log x| ≤ D * log (log x)) :
    |log (log y) - log (log x)| ≤ 2 * D / log (log x) ∧
    |log (log (log y)) - log (log (log x))| ≤ 4 * D / log (log x) ∧
    log (log y) ≤ 2 * log (log x) := by
  have hp : 0 < log (log x) := by linarith
  have he : D / log (log x) ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  have hb : |log y - log x| ≤ D / log (log x) * log x := by
    apply h.trans
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_assoc, ← sq]
    gcongr
  have h₁ := logControl hy hx (by positivity) he hb
  rw [← mul_div_assoc] at h₁
  have he' : 2 * D / log (log x) ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  have h₂ := logControl (by linarith : 0 < log (log y)) hp (by positivity) he'
    (h₁.trans (le_mul_of_one_le_right (by positivity) hl))
  refine ⟨h₁, h₂.trans_eq (by ring), ?_⟩
  linarith [(abs_le.mp h₁).2]

private lemma invertCount (m d : ℕ) {F C : ℝ} (hf : 0 < F) (hc : 0 < C) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 1 < y → 1 ≤ log (log y) →
      |y - x / log x ^ m * (log (log x) ^ d / F)| ≤
        C * (x / log x ^ m * (log (log x) ^ d / F) / log (log x)) →
      |x - y * log y ^ m * (F / log (log y) ^ d)| ≤
        K * (y * log y ^ m * (F / log (log y) ^ d) / log (log y)) := by
  let D : ℝ := m + d + |log F| + 1
  let A : ℝ := 2 * C + m * (2 * D) + d * (4 * D)
  have hd : 0 < D := by unfold D; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨4 * A, ?_⟩
  have ht := tendsto_log_atTop.comp tendsto_log_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (4 * D),
    ht.eventually_ge_atTop (2 * C), ht.eventually_ge_atTop (2 * A),
    hsmall.bound zero_lt_one] with x hx hl hu hD hC hA hs
  simp only [Function.comp_apply] at hu hD hC hA
  have hs' : log (log x) ^ 2 ≤ log x := by
    simpa [Function.comp_def, Real.rpow_ofNat, abs_of_pos hl] using hs
  intro y hy hv h
  have hly := log_pos hy
  have hy0 : 0 < y := by linarith
  have hp : 0 < log (log x) := by linarith
  have hq : 0 < log (log y) := by linarith
  have he : C / log (log x) ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  rw [← mul_div_assoc C, ← div_mul_eq_mul_div C] at h
  have hr := logControl (b := x / log x ^ m * (log (log x) ^ d / F)) hy0
    (by positivity) (by positivity) he h
  rw [log_mul (by positivity) (by positivity), log_div hx.ne' (by positivity),
    log_div (by positivity) hf.ne', log_pow, log_pow, ← mul_div_assoc] at hr
  have hrough : |log y - log x| ≤ D * log (log x) := by
    have hb : 2 * C / log (log x) ≤ 1 := by rw [div_le_iff₀ hp]; linarith
    have hf' := le_mul_of_one_le_right (abs_nonneg (log F)) hu
    have h₁ := mul_le_mul_of_nonneg_left (log_le_self hp.le) (Nat.cast_nonneg (α := ℝ) d)
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (log_nonneg hu)
    have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp.le
    obtain ⟨h₄, h₅⟩ := abs_le.mp hr
    unfold D
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log F), neg_le_abs (log F)]
  obtain ⟨h₁, h₂, h₃⟩ := shiftLogs hl hly hu hv hd hD hs' hrough
  have hfinal : |log x - log (y * log y ^ m * (F / log (log y) ^ d))| ≤
      A / log (log x) := by
    rw [log_mul (by positivity) (by positivity), log_mul hy0.ne' (by positivity),
      log_div hf.ne' (by positivity), log_pow, log_pow]
    have hm := abs_le.mp (show |(m : ℝ) * (log (log y) - log (log x))| ≤
        m * (2 * D / log (log x)) by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      gcongr)
    have hn := abs_le.mp (show |(d : ℝ) * (log (log (log y)) - log (log (log x)))| ≤
        d * (4 * D / log (log x)) by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      gcongr)
    unfold A
    rw [abs_le, add_div, add_div, mul_div_assoc (m : ℝ), mul_div_assoc (d : ℝ)]
    constructor <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2, hm.1, hm.2, hn.1, hn.2]
  have he' : A / log (log x) ≤ 1 / 2 := by rw [div_le_iff₀ hp]; linarith
  apply (undoLog (b := y * log y ^ m * (F / log (log y) ^ d)) hx
    (by positivity) (by positivity) he' hfinal).trans
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc (4 * A), div_le_div_iff₀ hp hq]
  nlinarith only [mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 2 * A * (y * log y ^ m * (F / log (log y) ^ d)))]

end Helpers

/-- **Size of the nth element of an iterated almost prime index set.** Let $m \ge 1$, let
$k_1, \dots, k_m$ be positive integers, and for $n \ge 1$ let $p_{k_1, \dots, k_m, n}$ be the
$n$th element, in increasing order, of the almost prime index set $N_{k_1 \cdots k_m}$. Writing
$P(n) = n (\log n)^m \prod_{i=1}^m \frac{(k_i - 1)!}{(\log \log n)^{k_i - 1}}$, we have
$p_{k_1, \dots, k_m, n} - P(n) = O(P(n) / \log \log n)$ as $n \to \infty$ through the integers.

Source: Paul Kinlaw, Megan Triplett, and William Tripp, *Almost Primes of Almost Prime Index*,
INTEGERS 24 (2024), Article A99, Corollary 3 (`integers-2024-A99-cor-3`). -/
public theorem nth_almostPrimeIndexSet_asymptotic {k : ℕ} {ks : List ℕ}
    (hpos : ∀ i ∈ k :: ks, 1 ≤ i) :
    (fun n : ℕ => (Nat.nth (· ∈ almostPrimeIndexSet k ks) (n - 1) : ℝ) -
        n * Real.log n ^ (ks.length + 1) *
          ((k :: ks).map fun i => ((i - 1).factorial : ℝ) / Real.log (Real.log n) ^ (i - 1)).prod)
      =O[atTop] fun n : ℕ => n * Real.log n ^ (ks.length + 1) *
          ((k :: ks).map fun i => ((i - 1).factorial : ℝ) / Real.log (Real.log n) ^ (i - 1)).prod /
          Real.log (Real.log n)
    := by
  have hi := infiniteIndices hpos
  let p := fun i => i ∈ almostPrimeIndexSet k ks
  let x := fun n : ℕ => (Nat.nth p (n - 1) : ℝ)
  have ht : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((Nat.nth_strictMono (p := p) hi).tendsto_atTop.comp
      (tendsto_atTop.2 fun b => (eventually_ge_atTop (b + 1)).mono fun n hn => by omega))
  obtain ⟨C, hc, hb⟩ := (almostPrimeIndexSet_count_asymptotic hpos).exists_pos
  have hf := (products (k :: ks) 1).1
  obtain ⟨K, hK⟩ := invertCount (ks.length + 1) (degree (k :: ks)) hf hc
  apply IsBigO.of_bound K
  have hl := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually hb.bound, ht.eventually hK, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    tendsto_natCast_atTop_atTop.eventually (hl.eventually_ge_atTop 1),
    ht.eventually (Real.tendsto_log_atTop.eventually_gt_atTop 0),
    ht.eventually (hl.eventually_gt_atTop 0)] with n h h' hn hn' hu hx hv
  simp only [Function.comp_apply] at hu hv
  have hl' := Real.log_pos hn'
  have hu' : 0 < Real.log (Real.log n) := by linarith
  rw [(products (k :: ks) _).2.2, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  apply h' n hn' hu
  have hr : Set.ncard {i | i ∈ almostPrimeIndexSet k ks ∧ (i : ℝ) ≤ x n} = n := rank hi hn
  have hx' : 0 ≤ x n := Nat.cast_nonneg _
  rw [hr, (products (k :: ks) _).2.1, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)] at h
  exact h

end

end MetaMathlibExt
