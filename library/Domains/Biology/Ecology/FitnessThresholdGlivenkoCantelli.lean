/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Glivenko–Cantelli theorem for the fitness-threshold ecosystem

When `E I₋ < E I₊`, the empirical fitness distribution of the Michael–Volkov generalization
of the Guiol–Machado–Schinazi species-survival model converges uniformly, almost surely, to the
uniform law on `[f_c, 1]`.

This module proves `tendsto_empiricalFitness_uniform` (Ben-Ari, arXiv:1210.1112, Theorem 1).
The proof enumerates the newborns in birth order, so that their fitness marks form an i.i.d.
uniform sequence, and applies the strong law of large numbers to the marks and to the birth and
death totals (with truncation when `E I₊ = ∞`). The running minimum of the walk `S_n(f)` then has
slope `-(f - f_c)₋`, which gives pointwise convergence. Monotonicity in `f`, via the Lindley
recursion, and continuity of the limit upgrade this to uniform convergence.
-/

@[expose] public section

namespace WantedExt.Biology.FitnessThresholdGlivenkoCantelliWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- The mean positive part `E I₊` of the increment law `μ`, where `x₊ = max(x, 0)`, as an
extended nonnegative real, so an infinite positive mean is the value `+∞`. -/
noncomputable def posMean (μ : Measure ℤ) : ℝ≥0∞ :=
  ∫⁻ x, ((x.toNat : ℕ) : ℝ≥0∞) ∂μ

/-- The mean negative part `E I₋` of the increment law `μ`, where `x₋ = max(-x, 0)`, as an
extended nonnegative real. -/
noncomputable def negMean (μ : Measure ℤ) : ℝ≥0∞ :=
  ∫⁻ x, (((-x).toNat : ℕ) : ℝ≥0∞) ∂μ

/-- The critical fitness `f_c = E I₋ / E I₊`. Under the hypothesis `E I₋ < E I₊` of Ben-Ari
(arXiv:1210.1112) this lies in `[0, 1)`; with `E I₊ = ∞` (hence `E I₋ < ∞`) the extended
quotient is `0`, so `f_c = 0`. -/
noncomputable def criticalFitness (μ : Measure ℤ) : ℝ :=
  (negMean μ / posMean μ).toReal

/-- The number `C_j(f)` of members born at step `j ≥ 1` with fitness at most `f`:
among the `(I_j)₊` newborns, those whose fitness mark `U j i` is at most `f`.
With `(I_j)₊ = 0` (no births at step `j`) the count is `0`. Ben-Ari (arXiv:1210.1112) draws
all fitness marks from one `U[0,1]` stream, while here they are indexed by step and newborn;
that the two give the same joint law of the birth counts is a modelling remark, not proved
here. -/
noncomputable def birthCount {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (j : ℕ) (f : unitInterval) (ω : Ω) : ℕ := by
  classical
  exact ((Finset.range (I j ω).toNat).filter (fun i => U j i ω ≤ f)).card

/-- The walk `S_n(f) = ∑_{0<j≤n} (C_j(f) - (I_j)₋)`, with `S_0(f) = 0`. -/
noncomputable def partialSum {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (n : ℕ) (f : unitInterval) (ω : Ω) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n,
    ((birthCount I U j f ω : ℤ) - (((-(I j ω)).toNat : ℕ) : ℤ))

/-- The running minimum `M_n(f)`, with `M_0(f) = 0` and
`M_{n+1}(f) = min (M_n(f)) (S_{n+1}(f))`, hence the minimum of `S_k(f)` over
`0 ≤ k ≤ n`. -/
noncomputable def runningMin {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (f : unitInterval) (ω : Ω) : ℕ → ℤ
  | 0 => 0
  | n + 1 => min (runningMin I U f ω n) (partialSum I U (n + 1) f ω)

/-- The number `L_n(f)` of members at time `n` with fitness at most `f`, via the
reflected-walk representation `L_n(f) = S_n(f) - M_n(f)` (Ben-Ari, arXiv:1210.1112,
Lemma 1). At `f = 1` this is the population size `X_n`, since every fitness mark lies in
`[0,1]`, as the paper remarks after its recursion (1). -/
noncomputable def levelCount {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (n : ℕ) (f : unitInterval) (ω : Ω) : ℤ :=
  partialSum I U n f ω - runningMin I U f ω n

/-- The empirical fitness distribution `F̂_n(f) = L_n(f) / X_n`, with `X_n` the
population size `L_n(1)`, and `0` when `X_n = 0`. -/
noncomputable def empiricalCDF {Ω : Type*} (I : ℕ → Ω → ℤ)
    (U : ℕ → ℕ → Ω → unitInterval) (n : ℕ) (f : unitInterval) (ω : Ω) : ℝ :=
  if levelCount I U n 1 ω = 0 then 0
  else (levelCount I U n f ω : ℝ) / (levelCount I U n 1 ω : ℝ)

/-- The distribution function `F(f) = (min(f, 1) - f_c)₊ / (1 - f_c)` of the `U[f_c, 1]` law,
with `F := 0` when `f_c = 1`. The denominator is positive when `f_c < 1`, which follows from
the hypothesis `E I₋ < E I₊` of Ben-Ari (arXiv:1210.1112). -/
noncomputable def limitCDF (μ : Measure ℤ) (f : unitInterval) : ℝ :=
  max (min (f : ℝ) 1 - criticalFitness μ) 0 / (1 - criticalFitness μ)

section Helpers

/-! ### Deterministic facts about the reflected walk -/

private lemma partialSum_succ {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (n : ℕ) (f : unitInterval) (ω : Ω) :
    partialSum I U (n + 1) f ω = partialSum I U n f ω +
      ((birthCount I U (n + 1) f ω : ℤ) - (((-(I (n + 1) ω)).toNat : ℕ) : ℤ)) := by
  unfold partialSum
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma levelCount_zero {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (f : unitInterval) (ω : Ω) : levelCount I U 0 f ω = 0 := by
  simp [levelCount, partialSum, runningMin]

private lemma levelCount_succ {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (n : ℕ) (f : unitInterval) (ω : Ω) :
    levelCount I U (n + 1) f ω = max (levelCount I U n f ω +
      ((birthCount I U (n + 1) f ω : ℤ) - (((-(I (n + 1) ω)).toNat : ℕ) : ℤ))) 0 := by
  unfold levelCount
  rw [runningMin, partialSum_succ]
  omega

private lemma birthCount_mono {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (j : ℕ) (ω : Ω) {f g : unitInterval} (h : f ≤ g) :
    birthCount I U j f ω ≤ birthCount I U j g ω := by
  unfold birthCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

private lemma levelCount_nonneg {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (n : ℕ) (f : unitInterval) (ω : Ω) : 0 ≤ levelCount I U n f ω := by
  cases n with
  | zero => rw [levelCount_zero]
  | succ n => rw [levelCount_succ]; exact le_max_right _ _

private lemma levelCount_mono {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (n : ℕ) (ω : Ω) {f g : unitInterval} (h : f ≤ g) :
    levelCount I U n f ω ≤ levelCount I U n g ω := by
  induction n with
  | zero => rw [levelCount_zero, levelCount_zero]
  | succ n ih =>
    rw [levelCount_succ, levelCount_succ]
    have := birthCount_mono I U (n + 1) ω h
    omega

private lemma empiricalCDF_mono {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (n : ℕ) (ω : Ω) : Monotone fun f => empiricalCDF I U n f ω := by
  intro f g h
  unfold empiricalCDF
  split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (by exact_mod_cast levelCount_mono I U n ω h)
      (by exact_mod_cast levelCount_nonneg I U n 1 ω)

private lemma birthCount_one {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (j : ℕ) (ω : Ω) : birthCount I U j 1 ω = (I j ω).toNat := by
  unfold birthCount
  rw [Finset.filter_true_of_mem (fun i _ => unitInterval.le_one'), Finset.card_range]

/-- The running minimum of a sequence with asymptotic slope `c` has slope `min c 0`. -/
private lemma tendsto_runningMin_div {s m A : ℕ → ℝ} {c : ℝ}
    (hm0 : m 0 = 0) (hms : ∀ n, m (n + 1) = min (m n) (s (n + 1)))
    (hAmono : Monotone A) (hA : Tendsto A atTop atTop)
    (hs : Tendsto (fun n => s n / A n) atTop (𝓝 c)) :
    Tendsto (fun n => m n / A n) atTop (𝓝 (min c 0)) := by
  have hmnp : ∀ n, m n ≤ 0 := by
    intro n
    induction n with
    | zero => rw [hm0]
    | succ n ih => rw [hms]; exact (min_le_left _ _).trans ih
  have hApos : ∀ᶠ n in atTop, 0 < A n := hA.eventually_gt_atTop 0
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set c' := (min c 0 + a) / 2 with hc'
    have hc'c : c' < c := by
      have := min_le_left c 0
      linarith
    have hc'0 : c' < 0 := by
      have := min_le_right c 0
      linarith
    have hac' : a < c' := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hs.eventually (lt_mem_nhds hc'c)).and hApos)
    have hind : ∀ n, N ≤ n → min (m N) (c' * A n) ≤ m n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact min_le_left _ _
      | succ n hn ih =>
        rw [hms]
        refine le_min ?_ ?_
        · refine le_trans ?_ ih
          exact min_le_min_left _ (mul_le_mul_of_nonpos_left (hAmono (Nat.le_succ n)) hc'0.le)
        · refine (min_le_right _ _).trans ?_
          have h1 := (hN (n + 1) (by omega)).1
          have h2 := (hN (n + 1) (by omega)).2
          rw [lt_div_iff₀ h2] at h1
          exact h1.le
    have hK : Tendsto (fun n => m N / A n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hA
    have ha0 : a < 0 := lt_of_lt_of_le ha (min_le_right _ _)
    filter_upwards [hK.eventually (lt_mem_nhds ha0), hApos, eventually_ge_atTop N] with n h1 h2 h3
    have := hind n h3
    rw [lt_div_iff₀ h2]
    rw [lt_div_iff₀ h2] at h1
    have h4 : a * A n < c' * A n := mul_lt_mul_of_pos_right hac' h2
    exact lt_of_lt_of_le (lt_min h1 h4) this
  · have hlim : Tendsto (fun n => min (s n / A n) 0) atTop (𝓝 (min c 0)) :=
      hs.min tendsto_const_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hb), hApos, eventually_ge_atTop 1] with n h1 h2 h3
    refine lt_of_le_of_lt ?_ h1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine le_min ?_ (div_nonpos_of_nonpos_of_nonneg (hmnp _) h2.le)
    rw [hms]
    exact div_le_div_of_nonneg_right (min_le_right _ _) h2.le

/-- Grid points `k / m` of the unit interval (clamped). -/
private noncomputable def gridPt (m k : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((k : ℝ) / m)

private lemma gridPt_coe {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) : (gridPt m k : ℝ) = k / m := by
  unfold gridPt
  rw [Set.projIcc_of_mem]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hm']
  exact_mod_cast hk

/-- Pointwise convergence on a grid of monotone functions to a continuous limit is uniform. -/
private lemma tendsto_iSup_of_grid {g : ℕ → unitInterval → ℝ} {F : unitInterval → ℝ}
    (hmono : ∀ n, Monotone (g n)) (hF : Continuous F)
    (hgrid : ∀ m k : ℕ, Tendsto (fun n => g n (gridPt m k)) atTop (𝓝 (F (gridPt m k)))) :
    Tendsto (fun n => ⨆ f, |g n f - F f|) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (Real.iSup_nonneg fun _ => abs_nonneg _), fun b hb => ?_⟩
  set ε := b / 3 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδF⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hF) ε hεpos
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hδ
  set m := m0 + 1 with hm
  have hmpos : (0 : ℝ) < m := by positivity
  have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (m + 1),
      |g n (gridPt m k) - F (gridPt m k)| < ε := by
    refine (eventually_all_finset _).2 fun k _ => ?_
    filter_upwards [Metric.tendsto_nhds.1 (hgrid m k) ε hεpos] with n hn
    rwa [Real.dist_eq] at hn
  filter_upwards [hev] with n hn
  refine lt_of_le_of_lt (ciSup_le fun f => ?_) (by linarith : 2 * ε < b)
  set k := ⌊(f : ℝ) * m⌋₊ with hk
  have hf0 : 0 ≤ (f : ℝ) := f.2.1
  have hf1 : (f : ℝ) ≤ 1 := f.2.2
  have hkm : k ≤ m := Nat.floor_le_of_le (by nlinarith)
  have hk1 : (k : ℝ) ≤ f * m := Nat.floor_le (by positivity)
  have hk2 : (f : ℝ) * m < k + 1 := Nat.lt_floor_add_one _
  set ku := min (k + 1) m with hku
  have hkum : ku ≤ m := min_le_right _ _
  have hlo : (gridPt m k : ℝ) = k / m := gridPt_coe (by omega) hkm
  have hup : (gridPt m ku : ℝ) = ku / m := gridPt_coe (by omega) hkum
  have hlo_le : gridPt m k ≤ f := by
    change (gridPt m k : ℝ) ≤ f
    rw [hlo, div_le_iff₀ hmpos]
    exact hk1
  have hup_ge : f ≤ gridPt m ku := by
    change (f : ℝ) ≤ gridPt m ku
    rw [hup, le_div_iff₀ hmpos]
    rcases le_total (k + 1) m with h | h
    · rw [hku, min_eq_left h]; push_cast; linarith
    · rw [hku, min_eq_right h]; nlinarith
  have hku_le : (ku : ℝ) ≤ k + 1 := by
    have : ku ≤ k + 1 := min_le_left _ _
    exact_mod_cast this
  have hd1 : dist (gridPt m k) f < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, hlo, abs_sub_comm, abs_of_nonneg]
    · have : (f : ℝ) - k / m < 1 / m := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hmpos]
        linarith
      calc (f : ℝ) - k / m < 1 / m := this
        _ = 1 / (m0 + 1) := by rw [hm]; push_cast; ring
        _ < δ := hm0
    · rw [sub_nonneg, div_le_iff₀ hmpos]; exact hk1
  have hd2 : dist (gridPt m ku) f < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, hup, abs_of_nonneg]
    · have : (ku : ℝ) / m - f ≤ 1 / m := by
        rw [div_sub' hmpos.ne', div_le_div_iff_of_pos_right hmpos]
        linarith
      calc (ku : ℝ) / m - f ≤ 1 / m := this
        _ = 1 / (m0 + 1) := by rw [hm]; push_cast; ring
        _ < δ := hm0
    · rw [sub_nonneg, le_div_iff₀ hmpos]
      have := hup_ge
      change (f : ℝ) ≤ gridPt m ku at this
      rw [hup, le_div_iff₀ hmpos] at this
      exact this
  have e1 := hn k (Finset.mem_range.2 (by omega))
  have e2 := hn ku (Finset.mem_range.2 (by omega))
  have f1 := hδF hd1
  have f2 := hδF hd2
  rw [Real.dist_eq] at f1 f2
  have m1 := hmono n hlo_le
  have m2 := hmono n hup_ge
  rw [abs_lt] at e1 e2 f1 f2
  rw [abs_le]
  constructor <;> linarith

/-! ### Enumeration of the newborns -/

/-- Cumulative number of births `A_n = ∑_{0<j≤n} (x_j)₊`. -/
private def cum (x : ℕ → ℤ) (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, (x j).toNat

private lemma cum_zero (x : ℕ → ℤ) : cum x 0 = 0 := by simp [cum]

private lemma cum_succ (x : ℕ → ℤ) (n : ℕ) : cum x (n + 1) = cum x n + (x (n + 1)).toNat := by
  unfold cum
  rw [Finset.sum_Icc_succ_top (by omega)]

private lemma cum_mono (x : ℕ → ℤ) : Monotone (cum x) :=
  monotone_nat_of_le_succ fun n => by rw [cum_succ]; omega

/-- The (step, index) label of the `k`-th newborn, or the unused label `(0, k)`. -/
private noncomputable def pairFn (k : ℕ) (x : ℕ → ℤ) : ℕ × ℕ := by
  classical
  exact if h : ∃ j, k < cum x j then (Nat.find h, k - cum x (Nat.find h - 1)) else (0, k)

private lemma pairFn_of_mem {k n : ℕ} {x : ℕ → ℤ} (h1 : cum x n ≤ k) (h2 : k < cum x (n + 1)) :
    pairFn k x = (n + 1, k - cum x n) := by
  have h : ∃ j, k < cum x j := ⟨n + 1, h2⟩
  have hf : Nat.find h = n + 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨h2, fun j hj => ?_⟩
    have := cum_mono x (show j ≤ n by omega)
    omega
  unfold pairFn
  split
  · rename_i h'
    have hf' : Nat.find h' = n + 1 := hf
    rw [hf']
    rfl
  · rename_i h'
    exact absurd h h'

private lemma pairFn_of_forall {k : ℕ} {x : ℕ → ℤ} (h : ∀ j, cum x j ≤ k) :
    pairFn k x = (0, k) := by
  unfold pairFn
  split
  · rename_i h'
    obtain ⟨j, hj⟩ := h'
    exact absurd (h j) (by omega)
  · rfl

private lemma pairFn_cases (k : ℕ) (x : ℕ → ℤ) :
    (∃ n, cum x n ≤ k ∧ k < cum x (n + 1)) ∨ ∀ j, cum x j ≤ k := by
  by_cases h : ∃ j, k < cum x j
  · left
    have hpos : Nat.find h ≠ 0 := by
      intro h0
      have := Nat.find_spec h
      rw [h0, cum_zero] at this
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    refine ⟨n, ?_, ?_⟩
    · have := Nat.find_min h (show n < Nat.find h by omega)
      omega
    · have := Nat.find_spec h
      rwa [hn] at this
  · right
    intro j
    by_contra hj
    exact h ⟨j, by omega⟩

private lemma pairFn_ne {k l : ℕ} {x : ℕ → ℤ} (hkl : k ≠ l) : pairFn k x ≠ pairFn l x := by
  rcases pairFn_cases k x with ⟨n, h1, h2⟩ | h <;>
    rcases pairFn_cases l x with ⟨n', h1', h2'⟩ | h'
  · rw [pairFn_of_mem h1 h2, pairFn_of_mem h1' h2']
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hn, hk⟩ := heq
    have : n = n' := by omega
    subst this
    omega
  · rw [pairFn_of_mem h1 h2, pairFn_of_forall h']
    simp
  · rw [pairFn_of_forall h, pairFn_of_mem h1' h2']
    simp
  · rw [pairFn_of_forall h, pairFn_of_forall h']
    simpa using hkl

private lemma measurable_cum (n : ℕ) : Measurable fun x : ℕ → ℤ => cum x n := by
  induction n with
  | zero => simp only [cum_zero]; exact measurable_const
  | succ n ih =>
    simp only [cum_succ]
    exact (measurable_of_countable fun p : ℕ × ℕ => p.1 + p.2).comp
      (ih.prodMk ((measurable_of_countable fun z : ℤ => z.toNat).comp (measurable_pi_apply _)))

private lemma measurableSet_cum (n : ℕ) (p : ℕ → Prop) :
    MeasurableSet {x : ℕ → ℤ | p (cum x n)} :=
  measurable_cum n (MeasurableSet.of_discrete (s := {a : ℕ | p a}))

private lemma measurable_pairFn (k : ℕ) : Measurable (pairFn k) := by
  refine measurable_to_countable' fun p => ?_
  obtain ⟨a, i⟩ := p
  rcases a with _ | n
  · have : pairFn k ⁻¹' {(0, i)} = (⋂ j, {x | cum x j ≤ k}) ∩ {_x | k = i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter]
      rcases pairFn_cases k x with ⟨n, h1, h2⟩ | h
      · rw [pairFn_of_mem h1 h2]
        simp only [Prod.mk.injEq, Nat.add_one_ne_zero, false_and, false_iff, not_and]
        intro hall
        exact absurd (hall (n + 1)) (by simp; omega)
      · rw [pairFn_of_forall h]
        simp only [Prod.mk.injEq, true_and]
        exact ⟨fun hk => ⟨h, hk⟩, fun hk => hk.2⟩
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_cum j (· ≤ k)).inter
      (MeasurableSet.const _)
  · have : pairFn k ⁻¹' {(n + 1, i)} = {x | cum x n ≤ k} ∩ {x | k < cum x (n + 1)} ∩
        {x | k - cum x n = i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
      rcases pairFn_cases k x with ⟨n', h1, h2⟩ | h
      · rw [pairFn_of_mem h1 h2]
        simp only [Prod.mk.injEq, Nat.add_right_cancel_iff]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨h1, h2⟩, rfl⟩
        · rintro ⟨⟨h3, h4⟩, h5⟩
          change cum x n ≤ k at h3
          change k < cum x (n + 1) at h4
          change k - cum x n = i at h5
          have : n = n' := by
            rcases lt_trichotomy n n' with h6 | h6 | h6
            · have := cum_mono x (show n + 1 ≤ n' by omega)
              change cum x (n + 1) ≤ cum x n' at this
              omega
            · exact h6
            · have := cum_mono x (show n' + 1 ≤ n by omega)
              change cum x (n' + 1) ≤ cum x n at this
              omega
          subst this
          exact ⟨rfl, h5⟩
      · rw [pairFn_of_forall h]
        simp only [Prod.mk.injEq, (Nat.succ_ne_zero n).symm, false_and, false_iff]
        rintro ⟨⟨_, h4⟩, _⟩
        change k < cum x (n + 1) at h4
        exact absurd (h (n + 1)) (by omega)
    rw [this]
    exact ((measurableSet_cum n (· ≤ k)).inter (measurableSet_cum (n + 1) (k < ·))).inter
      (measurableSet_cum n (fun a => k - a = i))

private lemma sum_Icc_one_eq (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, g j = ∑ i ∈ Finset.range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-! ### Independence bookkeeping -/

/-- The family of all increments and marks, as in the independence hypothesis. -/
private def fam {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval) :
    ℕ ⊕ (ℕ × ℕ) → Ω → ℤ ⊕ unitInterval
  | .inl n => fun ω => Sum.inl (I n ω)
  | .inr (j, i) => fun ω => Sum.inr (U j i ω)

private def getI : ℤ ⊕ unitInterval → ℤ := Sum.elim id fun _ => 0

private def getU : ℤ ⊕ unitInterval → unitInterval := Sum.elim (fun _ => 0) id

private lemma measurable_getI : Measurable getI := measurable_id.sumElim measurable_const

private lemma measurable_getU : Measurable getU := measurable_const.sumElim measurable_id

/-- The whole increment sequence as a point of `ℕ → ℤ`. -/
private def seqI {Ω : Type*} (I : ℕ → Ω → ℤ) (ω : Ω) : ℕ → ℤ := fun n => I n ω

/-- The fitness mark of the `k`-th newborn. -/
private noncomputable def eta {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (k : ℕ) (ω : Ω) : unitInterval :=
  U (pairFn k (seqI I ω)).1 (pairFn k (seqI I ω)).2 ω

/-- The σ-algebra generated by the members of the family indexed by `s`. -/
private abbrev sigmaOf {Ω : Type*} (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (s : Set (ℕ ⊕ (ℕ × ℕ))) : MeasurableSpace Ω :=
  ⨆ k ∈ s, MeasurableSpace.comap (fam I U k) inferInstance

private lemma measurable_seqI_of {Ω : Type*} {I : ℕ → Ω → ℤ} {m : MeasurableSpace Ω}
    (h : ∀ n, Measurable[m] (I n)) : Measurable[m] (seqI I) :=
  measurable_pi_iff.mpr h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : ℕ → Ω → ℤ}
  {U : ℕ → ℕ → Ω → unitInterval}

private lemma measurable_fam (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (k : ℕ ⊕ (ℕ × ℕ)) : Measurable (fam I U k) := by
  rcases k with n | ⟨j, i⟩
  · exact measurable_inl.comp (hImeas n)
  · exact measurable_inr.comp (hUmeas j i)

private lemma measurable_seqI (hImeas : ∀ n, Measurable (I n)) : Measurable (seqI I) :=
  measurable_pi_iff.mpr hImeas

private lemma indepFun_I (hind : iIndepFun (fam I U) P) {n m : ℕ} (h : n ≠ m) :
    IndepFun (I n) (I m) P :=
  (hind.indepFun (i := .inl n) (j := .inl m) (Sum.inl_injective.ne h)).comp
    measurable_getI measurable_getI

private lemma indepFun_U (hind : iIndepFun (fam I U) P) {j i j' i' : ℕ}
    (h : (j, i) ≠ (j', i')) : IndepFun (U j i) (U j' i') P :=
  (hind.indepFun (i := .inr (j, i)) (j := .inr (j', i')) (Sum.inr_injective.ne h)).comp
    measurable_getU measurable_getU

private lemma measure_U (hUmeas : ∀ j i, Measurable (U j i))
    (hU : ∀ j i, HasLaw (U j i) volume P) (j i : ℕ) {S : Set unitInterval}
    (hS : MeasurableSet S) : P (U j i ⁻¹' S) = volume S := by
  rw [← Measure.map_apply (hUmeas j i) hS, (hU j i).map_eq]

/-- The increments are jointly independent of any two distinct marks. -/
private lemma indep_seq_marks (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (fam I U) P) {T : Set (ℕ → ℤ)} (hT : MeasurableSet T)
    {p q : ℕ × ℕ} (hpq : p ≠ q) {S S' : Set unitInterval} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') :
    P (seqI I ⁻¹' T ∩ (U p.1 p.2 ⁻¹' S ∩ U q.1 q.2 ⁻¹' S')) =
      P (seqI I ⁻¹' T) * (volume S * volume S') := by
  obtain ⟨j, i⟩ := p
  obtain ⟨j', i'⟩ := q
  have hiI := (iIndepFun_iff_iIndep _ _ _).1 hind
  have hle : ∀ k, MeasurableSpace.comap (fam I U k) inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun k => (measurable_fam hImeas hUmeas k).comap_le
  have hdisj : Disjoint (Set.range (Sum.inl : ℕ → ℕ ⊕ (ℕ × ℕ)))
      {Sum.inr (j, i), Sum.inr (j', i')} := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    simp at h
  have hInd : Indep (sigmaOf I U (Set.range Sum.inl))
      (sigmaOf I U {Sum.inr (j, i), Sum.inr (j', i')}) P :=
    indep_iSup_of_disjoint hle hiI hdisj
  rw [Indep_iff] at hInd
  have hseq : Measurable[sigmaOf I U (Set.range Sum.inl)] (seqI I) := by
    refine measurable_seqI_of fun n => ?_
    have hmeas : Measurable[MeasurableSpace.comap (fam I U (.inl n)) inferInstance]
        (fam I U (.inl n)) := comap_measurable _
    exact (measurable_getI.comp hmeas).mono
      (le_iSup₂ (f := fun k (_ : k ∈ Set.range (Sum.inl : ℕ → ℕ ⊕ (ℕ × ℕ))) =>
        MeasurableSpace.comap (fam I U k) inferInstance) (Sum.inl n) ⟨n, rfl⟩) le_rfl
  have hmark : ∀ r : ℕ × ℕ, Sum.inr r ∈ ({Sum.inr (j, i), Sum.inr (j', i')} :
      Set (ℕ ⊕ (ℕ × ℕ))) → ∀ {A : Set unitInterval}, MeasurableSet A →
      MeasurableSet[sigmaOf I U {Sum.inr (j, i), Sum.inr (j', i')}] (U r.1 r.2 ⁻¹' A) := by
    rintro ⟨a, b⟩ hr A hA
    have h1 : MeasurableSet[MeasurableSpace.comap (fam I U (.inr (a, b))) inferInstance]
        (U a b ⁻¹' A) := ⟨getU ⁻¹' A, measurable_getU hA, rfl⟩
    exact le_iSup₂ (f := fun k (_ : k ∈ ({Sum.inr (j, i), Sum.inr (j', i')} :
      Set (ℕ ⊕ (ℕ × ℕ)))) => MeasurableSpace.comap (fam I U k) inferInstance)
      (Sum.inr (a, b)) hr _ h1
  have h2 : MeasurableSet[sigmaOf I U {Sum.inr (j, i), Sum.inr (j', i')}]
      (U j i ⁻¹' S ∩ U j' i' ⁻¹' S') :=
    (hmark (j, i) (by simp) hS).inter (hmark (j', i') (by simp) hS')
  rw [hInd _ _ (hseq hT) h2, (indepFun_U hind hpq).measure_inter_preimage_eq_mul _ _ hS hS',
    measure_U hUmeas hU _ _ hS, measure_U hUmeas hU _ _ hS']

/-- Decomposition of a probability along a countable random label. -/
private lemma measure_decomp [IsProbabilityMeasure P] {Q : Type*} [Countable Q]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] {π : Ω → Q} (hπ : Measurable π)
    {G : Q → Set Ω} (hG : ∀ q, MeasurableSet (G q)) {c : ℝ≥0∞}
    (h : ∀ q, P (π ⁻¹' {q} ∩ G q) = P (π ⁻¹' {q}) * c) :
    P {ω | ω ∈ G (π ω)} = c := by
  have hdisj : Pairwise (Function.onFun Disjoint fun q => π ⁻¹' {q}) := by
    intro a b hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    rw [← h1, ← h2]
  have hU : {ω | ω ∈ G (π ω)} = ⋃ q, π ⁻¹' {q} ∩ G q := by
    ext ω
    simp
  have hone : ∑' q, P (π ⁻¹' {q}) = 1 := by
    rw [← measure_iUnion hdisj fun q => hπ (measurableSet_singleton q)]
    have : (⋃ q, π ⁻¹' {q}) = Set.univ := by
      ext ω
      simp
    rw [this, measure_univ]
  rw [hU, measure_iUnion (fun a b hab => (hdisj hab).mono Set.inter_subset_left
      Set.inter_subset_left) fun q => (hπ (measurableSet_singleton q)).inter (hG q),
    tsum_congr h, ENNReal.tsum_mul_right, hone, one_mul]

private lemma measurable_eta (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (k : ℕ) : Measurable (eta I U k) := by
  have h1 : Measurable fun r : (ℕ × ℕ) × Ω => U r.1.1 r.1.2 r.2 :=
    measurable_from_prod_countable_right fun r => hUmeas r.1 r.2
  exact h1.comp (((measurable_pairFn k).comp (measurable_seqI hImeas)).prodMk measurable_id)

private lemma measure_eta [IsProbabilityMeasure P] (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (fam I U) P) (k : ℕ) {S : Set unitInterval} (hS : MeasurableSet S) :
    P (eta I U k ⁻¹' S) = volume S := by
  refine measure_decomp (π := fun ω => pairFn k (seqI I ω))
    ((measurable_pairFn k).comp (measurable_seqI hImeas)) (G := fun r => U r.1 r.2 ⁻¹' S)
    (fun r => hUmeas _ _ hS) fun r => ?_
  have h := indep_seq_marks hImeas hUmeas hU hind (T := pairFn k ⁻¹' {r})
    (measurable_pairFn k (measurableSet_singleton r)) (p := r) (q := (r.1, r.2 + 1))
    (by simp [Prod.ext_iff]) hS MeasurableSet.univ
  rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h
  exact h

private lemma hasLaw_eta [IsProbabilityMeasure P] (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (fam I U) P) (k : ℕ) : HasLaw (eta I U k) volume P where
  aemeasurable := (measurable_eta hImeas hUmeas k).aemeasurable
  map_eq := by
    ext S hS
    rw [Measure.map_apply (measurable_eta hImeas hUmeas k) hS,
      measure_eta hImeas hUmeas hU hind k hS]

private lemma indepFun_eta [IsProbabilityMeasure P] (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (fam I U) P) {k l : ℕ} (hkl : k ≠ l) :
    IndepFun (eta I U k) (eta I U l) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S S' hS hS'
  rw [measure_eta hImeas hUmeas hU hind k hS, measure_eta hImeas hUmeas hU hind l hS']
  have hπ : Measurable fun ω => (pairFn k (seqI I ω), pairFn l (seqI I ω)) :=
    ((measurable_pairFn k).comp (measurable_seqI hImeas)).prodMk
      ((measurable_pairFn l).comp (measurable_seqI hImeas))
  refine measure_decomp hπ (G := fun r => U r.1.1 r.1.2 ⁻¹' S ∩ U r.2.1 r.2.2 ⁻¹' S')
    (fun r => (hUmeas _ _ hS).inter (hUmeas _ _ hS')) fun r => ?_
  by_cases hr : r.1 = r.2
  · have hempty : (fun ω => (pairFn k (seqI I ω), pairFn l (seqI I ω))) ⁻¹' {r} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      apply pairFn_ne hkl (x := seqI I ω)
      rw [Prod.ext_iff] at h
      have h1 : pairFn k (seqI I ω) = r.1 := h.1
      have h2 : pairFn l (seqI I ω) = r.2 := h.2
      rw [h1, h2, hr]
    rw [hempty]
    simp
  · exact indep_seq_marks hImeas hUmeas hU hind
      (T := (fun x => (pairFn k x, pairFn l x)) ⁻¹' {r})
      (((measurable_pairFn k).prodMk (measurable_pairFn l)) (measurableSet_singleton r)) hr hS hS'

/-- Strong law for the marks of the successive newborns. -/
private lemma slln_eta [IsProbabilityMeasure P] (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (fam I U) P) (f : unitInterval) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m,
      (Set.Iic f).indicator (fun _ => (1 : ℝ)) (eta I U k ω)) / m) atTop (𝓝 (f : ℝ)) := by
  set g : unitInterval → ℝ := (Set.Iic f).indicator (fun _ => (1 : ℝ)) with hg
  have hgm : Measurable g := measurable_const.indicator measurableSet_Iic
  have hgi : Integrable g volume := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hlaw := fun k => hasLaw_eta hImeas hUmeas hU hind k
  have hmean : ∫ ω, g (eta I U 0 ω) ∂P = f := by
    have := (hlaw 0).integral_comp hgm.aestronglyMeasurable
    rw [Function.comp_def] at this
    rw [this, hg, integral_indicator_const _ measurableSet_Iic, measureReal_def,
      unitInterval.volume_Iic, ENNReal.toReal_ofReal f.2.1, smul_eq_mul, mul_one]
  have h := strong_law_ae_real (fun k ω => g (eta I U k ω)) ((hlaw 0).integrable_comp hgi)
    (fun k l hkl => (indepFun_eta hImeas hUmeas hU hind hkl).comp hgm hgm)
    (fun k => (IdentDistrib.mk (hlaw k).aemeasurable (hlaw 0).aemeasurable
      ((hlaw k).map_eq.trans (hlaw 0).map_eq.symm)).comp hgm)
  filter_upwards [h] with ω hω
  rw [← hmean]
  exact hω

/-- Strong law for a function of the increments of steps `1, 2, …`. -/
private lemma slln_I {μ : Measure ℤ} (hI : ∀ n, HasLaw (I n) μ P)
    (hind : iIndepFun (fam I U) P) (φ : ℤ → ℝ) (hφ : Integrable φ μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, φ (I j ω)) / n) atTop
      (𝓝 (∫ x, φ x ∂μ)) := by
  have hφm : Measurable φ := measurable_of_countable φ
  have h := strong_law_ae_real (fun i ω => φ (I (i + 1) ω)) ((hI 1).integrable_comp hφ)
    (fun a b hab => (indepFun_I hind (by simpa using hab : a + 1 ≠ b + 1)).comp hφm hφm)
    (fun i => (IdentDistrib.mk (hI (i + 1)).aemeasurable (hI 1).aemeasurable
      ((hI _).map_eq.trans (hI 1).map_eq.symm)).comp hφm)
  have hmean : ∫ ω, φ (I 1 ω) ∂P = ∫ x, φ x ∂μ :=
    (hI 1).integral_comp hφm.aestronglyMeasurable
  filter_upwards [h] with ω hω
  have hfun : (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n, φ (I j ω)) / n) =
      fun n : ℕ => (∑ i ∈ Finset.range n, φ (I (i + 1) ω)) / n := by
    funext n
    rw [sum_Icc_one_eq (fun j => φ (I j ω))]
  rw [hfun, ← hmean]
  exact hω

private lemma integrable_natFun {μ : Measure ℤ} (ψ : ℤ → ℕ)
    (h : ∫⁻ x, (ψ x : ℝ≥0∞) ∂μ ≠ ⊤) :
    Integrable (fun x => (ψ x : ℝ)) μ ∧
      ∫ x, (ψ x : ℝ) ∂μ = (∫⁻ x, (ψ x : ℝ≥0∞) ∂μ).toReal := by
  have hm : AEMeasurable (fun x : ℤ => (ψ x : ℝ≥0∞)) μ := (measurable_of_countable _).aemeasurable
  have h1 := integrable_toReal_of_lintegral_ne_top hm h
  have h2 := integral_toReal hm (ae_of_all _ fun x => ENNReal.natCast_lt_top _)
  simp only [ENNReal.toReal_natCast] at h1 h2
  exact ⟨h1, h2⟩

omit [MeasurableSpace Ω] in
private lemma cum_cast (ω : Ω) (n : ℕ) :
    (cum (seqI I ω) n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (((I j ω).toNat : ℕ) : ℝ) := by
  simp [cum, seqI]

private lemma toReal_lt_of_ofReal_lt {M : ℝ} {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ENNReal.ofReal M < b) : M < b.toReal := by
  rcases lt_or_ge M 0 with hM | hM
  · exact hM.trans_le ENNReal.toReal_nonneg
  · exact (ENNReal.ofReal_lt_iff_lt_toReal hM hb).1 h

/-- Strong-law behaviour of the birth and death totals. -/
private lemma ae_births [IsProbabilityMeasure P] {μ : Measure ℤ} [IsProbabilityMeasure μ]
    (hI : ∀ n, HasLaw (I n) μ P) (hind : iIndepFun (fam I U) P)
    (hmoment : negMean μ < posMean μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (cum (seqI I ω) n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (∑ j ∈ Finset.Icc 1 n, (((-(I j ω)).toNat : ℕ) : ℝ)) /
        cum (seqI I ω) n) atTop (𝓝 (criticalFitness μ)) := by
  have hneg_fin : negMean μ ≠ ⊤ := (hmoment.trans_le le_top).ne
  obtain ⟨hbi, hbm⟩ : Integrable (fun x : ℤ => (((-x).toNat : ℕ) : ℝ)) μ ∧
      ∫ x, (((-x).toNat : ℕ) : ℝ) ∂μ = (negMean μ).toReal :=
    integrable_natFun (fun x : ℤ => (-x).toNat) hneg_fin
  have hB : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n,
      (((-(I j ω)).toNat : ℕ) : ℝ)) / n) atTop (𝓝 (negMean μ).toReal) := by
    have := slln_I hI hind (fun x : ℤ => (((-x).toNat : ℕ) : ℝ)) hbi
    rwa [hbm] at this
  by_cases hpos : posMean μ = ⊤
  · have hbdd : ∀ K : ℕ, ∫⁻ x, ((min x.toNat K : ℕ) : ℝ≥0∞) ∂μ ≠ ⊤ := by
      intro K
      refine (lt_of_le_of_lt (lintegral_mono fun x => (Nat.cast_le.2 (min_le_right _ K)))
        ?_).ne
      simp [lintegral_const]
    have hK : ∀ K : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ j ∈ Finset.Icc 1 n,
        ((min (I j ω).toNat K : ℕ) : ℝ)) / n) atTop
        (𝓝 (∫ x, ((min x.toNat K : ℕ) : ℝ) ∂μ)) := fun K =>
      slln_I hI hind (fun x : ℤ => ((min x.toNat K : ℕ) : ℝ))
        (integrable_natFun (fun x : ℤ => min x.toNat K) (hbdd K)).1
    have hsup : ⨆ K : ℕ, ∫⁻ x, ((min x.toNat K : ℕ) : ℝ≥0∞) ∂μ = ⊤ := by
      rw [← lintegral_iSup (f := fun K (x : ℤ) => ((min x.toNat K : ℕ) : ℝ≥0∞))
        (fun K => measurable_of_countable _)
        (fun K K' hKK' x => Nat.cast_le.2 (min_le_min_left _ hKK')), ← hpos]
      unfold posMean
      congr 1
      funext x
      apply le_antisymm
      · exact iSup_le fun K => Nat.cast_le.2 (min_le_left _ _)
      · exact le_iSup_of_le x.toNat (by rw [min_self])
    filter_upwards [hB, ae_all_iff.2 hK] with ω hBω hKω
    have hAn : Tendsto (fun n : ℕ => (cum (seqI I ω) n : ℝ) / n) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      obtain ⟨K, hKM⟩ : ∃ K : ℕ, M < ∫ x, ((min x.toNat K : ℕ) : ℝ) ∂μ := by
        have : ENNReal.ofReal M < ⨆ K : ℕ, ∫⁻ x, ((min x.toNat K : ℕ) : ℝ≥0∞) ∂μ := by
          rw [hsup]
          exact ENNReal.ofReal_lt_top
        obtain ⟨K, hK⟩ := lt_iSup_iff.1 this
        refine ⟨K, ?_⟩
        rw [(integrable_natFun (fun x : ℤ => min x.toNat K) (hbdd K)).2]
        exact toReal_lt_of_ofReal_lt (hbdd K) hK
      filter_upwards [(hKω K).eventually (lt_mem_nhds hKM)] with n hn
      refine hn.le.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      rw [cum_cast]
      exact Finset.sum_le_sum fun j _ => Nat.cast_le.2 (min_le_left _ _)
    have hA : Tendsto (fun n => (cum (seqI I ω) n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hAn
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hn)
    refine ⟨hA, ?_⟩
    have hc : criticalFitness μ = 0 := by
      unfold criticalFitness
      rw [hpos, ENNReal.div_top, ENNReal.toReal_zero]
    rw [hc]
    refine (hBω.div_atTop hAn).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 hn) _ _
  · obtain ⟨hai, ham⟩ : Integrable (fun x : ℤ => ((x.toNat : ℕ) : ℝ)) μ ∧
        ∫ x, ((x.toNat : ℕ) : ℝ) ∂μ = (posMean μ).toReal :=
      integrable_natFun (fun x : ℤ => x.toNat) hpos
    have hA := slln_I hI hind _ hai
    have hpos0 : posMean μ ≠ 0 := (lt_of_le_of_lt (by simp) hmoment).ne'
    have hαpos : 0 < (posMean μ).toReal := ENNReal.toReal_pos hpos0 hpos
    filter_upwards [hA, hB] with ω hAω hBω
    rw [ham] at hAω
    have hAω' : Tendsto (fun n : ℕ => (cum (seqI I ω) n : ℝ) / n) atTop
        (𝓝 (posMean μ).toReal) := by
      simpa only [cum_cast] using hAω
    have hAinf : Tendsto (fun n : ℕ => (cum (seqI I ω) n : ℝ)) atTop atTop := by
      refine (hAω'.pos_mul_atTop hαpos tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)
    refine ⟨hAinf, ?_⟩
    have := hBω.div hAω' hαpos.ne'
    unfold criticalFitness
    rw [ENNReal.toReal_div]
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 hn) _ _

omit [MeasurableSpace Ω] in
/-- The births up to step `n`, counted through the enumeration of newborns. -/
private lemma sum_birthCount_eq (f : unitInterval) (ω : Ω) (n : ℕ) :
    ((∑ j ∈ Finset.Icc 1 n, birthCount I U j f ω : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (cum (seqI I ω) n),
        (Set.Iic f).indicator (fun _ => (1 : ℝ)) (eta I U k ω) := by
  induction n with
  | zero => simp [cum_zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih, cum_succ, Finset.sum_range_add]
    congr 1
    unfold birthCount
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < (I (n + 1) ω).toNat := Finset.mem_range.1 hi
    have hp : pairFn (cum (seqI I ω) n + i) (seqI I ω) = (n + 1, i) := by
      rw [pairFn_of_mem (n := n) (by omega)
        (by rw [cum_succ]; change _ < _ + (I (n + 1) ω).toNat; omega)]
      simp
    by_cases h : U (n + 1) i ω ≤ f <;> simp [eta, hp, h]

/-! ### Assembling the limit -/

omit [MeasurableSpace Ω] in
private lemma level_limit (ω : Ω) {c : ℝ}
    (hA : Tendsto (fun n => (cum (seqI I ω) n : ℝ)) atTop atTop)
    (hB : Tendsto (fun n => (∑ j ∈ Finset.Icc 1 n, (((-(I j ω)).toNat : ℕ) : ℝ)) /
      cum (seqI I ω) n) atTop (𝓝 c)) (g : unitInterval)
    (hCg : Tendsto (fun n => ((∑ j ∈ Finset.Icc 1 n, birthCount I U j g ω : ℕ) : ℝ) /
      cum (seqI I ω) n) atTop (𝓝 (g : ℝ))) :
    Tendsto (fun n => (levelCount I U n g ω : ℝ) / cum (seqI I ω) n) atTop
      (𝓝 (max ((g : ℝ) - c) 0)) := by
  have hS : ∀ n, (partialSum I U n g ω : ℝ) =
      ((∑ j ∈ Finset.Icc 1 n, birthCount I U j g ω : ℕ) : ℝ) -
        ∑ j ∈ Finset.Icc 1 n, (((-(I j ω)).toNat : ℕ) : ℝ) := by
    intro n
    unfold partialSum
    push_cast
    rw [Finset.sum_sub_distrib]
  have hSlim : Tendsto (fun n => (partialSum I U n g ω : ℝ) / cum (seqI I ω) n) atTop
      (𝓝 ((g : ℝ) - c)) := by
    refine (hCg.sub hB).congr' (Eventually.of_forall fun n => ?_)
    simp only [hS, sub_div]
  have hM := tendsto_runningMin_div (s := fun n => (partialSum I U n g ω : ℝ))
    (m := fun n => (runningMin I U g ω n : ℝ)) (A := fun n => (cum (seqI I ω) n : ℝ))
    (by simp [runningMin]) (fun n => by simp only [runningMin, Int.cast_min])
    (fun a b h => Nat.cast_le.2 (cum_mono _ h)) hA hSlim
  have hlim : (g : ℝ) - c - min ((g : ℝ) - c) 0 = max ((g : ℝ) - c) 0 := by
    rcases le_total ((g : ℝ) - c) 0 with h | h
    · rw [min_eq_left h, max_eq_right h]
      ring
    · rw [min_eq_right h, max_eq_left h]
      ring
  rw [← hlim]
  refine (hSlim.sub hM).congr' (Eventually.of_forall fun n => ?_)
  simp only [levelCount, Int.cast_sub, sub_div]

omit [MeasurableSpace Ω] in
private lemma pointwise_limit (ω : Ω) (μ : Measure ℤ) (hc : criticalFitness μ < 1)
    (hA : Tendsto (fun n => (cum (seqI I ω) n : ℝ)) atTop atTop)
    (hB : Tendsto (fun n => (∑ j ∈ Finset.Icc 1 n, (((-(I j ω)).toNat : ℕ) : ℝ)) /
      cum (seqI I ω) n) atTop (𝓝 (criticalFitness μ))) (f : unitInterval)
    (hCf : Tendsto (fun n => ((∑ j ∈ Finset.Icc 1 n, birthCount I U j f ω : ℕ) : ℝ) /
      cum (seqI I ω) n) atTop (𝓝 (f : ℝ))) :
    Tendsto (fun n => empiricalCDF I U n f ω) atTop (𝓝 (limitCDF μ f)) := by
  have hc1 : 0 < 1 - criticalFitness μ := by linarith
  have hL1 : Tendsto (fun n => (levelCount I U n 1 ω : ℝ) / cum (seqI I ω) n) atTop
      (𝓝 (1 - criticalFitness μ)) := by
    have h1 : Tendsto (fun n => ((∑ j ∈ Finset.Icc 1 n, birthCount I U j 1 ω : ℕ) : ℝ) /
        cum (seqI I ω) n) atTop (𝓝 ((1 : unitInterval) : ℝ)) := by
      have heq : ∀ n, ((∑ j ∈ Finset.Icc 1 n, birthCount I U j 1 ω : ℕ) : ℝ) =
          cum (seqI I ω) n := by
        intro n
        simp [birthCount_one, cum, seqI]
      simp only [heq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hA.eventually_gt_atTop 0] with n hn
      rw [div_self hn.ne']
      simp
    have := level_limit ω hA hB 1 h1
    rwa [show max (((1 : unitInterval) : ℝ) - criticalFitness μ) 0 = 1 - criticalFitness μ by
      simp only [Set.Icc.coe_one]; exact max_eq_left hc1.le] at this
  have hdiv := (level_limit ω hA hB f hCf).div hL1 hc1.ne'
  have hlimEq : max ((f : ℝ) - criticalFitness μ) 0 / (1 - criticalFitness μ) =
      limitCDF μ f := by
    unfold limitCDF
    rw [min_eq_left f.2.2]
  rw [← hlimEq]
  refine hdiv.congr' ?_
  filter_upwards [hL1.eventually (lt_mem_nhds hc1), hA.eventually_gt_atTop 0] with n h1 h2
  have hL : (levelCount I U n 1 ω : ℝ) ≠ 0 := ((div_pos_iff_of_pos_right h2).1 h1).ne'
  have hL' : levelCount I U n 1 ω ≠ 0 := by exact_mod_cast hL
  rw [Pi.div_apply, div_div_div_cancel_right₀ h2.ne']
  simp [empiricalCDF, hL']

private lemma criticalFitness_lt_one {μ : Measure ℤ} (h : negMean μ < posMean μ) :
    criticalFitness μ < 1 := by
  unfold criticalFitness
  have hne : negMean μ ≠ ⊤ := (h.trans_le le_top).ne
  have hpos0 : posMean μ ≠ 0 := (lt_of_le_of_lt (by simp) h).ne'
  have hlt : negMean μ / posMean μ < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl hpos0) (Or.inr hne), one_mul]
    exact h
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) ENNReal.one_ne_top).2 hlt

private lemma limitCDF_continuous (μ : Measure ℤ) : Continuous (limitCDF μ) := by
  unfold limitCDF
  exact (((continuous_subtype_val.min continuous_const).sub continuous_const).max
    continuous_const).div_const _

private theorem main_measurable [IsProbabilityMeasure P] (μ : Measure ℤ)
    [IsProbabilityMeasure μ] (hImeas : ∀ n, Measurable (I n))
    (hUmeas : ∀ j i, Measurable (U j i)) (hI : ∀ n, HasLaw (I n) μ P)
    (hU : ∀ j i, HasLaw (U j i) volume P) (hind : iIndepFun (fam I U) P)
    (hmoment : negMean μ < posMean μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ f : unitInterval, |empiricalCDF I U n f ω - limitCDF μ f|)
      atTop (𝓝 0) := by
  have hc : criticalFitness μ < 1 := criticalFitness_lt_one hmoment
  have hgrid : ∀ m k : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n =>
      ((∑ j ∈ Finset.Icc 1 n, birthCount I U j (gridPt m k) ω : ℕ) : ℝ) /
        cum (seqI I ω) n) atTop (𝓝 (gridPt m k : ℝ)) := by
    intro m k
    filter_upwards [slln_eta hImeas hUmeas hU hind (gridPt m k), ae_births hI hind hmoment]
      with ω h1 h2
    refine (h1.comp (tendsto_natCast_atTop_iff.1 h2.1)).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, sum_birthCount_eq]
  filter_upwards [ae_births hI hind hmoment, ae_all_iff.2 fun m => ae_all_iff.2 (hgrid m)]
    with ω hAB hG
  exact tendsto_iSup_of_grid (fun n => empiricalCDF_mono I U n ω) (limitCDF_continuous μ)
    (fun m k => pointwise_limit ω μ hc hAB.1 hAB.2 _ (hG m k))

omit [MeasurableSpace Ω] in
private lemma empiricalCDF_congr {I I' : ℕ → Ω → ℤ} {U U' : ℕ → ℕ → Ω → unitInterval} {ω : Ω}
    (hI : ∀ n, I n ω = I' n ω) (hU : ∀ j i, U j i ω = U' j i ω) (n : ℕ) (f : unitInterval) :
    empiricalCDF I U n f ω = empiricalCDF I' U' n f ω := by
  have hb : ∀ j g, birthCount I U j g ω = birthCount I' U' j g ω := by
    intro j g
    simp only [birthCount, hI, hU]
  have hs : ∀ n g, partialSum I U n g ω = partialSum I' U' n g ω := by
    intro n g
    simp only [partialSum, hb, hI]
  have hm : ∀ g n, runningMin I U g ω n = runningMin I' U' g ω n := by
    intro g n
    induction n with
    | zero => rfl
    | succ n ih => simp only [runningMin, ih, hs]
  have hl : ∀ n g, levelCount I U n g ω = levelCount I' U' n g ω := by
    intro n g
    simp only [levelCount, hs, hm]
  simp only [empiricalCDF, hl]

end Helpers

/-- **Glivenko–Cantelli theorem for the fitness-threshold ecosystem (Ben-Ari,
arXiv:1210.1112, Theorem 1).** In the Michael–Volkov generalization of the
Guiol–Machado–Schinazi model of species survival, with i.i.d. `ℤ`-valued increments `I` of law
`μ` and independent `U[0,1]` fitness marks `U` at every birth, assume `E I₋ < E I₊ ≤ ∞`. Then the
empirical fitness distribution `F̂_n` converges uniformly on `[0,1]` to the
distribution function `F` of the `U[f_c, 1]` law, almost surely:
`lim_n sup_f |F̂_n(f) - F(f)| = 0`. The surviving fitnesses are asymptotically
uniform above the sharp threshold `f_c = E I₋ / E I₊`. As background, the source remarks that
under this hypothesis the population size tends to infinity almost surely; the statement does
not include this.

Steps are numbered from `1` as in the source; the `0`-indexed copies `I 0` and
`U 0` are further independent copies unused by the construction. Count
definitions are totalized at degenerate parameters, as noted above.

Source: Iddo Ben-Ari, "An Empirical Process Interpretation of a Model of Species
Survival", arXiv:1210.1112 (2012), Sections 1–2, Lemma 1 (reflected-walk
representation) and Theorem 1 (Glivenko–Cantelli analog),
https://doi.org/10.48550/arXiv.1210.1112. Published version: Stochastic
Processes and their Applications 123(2) (2013), 475–489,
https://doi.org/10.1016/j.spa.2012.09.009. -/
public theorem tendsto_empiricalFitness_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (I : ℕ → Ω → ℤ) (U : ℕ → ℕ → Ω → unitInterval)
    (hI : ∀ n, HasLaw (I n) μ P)
    (hU : ∀ j i, HasLaw (U j i) volume P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × ℕ) => ℤ ⊕ unitInterval)
      (fun k => match k with
      | .inl n => fun ω => Sum.inl (I n ω)
      | .inr (j, i) => fun ω => Sum.inr (U j i ω)) P)
    (hmoment : negMean μ < posMean μ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n => ⨆ f : unitInterval, |empiricalCDF I U n f ω - limitCDF μ f|)
      atTop (𝓝 0)
    := by
  set I' : ℕ → Ω → ℤ := fun n => (hI n).aemeasurable.mk (I n) with hI'def
  set U' : ℕ → ℕ → Ω → unitInterval := fun j i => (hU j i).aemeasurable.mk (U j i) with hU'def
  have hI'eq : ∀ n, I n =ᵐ[P] I' n := fun n => (hI n).aemeasurable.ae_eq_mk
  have hU'eq : ∀ j i, U j i =ᵐ[P] U' j i := fun j i => (hU j i).aemeasurable.ae_eq_mk
  have hind' : iIndepFun (fam I' U') P := by
    have h0 : iIndepFun (fam I U) P := hind
    refine h0.congr fun k => ?_
    rcases k with n | ⟨j, i⟩
    · filter_upwards [hI'eq n] with ω hω
      simp only [fam, hω]
    · filter_upwards [hU'eq j i] with ω hω
      simp only [fam, hω]
  have key := main_measurable μ (fun n => (hI n).aemeasurable.measurable_mk)
    (fun j i => (hU j i).aemeasurable.measurable_mk) (fun n => (hI n).congr (hI'eq n).symm)
    (fun j i => (hU j i).congr (hU'eq j i).symm) hind' hmoment
  have hae : ∀ᵐ ω ∂P, (∀ n, I n ω = I' n ω) ∧ ∀ j i, U j i ω = U' j i ω :=
    (ae_all_iff.2 hI'eq).and (ae_all_iff.2 fun j => ae_all_iff.2 (hU'eq j))
  filter_upwards [key, hae] with ω hω h'
  simpa only [empiricalCDF_congr h'.1 h'.2] using hω

end WantedExt.Biology.FitnessThresholdGlivenkoCantelliWanted
