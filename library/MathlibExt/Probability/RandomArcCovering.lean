/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Covering the circle by random arcs (Erdős Problem 526)

Source: T. F. Bloom, Erdős Problems, Problem #526, https://www.erdosproblems.com/526 (status
SOLVED). UnsolvedMath record UM-30006918 (`EP-526`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The circle has length `1` (`AddCircle 1`), as the thresholds `aₙ = (1 ± c)/n` on erdosproblems.com
require. A zero-length open arc is empty, so discard zero lengths before sorting the remaining
positive lengths in non-increasing order for Shepp's criterion. Since the lengths tend to zero,
this ordering exists, and reordering the arcs does not change their union. The strict bound
`ℓ 0 < 1` matters: a length-one arc misses only its start, so under `¬ Summable ℓ` the circle is
covered almost surely even though the Shepp series can converge. Under the same hypothesis, each
arc endpoint is almost surely inside another arc. There are only countably many endpoints, so open
and closed arcs give the same covering event almost surely.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomArcCoveringErdosProblem526Wanted

/-- The open arc of length `ℓ` starting at `x` on the circle `ℝ / ℤ` of length `1`. -/
def openArc (x : AddCircle (1 : ℝ)) (ℓ : ℝ) : Set (AddCircle (1 : ℝ)) :=
  (fun t : ℝ => x + (t : AddCircle (1 : ℝ))) '' Set.Ioo 0 ℓ

open MeasureTheory ProbabilityTheory in
/-- Erdős Problem 526 (Dvoretzky), Shepp's answer: for non-increasing lengths
`1 > ℓ 0 ≥ ℓ 1 ≥ ⋯ ≥ 0` with `ℓ n → 0` and `∑ ℓ n = ∞`, independent uniform random open arcs of
lengths `ℓ n` on the circle of length `1` cover it almost surely iff
`∑ₙ (n + 1) ^ (-2) exp(ℓ 0 + ⋯ + ℓ n) = ∞`. -/
def randomArcsCoverIffShepp : Prop :=
  ∀ ℓ : ℕ → ℝ, (∀ n, 0 ≤ ℓ n) → Antitone ℓ → ℓ 0 < 1 →
    Filter.Tendsto ℓ Filter.atTop (nhds 0) → ¬ Summable ℓ →
    ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
      (X : ℕ → Ω → AddCircle (1 : ℝ)), (∀ n, Measurable (X n)) → iIndepFun X →
      (∀ n, Measure.map (X n) volume = volume) →
      ((∀ᵐ ω, ∀ x : AddCircle (1 : ℝ), ∃ n, x ∈ openArc (X n ω) (ℓ n)) ↔
        ¬ Summable fun n : ℕ => Real.exp (∑ i ∈ Finset.range (n + 1), ℓ i) / ((n : ℝ) + 1) ^ 2)

open MeasureTheory ProbabilityTheory Set

private abbrev C := AddCircle (1 : ℝ)

private def originArc (a : ℝ) : Set C := (fun t : ℝ => (t : C)) '' Ioo 0 a

private theorem isOpen_originArc (a : ℝ) : IsOpen (originArc a) := by
  have h : IsOpenMap (fun t : ℝ => (t : C)) := QuotientAddGroup.isOpenMap_coe
  exact h _ isOpen_Ioo

private theorem mem_arc_iff (x y : C) (a : ℝ) : y ∈ openArc x a ↔ y - x ∈ originArc a := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by change (t : C) = (x + (t : C)) - x; simp⟩
  · rintro ⟨t, ht, he⟩
    change (t : C) = y - x at he
    exact ⟨t, ht, by change x + (t : C) = y; simp [he, add_comm x]⟩

private theorem isOpen_arc (x : C) (a : ℝ) : IsOpen (openArc x a) := by
  have he : openArc x a = (fun y : C => y - x) ⁻¹' originArc a :=
    Set.ext fun y => mem_arc_iff x y a
  rw [he]
  exact (isOpen_originArc a).preimage (continuous_id.sub continuous_const)

private theorem covers_iff_finite (z : ℕ → C) (ℓ : ℕ → ℝ) :
    (∀ x, ∃ i, x ∈ openArc (z i) (ℓ i)) ↔
      ∃ N : ℕ, ∀ x, ∃ i < N, x ∈ openArc (z i) (ℓ i) := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => openArc (z i) (ℓ i))
      (fun i => isOpen_arc _ _) (fun x _ => mem_iUnion.mpr (h x))
    refine ⟨s.sup id + 1, fun x => ?_⟩
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), hx⟩
  · rintro ⟨N, h⟩ x
    obtain ⟨i, _, hi⟩ := h x
    exact ⟨i, hi⟩

private theorem isOpen_covers (I : Set ℕ) (ℓ : ℕ → ℝ) :
    IsOpen {z : ℕ → C | ∀ x, ∃ i ∈ I, x ∈ openArc (z i) (ℓ i)} := by
  let D := (ℕ → C) × C
  let U : Set D := ⋃ i ∈ I, {p : D | p.2 - p.1 i ∈ originArc (ℓ i)}
  have hU : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ =>
    (isOpen_originArc _).preimage (continuous_snd.sub ((continuous_apply i).comp continuous_fst))
  have hclosed := (hU.isClosed_compl.isCompact.image continuous_fst).isClosed
  convert hclosed.isOpen_compl using 1
  ext z
  change (∀ x, ∃ i ∈ I, x ∈ openArc (z i) (ℓ i)) ↔ z ∉ Prod.fst '' Uᶜ
  have hmem (w : ℕ → C) (y : C) : (w, y) ∈ U ↔ ∃ i ∈ I, y ∈ openArc (w i) (ℓ i) := by
    simp only [U, mem_iUnion, exists_prop]
    exact exists_congr fun i => and_congr_right fun _ => (mem_arc_iff (w i) y (ℓ i)).symm
  constructor
  · rintro hall ⟨⟨w, y⟩, hbad, rfl⟩
    exact hbad ((hmem w y).2 (hall y))
  · intro h x
    by_contra hx
    exact h ⟨(z, x), fun hU' => hx ((hmem z x).1 hU'), rfl⟩

private theorem measurableSet_covers {Ω : Type*} [MeasurableSpace Ω]
    (I : Set ℕ) (ℓ : ℕ → ℝ) (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) :
    MeasurableSet {ω | ∀ x, ∃ i ∈ I, x ∈ openArc (X i ω) (ℓ i)} :=
  (isOpen_covers I ℓ).measurableSet.preimage (Measurable.of_eval hX)

private theorem summable_sq_lengths {ℓ : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ ℓ n) (hanti : Antitone ℓ)
    (h : Summable fun n : ℕ => Real.exp (∑ i ∈ Finset.range (n + 1), ℓ i) / ((n : ℝ) + 1) ^ 2) :
    Summable fun n => ℓ n ^ 2 := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ (h.mul_left 2)
  intro n
  let S := ∑ i ∈ Finset.range (n + 1), ℓ i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => h₀ i
  have hle : ((n : ℝ) + 1) * ℓ n ≤ S := by
    simpa [S] using Finset.sum_le_sum (s := Finset.range (n + 1))
      (fun i hi => hanti (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) :
        ∀ i ∈ Finset.range (n + 1), ℓ n ≤ ℓ i)
  have hexp := Real.pow_div_factorial_le_exp S hS 2
  norm_num at hexp
  change _ ≤ 2 * (Real.exp S / _)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hprod : 0 ≤ ((n : ℝ) + 1) * ℓ n := mul_nonneg (by positivity) (h₀ n)
  have hs := sq_le_sq' ((neg_nonpos.mpr hS).trans hprod) hle
  nlinarith only [hs, hexp]

private theorem pair_ratio_upper {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (ht : 0 ≤ t) :
    (1 - a - min a t) / (1 - a) ^ 2 ≤ Real.exp (max (a - t) 0 + 4 * a ^ 2) := by
  let p := max (a - t) 0
  have hp0 : 0 ≤ p := le_max_right _ _
  have hpa : p ≤ a := max_le (by linarith) ha
  have he : a - min a t = p := by
    rcases le_total a t with h | h
    · simp [p, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h]; exact (max_eq_left (sub_nonneg.mpr h)).symm
  have hden : (1 / 2 : ℝ) ≤ 1 - a := by linarith
  have hden2 : (1 / 2 : ℝ) ^ 2 ≤ (1 - a) ^ 2 := by gcongr
  have hprod := mul_le_mul_of_nonneg_left hden2 (by positivity : 0 ≤ 4 * a ^ 2)
  have hpa' := mul_le_mul_of_nonneg_left hpa (by positivity : 0 ≤ 2 * a)
  apply le_trans _ (Real.add_one_le_exp _)
  apply (div_le_iff₀ (by positivity : 0 < (1 - a) ^ 2)).2
  change _ ≤ (p + 4 * a ^ 2 + 1) * _
  nlinarith only [he, hprod, hpa', mul_nonneg hp0 (sq_nonneg a)]

/-- Overlap energy for the first `N` arcs at separation `t`. -/
private def energy (ℓ : ℕ → ℝ) (N : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range N, max (ℓ j - t) 0

private def totalLength (ℓ : ℕ → ℝ) (m : ℕ) := ∑ j ∈ Finset.range m, ℓ j

private theorem energy_ge (ℓ : ℕ → ℝ) (t : ℝ) {m N : ℕ} (hm : m ≤ N) :
    totalLength ℓ m - m * t ≤ energy ℓ N t := by
  calc totalLength ℓ m - m * t = ∑ j ∈ Finset.range m, (ℓ j - t) := by
          simp [totalLength, Finset.sum_sub_distrib]
    _ ≤ energy ℓ m t := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ energy ℓ N t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
          (fun _ _ _ => le_max_right _ _)

private theorem energy_attained {ℓ : ℕ → ℝ} (h : Antitone ℓ) (N : ℕ) (t : ℝ) :
    ∃ m ≤ N, energy ℓ N t = totalLength ℓ m - m * t := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp [energy, totalLength]⟩
  | succ N ih =>
    by_cases ht : ℓ N ≤ t
    · obtain ⟨m, hm, he⟩ := ih
      exact ⟨m, hm.trans (Nat.le_succ _), by
        simpa [energy, Finset.sum_range_succ, max_eq_right (sub_nonpos.mpr ht)] using he⟩
    · refine ⟨N + 1, le_rfl, ?_⟩
      have ht' (i) (hi : i ∈ Finset.range (N + 1)) : 0 ≤ ℓ i - t := by
        exact sub_nonneg.mpr
            ((le_of_not_ge ht).trans (h (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
      unfold energy totalLength
      rw [Finset.sum_congr rfl (fun i hi => max_eq_left (ht' i hi)), Finset.sum_sub_distrib]
      simp

private noncomputable def beam (ℓ : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  (2 * Real.exp (totalLength ℓ k) / k) * Real.exp (-(k : ℝ) / 2 * t)

private theorem energy_upper {ℓ : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ ℓ n) (h : Antitone ℓ)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (energy ℓ N t) ≤ 1 + ∑ k ∈ Finset.Ico 1 (2 * N), beam ℓ k t := by
  obtain ⟨m, hm, he⟩ := energy_attained h N t
  have hbeam (k : ℕ) : 0 ≤ beam ℓ k t := by unfold beam; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [he, totalLength, Finset.sum_nonneg (fun k _ => hbeam k)]
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hpos
  have hcomp (k : ℕ) (hk : k ∈ Finset.Ico m (2 * m)) :
      Real.exp (energy ℓ N t) / m ≤ beam ℓ k t := by
    obtain ⟨hmk, hk2⟩ := Finset.mem_Ico.mp hk
    have hkr : 0 < (k : ℝ) := by exact_mod_cast hpos.trans_le hmk
    have hk2r : (k : ℝ) ≤ 2 * m := by exact_mod_cast hk2.le
    have hSk : totalLength ℓ m ≤ totalLength ℓ k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) (fun j _ _ => h₀ j)
    have hExp : Real.exp (energy ℓ N t) ≤ Real.exp (totalLength ℓ k + -(k : ℝ) / 2 * t) :=
      Real.exp_le_exp.mpr (by rw [he]; nlinarith only [hSk, mul_le_mul_of_nonneg_right hk2r ht])
    rw [Real.exp_add] at hExp
    unfold beam
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hmr hkr]
    nlinarith only [mul_le_mul_of_nonneg_right hExp hmr.le,
      mul_le_mul_of_nonneg_left hk2r (Real.exp_pos (energy ℓ N t)).le]
  have hs := Finset.sum_le_sum hcomp
  have hcard : (Finset.Ico m (2 * m)).card = m := by simp [two_mul]
  simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hs
  rw [show (m : ℝ) * (Real.exp (energy ℓ N t) / m) = Real.exp (energy ℓ N t) by field_simp] at hs
  have hsub : Finset.Ico m (2 * m) ⊆ Finset.Ico 1 (2 * N) := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  linarith only [hs, Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hbeam k)]

private theorem continuous_energy (ℓ : ℕ → ℝ) (N : ℕ) : Continuous (energy ℓ N) := by
  unfold energy
  fun_prop

private theorem beam_integral (ℓ : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    (∫ t in (0 : ℝ)..1, beam ℓ k t) ≤ 4 * Real.exp (totalLength ℓ k) / k ^ 2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc : -(k : ℝ) / 2 ≠ 0 := by linarith
  unfold beam
  rw [intervalIntegral.integral_const_mul]
  have hI : (∫ t in (0 : ℝ)..1, Real.exp (-(k : ℝ) / 2 * t)) =
      (Real.exp (-(k : ℝ) / 2) - 1) / (-(k : ℝ) / 2) := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp]
    simp [div_eq_inv_mul]
  rw [hI]
  field_simp
  nlinarith [Real.exp_pos (-((k : ℝ) / 2))]

private theorem energy_integral_upper {ℓ : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ ℓ n) (h : Antitone ℓ) (N : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (energy ℓ N t)) ≤
      1 + ∑ k ∈ Finset.Ico 1 (2 * N), 4 * Real.exp (totalLength ℓ k) / k ^ 2 := by
  have hb (k : ℕ) : Continuous (beam ℓ k) := by unfold beam; fun_prop
  have hsum : Continuous fun t => ∑ k ∈ Finset.Ico 1 (2 * N), beam ℓ k t := by fun_prop
  calc (∫ t in (0 : ℝ)..1, Real.exp (energy ℓ N t)) ≤
        ∫ t in (0 : ℝ)..1, (1 + ∑ k ∈ Finset.Ico 1 (2 * N), beam ℓ k t) :=
          intervalIntegral.integral_mono_on zero_le_one
              ((continuous_energy ℓ N).rexp.intervalIntegrable ..)
            ((continuous_const.add hsum).intervalIntegrable ..)
                (fun t ht => energy_upper h₀ h N t ht.1)
    _ = 1 + ∑ k ∈ Finset.Ico 1 (2 * N), ∫ t in (0 : ℝ)..1, beam ℓ k t := by
          rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..)
              (hsum.intervalIntegrable ..),
            intervalIntegral.integral_finsetSum (fun i _ => (hb i).intervalIntegrable ..)]
          simp
    _ ≤ _ := add_le_add_right
        (Finset.sum_le_sum fun k hk => beam_integral ℓ k (Finset.mem_Ico.mp hk).1) _

private noncomputable def edge (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private noncomputable def term (ℓ : ℕ → ℝ) (k : ℕ) :=
    Real.exp (totalLength ℓ (k + 1)) / ((k : ℝ) + 1) ^ 2

private theorem scale_term_le_integral (ℓ : ℕ → ℝ) {N k : ℕ} (hk : k < N) :
    (Real.exp (-1) / 2) * term ℓ k ≤
      ∫ t in edge (k + 1)..edge k, Real.exp (energy ℓ N t) := by
  let b := (k : ℝ) + 1
  have hb : 1 ≤ b := by simp [b]
  have he : edge (k + 1) = 1 / (b + 1) := by simp [edge, b]
  have h1 : edge (k + 1) ≤ edge k := by rw [he]; change 1 / (b + 1) ≤ 1 / b; gcongr; linarith
  let L := Real.exp (totalLength ℓ (k + 1) - 1)
  have hlow (t : ℝ) (ht : t ∈ Icc (edge (k + 1)) (edge k)) : L ≤ Real.exp (energy ℓ N t) := by
    have hbt := (le_div_iff₀ (by linarith : 0 < b)).mp (show t ≤ 1 / b from ht.2)
    have hE := energy_ge ℓ t (Nat.succ_le_of_lt hk)
    push_cast at hE
    apply Real.exp_le_exp.mpr
    dsimp [b] at hbt
    linarith
  have hstep : 1 / (2 * b ^ 2) ≤ edge k - edge (k + 1) := by
    rw [he]
    change 1 / (2 * b ^ 2) ≤ 1 / b - 1 / (b + 1)
    field_simp
    nlinarith
  calc (Real.exp (-1) / 2) * term ℓ k = (1 / (2 * b ^ 2)) * L := by
          simp only [term, L, sub_eq_add_neg, Real.exp_add, b]; field_simp
    _ ≤ (edge k - edge (k + 1)) * L := mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
    _ = ∫ _ in edge (k + 1)..edge k, L := by simp
    _ ≤ _ := intervalIntegral.integral_mono_on h1 (continuous_const.intervalIntegrable ..)
      ((continuous_energy ℓ N).rexp.intervalIntegrable ..) hlow

private theorem energy_integral_lower (ℓ : ℕ → ℝ) (N : ℕ) :
    (Real.exp (-1) / 2) * ∑ k ∈ Finset.range N, term ℓ k ≤
      ∫ t in (0 : ℝ)..1, Real.exp (energy ℓ N t) := by
  let f := fun t => Real.exp (energy ℓ N t)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
      (continuous_energy ℓ N).rexp.intervalIntegrable ..
  have hs (m : ℕ) (hm : m ≤ N) : (Real.exp (-1) / 2) * ∑ k ∈ Finset.range m, term ℓ k ≤
      ∫ t in edge m..1, f t := by
    induction m with
    | zero => simp [edge]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
        (hi (edge (m + 1)) (edge m)) (hi (edge m) 1)]
      linarith only [scale_term_le_integral ℓ (N := N) (k := m) (by omega), ih (by omega)]
  have hn : 0 ≤ ∫ t in 0..edge N, f t := intervalIntegral.integral_nonneg
    (by dsimp [edge]; positivity) (fun t _ => (Real.exp_pos _).le)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (edge N)) (hi (edge N) 1)]
  linarith only [hs N le_rfl, hn]

open scoped ENNReal

private theorem volume_originArc {a : ℝ} (ha : a ≤ 1) :
    volume (originArc a) = ENNReal.ofReal a := by
  let f := fun t : ℝ => (t : C)
  have hf : MeasurePreserving f (volume.restrict (Ioc 0 (0 + 1))) volume :=
    AddCircle.measurePreserving_mk 1 0
  have he : (f ⁻¹' originArc a) ∩ Ioc 0 (0 + 1) = Ioo 0 a := by
    ext t
    constructor
    · rintro ⟨⟨u, hu, heq⟩, ht⟩
      have hu' : u ∈ Ioc (0 : ℝ) (0 + 1) := ⟨hu.1, by linarith [hu.2]⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) hu' ht).mp heq ▸ hu
    · intro ht
      exact ⟨⟨t, ht, rfl⟩, ht.1, by linarith [ht.2]⟩
  rw [← hf.measure_preimage (isOpen_originArc a).measurableSet.nullMeasurableSet,
    Measure.restrict_apply ((isOpen_originArc a).measurableSet.preimage hf.measurable), he,
    Real.volume_Ioo, sub_zero]

private def hitting (x : C) (a : ℝ) : Set C := (fun z : C => x - z) ⁻¹' originArc a

private theorem measurableSet_hitting (x : C) (a : ℝ) : MeasurableSet (hitting x a) :=
  (isOpen_originArc a).measurableSet.preimage (measurable_const.sub measurable_id)

private theorem volume_hitting (x : C) {a : ℝ} (ha : a ≤ 1) :
    volume (hitting x a) = ENNReal.ofReal a :=
  ((volume : Measure C).measurePreserving_sub_left x).measure_preimage
    (isOpen_originArc a).measurableSet.nullMeasurableSet |>.trans (volume_originArc ha)

private theorem measure_miss {Ω : Type*} [MeasureSpace Ω] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
        (hlaw : ∀ i, Measure.map (X i) volume = volume)
    (ℓ : ℕ → ℝ) (hlt : ∀ i, ℓ i ≤ 1) (s : Finset ℕ) (x : C) :
    volume {ω | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i)} = ∏ i ∈ s, (1 - ENNReal.ofReal (ℓ i)) := by
  let A (i : ℕ) := (hitting x (ℓ i))ᶜ
  have hm (i : ℕ) : MeasurableSet (A i) := (measurableSet_hitting x _).compl
  have he : {ω | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i)} = ⋂ i ∈ s, X i ⁻¹' A i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, A, mem_compl_iff, hitting, mem_arc_iff]
  rw [he, hind.measure_inter_preimage_eq_mul s (fun i _ => hm i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (hX i) (hm i), hlaw i]
  change volume (hitting x (ℓ i))ᶜ = _
  rw [measure_compl (measurableSet_hitting x _) (measure_ne_top _ _),
    volume_hitting x (hlt i), AddCircle.measure_univ]
  simp

private theorem summable_iff_bdd_energy {ℓ : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ ℓ n) (h : Antitone ℓ) :
    Summable (term ℓ) ↔ BddAbove
        (Set.range fun N : ℕ => ∫ t in (0 : ℝ)..1, Real.exp (energy ℓ N t)) := by
  have ht (n : ℕ) : 0 ≤ term ℓ n := by unfold term; positivity
  constructor
  · intro hs
    refine ⟨1 + 4 * ∑' n, term ℓ n, ?_⟩
    rintro _ ⟨N, rfl⟩
    refine (energy_integral_upper h₀ h N).trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    have hb := hs.sum_le_tsum (Finset.range (2 * N - 1)) (fun n _ => ht n)
    calc 1 + ∑ k ∈ Finset.range (2 * N - 1), 4 * Real.exp (totalLength ℓ (1 + k))
        / ((1 + k : ℕ) : ℝ) ^ 2 =
        1 + 4 * ∑ k ∈ Finset.range (2 * N - 1), term ℓ k := by
          rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro k _
          simp only [term, Nat.cast_add, Nat.cast_one, Nat.add_comm 1 k]; ring
      _ ≤ _ := by linarith
  · rintro ⟨B, hB⟩
    have hp : 0 < Real.exp (-1) / 2 := by positivity
    refine summable_of_sum_range_le ht (c := B / (Real.exp (-1) / 2)) fun N => ?_
    rw [le_div_iff₀ hp, mul_comm]
    exact (energy_integral_lower ℓ N).trans (hB (mem_range_self N))

private theorem expected_uncovered {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
    (hlaw : ∀ i, Measure.map (X i) volume = volume) (ℓ : ℕ → ℝ) (hlt : ∀ i, ℓ i ≤ 1)
    (s : Finset ℕ) :
    (∫⁻ ω : Ω, volume {x : C | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i)}) =
      ∏ i ∈ s, (1 - ENNReal.ofReal (ℓ i)) := by
  let E : Set (Ω × C) := {p | ∀ i ∈ s, p.2 ∉ openArc (X i p.1) (ℓ i)}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i ∈ s, ((fun p : Ω × C => p.2 - X i p.1) ⁻¹' originArc (ℓ i))ᶜ := by
      ext p; simp [E, mem_arc_iff]
    rw [he]
    exact MeasurableSet.biInter s.countable_toSet fun i _ =>
      ((isOpen_originArc _).measurableSet.preimage
          (measurable_snd.sub ((hX i).comp measurable_fst))).compl
  calc (∫⁻ ω : Ω, volume {x : C | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i)}) =
      (volume.prod volume) E := (Measure.prod_apply hE).symm
    _ = ∫⁻ x : C, volume {ω : Ω | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i)} := Measure.prod_apply_symm hE
    _ = _ := by simp_rw [measure_miss X hX hind hlaw ℓ hlt s]; simp [AddCircle.measure_univ]

private theorem joint_hitting_eq (x : C) {a t : ℝ} (ha : a ≤ 1 / 2) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    hitting x a ∩ hitting (x + (t : C)) a = hitting x (a - t) := by
  ext z
  change (x - z ∈ originArc a ∧ x + (t : C) - z ∈ originArc a) ↔ x - z ∈ originArc (a - t)
  constructor
  · rintro ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩
    change (u : C) = x - z at eu
    change (v : C) = x + (t : C) - z at ev
    have eqv : ((u + t : ℝ) : C) = (v : C) := by
      rw [AddCircle.coe_add, eu, ev]; abel
    have uv : u + t = v := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := 0)
      (x := u + t) (y := v) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨hv.1, by linarith [hv.2]⟩).mp eqv
    exact ⟨u, ⟨hu.1, by linarith [hv.2]⟩, eu⟩
  · rintro ⟨u, hu, eu⟩
    change (u : C) = x - z at eu
    refine ⟨⟨u, ⟨hu.1, by linarith [hu.2]⟩, eu⟩, u + t,
        ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    change ((u + t : ℝ) : C) = x + (t : C) - z
    rw [AddCircle.coe_add, eu]; abel

private theorem joint_miss_factor (x : C) {a t : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    volume.real ((hitting x a ∪ hitting (x + (t : C)) a)ᶜ) = 1 - a - min a t := by
  let A := hitting x a
  let B := hitting (x + (t : C)) a
  have hA := measurableSet_hitting x a
  have hB := measurableSet_hitting (x + (t : C)) a
  have hmA : volume.real A = a := by
      rw [measureReal_def, volume_hitting x (by linarith), ENNReal.toReal_ofReal ha₀]
  have hmB : volume.real B = a := by
      rw [measureReal_def, volume_hitting _ (by linarith), ENNReal.toReal_ofReal ha₀]
  have hmAB : volume.real (A ∩ B) = max (a - t) 0 := by
    rw [measureReal_def, joint_hitting_eq x ha ht ht', volume_hitting x (by linarith),
        ENNReal.toReal_ofReal']
  have hu : volume.real (A ∪ B) + volume.real (A ∩ B) = volume.real A + volume.real B :=
    measureReal_union_add_inter hB
  change volume.real ((A ∪ B)ᶜ) = _
  rw [measureReal_compl (hA.union hB), measureReal_def, AddCircle.measure_univ]
  simp only [ENNReal.ofReal_one, ENNReal.toReal_one]
  rcases le_total a t with h | h
  · rw [min_eq_left h]
    rw [max_eq_right (sub_nonpos.mpr h)] at hmAB
    linarith
  · rw [min_eq_right h]
    rw [max_eq_left (sub_nonneg.mpr h)] at hmAB
    linarith

private theorem measure_joint_miss {Ω : Type*} [MeasureSpace Ω] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
        (hlaw : ∀ i, Measure.map (X i) volume = volume)
    (ℓ : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ ℓ i) (hlt : ∀ i, ℓ i ≤ 1 / 2) (s : Finset ℕ) (x : C)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    volume.real {ω | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i) ∧ x + (t : C) ∉ openArc (X i ω) (ℓ i)} =
      ∏ i ∈ s, (1 - ℓ i - min (ℓ i) t) := by
  let A (i : ℕ) := (hitting x (ℓ i) ∪ hitting (x + (t : C)) (ℓ i))ᶜ
  have hm (i : ℕ) : MeasurableSet (A i) :=
      ((measurableSet_hitting _ _).union (measurableSet_hitting _ _)).compl
  have he : {ω | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i) ∧ x + (t : C) ∉ openArc (X i ω) (ℓ i)} =
      ⋂ i ∈ s, X i ⁻¹' A i := by
    ext ω
    simp [A, hitting, mem_arc_iff]
  rw [measureReal_def, he, hind.measure_inter_preimage_eq_mul s (fun i _ => hm i),
      ENNReal.toReal_prod]
  apply Finset.prod_congr rfl fun i _ => ?_
  rw [← Measure.map_apply (hX i) (hm i), hlaw i]
  exact joint_miss_factor x (h₀ i) (hlt i) ht ht'

private theorem kernel_bound {ℓ : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ ℓ i) (hlt : ∀ i, ℓ i ≤ 1 / 2)
    (hs : Summable fun i => ℓ i ^ 2) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∏ i ∈ Finset.range N, (1 - ℓ i - min (ℓ i) t) / (1 - ℓ i) ^ 2) ≤
      Real.exp (4 * ∑' i, ℓ i ^ 2) * Real.exp (energy ℓ N t) := by
  let f i := (1 - ℓ i - min (ℓ i) t) / (1 - ℓ i) ^ 2
  let g i := Real.exp (max (ℓ i - t) 0 + 4 * ℓ i ^ 2)
  have hf i : 0 ≤ f i := div_nonneg (by linarith [min_le_left (ℓ i) t, hlt i]) (sq_nonneg _)
  have hp (s : Finset ℕ) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      exact mul_le_mul (pair_ratio_upper (h₀ j) (hlt j) ht) ih
        (Finset.prod_nonneg fun i _ => hf i) (Real.exp_pos _).le
  refine (hp (Finset.range N)).trans ?_
  simp only [g, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hsum := hs.sum_le_tsum (Finset.range N) (fun i _ => sq_nonneg (ℓ i))
  unfold energy; linarith

private theorem integrated_kernel_bound {ℓ : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ ℓ i)
    (hlt : ∀ i, ℓ i ≤ 1 / 2) (ha : Antitone ℓ) (hs : Summable (term ℓ)) :
    ∃ K : ℝ, ∀ N : ℕ, (∫ t in (0 : ℝ)..1 / 2,
      ∏ i ∈ Finset.range N, (1 - ℓ i - min (ℓ i) t) / (1 - ℓ i) ^ 2) ≤ K := by
  obtain ⟨B, hB⟩ := (summable_iff_bdd_energy h₀ ha).mp hs
  let c := Real.exp (4 * ∑' i, ℓ i ^ 2)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  refine ⟨c * B, fun N => ?_⟩
  let f := fun t => Real.exp (energy ℓ N t)
  have hf : Continuous f := (continuous_energy ℓ N).rexp
  have hhalf : (∫ t in (0 : ℝ)..1 / 2, f t) ≤ ∫ t in (0 : ℝ)..1, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (1 / 2))
      (hf.intervalIntegrable (1 / 2) 1)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by norm_num)
      (fun t _ => (Real.exp_pos _).le))
  calc _ ≤ ∫ t in (0 : ℝ)..1 / 2, c * f t := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (by fun_prop : Continuous fun t : ℝ => ∏ i ∈ Finset.range N,
                (1 - ℓ i - min (ℓ i) t) / (1 - ℓ i) ^ 2).intervalIntegrable ..
          · exact (continuous_const.mul hf).intervalIntegrable ..
          · exact fun t ht => kernel_bound h₀ hlt (summable_sq_lengths h₀ ha hs) N ht.1
    _ = _ := intervalIntegral.integral_const_mul c f
    _ ≤ c * B := mul_le_mul_of_nonneg_left (hhalf.trans (hB (mem_range_self N))) hc

private theorem second_moment_uncovered {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (ℓ : ℕ → ℝ) (s : Finset ℕ) :
    (∫⁻ ω : Ω, (volume {x : C | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i)}) ^ 2) =
      ∫⁻ p : C × C, volume {ω : Ω | ∀ i ∈ s,
        p.1 ∉ openArc (X i ω) (ℓ i) ∧ p.2 ∉ openArc (X i ω) (ℓ i)} ∂(volume.prod volume) := by
  let U (ω : Ω) := {x : C | ∀ i ∈ s, x ∉ openArc (X i ω) (ℓ i)}
  let E : Set (Ω × (C × C)) := {q | ∀ i ∈ s, q.2.1 ∉ openArc (X i q.1) (ℓ i) ∧
    q.2.2 ∉ openArc (X i q.1) (ℓ i)}
  have hE : MeasurableSet E := by
    let F (g : Ω × (C × C) → C) i := (fun p => g p - X i p.1) ⁻¹' (originArc (ℓ i))ᶜ
    have hF (g : Ω × (C × C) → C) (hg : Measurable g) (i) : MeasurableSet (F g i) :=
      (isOpen_originArc _).measurableSet.compl.preimage (hg.sub ((hX i).comp measurable_fst))
    have he : E = ⋂ i ∈ s, F (fun p => p.2.1) i ∩ F (fun p => p.2.2) i := by
      ext p; simp [E, F, mem_arc_iff]
    rw [he]
    exact MeasurableSet.biInter s.countable_toSet fun i _ =>
      (hF _ (measurable_fst.comp measurable_snd) i).inter
          (hF _ (measurable_snd.comp measurable_snd) i)
  have hf (ω : Ω) : Prod.mk ω ⁻¹' E = (U ω) ×ˢ (U ω) := by
    ext p
    simp [E, U, forall_and]
  calc (∫⁻ ω : Ω, (volume (U ω)) ^ 2) = ∫⁻ ω : Ω, (volume.prod volume) (Prod.mk ω ⁻¹' E) := by
          refine lintegral_congr fun ω => ?_
          rw [hf, Measure.prod_prod, sq]
    _ = (volume.prod (volume.prod volume)) E := (Measure.prod_apply hE).symm
    _ = _ := Measure.prod_apply_symm hE

private theorem probability_cover_eq_sup {Ω : Type*} [MeasureSpace Ω]
    (ℓ : ℕ → ℝ) (X : ℕ → Ω → C) :
    volume {ω | ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n)} =
      ⨆ N : ℕ, volume {ω | ∀ x, ∃ n < N, x ∈ openArc (X n ω) (ℓ n)} := by
  let B (N : ℕ) : Set Ω := {ω | ∀ x, ∃ n < N, x ∈ openArc (X n ω) (ℓ n)}
  have hm : Monotone B := by
    intro m n hmn ω hω x
    obtain ⟨j, hj, hx⟩ := hω x
    exact ⟨j, hj.trans_le hmn, hx⟩
  have hu : {ω | ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n)} = ⋃ N, B N := by
    ext ω
    rw [mem_iUnion]
    change (∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n)) ↔
      ∃ N : ℕ, ∀ x, ∃ n < N, x ∈ openArc (X n ω) (ℓ n)
    exact covers_iff_finite (fun n => X n ω) ℓ
  rw [hu]
  exact hm.measure_iUnion

private theorem not_ae_cover_of_uniform_failure {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (ℓ : ℕ → ℝ) (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) {p : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ N : ℕ, p ≤ volume {ω | ¬ ∀ x, ∃ n < N, x ∈ openArc (X n ω) (ℓ n)}) :
    ¬ ∀ᵐ ω, ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n) := by
  intro hcov
  let B (N : ℕ) : Set Ω := {ω | ∀ x, ∃ n < N, x ∈ openArc (X n ω) (ℓ n)}
  have hm (N) : MeasurableSet (B N) := measurableSet_covers (Set.Iio N) ℓ X hX
  have hsup : (⨆ N, volume (B N)) = 1 := by
    rw [← probability_cover_eq_sup ℓ X]
    let S : Set Ω := {ω | ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n)}
    have hS : MeasurableSet S := by
      simpa only [mem_univ, true_and] using measurableSet_covers univ ℓ X hX
    have hzero : volume Sᶜ = 0 := ae_iff.mp hcov
    have hmass := measure_add_measure_compl (μ := (volume : Measure Ω)) hS
    rwa [hzero, add_zero, measure_univ] at hmass
  have hb (N) : p + volume (B N) ≤ 1 := by
    calc p + volume (B N) ≤ volume (B N)ᶜ + volume (B N) := add_le_add_left (h N) _
      _ = 1 := by rw [add_comm, measure_add_measure_compl (hm N), measure_univ]
  have hbad : p + (⨆ N, volume (B N)) ≤ 1 := by
    rw [ENNReal.add_iSup]; exact iSup_le hb
  rw [hsup] at hbad
  exact not_le.mpr (ENNReal.lt_add_right (by simp : (1 : ℝ≥0∞) ≠ ⊤) hp.ne') (add_comm p 1 ▸ hbad)

private def gapSet {Ω : Type*} (X : ℕ → Ω → C) (ℓ : ℕ → ℝ) (N : ℕ) : Set (Ω × C) :=
  {p | ∀ i ∈ Finset.range N, p.2 ∉ openArc (X i p.1) (ℓ i)}

private theorem measurableSet_gapSet {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (ℓ : ℕ → ℝ) (N : ℕ) : MeasurableSet (gapSet X ℓ N) := by
  have he : gapSet X ℓ N = ⋂ i ∈ Finset.range N,
      ((fun p : Ω × C => p.2 - X i p.1) ⁻¹' originArc (ℓ i))ᶜ := by
    ext p; simp [gapSet, mem_arc_iff]
  rw [he]
  exact MeasurableSet.biInter (Finset.range N).countable_toSet fun i _ =>
    ((isOpen_originArc _).measurableSet.preimage
        (measurable_snd.sub ((hX i).comp measurable_fst))).compl

private noncomputable def gapMass {Ω : Type*} (X : ℕ → Ω → C) (ℓ : ℕ → ℝ) (N : ℕ) (ω : Ω) :=
  volume.real (Prod.mk ω ⁻¹' gapSet X ℓ N)

private noncomputable def jointMass {Ω : Type*} [MeasureSpace Ω] (X : ℕ → Ω → C) (ℓ : ℕ → ℝ)
    (N : ℕ) (p : C × C) := volume.real {ω | ∀ i ∈ Finset.range N,
      p.1 ∉ openArc (X i ω) (ℓ i) ∧ p.2 ∉ openArc (X i ω) (ℓ i)}

private theorem measurable_gapMass {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (ℓ : ℕ → ℝ) (N : ℕ) : Measurable (gapMass X ℓ N) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure C))
    (measurableSet_gapSet X hX ℓ N)).ennreal_toReal

private theorem measurable_jointMass {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (ℓ : ℕ → ℝ) (N : ℕ) : Measurable (jointMass X ℓ N) := by
  let A := gapSet X ℓ N
  have hA := measurableSet_gapSet X hX ℓ N
  let E : Set ((C × C) × Ω) := (fun q => (q.2, q.1.1)) ⁻¹' A ∩ (fun q => (q.2, q.1.2)) ⁻¹' A
  have hE : MeasurableSet E := (hA.preimage (measurable_snd.prodMk (measurable_fst.comp
    measurable_fst))).inter
      (hA.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have he (p : C × C) : Prod.mk p ⁻¹' E = {ω | ∀ i ∈ Finset.range N,
      p.1 ∉ openArc (X i ω) (ℓ i) ∧ p.2 ∉ openArc (X i ω) (ℓ i)} := by
    ext; simp [E, A, gapSet, forall_and]
  have hfun : jointMass X ℓ N = fun p => (volume (Prod.mk p ⁻¹' E)).toReal :=
    funext fun p => by rw [he]; rfl
  rw [hfun]
  exact (measurable_measure_prodMk_left (ν := (volume : Measure Ω)) hE).ennreal_toReal

private theorem circle_mass_le_one (s : Set C) : volume.real s ≤ 1 := by
  have h := measureReal_mono (μ := (volume : Measure C)) (subset_univ s)
  simpa [measureReal_def, AddCircle.measure_univ] using h

private theorem gap_mean {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
    (hlaw : ∀ i, Measure.map (X i) volume = volume) (ℓ : ℕ → ℝ)
    (h₀ : ∀ i, 0 ≤ ℓ i) (hlt : ∀ i, ℓ i ≤ 1) (N : ℕ) :
    (∫ ω, gapMass X ℓ N ω) = ∏ i ∈ Finset.range N, (1 - ℓ i) := by
  let g (ω : Ω) := volume (Prod.mk ω ⁻¹' gapSet X ℓ N)
  have hg : Measurable g := measurable_measure_prodMk_left (measurableSet_gapSet X hX ℓ N)
  change (∫ ω, (g ω).toReal) = _
  rw [integral_toReal hg.aemeasurable (Filter.Eventually.of_forall fun ω => measure_lt_top _ _)]
  change (∫⁻ ω : Ω, volume {x : C | ∀ i ∈ Finset.range N, x ∉ openArc (X i ω) (ℓ i)}).toReal = _
  rw [expected_uncovered X hX hind hlaw ℓ hlt, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sub_of_le (by simpa using (ENNReal.ofReal_le_ofReal (hlt i) :
    ENNReal.ofReal (ℓ i) ≤ ENNReal.ofReal 1)) (by simp), ENNReal.toReal_ofReal (h₀ i)]
  simp

private theorem gap_second {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (ℓ : ℕ → ℝ) (N : ℕ) :
    (∫ ω, gapMass X ℓ N ω ^ 2) = ∫ p, jointMass X ℓ N p ∂(volume.prod volume) := by
  let g (ω : Ω) := volume (Prod.mk ω ⁻¹' gapSet X ℓ N)
  let j (p : C × C) := volume {ω : Ω | ∀ i ∈ Finset.range N,
      p.1 ∉ openArc (X i ω) (ℓ i) ∧ p.2 ∉ openArc (X i ω) (ℓ i)}
  have hg : Measurable g := measurable_measure_prodMk_left (measurableSet_gapSet X hX ℓ N)
  have hj : Measurable j := by
    have he : j = fun p => ENNReal.ofReal (jointMass X ℓ N p) := funext fun p =>
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [he]; exact (measurable_jointMass X hX ℓ N).ennreal_ofReal
  change (∫ ω, (g ω).toReal ^ 2) = ∫ p, (j p).toReal ∂(volume.prod volume)
  simp only [← ENNReal.toReal_pow]
  rw [integral_toReal (hg.pow_const 2).aemeasurable (Filter.Eventually.of_forall fun ω =>
      ENNReal.pow_lt_top (measure_lt_top _ _)), integral_toReal hj.aemeasurable
      (Filter.Eventually.of_forall fun p => measure_lt_top _ _)]
  exact congrArg ENNReal.toReal (second_moment_uncovered X hX ℓ (Finset.range N))

private noncomputable def survival (ℓ : ℕ → ℝ) (N : ℕ) := ∏ i ∈ Finset.range N, (1 - ℓ i)

private theorem survival_pos {ℓ : ℕ → ℝ} (h : ∀ i, ℓ i < 1) (N : ℕ) : 0 < survival ℓ N :=
  Finset.prod_pos fun i _ => sub_pos.mpr (h i)

private theorem survival_clip {ℓ : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ ℓ i) (ha : Antitone ℓ) (hl : ℓ 0 < 1)
    (ht : Filter.Tendsto ℓ Filter.atTop (nhds 0)) : ∃ c : ℝ, 0 < c ∧ ∀ N,
      c * survival (fun i => min (ℓ i) (1 / 2)) N ≤ survival ℓ N := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  let d := 1 - ℓ 0
  have hd : 0 < d := sub_pos.mpr hl
  have hd' : d ≤ 1 := sub_le_self _ (h₀ 0)
  have hpos (i) : 0 < 1 - ℓ i := sub_pos.mpr ((ha (Nat.zero_le i)).trans_lt hl)
  let b (i : ℕ) := min (ℓ i) (1 / 2)
  have hb (i) : 0 ≤ b i := le_min (h₀ i) (by norm_num)
  have hpb (N) : 0 ≤ survival b N := (survival_pos (fun i => (min_le_right _ _).trans_lt
    (by norm_num : (1 : ℝ) / 2 < 1)) N).le
  refine ⟨d ^ k, pow_pos hd _, fun N => ?_⟩
  have hh : d ^ min N k * survival b N ≤ survival ℓ N := by
    induction N with
    | zero => simp [survival]
    | succ N ih =>
      have hstep (f : ℕ → ℝ) : survival f (N + 1) = survival f N * (1 - f N) :=
        Finset.prod_range_succ ..
      rw [hstep, hstep]
      by_cases hn : N < k
      · rw [min_eq_left (by omega : N + 1 ≤ k), pow_succ]
        rw [min_eq_left hn.le] at ih
        have hdN : d * (1 - b N) ≤ 1 - ℓ N := calc
          _ ≤ d * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (hb N)) hd.le
          _ ≤ _ := by dsimp [d]; linarith [ha (Nat.zero_le N)]
        calc _ = (d ^ N * survival b N) * (d * (1 - b N)) := by ring
             _ ≤ _ := mul_le_mul ih hdN (mul_nonneg hd.le (sub_nonneg.mpr ((min_le_right _ _).trans
               (by norm_num : (1 : ℝ) / 2 ≤ 1))))
               (survival_pos (fun i => (ha (Nat.zero_le i)).trans_lt hl) N).le
      · rw [min_eq_right (by omega : k ≤ N + 1),
         show b N = ℓ N from min_eq_left (hk N (by omega)).le]
        rw [min_eq_right (by omega : k ≤ N)] at ih
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (hpos N).le
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le hd' (min_le_right N k))
    (hpb N)).trans hh

private theorem summable_term_clip {ℓ : ℕ → ℝ} (h : Summable (term ℓ)) :
    Summable (term fun i => min (ℓ i) (1 / 2)) := by
  apply Summable.of_nonneg_of_le (fun n => by unfold term; positivity) _ h
  intro n
  unfold term totalLength
  gcongr with i _
  exact min_le_left _ _

private theorem circle_pair_integral (J : C × C → ℝ) (hJ : Integrable J (volume.prod volume))
    (q : ℝ → ℝ) (hq : Continuous q) (hsym : ∀ x y, J (x, y) = J (y, x))
    (he : ∀ x : C, ∀ t ∈ Icc (0 : ℝ) (1 / 2), J (x, x + (t : C)) = q t) :
    (∫ p, J p ∂(volume.prod volume)) = 2 * ∫ t in (0 : ℝ)..1 / 2, q t := by
  have hrow (x : C) : (∫ y : C, J (x, y)) = 2 * ∫ t in (0 : ℝ)..1 / 2, q t := by
    let f (t : ℝ) := J (x, x + (t : C))
    have hfull : (∫ y : C, J (x, y)) = ∫ t in (-(1 / 2) : ℝ)..1 / 2, f t := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have h := AddCircle.integral_preimage 1 (-(1 / 2)) (fun y : C => J (x, x + y))
      norm_num only [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] at h
      exact (integral_add_left_eq_self (fun y : C => J (x, y)) x).symm.trans h.symm
    have habs : EqOn f (fun t => q |t|) (uIcc (-(1 / 2) : ℝ) (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      rcases le_total 0 t with h | h
      · simpa [f, abs_of_nonneg h] using he x t ⟨h, ht.2⟩
      · change J (x, x + (t : C)) = q |t|
        rw [abs_of_nonpos h, hsym x (x + (t : C))]
        have hz := he (x + (t : C)) (-t) ⟨neg_nonneg.mpr h, by linarith [ht.1]⟩
        simpa only [AddCircle.coe_neg, add_neg_cancel_right] using hz
    rw [hfull, intervalIntegral.integral_congr habs]
    have hcont : Continuous fun t : ℝ => q |t| := hq.comp continuous_abs
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-(1 / 2)) 0)
        (hcont.intervalIntegrable 0 (1 / 2))]
    have hneg : (∫ t in (-(1 / 2) : ℝ)..0, q |t|) = ∫ t in (0 : ℝ)..1 / 2, q t := by
      rw [intervalIntegral.integral_congr (g := fun t => q (-t)) (fun t ht => by
        rw [uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonpos ht.2]),
        intervalIntegral.integral_comp_neg]; simp
    have hpos : (∫ t in (0 : ℝ)..1 / 2, q |t|) = ∫ t in (0 : ℝ)..1 / 2, q t := by
      exact intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (by norm_num)] at ht; rw [abs_of_nonneg ht.1]
    rw [hneg, hpos, two_mul]
  rw [integral_prod J hJ]; simp_rw [hrow]; simp [measureReal_def, AddCircle.measure_univ]

private theorem clipped_second_bound {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X) (hlaw : ∀ i, Measure.map (X i) volume = volume)
    (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1 / 2) (ha : Antitone b)
    (hs : Summable (term b)) : ∃ K : ℝ, 0 < K ∧ ∀ N,
      (∫ ω, gapMass X b N ω ^ 2) ≤ K * survival b N ^ 2 := by
  obtain ⟨B, hB⟩ := integrated_kernel_bound hb hb' ha hs
  refine ⟨2 * |B| + 1, by positivity, fun N => ?_⟩
  let J := jointMass X b N
  let q (t : ℝ) := ∏ i ∈ Finset.range N, (1 - b i - min (b i) t)
  have hJ : Integrable J (volume.prod volume) := Integrable.of_bound
    (measurable_jointMass X hX b N).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ J p from measureReal_nonneg)]
      exact (measureReal_mono (subset_univ _)).trans_eq (by simp))
  have hsym (x y : C) : J (x, y) = J (y, x) := by simp [J, jointMass, and_comm]
  have he (x : C) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : J (x, x + (t : C)) = q t :=
    measure_joint_miss X hX hind hlaw b hb hb' _ x ht.1 ht.2
  have hp := survival_pos (fun i => (hb' i).trans_lt (by norm_num : (1 : ℝ) / 2 < 1)) N
  have hkernel (t : ℝ) : (∏ i ∈ Finset.range N, (1 - b i - min (b i) t) / (1 - b i) ^ 2) =
      q t / survival b N ^ 2 := by rw [Finset.prod_div_distrib, Finset.prod_pow]; rfl
  have hh := hB N
  simp_rw [hkernel] at hh
  rw [intervalIntegral.integral_div] at hh
  have hh' := (div_le_iff₀ (sq_pos_of_pos hp)).mp hh
  rw [gap_second X hX, circle_pair_integral J hJ q (by dsimp [q]; fun_prop) hsym he]
  nlinarith only [hh', mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg (survival b N)),
    sq_nonneg (survival b N)]

private theorem bounded_mass_integrable {Ω : Type*} [MeasureSpace Ω]
    [IsFiniteMeasure (volume : Measure Ω)]
    (f : Ω → ℝ) (hf : Measurable f) (hf₀ : ∀ ω, 0 ≤ f ω) (hf' : ∀ ω, f ω ≤ 1) :
    Integrable f ∧ Integrable (fun ω => f ω ^ 2) := by
  refine ⟨Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_),
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)⟩
  · simpa [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)] using hf' ω
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (1 - f ω), mul_nonneg (hf₀ ω) (sub_nonneg.mpr (hf' ω)), hf' ω]

private theorem mass_failure {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (f : Ω → ℝ) (hi : Integrable f) (hi₂ : Integrable fun ω => f ω ^ 2)
    (F : Set Ω) (hF : MeasurableSet F) (hz : ∀ ω ∉ F, f ω = 0) {p M : ℝ}
    (hp : 0 < p) (hM : 0 < M) (hm : (∫ ω, f ω) = p) (hm₂ : (∫ ω, f ω ^ 2) ≤ M * p ^ 2) :
    1 / (M + 1) ^ 2 ≤ volume.real F := by
  let a := (M + 1) * p
  let H := F.indicator (fun _ : Ω => a ^ 2)
  have hH : Integrable H := (integrable_const _).indicator hF
  have h (ω) : 2 * a * f ω ≤ f ω ^ 2 + H ω := by
    by_cases hw : ω ∈ F
    · simp only [H, indicator_of_mem hw]; nlinarith [sq_nonneg (f ω - a)]
    · simp [H, hw, hz ω hw]
  have hh := integral_mono (hi.const_mul (2 * a)) (hi₂.add hH) h
  change (∫ ω, 2 * a * f ω) ≤ ∫ ω, (f ω ^ 2 + H ω) at hh
  rw [integral_const_mul, hm, integral_add hi₂ hH] at hh
  have hI : (∫ ω, H ω) = volume.real F * a ^ 2 := by rw [integral_indicator hF]; simp
  rw [hI] at hh
  have hpp : 0 < p ^ 2 := sq_pos_of_pos hp
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < M + 1))).mpr
  apply (mul_le_mul_iff_left₀ hpp).mp
  dsimp [a] at hh
  nlinarith only [hh, hm₂, mul_nonneg hM.le hpp.le, hpp.le]

/-- A bounded second moment gives uniformly positive failure probability for every prefix.
Clipping the finitely many large arcs affects the first moment by only a fixed factor. -/
private theorem necessity {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (ℓ : ℕ → ℝ) (h₀ : ∀ n, 0 ≤ ℓ n) (ha : Antitone ℓ) (hl : ℓ 0 < 1)
    (ht : Filter.Tendsto ℓ Filter.atTop (nhds 0)) (hs : Summable (term ℓ))
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
    (hlaw : ∀ i, Measure.map (X i) volume = volume) :
    ¬ ∀ᵐ ω, ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n) := by
  let b (i : ℕ) := min (ℓ i) (1 / 2)
  have hb (i) : 0 ≤ b i := le_min (h₀ i) (by norm_num)
  have hlt (i) : ℓ i < 1 := (ha (Nat.zero_le i)).trans_lt hl
  obtain ⟨c, hc, hcmp⟩ := survival_clip h₀ ha hl ht
  obtain ⟨K, hK, hbound⟩ := clipped_second_bound X hX hind hlaw b hb (fun _ => min_le_right _ _)
    (fun i j hij => min_le_min (ha hij) le_rfl) (summable_term_clip hs)
  let M := K / c ^ 2
  have hM : 0 < M := div_pos hK (sq_pos_of_pos hc)
  have hr : 0 < 1 / (M + 1) ^ 2 := by positivity
  apply not_ae_cover_of_uniform_failure ℓ X hX (ENNReal.ofReal_pos.mpr hr)
  intro N
  let F := {ω | ¬ ∀ x, ∃ i < N, x ∈ openArc (X i ω) (ℓ i)}
  have hF : MeasurableSet F := (measurableSet_covers (Set.Iio N) ℓ X hX).compl
  have hle (ω : Ω) : gapMass X ℓ N ω ≤ gapMass X b N ω := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx i hi ⟨t, hut, het⟩
    exact hx i hi ⟨t, ⟨hut.1, hut.2.trans_le (min_le_left _ _)⟩, het⟩
  have hI (f : ℕ → ℝ) := bounded_mass_integrable (gapMass X f N) (measurable_gapMass X hX f N)
    (fun _ => measureReal_nonneg) (fun _ => circle_mass_le_one _)
  have h₂ : (∫ ω, gapMass X ℓ N ω ^ 2) ≤ M * survival ℓ N ^ 2 := by
    calc _ ≤ ∫ ω, gapMass X b N ω ^ 2 := integral_mono (hI ℓ).2 (hI b).2 fun ω =>
            pow_le_pow_left₀ measureReal_nonneg (hle ω) 2
         _ ≤ _ := hbound N
         _ ≤ _ := by
           have hcmp' := pow_le_pow_left₀ (mul_nonneg hc.le
             (survival_pos (fun i => (min_le_left _ _).trans_lt (hlt i)) N).le) (hcmp N) 2
           dsimp [M]; rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
           calc _ = K * (c * survival b N) ^ 2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hcmp' hK.le
  have hz (ω : Ω) (hw : ω ∉ F) : gapMass X ℓ N ω = 0 := by
    have hall : ∀ x, ∃ i < N, x ∈ openArc (X i ω) (ℓ i) := not_not.mp hw
    have he : Prod.mk ω ⁻¹' gapSet X ℓ N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx; obtain ⟨i, hi, hix⟩ := hall x; exact hx i (Finset.mem_range.mpr hi) hix
    simp [gapMass, he]
  have hfail := mass_failure (gapMass X ℓ N) (hI ℓ).1 (hI ℓ).2 F hF hz (survival_pos hlt N) hM
    (gap_mean X hX hind hlaw ℓ h₀ (fun i => (hlt i).le) N) h₂
  exact (ENNReal.ofReal_le_ofReal hfail).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

private theorem arc_order_convex {a r u y : ℝ} (ha : a ≤ 1 / 4) (hr : r ≤ u) (hy : u ≤ y)
    (hd : y - r ≤ 3 / 4) (z : C) (h₁ : (r : C) ∈ openArc z a) (h₂ : (y : C) ∈ openArc z a) :
    (u : C) ∈ openArc z a := by
  obtain ⟨s, hs, es⟩ := h₁
  obtain ⟨t, ht, et⟩ := h₂
  change z + (s : C) = (r : C) at es
  change z + (t : C) = (y : C) at et
  have e : ((t - s : ℝ) : C) = ((y - r : ℝ) : C) := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, ← es, ← et]; abel
  have e' := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := -(1 / 4))
    (x := t - s) (y := y - r) ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    ⟨by linarith, by linarith⟩).mp e
  refine ⟨s + (u - r), ⟨by linarith [hs.1], by linarith [ht.2]⟩, ?_⟩
  change z + ((s + (u - r) : ℝ) : C) = (u : C)
  rw [AddCircle.coe_add, AddCircle.coe_sub, ← add_assoc, es]; abel

private theorem pair_ratio_lower {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 4) (ht : 0 ≤ t) :
    Real.exp (max (a - t) 0 - 16 * a ^ 2) ≤ (1 - a - min a t) / (1 - a) ^ 2 := by
  let v := max (a - t) 0
  have hv : 0 ≤ v := le_max_right _ _
  have hv' : v ≤ a := max_le (by linarith) ha
  have hid : a - min a t = v := by
    rcases le_total a t with h|h
    · simp [v, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h]; exact (max_eq_left (sub_nonneg.mpr h)).symm
  let r := (1 - a - min a t) / (1 - a) ^ 2
  have hnum : 0 < 1 - a - min a t := by linarith [min_le_left a t]
  have hr : 0 < r := div_pos hnum (sq_pos_of_pos (by linarith))
  have hlog := Real.add_one_le_exp (-Real.log r)
  rw [Real.exp_neg, Real.exp_log hr] at hlog
  have hlow : v - 16 * a ^ 2 ≤ 1 - r⁻¹ := by
    dsimp [r]; rw [inv_div, le_sub_comm, div_le_iff₀ hnum]
    have han : 1 / 2 ≤ 1 - a - min a t := by linarith [min_le_left a t]
    have hp := mul_le_mul_of_nonneg_left han (sq_nonneg a)
    have hn : 1 - a - min a t ≤ 1 := by linarith [le_min ha ht]
    nlinarith only [hid, hp, mul_le_mul_of_nonneg_left hn hv, sq_nonneg a]
  exact (Real.exp_le_exp.mpr (by change v - 16 * a ^ 2 ≤ Real.log r; linarith)).trans_eq
    (Real.exp_log hr)

private theorem pivotal_comparison {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {H O A B : Set Ω}
    (hH : MeasurableSet H) (hO : MeasurableSet O) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hOH : O ⊆ H) (hBA : B ⊆ A) (hpiv : (H ∩ A) \ O ⊆ B)
    (hindA : volume.real (O ∩ A) = volume.real O * volume.real A)
    (hindB : volume.real (O ∩ B) = volume.real O * volume.real B) :
    volume.real (H ∩ A) * volume.real B ≤ volume.real (H ∩ B) * volume.real A := by
  have hrest : (H ∩ A) \ O = (H ∩ B) \ O := by
    ext ω
    exact ⟨fun h => ⟨⟨h.1.1, hpiv h⟩, h.2⟩, fun h => ⟨⟨h.1.1, hBA h.1.2⟩, h.2⟩⟩
  have split (S : Set Ω) (hm : MeasurableSet S) :
      volume.real (H ∩ S) = volume.real (O ∩ S) + volume.real ((H ∩ S) \ O) := by
    have he : (O ∩ S) ∪ ((H ∩ S) \ O) = H ∩ S := by
      ext ω; change (ω ∈ O ∧ ω ∈ S ∨ (ω ∈ H ∧ ω ∈ S) ∧ ω ∉ O) ↔ ω ∈ H ∧ ω ∈ S
      constructor
      · rintro (h|h)
        · exact ⟨hOH h.1, h.2⟩
        · exact h.1
      · intro h; by_cases ho : ω ∈ O
        · exact Or.inl ⟨ho, h.2⟩
        · exact Or.inr ⟨h, ho⟩
    have hd : Disjoint (O ∩ S) ((H ∩ S) \ O) := Set.disjoint_left.mpr fun _ h h' => h'.2 h.1
    calc volume.real (H ∩ S) = volume.real ((O ∩ S) ∪ ((H ∩ S) \ O)) := congrArg _ he.symm
         _ = _ := measureReal_union hd ((hH.inter hm).diff hO)
  rw [split A hA, split B hB, hindA, hindB, hrest]
  have hle := mul_le_mul_of_nonneg_left (measureReal_mono (μ := volume) hBA)
    (measureReal_nonneg (μ := volume)
    (s := (H ∩ B) \ O))
  nlinarith only [hle]

private def allHit {Ω : Type*} (X : ℕ → Ω → C) (b : ℕ → ℝ) (s : Finset ℕ) (G : Finset ℝ) : Set Ω :=
  {ω | ∀ r ∈ G, ∃ i ∈ s, (r : C) ∈ openArc (X i ω) (b i)}

private def allIn {Ω : Type*} (X : ℕ → Ω → C) (s : Finset ℕ) (A : ℕ → Set C) : Set Ω :=
  {ω | ∀ i ∈ s, X i ω ∈ A i}

private theorem measurableSet_allHit {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (b : ℕ → ℝ) (s : Finset ℕ) (G : Finset ℝ) :
    MeasurableSet (allHit X b s G) := by
  have he : allHit X b s G = ⋂ r ∈ G, ⋃ i ∈ s, X i ⁻¹' hitting (r : C) (b i) := by
    ext ω; simp [allHit, hitting, mem_arc_iff]
  rw [he]; exact MeasurableSet.biInter G.countable_toSet fun r _ =>
    MeasurableSet.biUnion s.countable_toSet fun i _ => (measurableSet_hitting _ _).preimage (hX i)

private theorem measurableSet_allIn {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (s : Finset ℕ) (A : ℕ → Set C) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (allIn X s A) := by
  have he : allIn X s A = ⋂ i ∈ s, X i ⁻¹' A i := by ext ω; simp [allIn]
  rw [he]; exact MeasurableSet.biInter s.countable_toSet fun i _ => (hA i).preimage (hX i)

private noncomputable def mesh (m : ℕ) : ℝ := 1 / (4 * (m : ℝ))

private theorem grid_detects {m N : ℕ} (hm : 0 < m) (z : ℕ → C) (a : ℕ → ℝ)
    (h : ∀ j < 4 * m, ∃ i < N, (((j : ℝ) * mesh m : ℝ) : C) ∈
      openArc (z i) (max (a i - mesh m) 0)) : ∀ x, ∃ i < N, x ∈ openArc (z i) (a i) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hδ : 0 < mesh m := by dsimp [mesh]; positivity
  have hscale : (4 * (m : ℝ)) * mesh m = 1 := by dsimp [mesh]; field_simp
  intro x
  have hex : ∃ r ∈ Ico (0 : ℝ) (0 + 1), (r : C) = x := by
    exact ⟨_, ((AddCircle.equivIco 1 0) x).property, AddCircle.coe_equivIco⟩
  obtain ⟨r, hr, er⟩ := hex
  let j : ℕ := ⌊r / mesh m⌋₊
  have hlow : (j : ℝ) ≤ r / mesh m := Nat.floor_le (div_nonneg hr.1 hδ.le)
  have hupp : r / mesh m < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ := (le_div_iff₀ hδ).mp hlow
  have h₂ := (div_lt_iff₀ hδ).mp hupp
  have hj : j < 4 * m := by
    have h' : (j : ℝ) < 4 * (m : ℝ) := (mul_lt_mul_iff_left₀ hδ).mp (by linarith [hr.2])
    exact_mod_cast h'
  obtain ⟨i, hi, t, ht, et⟩ := h j hj
  have ht' : t < a i - mesh m := by
    rcases lt_max_iff.mp ht.2 with h | h
    · exact h
    · linarith [ht.1]
  refine ⟨i, hi, t + (r - (j : ℝ) * mesh m), ⟨by linarith [ht.1], by linarith⟩, ?_⟩
  change z i + (t : C) = (((j : ℝ) * mesh m : ℝ) : C) at et
  change z i + ((t + (r - (j : ℝ) * mesh m) : ℝ) : C) = x
  rw [AddCircle.coe_add, AddCircle.coe_sub, ← add_assoc, et, ← er]; abel

private theorem independent_rest {Ω : Type*} [MeasureSpace Ω] (X : ℕ → Ω → C)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X) (s : Finset ℕ) {j : ℕ} (hj : j ∉ s)
    (D : Set (s → C)) (hD : MeasurableSet D) (T : Set C) (hT : MeasurableSet T) :
    volume.real ((fun ω (i : s) => X i ω) ⁻¹' D ∩ X j ⁻¹' T) =
      volume.real ((fun ω (i : s) => X i ω) ⁻¹' D) * volume.real (X j ⁻¹' T) := by
  classical
  have h := iIndepFun.indepFun_finset s {j} (Finset.disjoint_singleton_right.mpr hj) hind hX
  let e : ({j} : Finset ℕ) := ⟨j, Finset.mem_singleton_self _⟩
  have hh := h.measure_inter_preimage_eq_mul D ((fun z : ({j} : Finset ℕ) → C => z e) ⁻¹' T)
    hD (hT.preimage (measurable_pi_apply e))
  have he : (fun ω (i : ({j} : Finset ℕ)) => X i ω) ⁻¹' ((fun z => z e) ⁻¹' T) = X j ⁻¹' T := rfl
  rw [he] at hh
  exact (congrArg ENNReal.toReal hh).trans ENNReal.toReal_mul

/-- While all arcs miss `u`, an arc that hits a previous point cannot also hit `y`.
Requiring this coordinate to miss `y` therefore cannot lower the conditional probability
that all the previous points were hit. The inequality is written without conditional measures. -/
private theorem replace_miss {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X) (b : ℕ → ℝ)
    (s : Finset ℕ) {j : ℕ} (hj : j ∉ s) (G : Finset ℝ) (u y : ℝ)
    (huy : u ≤ y) (hG : ∀ r ∈ G, r ≤ u ∧ y - r ≤ 3 / 4) (hb : b j ≤ 1 / 4)
    (D : ℕ → Set C) (hD : ∀ i, MeasurableSet (D i)) :
    let H := allHit X b (insert j s) G ∩ allIn X s D
    let A := (hitting (u : C) (b j))ᶜ
    let B := A ∩ (hitting (y : C) (b j))ᶜ
    volume.real (H ∩ X j ⁻¹' A) * volume.real (X j ⁻¹' B) ≤
      volume.real (H ∩ X j ⁻¹' B) * volume.real (X j ⁻¹' A) := by
  classical
  dsimp only
  let O := allHit X b s G ∩ allIn X s D
  let D' : Set (s → C) := {z | (∀ r ∈ G, ∃ i : s, (r : C) ∈ openArc (z i) (b i)) ∧
    ∀ i : s, z i ∈ D i}
  have hD' : MeasurableSet D' := by
    have he : D' = (⋂ r ∈ G, ⋃ i : s, (fun z : s → C => z i) ⁻¹' hitting (r : C) (b i)) ∩
        ⋂ i : s, (fun z : s → C => z i) ⁻¹' D i := by ext; simp [D', hitting, mem_arc_iff]
    rw [he]; apply MeasurableSet.inter
    · apply MeasurableSet.biInter G.countable_toSet
      intro r _; apply MeasurableSet.iUnion; intro i
      exact (measurableSet_hitting (r : C) (b i)).preimage (measurable_pi_apply i)
    · exact MeasurableSet.iInter fun (i : s) => (hD i).preimage (measurable_pi_apply i)
  have he : O = (fun ω (i : s) => X i ω) ⁻¹' D' := by
    ext ω; simp [O, allHit, allIn, D', Subtype.exists, Subtype.forall]
  have hind' (T : Set C) (hT : MeasurableSet T) : volume.real (O ∩ X j ⁻¹' T) =
      volume.real O * volume.real (X j ⁻¹' T) := by
    rw [he]; exact independent_rest X hX hind s hj D' hD' T hT
  have hA := (measurableSet_hitting (u : C) (b j)).compl
  have hB := hA.inter (measurableSet_hitting (y : C) (b j)).compl
  apply pivotal_comparison (O := O) ((measurableSet_allHit X hX b (insert j s) G).inter
    (measurableSet_allIn X hX s D hD)) ((measurableSet_allHit X hX b s G).inter
    (measurableSet_allIn X hX s D hD)) (hA.preimage (hX j)) (hB.preimage (hX j))
  · intro ω hw; refine ⟨fun r hr => ?_, hw.2⟩; obtain ⟨i, hi, he'⟩ := hw.1 r hr
    exact ⟨i, Finset.mem_insert_of_mem hi, he'⟩
  · exact fun ω hw => hw.1
  · rintro ω ⟨⟨⟨hwG, hwD⟩, hwu⟩, hwo⟩
    refine ⟨hwu, fun hwy => hwo ⟨fun r hr => ?_, hwD⟩⟩
    obtain ⟨i, hi, hri⟩ := hwG r hr
    rcases Finset.mem_insert.mp hi with rfl|his
    · exact False.elim (hwu ((mem_arc_iff _ _ _).mp (arc_order_convex hb (hG r hr).1 huy
        (hG r hr).2 _ hri ((mem_arc_iff _ _ _).mpr hwy))))
    · exact ⟨i, his, hri⟩
  · exact hind' _ hA
  · exact hind' _ hB

private def jointFactor (b : ℕ → ℝ) (t : ℝ) (i : ℕ) := 1 - b i - min (b i) t

private theorem first_miss_compare {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X) (hlaw : ∀ i, Measure.map (X i) volume = volume) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1 / 4) (N : ℕ) (G : Finset ℝ) (u t : ℝ)
    (hG : ∀ r ∈ G, r ≤ u ∧ u + t - r ≤ 3 / 4) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    let S := Finset.range N
    let F := allHit X b S G ∩ allIn X S (fun i => (hitting (u : C) (b i))ᶜ)
    volume.real F * (∏ i ∈ S, jointFactor b t i) ≤
      volume.real (F ∩ allIn X S (fun i => (hitting ((u + t : ℝ) : C) (b i))ᶜ)) * survival b N := by
  classical
  let S := Finset.range N
  let A i := (hitting (u : C) (b i))ᶜ
  let Y i := (hitting ((u + t : ℝ) : C) (b i))ᶜ
  let B i := A i ∩ Y i
  let D (k i : ℕ) := if i < k then B i else A i
  let V k := volume.real (allHit X b S G ∩ allIn X S (D k))
  have hA i : MeasurableSet (A i) := (measurableSet_hitting _ _).compl
  have hB i : MeasurableSet (B i) := (hA i).inter (measurableSet_hitting _ _).compl
  have ha i : volume.real (X i ⁻¹' A i) = 1 - b i := by
    rw [measureReal_def, ← Measure.map_apply (hX i) (hA i), hlaw i]
    change volume.real (hitting (u : C) (b i))ᶜ = _
    rw [measureReal_compl (measurableSet_hitting _ _), measureReal_def, AddCircle.measure_univ]
    simp only [ENNReal.ofReal_one, ENNReal.toReal_one]; rw [measureReal_def, volume_hitting _
      (by linarith [hb' i]), ENNReal.toReal_ofReal (hb i)]
  have hbv i : volume.real (X i ⁻¹' B i) = jointFactor b t i := by
    rw [measureReal_def, ← Measure.map_apply (hX i) (hB i), hlaw i]
    have he : B i = (hitting (u : C) (b i) ∪ hitting ((u : C) + (t : C)) (b i))ᶜ := by
      simp [B, A, Y]
    rw [he]; exact joint_miss_factor _ (hb i) (by linarith [hb' i]) ht (by linarith)
  have step (j : ℕ) (hj : j < N) : V j * jointFactor b t j ≤ V (j + 1) * (1 - b j) := by
    let s := S.erase j
    have his : j ∈ S := Finset.mem_range.mpr hj
    have hi : insert j s = S := Finset.insert_erase his
    let H := allHit X b S G ∩ allIn X s (D j)
    have hD (i) : MeasurableSet (D j i) := by dsimp [D]; split <;> first | apply hA | apply hB
    have hc := replace_miss X hX hind b s (j := j) (Finset.notMem_erase _ _) G u (u + t)
      (by linarith) hG (hb' j) (D j) hD
    change volume.real ((allHit X b (insert j s) G ∩ allIn X s (D j)) ∩ X j ⁻¹' A j) *
      volume.real (X j ⁻¹' B j) ≤
      volume.real ((allHit X b (insert j s) G ∩ allIn X s (D j)) ∩
        X j ⁻¹' B j) * volume.real (X j ⁻¹' A j) at hc
    rw [hi, ha, hbv] at hc
    have eqv (k : ℕ) (T : Set C) (hkj : ∀ i ∈ s, D k i = D j i) (hT : D k j = T) :
        V k = volume.real (H ∩ X j ⁻¹' T) := by
      apply congrArg (volume.real : Set Ω → ℝ); ext ω
      change (_ ∧ (∀ i ∈ S, X i ω ∈ D k i)) ↔ (_ ∧ (∀ i ∈ s, X i ω ∈ D j i)) ∧ X j ω ∈ T
      constructor
      · rintro ⟨hh, hw⟩; exact ⟨⟨hh, fun i hs => hkj i hs ▸ hw i (Finset.mem_of_mem_erase hs)⟩,
          hT ▸ hw j his⟩
      · rintro ⟨⟨hh, hw⟩, hj'⟩; refine ⟨hh, fun i hi' => ?_⟩
        by_cases e : i = j
        · subst i; rwa [hT]
        · have hmem : i ∈ s := Finset.mem_erase.mpr ⟨e, hi'⟩; rw [hkj i hmem]; exact hw i hmem
    rw [eqv j (A j) (fun _ _ => rfl) (by simp [D]), eqv (j + 1) (B j) (fun i hi' => by
      have hne := (Finset.mem_erase.mp hi').1
      have iff' : i < j + 1 ↔ i < j := by omega
      simp only [D, iff']) (by simp [D])]
    exact hc
  have cum (k : ℕ) (hk : k ≤ N) : V 0 * (∏ i ∈ Finset.range k, jointFactor b t i) ≤
      V k * survival b k := by
    induction k with
    | zero => simp [survival]
    | succ k ih =>
      have hq : 0 ≤ jointFactor b t k := hbv k ▸ measureReal_nonneg
      have hp := (survival_pos (fun i => (hb' i).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)) k).le
      calc _ = (V 0 * ∏ i ∈ Finset.range k, jointFactor b t i) * jointFactor b t k := by
              rw [Finset.prod_range_succ, mul_assoc]
           _ ≤ (V k * survival b k) * jointFactor b t k :=
               mul_le_mul_of_nonneg_right (ih (by omega)) hq
           _ = (V k * jointFactor b t k) * survival b k := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_right (step k (by omega)) hp).trans_eq (by
              simp [survival, Finset.prod_range_succ]; ring)
  have e0 : D 0 = A := by funext i; simp [D]
  have eN : allIn X S (D N) = allIn X S A ∩ allIn X S Y := by
    ext ω; change (∀ i ∈ S, X i ω ∈ D N i) ↔ _
    simp only [D, allIn, mem_inter_iff, mem_ofPred, ← forall_and, B]
    exact forall_congr' fun i => forall_congr' fun hi => by simp [Finset.mem_range.mp hi]
  simpa only [V, e0, eN, inter_assoc, S, A, Y] using cum N le_rfl

private noncomputable def cap (n : ℕ) := ((n : ℝ) + 1) ^ (-(3 / 4) : ℝ) / 4

private theorem cap_pos (n : ℕ) : 0 < cap n := by unfold cap; positivity

private theorem cap_small (n : ℕ) : cap n ≤ 1 / 4 := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    (by norm_num)

private theorem cap_anti : Antitone cap := by
  intro i j hij; apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    (by norm_num)

private theorem cap_square_summable : Summable fun i => cap i ^ 2 := by
  have hs : Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ) := by
    apply Real.summable_nat_rpow.mpr; norm_num
  have h := (hs.comp_injective (i := fun n : ℕ => n + 1) (fun i j he => by
    change i + 1 = j + 1 at he; omega)).div_const 16
  apply h.congr
  intro n
  change ((↑(n + 1) : ℝ) ^ (-(3 / 2) : ℝ)) / 16 = cap n ^ 2
  simp only [cap, Nat.cast_add, Nat.cast_one, div_pow]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ) + 1)]
  norm_num

/-- The power cap gives square-summable lengths without losing divergence of Shepp's series:
at each active cap the prefix sum is at least a constant times the fourth root of its size. -/
private theorem cap_preserves_divergence {ℓ : ℕ → ℝ} (h₀ : ∀ n, 0 ≤ ℓ n) (ha : Antitone ℓ)
    (hs : Summable (term fun i => min (ℓ i) (cap i))) : Summable (term ℓ) := by
  let a (i : ℕ) := min (ℓ i) (cap i)
  have haa : Antitone a := fun i j h => min_le_min (ha h) (cap_anti h)
  have hnon i : 0 ≤ a i := le_min (h₀ i) (cap_pos i).le
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually_lt_const zero_lt_one)
  let B : ℕ := 4 ^ 12 * Nat.factorial 12
  let K := max k B
  have hsame (n : ℕ) (hn : K ≤ n) : ℓ n ≤ cap n := by
    by_contra! hbad
    let w : ℝ := n + 1
    have hw : 0 < w := by dsimp [w]; positivity
    have hs' : Real.exp (totalLength a (n + 1)) < w ^ 2 := by
      have h' : term a n < 1 := hk n ((le_max_left ..).trans hn)
      exact (lt_of_lt_of_le ((div_lt_iff₀ (sq_pos_of_pos hw)).mp h') (by simp))
    have hsum : w * cap n ≤ totalLength a (n + 1) := by
      have h := Finset.sum_le_sum (s := Finset.range (n + 1)) (f := fun _ => a n)
        (g := a) (fun i hi => haa (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      simpa [a, w, totalLength, min_eq_right hbad.le] using h
    have hpow := pow_le_pow_left₀ (mul_nonneg hw.le (cap_pos n).le) hsum 12
    have he := Real.pow_div_factorial_le_exp (totalLength a (n + 1))
      (Finset.sum_nonneg (fun i _ => hnon i)) 12
    have hid : (w * cap n) ^ 12 = w ^ 3 / 4 ^ 12 := by
      change (w * (w ^ (-(3 / 4) : ℝ) / 4)) ^ 12 = _
      have he : w * w ^ (-(3 / 4) : ℝ) = w ^ (1 / 4 : ℝ) := by
        calc _ = w ^ (1 : ℝ) * w ^ (-(3 / 4) : ℝ) := by rw [Real.rpow_one]
             _ = _ := by rw [← Real.rpow_add hw]; norm_num
      rw [← mul_div_assoc, he, div_pow, ← Real.rpow_mul_natCast hw.le]; norm_num
    have hlarge : (B : ℝ) < w := by
      dsimp [w]; exact_mod_cast Nat.lt_succ_of_le ((le_max_right ..).trans hn)
    norm_num [B, Nat.factorial] at he hlarge
    rw [hid] at hpow
    have hmul := mul_lt_mul_of_pos_right hlarge (sq_pos_of_pos hw)
    norm_num at hpow hmul
    nlinarith only [he, hs', hpow, hmul]
  let D := totalLength ℓ K
  have hm (n : ℕ) : totalLength ℓ n ≤ D + totalLength a n := by
    induction n with
    | zero => simp [totalLength, D, Finset.sum_nonneg fun i _ => h₀ i]
    | succ n ih =>
      by_cases hn : n < K
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hn))
          (fun i _ _ => h₀ i)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnon i))
      · simpa only [totalLength, Finset.sum_range_succ, a,
          min_eq_left (hsame n (by omega)), add_assoc]
          using add_le_add_left ih (ℓ n)
  apply Summable.of_nonneg_of_le (fun n => by unfold term; positivity) _ (hs.mul_left (Real.exp D))
  intro n
  change Real.exp (totalLength ℓ (n + 1)) / _ ≤ Real.exp D * (Real.exp (totalLength a (n + 1)) / _)
  rw [← mul_div_assoc, ← Real.exp_add]; gcongr; exact hm _

private def missingAt {Ω : Type*} (X : ℕ → Ω → C) (b : ℕ → ℝ) (N : ℕ) (u : ℝ) :=
  allIn X (Finset.range N) fun i => (hitting (u : C) (b i))ᶜ

/-- Partition grid failures by their first missed point `u`. Integrate the probability of
also missing `u + t` forward from `u`. At each later position the first-miss events are disjoint. -/
private theorem window_bound {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
    (hlaw : ∀ i, Measure.map (X i) volume = volume) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hb' : ∀ i, b i ≤ 1 / 4) (N : ℕ) (G : Finset ℝ) (w : ℝ)
    (hG : ∀ u ∈ G, u ∈ Icc w (w + 1 / 2)) :
    volume.real (⋃ u ∈ G, missingAt X b N u) *
      (∫ t in (0 : ℝ)..1 / 4, ∏ i ∈ Finset.range N, jointFactor b t i) ≤ survival b N ^ 2 := by
  classical
  let M := missingAt X b N
  let S := Finset.range N
  let F (u : ℝ) := allHit X b S (G.filter (· < u)) ∩ M u
  let p := survival b N
  let q (t : ℝ) := ∏ i ∈ S, jointFactor b t i
  have hp : 0 < p := survival_pos (fun i => (hb' i).trans_lt (by norm_num)) N
  have hq : Continuous q := by dsimp [q, jointFactor]; fun_prop
  have hm (u) : MeasurableSet (M u) := measurableSet_allIn X hX S _ fun i =>
    (measurableSet_hitting _ _).compl
  have hF u : MeasurableSet (F u) := (measurableSet_allHit X hX b S _).inter (hm u)
  have hprob (y : ℝ) : volume.real (M y) = p := by
    have he : M y = {ω | ∀ i ∈ S, (y : C) ∉ openArc (X i ω) (b i)} := by
      ext ω; simp [M, missingAt, allIn, S, mem_arc_iff, hitting]
    rw [measureReal_def, he, measure_miss X hX hind hlaw b (fun i => by linarith [hb' i]),
      ENNReal.toReal_prod]
    apply Finset.prod_congr rfl fun i _ => ?_
    have hle : ENNReal.ofReal (b i) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal (show b i ≤ 1 by linarith [hb' i])
    simp [ENNReal.toReal_sub_of_le hle, ENNReal.toReal_ofReal (hb i)]
  have hit_iff (ω : Ω) (T : Finset ℝ) : ω ∈ allHit X b S T ↔ ∀ r ∈ T, ω ∉ M r := by
    change (∀ r ∈ T, ∃ i ∈ S, (r : C) ∈ openArc (X i ω) (b i)) ↔ _
    simp [M, missingAt, allIn, S, mem_arc_iff, hitting]
  have disj : (↑G : Set ℝ).PairwiseDisjoint F := by
    intro u hu v hv huv
    apply Set.disjoint_left.mpr
    rintro ω h₁ h₂
    rcases lt_or_gt_of_ne huv with h|h
    · exact (hit_iff ω _).mp h₂.1 u (Finset.mem_filter.mpr ⟨hu, h⟩) h₁.2
    · exact (hit_iff ω _).mp h₁.1 v (Finset.mem_filter.mpr ⟨hv, h⟩) h₂.2
  have hU : (⋃ u ∈ G, M u) = ⋃ u ∈ G, F u := by
    ext ω; simp only [mem_iUnion, exists_prop]; constructor
    · rintro ⟨v, hv, hmiss⟩
      let T := G.filter fun u => ω ∈ M u
      have hv' : v ∈ T := Finset.mem_filter.mpr ⟨hv, hmiss⟩
      let u := T.min' ⟨v, hv'⟩
      have hu : u ∈ T := Finset.min'_mem ..
      refine ⟨u, (Finset.mem_filter.mp hu).1, (hit_iff ω _).mpr ?_, (Finset.mem_filter.mp hu).2⟩
      intro r hr hbad
      exact (not_le_of_gt (Finset.mem_filter.mp hr).2) (Finset.min'_le _ _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hbad⟩ : r ∈ T))
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, h.2⟩
  let f u y := volume.real (F u ∩ M y)
  have hf u : Measurable (f u) := by
    let E : Set (ℝ × Ω) := Prod.snd ⁻¹' F u ∩ ⋂ i ∈ S,
      ((fun z : ℝ × Ω => (z.1 : C) - X i z.2) ⁻¹' originArc (b i))ᶜ
    have hE : MeasurableSet E := (measurable_snd (hF u)).inter (MeasurableSet.biInter
      S.countable_toSet fun i _ => ((isOpen_originArc _).measurableSet.preimage
        ((by fun_prop : Measurable (fun z : ℝ × Ω => (z.1 : C))).sub
          ((hX i).comp measurable_snd))).compl)
    have he (y) : Prod.mk y ⁻¹' E = F u ∩ M y := by
      ext ω; simp [E, M, missingAt, allIn, hitting, S]
    have hh : f u = fun y => (volume (Prod.mk y ⁻¹' E)).toReal := funext fun y => by rw [he]; rfl
    rw [hh]; exact (measurable_measure_prodMk_left (ν := volume) hE).ennreal_toReal
  have hi u (a c : ℝ) : IntervalIntegrable (f u) volume a c := by
    have h (s : Set ℝ) (h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) s volume)
        : IntegrableOn (f u) s volume := by
      refine Integrable.mono' (μ := (volume : Measure ℝ).restrict s) h1 (hf u).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f u y from measureReal_nonneg)]
      exact measureReal_le_one
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a c := intervalIntegrable_const
    exact ⟨h _ hc.1, h _ hc.2⟩
  have hrow (u) (hu : u ∈ G) : volume.real (F u) * (∫ t in (0 : ℝ)..1 / 4, q t) ≤
      (∫ y in w..w + 1, f u y) * p := by
    have hh (t) (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : volume.real (F u) * q t ≤ f u (u + t) * p :=
      first_miss_compare X hX hind hlaw b hb hb' N _ u t (fun r hr =>
        ⟨(Finset.mem_filter.mp hr).2.le, by linarith [(hG r (Finset.mem_filter.mp hr).1).1,
          (hG u hu).2, ht.2]⟩) ht.1 ht.2
    have hshift : IntervalIntegrable (fun t => f u (u + t)) volume 0 (1 / 4) := by
      simpa [add_comm] using (hi u (0 + u) (1 / 4 + u)).comp_add_right u
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
      ((continuous_const.mul hq).intervalIntegrable ..) (hshift.mul_const p) hh
    change (∫ t in (0 : ℝ)..1 / 4, volume.real (F u) * q t) ≤
      ∫ t in (0 : ℝ)..1 / 4, f u (u + t) * p at hmono
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hmono
    have hshift' : (∫ t in (0 : ℝ)..1 / 4, f u (u + t)) = ∫ t in u..u + 1 / 4, f u t := by
      simp
    rw [hshift'] at hmono
    refine hmono.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi u w u) (hi u u (w + 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi u u (u + 1 / 4))
          (hi u (u + 1 / 4) (w + 1))]
    linarith only [intervalIntegral.integral_nonneg (μ := volume) (f := f u) (hG u hu).1
      (fun y _ => (measureReal_nonneg : 0 ≤ f u y)),
      intervalIntegral.integral_nonneg (μ := volume) (f := f u)
      (show u + 1 / 4 ≤ w + 1 by linarith [(hG u hu).2])
        (fun y _ => (measureReal_nonneg : 0 ≤ f u y))]
  have hcol y : ∑ u ∈ G, f u y ≤ p := by
    have hd : (↑G : Set ℝ).PairwiseDisjoint (fun u => F u ∩ M y) := fun u hu v hv hne =>
      (disj hu hv hne).mono inter_subset_left inter_subset_left
    change (∑ u ∈ G, volume.real (F u ∩ M y)) ≤ _
    rw [← measureReal_biUnion_finset hd (fun u _ => (hF u).inter (hm y)), ← hprob y]
    exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)
  change volume.real (⋃ u ∈ G, M u) * (∫ t in (0 : ℝ)..1 / 4, q t) ≤ p ^ 2
  rw [hU, measureReal_biUnion_finset disj (fun u _ => hF u), Finset.sum_mul]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.sum_mul, ← intervalIntegral.integral_finsetSum (fun u (_ : u ∈ G) => hi u w (w + 1))]
  have hiSum (T : Finset ℝ) : IntervalIntegrable (fun y => ∑ u ∈ T, f u y) volume w (w + 1) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
    | insert u T hu ih => simpa only [Finset.sum_insert hu] using (hi u w (w + 1)).add ih
  have hbound := intervalIntegral.integral_mono_on (show w ≤ w + 1 by linarith)
    (hiSum G) (intervalIntegrable_const (c := p))
    (fun y _ => hcol y)
  have hcint : (∫ _ in w..w + 1, p) = p := by simp
  exact (mul_le_mul_of_nonneg_right (hbound.trans_eq hcint) hp.le).trans_eq (sq p).symm

private theorem energy_vs_pair {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ cap i)
    (N : ℕ) (h : ℝ) (hh : 0 ≤ h) (hNh : (N : ℝ) * h ≤ 1) :
    let b i := max (a i - h) 0
    let D := 1 + 16 * ∑' i, cap i ^ 2
    Real.exp (-D) * survival b N ^ 2 * (∫ t in (0 : ℝ)..1 / 4, Real.exp (energy a N t)) ≤
      ∫ t in (0 : ℝ)..1 / 4, ∏ i ∈ Finset.range N, jointFactor b t i := by
  let b i := max (a i - h) 0
  let D := 1 + 16 * ∑' i, cap i ^ 2
  have hb i : 0 ≤ b i := le_max_right _ _
  have hba i : b i ≤ a i := max_le (by linarith) (ha i)
  have hb' i : b i ≤ 1 / 4 := (hba i).trans ((ha' i).trans (cap_small i))
  have hp := survival_pos (fun i => (hb' i).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)) N
  change Real.exp (-D) * survival b N ^ 2 * _ ≤ ∫ t in (0 : ℝ)..1 / 4, _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul (continuous_energy a N).rexp).intervalIntegrable ..)
    ((by unfold jointFactor; fun_prop : Continuous fun t : ℝ => ∏ i ∈ Finset.range N,
      jointFactor b t i).intervalIntegrable ..)
  intro t ht
  change Real.exp (-D) * survival b N ^ 2 * Real.exp (energy a N t) ≤ _
  have he (i) : max (a i - t) 0 ≤ max (b i - t) 0 + h := by
    have h₁ : a i - h ≤ b i := le_max_left _ _
    exact max_le (by linarith only [h₁, le_max_left (b i - t) 0])
      (add_nonneg (le_max_right _ _) hh)
  have hsum := Finset.sum_le_sum (s := Finset.range N) fun i _ => he i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsquares : (∑ i ∈ Finset.range N, b i ^ 2) ≤ ∑' i, cap i ^ 2 :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hb i) ((hba i).trans (ha' i)) 2).trans
      (cap_square_summable.sum_le_tsum _ fun _ _ => sq_nonneg _)
  let f i := Real.exp (max (b i - t) 0 - 16 * b i ^ 2)
  let g i := jointFactor b t i / (1 - b i) ^ 2
  have hfg i : f i ≤ g i := pair_ratio_lower (hb i) (hb' i) ht.1
  have hprod (s : Finset ℕ) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (hfg i) ih (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        ((Real.exp_pos _).le.trans (hfg i))
  have hE : Real.exp (-D + energy a N t) ≤ ∏ i ∈ Finset.range N, f i := by
    simp only [f, ← Real.exp_sum, Real.exp_le_exp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change -(1 + 16 * ∑' i, cap i ^ 2) + (∑ i ∈ Finset.range N, max (a i - t) 0) ≤ _
    linarith only [hsum, hNh, hsquares]
  have hq := hE.trans (hprod (Finset.range N))
  simp only [g, Finset.prod_div_distrib, Finset.prod_pow, Real.exp_add] at hq
  have hh' := (le_div_iff₀ (sq_pos_of_pos hp)).mp hq
  calc _ = (Real.exp (-D) * Real.exp (energy a N t)) * survival b N ^ 2 := by ring
       _ ≤ _ := hh'

/-- Shortening the arcs by one mesh ensures that a missed point yields a missed grid point.
The two half-circle windows then bound the failure probability. -/
private theorem failure_times_pair {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X) (hlaw : ∀ i, Measure.map (X i) volume = volume) (a : ℕ → ℝ)
    (ha' : ∀ i, a i ≤ 1 / 4) (N : ℕ) (F : Set Ω)
    (hF : ∀ ω ∈ F, ¬ ∀ x, ∃ n < N, x ∈ openArc (X n ω) (a n)) :
    let b (i : ℕ) := max (a i - mesh (N + 1)) 0
    volume.real F * (∫ t in (0 : ℝ)..1 / 4, ∏ i ∈ Finset.range N, jointFactor b t i) ≤
      2 * survival b N ^ 2 := by
  classical
  let m := N + 1
  let h := mesh m
  let b i := max (a i - h) 0
  let pt (j : ℕ) := (j : ℝ) * h
  let G := (Finset.range (4 * m)).image pt
  let L := G.filter (· ≤ 1 / 2)
  let R := G.filter (1 / 2 < ·)
  let M := missingAt X b N
  let U (T : Finset ℝ) := ⋃ u ∈ T, M u
  let Q := ∫ t in (0 : ℝ)..1 / 4, ∏ i ∈ Finset.range N, jointFactor b t i
  have hm : 0 < m := Nat.succ_pos _
  have hpos : 0 < h := by dsimp [h, mesh]; positivity
  have hb i : 0 ≤ b i := le_max_right _ _
  have hb' i : b i ≤ 1 / 4 := max_le (by linarith [ha' i]) (by norm_num)
  have h₁ : (4 * (m : ℝ)) * h = 1 := by dsimp [h, mesh]; field_simp
  have hg (u) (hu : u ∈ G) : 0 ≤ u ∧ u ≤ 1 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj' : (j : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hpos.le,
      (mul_le_mul_of_nonneg_right hj' hpos.le).trans_eq h₁⟩
  have hsub : F ⊆ U L ∪ U R := by
    intro ω hw; by_contra hbad
    apply hF ω hw
    apply grid_detects hm (fun i => X i ω) a
    intro j hj
    have hg' : pt j ∈ G := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have hnot : ω ∉ M (pt j) := by
      intro hmiss; apply hbad; rcases le_or_gt (pt j) (1 / 2) with hh|hh
      · exact Or.inl (mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr ⟨hg', hh⟩, hmiss⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr ⟨hg', hh⟩, hmiss⟩)
    simpa [M, missingAt, allIn, hitting, mem_arc_iff, pt, b, h] using hnot
  have hQ : 0 ≤ Q := intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    Finset.prod_nonneg fun i _ => by dsimp [jointFactor]; linarith [hb' i, min_le_left (b i) t]
  have hL := window_bound X hX hind hlaw b hb hb' N L 0 (fun u hu => by
    obtain ⟨hu', hu''⟩ := Finset.mem_filter.mp hu; exact ⟨(hg u hu').1, by linarith⟩)
  have hR := window_bound X hX hind hlaw b hb hb' N R (1 / 2) (fun u hu => by
    obtain ⟨hu', hu''⟩ := Finset.mem_filter.mp hu; exact ⟨hu''.le, by linarith [(hg u hu').2]⟩)
  change volume.real (U L) * Q ≤ _ at hL
  change volume.real (U R) * Q ≤ _ at hR
  have hm' : volume.real F ≤ volume.real (U L) + volume.real (U R) :=
    (measureReal_mono hsub).trans (measureReal_union_le ..)
  change volume.real F * Q ≤ 2 * survival b N ^ 2
  nlinarith only [hL, hR, mul_le_mul_of_nonneg_right hm' hQ]

private theorem sufficiency {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (ℓ : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ ℓ i) (ha : Antitone ℓ) (hs : ¬ Summable (term ℓ))
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
    (hlaw : ∀ i, Measure.map (X i) volume = volume)
    : ∀ᵐ ω, ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n) := by
  let a i := min (ℓ i) (cap i)
  have ha₀ i : 0 ≤ a i := le_min (h₀ i) (cap_pos i).le
  have hac i : a i ≤ cap i := min_le_right _ _
  have ha' i : a i ≤ 1 / 4 := (hac i).trans (cap_small i)
  have haa : Antitone a := fun i j hij => min_le_min (ha hij) (cap_anti hij)
  let F := {ω | ¬ ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n)}
  by_contra hn
  have hn' : volume F ≠ 0 := fun he => hn (ae_iff.mpr he)
  have hP : 0 < volume.real F := ENNReal.toReal_pos hn' (measure_ne_top _ _)
  apply hs
  apply cap_preserves_divergence h₀ ha
  apply (summable_iff_bdd_energy ha₀ haa).mpr
  let D := 1 + 16 * ∑' i, cap i ^ 2
  let c := volume.real F * Real.exp (-D)
  have hc : 0 < c := mul_pos hP (Real.exp_pos _)
  refine ⟨2 / c + 1, ?_⟩
  rintro _ ⟨N, rfl⟩
  let h := mesh (N + 1)
  let b i := max (a i - h) 0
  have hh : 0 < h := by dsimp [h, mesh]; positivity
  have hNh : (N : ℝ) * h ≤ 1 := by
    dsimp [h, mesh]; push_cast
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hp : 0 < survival b N := survival_pos (fun i => max_lt (by linarith [ha' i]) zero_lt_one) N
  have hfail := failure_times_pair X hX hind hlaw a ha' N F (fun ω hw hall => hw (fun x => by
    obtain ⟨i, _, t, ht, et⟩ := hall x; exact ⟨i, t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, et⟩))
  let I := ∫ t in (0 : ℝ)..1 / 4, Real.exp (energy a N t)
  have hcomp := energy_vs_pair ha₀ hac N h hh.le hNh
  have hsmall : c * I ≤ 2 := by
    have hmain := (mul_le_mul_of_nonneg_left hcomp hP.le).trans hfail
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
    calc (c * I) * survival b N ^ 2 = volume.real F * (Real.exp (-D) * survival b N ^ 2 * I) := by
           dsimp [c]; ring
         _ ≤ _ := hmain
  have htail : (∫ t in (1 / 4 : ℝ)..1, Real.exp (energy a N t)) = 3 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      have he (i) : max (a i - t) 0 = 0 := max_eq_right (sub_nonpos.mpr ((ha' i).trans ht.1))
      simp [energy, he])]; norm_num
  change (∫ t in (0 : ℝ)..1, Real.exp (energy a N t)) ≤ 2 / c + 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_energy a N).rexp.intervalIntegrable 0 (1 / 4))
    ((continuous_energy a N).rexp.intervalIntegrable (1 / 4) 1), htail]
  have he : I ≤ 2 / c := (le_div_iff₀ hc).mpr (by linarith only [hsmall])
  change I + 3 / 4 ≤ _; linarith

private theorem ae_cover_iff_not_summable {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (ℓ : ℕ → ℝ) (h₀ : ∀ n, 0 ≤ ℓ n)
    (ha : Antitone ℓ) (hl : ℓ 0 < 1) (ht : Filter.Tendsto ℓ Filter.atTop (nhds 0))
    (X : ℕ → Ω → C) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X)
    (hlaw : ∀ i, Measure.map (X i) volume = volume) :
    (∀ᵐ ω, ∀ x, ∃ n, x ∈ openArc (X n ω) (ℓ n)) ↔ ¬ Summable (term ℓ) :=
  ⟨fun hcov hs => necessity ℓ h₀ ha hl ht hs X hX hind hlaw hcov,
    fun hs => sufficiency ℓ h₀ ha hs X hX hind hlaw⟩

/--
Resolved true: Shepp proved that for lengths `1 > ℓ₁ ≥ ℓ₂ ≥ ⋯ > 0` on the circle of length `1` the
circle is covered almost surely iff `∑ₙ n ^ (-2) exp(ℓ₁ + ⋯ + ℓₙ) = ∞`. Source: T. F. Bloom, Erdős
Problems, Problem #526, https://www.erdosproblems.com/526 (status SOLVED); resolution: L. A. Shepp,
Covering the circle with random arcs, Israel J. Math. 11 (1972), 328-345, erdosproblems.com/526 and
Encyclopedia of Mathematics, Dvoretzky problem (J.-P. Kahane): for 1 > l_1 ≥ l_2 ≥ ... > 0 on the
circle of length 1, covering holds iff ∑ n^{-2} exp(l_1 + ... + l_n) = ∞,
https://encyclopediaofmath.org/wiki/Dvoretzky_problem.
-/
public theorem randomArcsCoverIffShepp_holds : randomArcsCoverIffShepp := by
  intro ℓ h₀ ha hl ht _hLengthSumDiverges Ω _ _ X hX hind hlaw
  -- The frozen formulation assumes `¬ Summable ℓ` for the endpoint observation above:
  -- conditional on one arc, the other arcs almost surely hit each of its endpoints.
  -- The covering equivalence itself needs no such assumption.
  exact ae_cover_iff_not_summable ℓ h₀ ha hl ht X hX hind hlaw

end MathlibExt.Probability.RandomArcCoveringErdosProblem526Wanted
