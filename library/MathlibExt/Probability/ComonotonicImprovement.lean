/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
import MathlibExt.MeasureTheory.Measure.UniquenessOnRd
import MathlibExt.Probability.Quantile
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Comonotonic improvement of an allocation in the convex order

On an atomless probability space, every allocation `(X₁, …, Xₙ)` of an aggregate `S` into parts
that are nonnegative and square integrable has a comonotonic allocation `(Y₁, …, Yₙ)` of `S`
whose coordinates are dominated by those of `X` in the convex order: `E[Yᵢ] = E[Xᵢ]` and
`E[(Yᵢ - d)₊] ≤ E[(Xᵢ - d)₊]` at every retention `d ≥ 0`.

## Main results

* `WantedExt.Economics.ComonotonicImprovement.comonotonicImprovement_of_isAtomless`: the result
  for an atomless probability measure in the sense of `MeasureTheory.IsAtomless`, with no
  hypothesis on `S` beyond `X₁ + ⋯ + Xₙ = S` almost everywhere.
* `WantedExt.Economics.ComonotonicImprovement.comonotonicImprovement`: the statement with the
  source's hypotheses that `S` is nonnegative and square integrable, proved from the general one.

## Implementation notes

The source proves its Theorem 3.1 by conditioning on `S` and by a majorization argument that
extends a result of Lorentz and Shimogaki. The proof here takes another route. The
square-integrable allocations of `S` whose coordinates have the means of the `Xᵢ` and smaller
stop-loss transforms `d ↦ E[(Yᵢ - d)₊]` at every retention `d ≥ 0` form a nonempty closed convex
subset of the Hilbert space `PiLp 2 (fun _ ↦ L²)`; let `Y` be its element of minimal norm. If two
coordinates `Yᵢ`, `Yⱼ` were ordered in opposite directions, with a positive gap, on two events of
positive probability, then a balanced transfer between them on these events would be a
mean-preserving contraction of both coordinates, hence stay in the set, and it would contradict
the variational inequality characterizing `Y` as the projection of `0`. So the sublevel sets
`{Yᵢ ≤ a}` are nested up to null sets, and the joint distribution function of `Y` is the minimum
of its marginal distribution functions: it is the joint distribution function of the marginal
quantiles evaluated at a uniform random variable. Such a random variable exists on any atomless
probability space, by a dyadic construction based on Sierpiński's theorem
(`MeasureTheory.isAtomless_exists_subset_measure_eq`). Nonnegativity of the `Yᵢ` follows from the
stop-loss inequality at `d = 0` and equal means.

## References

* [M. Denuit, J. Dhaene, M. Ghossoub and C. Y. Robert, *Comonotonicity and Pareto optimality, with
  application to collaborative insurance*][denuit2025comonotonicity]
-/

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.ComonotonicImprovement

section

open Set

open Classical in
/-- A measurable subset of `s` carrying half of the measure of `s` (the empty set when `s` is not
measurable), given by Sierpiński's theorem. -/
private noncomputable def halfSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (hP : IsAtomless P) (s : Set Ω) : Set Ω :=
  if hs : MeasurableSet s then
    Classical.choose (isAtomless_exists_subset_measure_eq hP hs (t := P s / 2)
      ENNReal.half_le_self)
  else ∅

private theorem halfSet_subset {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (hP : IsAtomless P) (s : Set Ω) : halfSet P hP s ⊆ s := by
  unfold halfSet
  split_ifs with hs
  · exact (Classical.choose_spec (isAtomless_exists_subset_measure_eq hP hs (t := P s / 2)
      ENNReal.half_le_self)).1
  · exact empty_subset s

private theorem measurableSet_halfSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (hP : IsAtomless P) (s : Set Ω) : MeasurableSet (halfSet P hP s) := by
  unfold halfSet
  split_ifs with hs
  · exact (Classical.choose_spec (isAtomless_exists_subset_measure_eq hP hs (t := P s / 2)
      ENNReal.half_le_self)).2.1
  · exact MeasurableSet.empty

private theorem measureReal_halfSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (hP : IsAtomless P) {s : Set Ω} (hs : MeasurableSet s) :
    P.real (halfSet P hP s) = P.real s / 2 := by
  have h := (Classical.choose_spec (isAtomless_exists_subset_measure_eq hP hs (t := P s / 2)
      ENNReal.half_le_self)).2.2
  simp only [halfSet, hs, ↓reduceDIte, measureReal_def, h, ENNReal.toReal_div]
  norm_num

/-- The dyadic chain built from a halving operation `h`: `dyadicChain h k j` plays the role of the
set `{U < j / 2 ^ k}` of the uniform random variable under construction. -/
private def dyadicChain {Ω : Type*} (h : Set Ω → Set Ω) : ℕ → ℕ → Set Ω
  | 0, j => if j = 0 then ∅ else univ
  | k + 1, j => if j % 2 = 0 then dyadicChain h k (j / 2)
      else dyadicChain h k (j / 2) ∪ h (dyadicChain h k (j / 2 + 1) \ dyadicChain h k (j / 2))

private theorem dyadicChain_even {Ω : Type*} (h : Set Ω → Set Ω) (k i : ℕ) :
    dyadicChain h (k + 1) (2 * i) = dyadicChain h k i := by
  simp [dyadicChain]

private theorem dyadicChain_odd {Ω : Type*} (h : Set Ω → Set Ω) (k i : ℕ) :
    dyadicChain h (k + 1) (2 * i + 1) =
      dyadicChain h k i ∪ h (dyadicChain h k (i + 1) \ dyadicChain h k i) := by
  have h1 : (2 * i + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp only [dyadicChain, h1, h2, ↓reduceIte]

private theorem dyadicChain_subset_succ {Ω : Type*} (h : Set Ω → Set Ω)
    (hsub : ∀ s, h s ⊆ s) : ∀ k j, dyadicChain h k j ⊆ dyadicChain h k (j + 1)
  | 0, j => by
      by_cases hj : j = 0 <;> simp [dyadicChain, hj]
  | k + 1, j => by
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
      · rw [dyadicChain_even, dyadicChain_odd]
        exact subset_union_left
      · rw [dyadicChain_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, dyadicChain_even]
        exact union_subset (dyadicChain_subset_succ h hsub k i) ((hsub _).trans sdiff_subset)

private theorem dyadicChain_mono {Ω : Type*} (h : Set Ω → Set Ω) (hsub : ∀ s, h s ⊆ s)
    (k : ℕ) : Monotone (dyadicChain h k) :=
  monotone_nat_of_le_succ (dyadicChain_subset_succ h hsub k)

private theorem measurableSet_dyadicChain {Ω : Type*} [MeasurableSpace Ω]
    (h : Set Ω → Set Ω) (hmeas : ∀ s, MeasurableSet (h s)) :
    ∀ k j, MeasurableSet (dyadicChain h k j)
  | 0, j => by
      by_cases hj : j = 0 <;> simp [dyadicChain, hj]
  | k + 1, j => by
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
      · rw [dyadicChain_even]
        exact measurableSet_dyadicChain h hmeas k i
      · rw [dyadicChain_odd]
        exact (measurableSet_dyadicChain h hmeas k i).union (hmeas _)

private theorem measureReal_dyadicChain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Set Ω → Set Ω) (hsub : ∀ s, h s ⊆ s)
    (hmeas : ∀ s, MeasurableSet (h s))
    (hhalf : ∀ s, MeasurableSet s → P.real (h s) = P.real s / 2) :
    ∀ k j, j ≤ 2 ^ k → P.real (dyadicChain h k j) = j / 2 ^ k
  | 0, j, hj => by
      simp only [pow_zero] at hj
      interval_cases j <;> simp [dyadicChain]
  | k + 1, j, hj => by
      rw [pow_succ] at hj
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
      · rw [dyadicChain_even, measureReal_dyadicChain P h hsub hmeas hhalf k i (by omega)]
        push_cast
        rw [pow_succ]
        field_simp
      · have hA := measurableSet_dyadicChain h hmeas k i
        have hA' := measurableSet_dyadicChain h hmeas k (i + 1)
        have hsubset := dyadicChain_subset_succ h hsub k i
        have hdisj : Disjoint (dyadicChain h k i)
            (h (dyadicChain h k (i + 1) \ dyadicChain h k i)) :=
          disjoint_of_subset_right (hsub _) disjoint_sdiff_self_right
        rw [dyadicChain_odd, measureReal_union hdisj (hmeas _), hhalf _ (hA'.diff hA),
          measureReal_sdiff hsubset hA, measureReal_dyadicChain P h hsub hmeas hhalf k i (by omega),
          measureReal_dyadicChain P h hsub hmeas hhalf k (i + 1) (by omega)]
        push_cast
        rw [pow_succ]
        field_simp
        ring

private theorem dyadicChain_mul_pow {Ω : Type*} (h : Set Ω → Set Ω) (k j : ℕ) :
    ∀ m, dyadicChain h (k + m) (j * 2 ^ m) = dyadicChain h k j
  | 0 => by simp
  | m + 1 => by
      rw [← add_assoc, pow_succ, show j * (2 ^ m * 2) = 2 * (j * 2 ^ m) by ring,
        dyadicChain_even, dyadicChain_mul_pow h k j m]

private theorem dyadicChain_subset_of_le {Ω : Type*} (h : Set Ω → Set Ω) (hsub : ∀ s, h s ⊆ s)
    {k j k' j' : ℕ} (hle : (j' : ℝ) / 2 ^ k' ≤ j / 2 ^ k) :
    dyadicChain h k' j' ⊆ dyadicChain h k j := by
  rw [← dyadicChain_mul_pow h k' j' k, ← dyadicChain_mul_pow h k j k', add_comm k k']
  apply dyadicChain_mono h hsub (k' + k)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  exact_mod_cast hle

/-- The candidate uniform random variable: the infimum of the dyadic levels `j / 2 ^ k` whose
chain set contains the point. -/
private noncomputable def dyadicU {Ω : Type*} (h : Set Ω → Set Ω) (ω : Ω) : ℝ :=
  sInf {x : ℝ | ∃ k j : ℕ, ω ∈ dyadicChain h k j ∧ (j : ℝ) / 2 ^ k = x}

private theorem dyadicU_set_nonempty {Ω : Type*} (h : Set Ω → Set Ω) (ω : Ω) :
    {x : ℝ | ∃ k j : ℕ, ω ∈ dyadicChain h k j ∧ (j : ℝ) / 2 ^ k = x}.Nonempty :=
  ⟨1, 0, 1, by simp [dyadicChain], by norm_num⟩

private theorem dyadicU_set_bddBelow {Ω : Type*} (h : Set Ω → Set Ω) (ω : Ω) :
    BddBelow {x : ℝ | ∃ k j : ℕ, ω ∈ dyadicChain h k j ∧ (j : ℝ) / 2 ^ k = x} := by
  refine ⟨0, ?_⟩
  rintro x ⟨k, j, -, rfl⟩
  positivity

private theorem dyadicU_le {Ω : Type*} (h : Set Ω → Set Ω) {ω : Ω} {k j : ℕ}
    (hω : ω ∈ dyadicChain h k j) : dyadicU h ω ≤ j / 2 ^ k :=
  csInf_le (dyadicU_set_bddBelow h ω) ⟨k, j, hω, rfl⟩

private theorem dyadicU_nonneg {Ω : Type*} (h : Set Ω → Set Ω) (ω : Ω) : 0 ≤ dyadicU h ω := by
  refine le_csInf (dyadicU_set_nonempty h ω) ?_
  rintro x ⟨k, j, -, rfl⟩
  positivity

private theorem dyadicU_le_one {Ω : Type*} (h : Set Ω → Set Ω) (ω : Ω) : dyadicU h ω ≤ 1 := by
  simpa using dyadicU_le h (k := 0) (j := 1) (ω := ω) (by simp [dyadicChain])

private theorem dyadicU_lt_iff {Ω : Type*} (h : Set Ω → Set Ω) (ω : Ω) (t : ℝ) :
    dyadicU h ω < t ↔ ∃ k j : ℕ, ω ∈ dyadicChain h k j ∧ (j : ℝ) / 2 ^ k < t := by
  rw [dyadicU, csInf_lt_iff (dyadicU_set_bddBelow h ω) (dyadicU_set_nonempty h ω)]
  constructor
  · rintro ⟨x, ⟨k, j, hω, rfl⟩, hx⟩
    exact ⟨k, j, hω, hx⟩
  · rintro ⟨k, j, hω, hx⟩
    exact ⟨_, ⟨k, j, hω, rfl⟩, hx⟩

private theorem measurable_dyadicU {Ω : Type*} [MeasurableSpace Ω] (h : Set Ω → Set Ω)
    (hmeas : ∀ s, MeasurableSet (h s)) : Measurable (dyadicU h) := by
  refine measurable_of_Iio fun t => ?_
  have heq : dyadicU h ⁻¹' Iio t =
      ⋃ k : ℕ, ⋃ j : ℕ, ⋃ (_ : (j : ℝ) / 2 ^ k < t), dyadicChain h k j := by
    ext ω
    simp only [mem_preimage, mem_Iio, dyadicU_lt_iff, mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, j, hω, hx⟩ => ⟨k, j, hx, hω⟩, fun ⟨k, j, hx, hω⟩ => ⟨k, j, hω, hx⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => measurableSet_dyadicChain h hmeas k j

private theorem measureReal_dyadicU_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Set Ω → Set Ω) (hsub : ∀ s, h s ⊆ s)
    (hmeas : ∀ s, MeasurableSet (h s))
    (hhalf : ∀ s, MeasurableSet s → P.real (h s) = P.real s / 2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) : P.real (dyadicU h ⁻¹' Iic t) = t := by
  have key : ∀ k : ℕ, |P.real (dyadicU h ⁻¹' Iic t) - t| ≤ 1 / 2 ^ k := by
    intro k
    set j := ⌊t * 2 ^ k⌋₊ with hj
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hjle : (j : ℝ) ≤ t * 2 ^ k := Nat.floor_le (by positivity)
    have hjlt : t * 2 ^ k < j + 1 := Nat.lt_floor_add_one _
    have hj2k : j < 2 ^ k := by
      have : t * 2 ^ k < 2 ^ k := by nlinarith
      exact (Nat.floor_lt (by positivity)).2 (by exact_mod_cast this)
    have hlow : dyadicChain h k j ⊆ dyadicU h ⁻¹' Iic t := by
      intro ω hω
      simp only [mem_preimage, mem_Iic]
      calc dyadicU h ω ≤ j / 2 ^ k := dyadicU_le h hω
        _ ≤ t := by rw [div_le_iff₀ h2k]; exact hjle
    have hup : dyadicU h ⁻¹' Iic t ⊆ dyadicChain h k (j + 1) := by
      intro ω hω
      simp only [mem_preimage, mem_Iic] at hω
      have hlt : dyadicU h ω < ((j + 1 : ℕ) : ℝ) / 2 ^ k := by
        refine hω.trans_lt ?_
        rw [lt_div_iff₀ h2k]
        push_cast
        exact hjlt
      obtain ⟨k', j', hω', hlt'⟩ := (dyadicU_lt_iff h ω _).1 hlt
      exact dyadicChain_subset_of_le h hsub hlt'.le hω'
    have hm1 := measureReal_mono (μ := P) hlow
    have hm2 := measureReal_mono (μ := P) hup
    rw [measureReal_dyadicChain P h hsub hmeas hhalf k j hj2k.le] at hm1
    rw [measureReal_dyadicChain P h hsub hmeas hhalf k (j + 1) hj2k] at hm2
    have hlow' : t - 1 / 2 ^ k ≤ j / 2 ^ k := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
      have : (t - (2 ^ k)⁻¹) * 2 ^ k ≤ j := by
        rw [sub_mul, inv_mul_cancel₀ h2k.ne']
        linarith
      calc t - (2 ^ k)⁻¹ = (t - (2 ^ k)⁻¹) * 2 ^ k * (2 ^ k)⁻¹ := by field_simp
        _ ≤ j * (2 ^ k)⁻¹ := by gcongr
    have hup' : ((j + 1 : ℕ) : ℝ) / 2 ^ k ≤ t + 1 / 2 ^ k := by
      rw [div_le_iff₀ h2k, add_mul, one_div_mul_cancel h2k.ne']
      push_cast
      linarith
    rw [abs_le]
    constructor <;> linarith
  have habs : |P.real (dyadicU h ⁻¹' Iic t) - t| = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (abs_nonneg _)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    calc |P.real (dyadicU h ⁻¹' Iic t) - t| ≤ 1 / 2 ^ k := key k
      _ = (1 / 2) ^ k := by rw [one_div_pow]
      _ < 0 + ε := by rw [zero_add]; exact hk
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

private theorem map_dyadicU {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Set Ω → Set Ω) (hsub : ∀ s, h s ⊆ s)
    (hmeas : ∀ s, MeasurableSet (h s))
    (hhalf : ∀ s, MeasurableSet s → P.real (h s) = P.real s / 2) :
    P.map (dyadicU h) = volume.restrict (Ioo (0 : ℝ) 1) := by
  have hU := measurable_dyadicU h hmeas
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hU measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht0 | ht0
  · have h1 : dyadicU h ⁻¹' Iic t = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact ht0.trans_le (dyadicU_nonneg h ω)
    have h2 : Iic t ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro hxt hx0
      linarith
    rw [h1, h2, measure_empty, measure_empty]
  rcases lt_or_ge t 1 with ht1 | ht1
  · have h2 : Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨hxt, hx0, -⟩
        exact ⟨hx0, hxt⟩
      · rintro ⟨hx0, hxt⟩
        exact ⟨hxt, hx0, hxt.trans_lt ht1⟩
    rw [h2, Real.volume_Ioc, sub_zero]
    conv_rhs => rw [← measureReal_dyadicU_le P h hsub hmeas hhalf ht0 ht1]
    rw [ofReal_measureReal]
  · have h1 : dyadicU h ⁻¹' Iic t = univ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (dyadicU_le_one h ω).trans ht1
    have h2 : Iic t ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      exact ⟨fun hx => hx.2, fun hx => ⟨hx.2.le.trans ht1, hx⟩⟩
    rw [h1, h2, measure_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- **A uniform random variable on an atomless probability space.** -/
private theorem exists_isUniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hP : IsAtomless P) :
    ∃ U : Ω → ℝ, MeasureTheory.pdf.IsUniform U (Set.Ioo (0 : ℝ) 1) P volume := by
  refine ⟨dyadicU (halfSet P hP), ?_⟩
  have hmap := map_dyadicU P (halfSet P hP) (halfSet_subset P hP) (measurableSet_halfSet P hP)
    (fun s hs => measureReal_halfSet P hP hs)
  refine ⟨(measurable_dyadicU _ (measurableSet_halfSet P hP)).aemeasurable, ?_⟩
  rw [hmap, ProbabilityTheory.cond, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one,
    one_smul]

/-- The stop-loss payoff `x ↦ (x - d)₊` is `1`-Lipschitz. -/
private theorem lipschitzWith_max_sub_const (d : ℝ) :
    LipschitzWith 1 (fun x : ℝ => max (x - d) 0) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    calc |max (x - d) 0 - max (y - d) 0| ≤ |(x - d) - (y - d)| := abs_max_sub_max_le_abs _ _ _
      _ = |x - y| := by ring_nf

/-- Integration is continuous on `L²` of a finite measure. -/
private theorem continuous_integral_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] : Continuous fun f : Lp ℝ 2 P => ∫ ω, f ω ∂P := by
  have h : (fun f : Lp ℝ 2 P => ∫ ω, f ω ∂P) = fun f =>
      inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P univ) (1 : ℝ)) f := by
    funext f
    rw [L2.inner_indicatorConstLp_one, setIntegral_univ]
  rw [h]
  exact continuous_const.inner continuous_id

/-- The stop-loss transform at a nonnegative retention is continuous on `L²`. -/
private theorem continuous_integral_max_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℝ} (hd : 0 ≤ d) :
    Continuous fun f : Lp ℝ 2 P => ∫ ω, max (f ω - d) 0 ∂P := by
  have g0 : (fun x : ℝ => max (x - d) 0) 0 = 0 := by simp [hd]
  have h : (fun f : Lp ℝ 2 P => ∫ ω, max (f ω - d) 0 ∂P) = fun f =>
      ∫ ω, ((lipschitzWith_max_sub_const d).compLp g0 f) ω ∂P := by
    funext f
    exact integral_congr_ae ((lipschitzWith_max_sub_const d).coeFn_compLp g0 f).symm
  rw [h]
  exact continuous_integral_L2.comp ((lipschitzWith_max_sub_const d).continuous_compLp g0)

/-- **Balanced transfers contract stop-loss transforms.** Lowering `f` by `cA` on `A`, where
`f ≥ a`, and raising it by `cB` on `B`, where `f ≤ b`, with equal transferred masses and
`b + cA + cB ≤ a`, does not increase `E[(f - d)₊]`. -/
private theorem integral_max_transfer_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) {a b cA cB : ℝ}
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hfA : ∀ ω ∈ A, a ≤ f ω) (hfB : ∀ ω ∈ B, f ω ≤ b)
    (hgap : b + cA + cB ≤ a) (hbal : cA * P.real A = cB * P.real B) (d : ℝ) :
    ∫ ω, max (f ω - A.indicator (fun _ => cA) ω + B.indicator (fun _ => cB) ω - d) 0 ∂P ≤
      ∫ ω, max (f ω - d) 0 ∂P := by
  have hIA : Integrable (A.indicator fun _ => cA) P := (integrable_const cA).indicator hA
  have hIB : Integrable (B.indicator fun _ => cB) P := (integrable_const cB).indicator hB
  have hint1 : Integrable (fun ω => max (f ω - A.indicator (fun _ => cA) ω +
      B.indicator (fun _ => cB) ω - d) 0) P :=
    (((hf.sub hIA).add hIB).sub (integrable_const d)).pos_part
  have hint2 : Integrable (fun ω => max (f ω - d) 0) P := (hf.sub (integrable_const d)).pos_part
  by_cases hd : d < b + cB
  · have hpt : ∀ ω, max (f ω - A.indicator (fun _ => cA) ω + B.indicator (fun _ => cB) ω - d) 0
        ≤ max (f ω - d) 0 - A.indicator (fun _ => cA) ω + B.indicator (fun _ => cB) ω := by
      intro ω
      by_cases hωA : ω ∈ A
      · have hωB : ω ∉ B := Set.disjoint_left.1 hAB hωA
        simp only [indicator_of_mem hωA, indicator_of_notMem hωB]
        have h1 := hfA ω hωA
        rw [max_eq_left (by linarith)]
        linarith [le_max_left (f ω - d) 0]
      · by_cases hωB : ω ∈ B
        · simp only [indicator_of_mem hωB, indicator_of_notMem hωA]
          exact max_le (by linarith [le_max_left (f ω - d) 0])
            (by linarith [le_max_right (f ω - d) 0])
        · simp [indicator_of_notMem hωA, indicator_of_notMem hωB]
    calc _ ≤ ∫ ω, (max (f ω - d) 0 - A.indicator (fun _ => cA) ω +
          B.indicator (fun _ => cB) ω) ∂P := integral_mono hint1 ((hint2.sub hIA).add hIB) hpt
      _ = ∫ ω, max (f ω - d) 0 ∂P - P.real A * cA + P.real B * cB := by
          have h1 : ∫ ω, (max (f ω - d) 0 - A.indicator (fun _ => cA) ω +
              B.indicator (fun _ => cB) ω) ∂P = ∫ ω, (max (f ω - d) 0 -
              A.indicator (fun _ => cA) ω) ∂P + ∫ ω, B.indicator (fun _ => cB) ω ∂P :=
            integral_add (hint2.sub hIA) hIB
          have h2 : ∫ ω, (max (f ω - d) 0 - A.indicator (fun _ => cA) ω) ∂P =
              ∫ ω, max (f ω - d) 0 ∂P - ∫ ω, A.indicator (fun _ => cA) ω ∂P :=
            integral_sub hint2 hIA
          rw [h1, h2, integral_indicator_const _ hA, integral_indicator_const _ hB, smul_eq_mul,
            smul_eq_mul]
      _ = _ := by linarith
  · push Not at hd
    refine integral_mono hint1 hint2 fun ω => ?_
    by_cases hωA : ω ∈ A
    · have hωB : ω ∉ B := Set.disjoint_left.1 hAB hωA
      simp only [indicator_of_mem hωA, indicator_of_notMem hωB, add_zero]
      exact max_le_max (by linarith) le_rfl
    · by_cases hωB : ω ∈ B
      · simp only [indicator_of_mem hωB, indicator_of_notMem hωA, sub_zero]
        have h1 := hfB ω hωB
        rw [max_eq_right (by linarith)]
        exact le_max_right _ _
      · simp [indicator_of_notMem hωA, indicator_of_notMem hωB]

/-- A set integral of a function bounded above by `c` is at most `c` times the measure. -/
private theorem setIntegral_le_of_le_const_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} {s : Set Ω} {c : ℝ}
    (hs : MeasurableSet s) (hf : ∀ ω ∈ s, f ω ≤ c) (hint : IntegrableOn f s P) :
    ∫ ω in s, f ω ∂P ≤ c * P.real s := by
  have h := setIntegral_ge_of_const_le_real (f := fun ω => -f ω) (c := -c) hs
    (measure_ne_top P s) (fun ω hω => neg_le_neg (hf ω hω)) hint.neg
  rw [integral_neg] at h
  linarith

/-- A balanced transfer preserves the mean and does not increase stop-loss transforms. -/
private theorem transfer_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) {a b cA cB : ℝ}
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hfA : ∀ ω ∈ A, a ≤ f ω) (hfB : ∀ ω ∈ B, f ω ≤ b)
    (hgap : b + cA + cB ≤ a) (hbal : cA * P.real A = cB * P.real B)
    (hg : g =ᵐ[P] fun ω => f ω - A.indicator (fun _ => cA) ω + B.indicator (fun _ => cB) ω) :
    ∫ ω, g ω ∂P = ∫ ω, f ω ∂P ∧
      ∀ d, ∫ ω, max (g ω - d) 0 ∂P ≤ ∫ ω, max (f ω - d) 0 ∂P := by
  have hIA : Integrable (A.indicator fun _ => cA) P := (integrable_const cA).indicator hA
  have hIB : Integrable (B.indicator fun _ => cB) P := (integrable_const cB).indicator hB
  refine ⟨?_, fun d => ?_⟩
  · have h1 : ∫ ω, (f ω - A.indicator (fun _ => cA) ω + B.indicator (fun _ => cB) ω) ∂P =
        ∫ ω, (f ω - A.indicator (fun _ => cA) ω) ∂P + ∫ ω, B.indicator (fun _ => cB) ω ∂P :=
      integral_add (hf.sub hIA) hIB
    have h2 : ∫ ω, (f ω - A.indicator (fun _ => cA) ω) ∂P =
        ∫ ω, f ω ∂P - ∫ ω, A.indicator (fun _ => cA) ω ∂P := integral_sub hf hIA
    rw [integral_congr_ae hg, h1, h2, integral_indicator_const _ hA,
      integral_indicator_const _ hB, smul_eq_mul, smul_eq_mul]
    linarith
  · have hg' : (fun ω => max (g ω - d) 0) =ᵐ[P] fun ω =>
        max (f ω - A.indicator (fun _ => cA) ω + B.indicator (fun _ => cB) ω - d) 0 :=
      hg.mono fun ω h => by simp only [h]
    rw [integral_congr_ae hg']
    exact integral_max_transfer_le hf hA hB hAB hcA hcB hfA hfB hgap hbal d

/-- The square-integrable allocations of `S'` whose coordinates have the means of the
coordinates of `X` and smaller stop-loss transforms at nonnegative retentions. -/
private def dominatedAllocations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (S' : Lp ℝ 2 P) (X : Fin n → Ω → ℝ) : Set (PiLp 2 fun _ : Fin n => Lp ℝ 2 P) :=
  {Y | ∑ i, Y i = S' ∧ ∀ i, ∫ ω, Y i ω ∂P = ∫ ω, X i ω ∂P ∧
    ∀ d : ℝ, 0 ≤ d → ∫ ω, max (Y i ω - d) 0 ∂P ≤ ∫ ω, max (X i ω - d) 0 ∂P}

/-- The dominated allocations form a closed set. -/
private theorem isClosed_dominatedAllocations {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (S' : Lp ℝ 2 P) (X : Fin n → Ω → ℝ) :
    IsClosed (dominatedAllocations P S' X) := by
  have h : dominatedAllocations P S' X = {Y | ∑ i, Y i = S'} ∩
      ⋂ i, ({Y : PiLp 2 fun _ : Fin n => Lp ℝ 2 P | ∫ ω, Y i ω ∂P = ∫ ω, X i ω ∂P} ∩
        ⋂ d, ⋂ (_ : 0 ≤ d), {Y : PiLp 2 fun _ : Fin n => Lp ℝ 2 P |
          ∫ ω, max (Y i ω - d) 0 ∂P ≤ ∫ ω, max (X i ω - d) 0 ∂P}) := by
    ext Y
    simp [dominatedAllocations]
  rw [h]
  refine IsClosed.inter (isClosed_eq (continuous_finsetSum _
    fun i _ => PiLp.continuous_apply 2 _ i) continuous_const) (isClosed_iInter fun i =>
      IsClosed.inter ?_ (isClosed_iInter fun d => isClosed_iInter fun hd => ?_))
  · exact isClosed_eq (continuous_integral_L2.comp (PiLp.continuous_apply 2 _ i))
      continuous_const
  · exact isClosed_le ((continuous_integral_max_sub hd).comp (PiLp.continuous_apply 2 _ i))
      continuous_const

/-- The dominated allocations form a convex set. -/
private theorem convex_dominatedAllocations {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (S' : Lp ℝ 2 P) (X : Fin n → Ω → ℝ) :
    Convex ℝ (dominatedAllocations P S' X) := by
  intro Y hY Y' hY' a b ha hb hab
  have hcoe : ∀ i, ⇑((a • Y + b • Y') i) =ᵐ[P] fun ω => a * Y i ω + b * Y' i ω := by
    intro i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    filter_upwards [Lp.coeFn_add (a • Y i) (b • Y' i), Lp.coeFn_smul a (Y i),
      Lp.coeFn_smul b (Y' i)] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine ⟨?_, fun i => ⟨?_, fun d hd => ?_⟩⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      hY.1, hY'.1, ← add_smul, hab, one_smul]
  · have hi : Integrable (Y i) P := (Lp.memLp (Y i)).integrable one_le_two
    have hi' : Integrable (Y' i) P := (Lp.memLp (Y' i)).integrable one_le_two
    rw [integral_congr_ae (hcoe i), integral_add (hi.const_mul a) (hi'.const_mul b),
      integral_const_mul, integral_const_mul, (hY.2 i).1, (hY'.2 i).1, ← add_mul, hab,
      one_mul]
  · have hi : Integrable (Y i) P := (Lp.memLp (Y i)).integrable one_le_two
    have hi' : Integrable (Y' i) P := (Lp.memLp (Y' i)).integrable one_le_two
    have h1 : Integrable (fun ω => max (Y i ω - d) 0) P := (hi.sub (integrable_const d)).pos_part
    have h2 : Integrable (fun ω => max (Y' i ω - d) 0) P :=
      (hi'.sub (integrable_const d)).pos_part
    calc ∫ ω, max ((a • Y + b • Y') i ω - d) 0 ∂P
        = ∫ ω, max (a * Y i ω + b * Y' i ω - d) 0 ∂P :=
          integral_congr_ae ((hcoe i).mono fun ω h => by simp only [h])
      _ ≤ ∫ ω, (a * max (Y i ω - d) 0 + b * max (Y' i ω - d) 0) ∂P := by
          refine integral_mono (((hi.const_mul a).add (hi'.const_mul b)).sub
            (integrable_const d)).pos_part ((h1.const_mul a).add (h2.const_mul b))
            fun ω => max_le ?_ (by positivity)
          have e1 := mul_le_mul_of_nonneg_left (le_max_left (Y i ω - d) 0) ha
          have e2 := mul_le_mul_of_nonneg_left (le_max_left (Y' i ω - d) 0) hb
          have e3 : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
          nlinarith
      _ = a * ∫ ω, max (Y i ω - d) 0 ∂P + b * ∫ ω, max (Y' i ω - d) 0 ∂P := by
          rw [integral_add (h1.const_mul a) (h2.const_mul b), integral_const_mul,
            integral_const_mul]
      _ ≤ a * ∫ ω, max (X i ω - d) 0 ∂P + b * ∫ ω, max (X i ω - d) 0 ∂P := by
          exact add_le_add (mul_le_mul_of_nonneg_left ((hY.2 i).2 d hd) ha)
            (mul_le_mul_of_nonneg_left ((hY'.2 i).2 d hd) hb)
      _ = ∫ ω, max (X i ω - d) 0 ∂P := by rw [← add_mul, hab, one_mul]

/-- The `L²` inner product with a constant on a set is a set integral. -/
private theorem inner_indicatorConstLp_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (f : Lp ℝ 2 P) {s : Set Ω} (hs : MeasurableSet s) (c : ℝ) :
    inner ℝ f (indicatorConstLp 2 hs (measure_ne_top P s) c) = c * ∫ ω in s, f ω ∂P := by
  rw [real_inner_comm, L2.inner_indicatorConstLp_eq_inner_setIntegral]
  simp [mul_comm]

/-- **The swap step.** A minimizer of the norm on the dominated allocations has no pair of
events on which two coordinates are ordered in opposite directions with a positive gap. -/
private theorem false_of_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {S' : Lp ℝ 2 P} {X : Fin n → Ω → ℝ}
    {v : PiLp 2 fun _ : Fin n => Lp ℝ 2 P} (hv : v ∈ dominatedAllocations P S' X)
    (hvar : ∀ w ∈ dominatedAllocations P S' X, inner ℝ (0 - v) (w - v) ≤ 0)
    {i j : Fin n} (hij : i ≠ j) {a b ε : ℝ} (hε : 0 < ε)
    (hH : P {ω | a + ε ≤ v i ω ∧ v j ω ≤ b} ≠ 0)
    (hL : P {ω | v i ω ≤ a ∧ b + ε ≤ v j ω} ≠ 0) : False := by
  set H := {ω | a + ε ≤ v i ω ∧ v j ω ≤ b} with hHdef
  set L := {ω | v i ω ≤ a ∧ b + ε ≤ v j ω} with hLdef
  have hmi : Measurable (v i) := (Lp.stronglyMeasurable (v i)).measurable
  have hmj : Measurable (v j) := (Lp.stronglyMeasurable (v j)).measurable
  have hHm : MeasurableSet H :=
    (measurableSet_le measurable_const hmi).inter (measurableSet_le hmj measurable_const)
  have hLm : MeasurableSet L :=
    (measurableSet_le hmi measurable_const).inter (measurableSet_le measurable_const hmj)
  have hHL : Disjoint H L := Set.disjoint_left.2 fun ω h1 h2 => by
    have e1 := h1.1
    have e2 := h2.1
    linarith
  have hpH : 0 < P.real H := ENNReal.toReal_pos hH (measure_ne_top P H)
  have hpL : 0 < P.real L := ENNReal.toReal_pos hL (measure_ne_top P L)
  have hpH1 : P.real H ≤ 1 := measureReal_le_one
  have hpL1 : P.real L ≤ 1 := measureReal_le_one
  set c := ε / 2 * P.real L with hc
  set c' := ε / 2 * P.real H with hc'
  have hc0 : 0 ≤ c := by positivity
  have hc'0 : 0 ≤ c' := by positivity
  have hgap : c + c' ≤ ε := by nlinarith
  set D : Lp ℝ 2 P := indicatorConstLp 2 hLm (measure_ne_top P L) c' -
    indicatorConstLp 2 hHm (measure_ne_top P H) c with hD
  have hDcoe : ⇑D =ᵐ[P] fun ω => L.indicator (fun _ => c') ω - H.indicator (fun _ => c) ω := by
    filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hLm (measure_ne_top P L) c')
      (indicatorConstLp 2 hHm (measure_ne_top P H) c),
      indicatorConstLp_coeFn (p := 2) (hs := hLm) (hμs := measure_ne_top P L) (c := c'),
      indicatorConstLp_coeFn (p := 2) (hs := hHm) (hμs := measure_ne_top P H) (c := c)]
      with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  set Δ : PiLp 2 (fun _ : Fin n => Lp ℝ 2 P) :=
    WithLp.toLp 2 fun k => (if k = i then D else 0) + (if k = j then -D else 0) with hΔ
  have hΔi : Δ i = D := by simp [hΔ, hij]
  have hΔj : Δ j = -D := by simp [hΔ, hij.symm]
  have hΔk : ∀ k, k ≠ i → k ≠ j → Δ k = 0 := fun k h1 h2 => by simp [hΔ, h1, h2]
  have hwK : v + Δ ∈ dominatedAllocations P S' X := by
    refine ⟨?_, fun k => ?_⟩
    · have hsum : ∑ k, Δ k = 0 := by
        rw [Fintype.sum_eq_add i j hij fun k hk => hΔk k hk.1 hk.2, hΔi, hΔj, add_neg_cancel]
      simp only [PiLp.add_apply, Finset.sum_add_distrib, hsum, add_zero]
      exact hv.1
    · by_cases hki : k = i
      · subst hki
        have hint := (Lp.memLp (v k)).integrable one_le_two
        have hg : ⇑((v + Δ) k) =ᵐ[P] fun ω =>
            v k ω - H.indicator (fun _ => c) ω + L.indicator (fun _ => c') ω := by
          rw [PiLp.add_apply, hΔi]
          filter_upwards [Lp.coeFn_add (v k) D, hDcoe] with ω h1 h2
          rw [h1, Pi.add_apply, h2]
          ring
        obtain ⟨h1, h2⟩ := transfer_integral hint hHm hLm hHL hc0 hc'0 (a := a + ε) (b := a)
          (fun ω hω => hω.1) (fun ω hω => hω.1) (by linarith) (by rw [hc, hc']; ring) hg
        exact ⟨h1.trans (hv.2 k).1, fun d hd => (h2 d).trans ((hv.2 k).2 d hd)⟩
      · by_cases hkj : k = j
        · subst hkj
          have hint := (Lp.memLp (v k)).integrable one_le_two
          have hg : ⇑((v + Δ) k) =ᵐ[P] fun ω =>
              v k ω - L.indicator (fun _ => c') ω + H.indicator (fun _ => c) ω := by
            rw [PiLp.add_apply, hΔj]
            filter_upwards [Lp.coeFn_add (v k) (-D), Lp.coeFn_neg D, hDcoe] with ω h1 h2 h3
            rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3]
            ring
          obtain ⟨h1, h2⟩ := transfer_integral hint hLm hHm hHL.symm hc'0 hc0 (a := b + ε)
            (b := b) (fun ω hω => hω.2) (fun ω hω => hω.2) (by linarith)
            (by rw [hc, hc']; ring) hg
          exact ⟨h1.trans (hv.2 k).1, fun d hd => (h2 d).trans ((hv.2 k).2 d hd)⟩
        · rw [PiLp.add_apply, hΔk k hki hkj, add_zero]
          exact hv.2 k
  have hinner : inner ℝ (0 - v) (v + Δ - v) = inner ℝ (v j) D - inner ℝ (v i) D := by
    rw [add_sub_cancel_left, zero_sub, inner_neg_left, PiLp.inner_apply,
      Fintype.sum_eq_add i j hij fun k hk => by rw [hΔk k hk.1 hk.2, inner_zero_right], hΔi,
      hΔj, inner_neg_right]
    ring
  have hD' : ∀ k, inner ℝ (v k) D =
      c' * ∫ ω in L, v k ω ∂P - c * ∫ ω in H, v k ω ∂P := fun k => by
    rw [hD, inner_sub_right, inner_indicatorConstLp_right, inner_indicatorConstLp_right]
  have hinti := (Lp.memLp (v i)).integrable one_le_two
  have hintj := (Lp.memLp (v j)).integrable one_le_two
  have b1 : (b + ε) * P.real L ≤ ∫ ω in L, v j ω ∂P :=
    setIntegral_ge_of_const_le_real hLm (measure_ne_top P L) (fun ω hω => hω.2)
      hintj.integrableOn
  have b2 : ∫ ω in L, v i ω ∂P ≤ a * P.real L :=
    setIntegral_le_of_le_const_real hLm (fun ω hω => hω.1) hinti.integrableOn
  have b3 : ∫ ω in H, v j ω ∂P ≤ b * P.real H :=
    setIntegral_le_of_le_const_real hHm (fun ω hω => hω.2) hintj.integrableOn
  have b4 : (a + ε) * P.real H ≤ ∫ ω in H, v i ω ∂P :=
    setIntegral_ge_of_const_le_real hHm (measure_ne_top P H) (fun ω hω => hω.1)
      hinti.integrableOn
  have k1 := mul_le_mul_of_nonneg_left
    (show (b + ε - a) * P.real L ≤ ∫ ω in L, v j ω ∂P - ∫ ω in L, v i ω ∂P by linarith) hc'0
  have k2 := mul_le_mul_of_nonneg_left
    (show (a + ε - b) * P.real H ≤ ∫ ω in H, v i ω ∂P - ∫ ω in H, v j ω ∂P by linarith) hc0
  have hid : c' * ((b + ε - a) * P.real L) + c * ((a + ε - b) * P.real H) =
      ε * ε * P.real H * P.real L := by
    rw [hc, hc']
    ring
  have hpos : 0 < ε * ε * P.real H * P.real L := by positivity
  have hle := hvar _ hwK
  rw [hinner, hD', hD'] at hle
  nlinarith

/-- A non-null strict inequality event contains a non-null event with a positive gap. -/
private theorem exists_gap_measure_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {a b : ℝ} (h : P {ω | f ω ≤ a ∧ b < g ω} ≠ 0) :
    ∃ m : ℕ, P {ω | f ω ≤ a ∧ b + 1 / ((m : ℝ) + 1) ≤ g ω} ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hcon)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hω.2)
  exact mem_iUnion.2 ⟨m, hω.1, by linarith⟩

/-- **Nested sublevel sets.** At a minimizer of the norm on the dominated allocations, any two
sublevel sets of any two coordinates are nested up to a null set. -/
private theorem nested_of_variational {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {S' : Lp ℝ 2 P} {X : Fin n → Ω → ℝ}
    {v : PiLp 2 fun _ : Fin n => Lp ℝ 2 P} (hv : v ∈ dominatedAllocations P S' X)
    (hvar : ∀ w ∈ dominatedAllocations P S' X, inner ℝ (0 - v) (w - v) ≤ 0)
    (i j : Fin n) (a b : ℝ) :
    {ω | v i ω ≤ a} ≤ᵐ[P] {ω | v j ω ≤ b} ∨ {ω | v j ω ≤ b} ≤ᵐ[P] {ω | v i ω ≤ a} := by
  by_contra hcon
  rw [not_or, ae_subset, ae_subset] at hcon
  obtain ⟨h1, h2⟩ := hcon
  by_cases hij : i = j
  · subst hij
    rcases le_total a b with hab | hab
    · refine h1 ?_
      rw [sdiff_eq_empty.2 (show {ω | v i ω ≤ a} ⊆ {ω | v i ω ≤ b} from
        fun ω hω => le_trans hω hab), measure_empty]
    · refine h2 ?_
      rw [sdiff_eq_empty.2 (show {ω | v i ω ≤ b} ⊆ {ω | v i ω ≤ a} from
        fun ω hω => le_trans hω hab), measure_empty]
  · have h1' : P {ω | v i ω ≤ a ∧ b < v j ω} ≠ 0 := by
      convert h1 using 2
      ext ω
      simp [not_le]
    have h2' : P {ω | v j ω ≤ b ∧ a < v i ω} ≠ 0 := by
      convert h2 using 2
      ext ω
      simp [not_le]
    obtain ⟨m₁, hm₁⟩ := exists_gap_measure_ne_zero h1'
    obtain ⟨m₂, hm₂⟩ := exists_gap_measure_ne_zero h2'
    have e1 : (1 : ℝ) / ((max m₁ m₂ : ℕ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) := by
      gcongr
      exact_mod_cast le_max_left m₁ m₂
    have e2 : (1 : ℝ) / ((max m₁ m₂ : ℕ) + 1) ≤ 1 / ((m₂ : ℝ) + 1) := by
      gcongr
      exact_mod_cast le_max_right m₁ m₂
    refine false_of_swap hv hvar hij (a := a) (b := b) (ε := 1 / (((max m₁ m₂ : ℕ) : ℝ) + 1))
      (by positivity) ?_ ?_
    · intro h0
      refine hm₂ (measure_mono_null (fun ω hω => ?_) h0)
      exact ⟨by linarith [hω.2], hω.1⟩
    · intro h0
      refine hm₁ (measure_mono_null (fun ω hω => ?_) h0)
      exact ⟨hω.1, by linarith [hω.2]⟩

/-- Lebesgue measure conditioned on `(0, 1)` is its restriction to `(0, 1)`. -/
private theorem cond_volume_Ioo_zero_one :
    ProbabilityTheory.cond volume (Ioo (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [ProbabilityTheory.cond, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

/-- **Comonotonicity from nested sublevel sets.** If all sublevel sets of the coordinates of a
random vector are nested up to null sets, the vector has the law of its marginal quantiles
evaluated at any uniform random variable. -/
private theorem identDistrib_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (Y : Fin n → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (hnest : ∀ i j (a b : ℝ), {ω | Y i ω ≤ a} ≤ᵐ[P] {ω | Y j ω ≤ b} ∨
      {ω | Y j ω ≤ b} ≤ᵐ[P] {ω | Y i ω ≤ a})
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Ioo (0 : ℝ) 1) P volume) :
    IdentDistrib (fun ω i => Y i ω)
      (fun ω i => sInf {x : ℝ | U ω ≤ cdf (P.map (Y i)) x}) P P := by
  have hUmem : ∀ᵐ ω ∂P, U ω ∈ Ioo (0 : ℝ) 1 := by
    have h := hU.measure_preimage (A := (Ioo (0 : ℝ) 1)ᶜ) measurableSet_Ioo.compl
    rw [inter_compl_self, measure_empty, ENNReal.zero_div] at h
    exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun ω hω => by simpa using hω
  have hYm : Measurable (fun ω i => Y i ω) := Measurable.of_eval hY
  have hQ : Measurable (fun u i => cdfQuantile (P.map (Y i)) u) :=
    Measurable.of_eval fun i => measurable_cdfQuantile _
  have hW : AEMeasurable (fun ω i => cdfQuantile (P.map (Y i)) (U ω)) P :=
    hQ.comp_aemeasurable hU.aemeasurable
  have hae : (fun ω i => cdfQuantile (P.map (Y i)) (U ω)) =ᵐ[P]
      fun ω i => sInf {x : ℝ | U ω ≤ cdf (P.map (Y i)) x} := by
    filter_upwards [hUmem] with ω hω
    funext i
    simp [cdfQuantile, hω]
  refine IdentDistrib.trans ?_ (IdentDistrib.of_ae_eq hW hae)
  refine ⟨hYm.aemeasurable, hW, ?_⟩
  refine Measure.ext_of_Iic_pi n _ _ fun y => ?_
  rw [← Set.pi_univ_Iic, Measure.map_apply hYm (MeasurableSet.univ_pi fun i => measurableSet_Iic),
    Measure.map_apply_of_aemeasurable hW (MeasurableSet.univ_pi fun i => measurableSet_Iic)]
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have h1 : ∀ f : Ω → Fin n → ℝ, f ⁻¹' Set.pi univ (fun i => Iic (y i)) = univ :=
      fun f => eq_univ_of_forall fun ω => mem_univ_pi.2 fun i => isEmptyElim i
    rw [h1, h1]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i => P {ω | Y i ω ≤ y i}) Finset.univ_nonempty
  have hsub : ∀ j, {ω | Y i₀ ω ≤ y i₀} ≤ᵐ[P] {ω | Y j ω ≤ y j} := by
    intro j
    rcases hnest i₀ j (y i₀) (y j) with h | h
    · exact h
    · exact (ae_eq_of_ae_subset_of_measure_ge h (hi₀ j (Finset.mem_univ j))
        (measurableSet_le (hY j) measurable_const).nullMeasurableSet
        (measure_ne_top _ _)).superset
  have hF : ∀ j, cdf (P.map (Y i₀)) (y i₀) ≤ cdf (P.map (Y j)) (y j) := by
    intro j
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply (hY i₀) measurableSet_Iic,
      map_measureReal_apply (hY j) measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hi₀ j (Finset.mem_univ j))
  have hL : (fun ω i => Y i ω) ⁻¹' Set.pi univ (fun i => Iic (y i)) =ᵐ[P]
      {ω | Y i₀ ω ≤ y i₀} := by
    have hall : ∀ᵐ ω ∂P, ∀ j, Y i₀ ω ≤ y i₀ → Y j ω ≤ y j := ae_all_iff.2 fun j => hsub j
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hall] with ω hω
    simp only [mem_preimage, mem_univ_pi, mem_Iic]
    exact ⟨fun h => h i₀, fun h j => hω j h⟩
  have hR : (fun ω i => cdfQuantile (P.map (Y i)) (U ω)) ⁻¹' Set.pi univ (fun i => Iic (y i))
      =ᵐ[P] U ⁻¹' (cdfQuantile (P.map (Y i₀)) ⁻¹' Iic (y i₀)) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hUmem] with ω hω
    simp only [mem_preimage, mem_univ_pi, mem_Iic]
    refine ⟨fun h => h i₀, fun h j => ?_⟩
    rw [cdfQuantile_le_iff _ hω] at h ⊢
    exact h.trans (hF j)
  rw [measure_congr hL, measure_congr hR, ← Measure.map_apply_of_aemeasurable hU.aemeasurable
    ((measurable_cdfQuantile _) measurableSet_Iic), hU.map_eq, cond_volume_Ioo_zero_one,
    Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← Measure.map_apply (measurable_cdfQuantile _) measurableSet_Iic,
    map_cdfQuantile_restrict_Icc, Measure.map_apply (hY i₀) measurableSet_Iic]
  rfl

/-- A variable with the mean of a nonnegative variable and a smaller stop-loss transform at `0`
is nonnegative almost everywhere. -/
private theorem ae_nonneg_of_stopLoss_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (hmean : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P)
    (h0 : ∫ ω, max (f ω - 0) 0 ∂P ≤ ∫ ω, max (g ω - 0) 0 ∂P) : ∀ᵐ ω ∂P, 0 ≤ f ω := by
  have hgpos : ∫ ω, max (g ω - 0) 0 ∂P = ∫ ω, g ω ∂P :=
    integral_congr_ae (hg0.mono fun ω h => by simp [h])
  have hpt : ∀ x : ℝ, max (-x) 0 = max (x - 0) 0 - x := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_right (by linarith), sub_zero, max_eq_left h, sub_self]
    · rw [max_eq_left (by linarith), sub_zero, max_eq_right h, zero_sub]
  have hneg : ∫ ω, max (-f ω) 0 ∂P = ∫ ω, max (f ω - 0) 0 ∂P - ∫ ω, f ω ∂P := by
    have h1 : ∫ ω, (max (f ω - 0) 0 - f ω) ∂P = ∫ ω, max (f ω - 0) 0 ∂P - ∫ ω, f ω ∂P :=
      integral_sub (hf.sub (integrable_const 0)).pos_part hf
    rw [← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => hpt (f ω))
  have hint : Integrable (fun ω => max (-f ω) 0) P := hf.neg.pos_part
  have hzero : ∫ ω, max (-f ω) 0 ∂P = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun ω => le_max_right _ _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => le_max_right _ _) hint).1 hzero
  filter_upwards [hae] with ω hω
  have hω' : max (-f ω) 0 = 0 := hω
  linarith [le_max_left (-f ω) 0]

end

/-- **Comonotonic improvement of an allocation in the convex order (general form).** Let $P$ be an
atomless probability measure on $\Omega$ (`MeasureTheory.IsAtomless`: every measurable set of
positive measure contains a measurable subset of strictly smaller positive measure). Let $n$ be a
natural number, let $X_1, \dots, X_n$ be real random variables that are nonnegative almost
everywhere and lie in $L^2(P)$ (`MemLp` with exponent $2$, which includes almost everywhere strong
measurability), and let $S : \Omega \to \mathbb{R}$ satisfy $\sum_{i=1}^n X_i = S$ almost
everywhere; for $n = 0$ the sum is empty. Then there are $Y_1, \dots, Y_n : \Omega \to \mathbb{R}$
such that:

- each $Y_i$ is nonnegative almost everywhere and lies in $L^2(P)$;
- $\sum_{i=1}^n Y_i = S$ almost everywhere;
- for some random variable $U$ on $\Omega$ uniformly distributed on $(0, 1)$, the vector
  $(Y_1, \dots, Y_n)$ has the same joint distribution as $(F_1^{-1}(U), \dots, F_n^{-1}(U))$,
  where $F_i$ is the distribution function of $Y_i$ and
  $F_i^{-1}(u) = \inf \lbrace x \in \mathbb{R} : u \le F_i(x) \rbrace$; values of $u$ outside
  $(0, 1)$ are irrelevant to this joint distribution;
- for every $i$, $E[Y_i] = E[X_i]$ and $E[(Y_i - d)_+] \le E[(X_i - d)_+]$ for every $d \ge 0$.

The source also assumes that $S$ is nonnegative and square integrable; the statement without
these assumptions is derived here.

Source: [M. Denuit, J. Dhaene, M. Ghossoub and C. Y. Robert, *Comonotonicity and Pareto
optimality, with application to collaborative insurance* (Section 2.1 and (2.1), pp. 2–3;
Definition 2.1, p. 3; (2.2) and (2.4) in Section 2.4, pp. 3–4; Theorem 3.1,
p. 5)][denuit2025comonotonicity]. -/
public theorem comonotonicImprovement_of_isAtomless {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hP_atomless : IsAtomless P)
    {n : ℕ} {S : Ω → ℝ} {X : Fin n → Ω → ℝ}
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (hX_memLp : ∀ i, MemLp (X i) 2 P)
    (hX_sum : ∀ᵐ ω ∂P, ∑ i, X i ω = S ω) :
    ∃ Y : Fin n → Ω → ℝ,
      (∀ i, ∀ᵐ ω ∂P, 0 ≤ Y i ω) ∧
      (∀ i, MemLp (Y i) 2 P) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = S ω) ∧
      (∃ U : Ω → ℝ,
        MeasureTheory.pdf.IsUniform U (Set.Ioo (0 : ℝ) 1) P volume ∧
        IdentDistrib (fun ω i => Y i ω)
          (fun ω i => sInf {x : ℝ | U ω ≤ cdf (P.map (Y i)) x}) P P) ∧
      (∀ i, (∫ ω, Y i ω ∂P) = (∫ ω, X i ω ∂P) ∧
        ∀ d : ℝ, 0 ≤ d →
          (∫ ω, max (Y i ω - d) 0 ∂P) ≤ (∫ ω, max (X i ω - d) 0 ∂P)) := by
  have hS_memLp : MemLp S 2 P :=
    (memLp_finsetSum Finset.univ fun i _ => hX_memLp i).ae_eq hX_sum
  obtain ⟨U, hU⟩ := exists_isUniform P hP_atomless
  have hX'K : (WithLp.toLp 2 fun i => (hX_memLp i).toLp (X i) :
      PiLp 2 fun _ : Fin n => Lp ℝ 2 P) ∈ dominatedAllocations P (hS_memLp.toLp S) X := by
    refine ⟨?_, fun i => ⟨integral_congr_ae (hX_memLp i).coeFn_toLp, fun d _ => le_of_eq
      (integral_congr_ae ((hX_memLp i).coeFn_toLp.mono fun ω h => by simp only [h]))⟩⟩
    refine Lp.ext ?_
    have h2 : ∀ᵐ ω ∂P, ∀ i, ((hX_memLp i).toLp (X i)) ω = X i ω :=
      ae_all_iff.2 fun i => (hX_memLp i).coeFn_toLp
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (hX_memLp i).toLp (X i)), h2,
      hX_sum, hS_memLp.coeFn_toLp] with ω h1 h2 h3 h4
    rw [h1, Finset.sum_apply, h4, ← h3]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have hKcvx := convex_dominatedAllocations (hS_memLp.toLp S) X
  obtain ⟨v, hvK, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_, hX'K⟩
    (isClosed_dominatedAllocations (hS_memLp.toLp S) X).isComplete hKcvx 0
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hKcvx hvK).1 hvmin
  have hmeas : ∀ i, Measurable (v i) := fun i => (Lp.stronglyMeasurable (v i)).measurable
  refine ⟨fun i => v i, fun i => ?_, fun i => Lp.memLp (v i), ?_,
    ⟨U, hU, identDistrib_quantile (fun i => v i) hmeas (nested_of_variational hvK hvar) hU⟩,
    fun i => ⟨(hvK.2 i).1, fun d hd => (hvK.2 i).2 d hd⟩⟩
  · exact ae_nonneg_of_stopLoss_zero ((Lp.memLp (v i)).integrable one_le_two) (hX_nonneg i)
      (hvK.2 i).1 ((hvK.2 i).2 0 le_rfl)
  · have h2 : ⇑(∑ i, v i) = ⇑(hS_memLp.toLp S) :=
      congrArg (fun f : Lp ℝ 2 P => (f : Ω → ℝ)) hvK.1
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => v i), hS_memLp.coeFn_toLp]
      with ω h1 h3
    rw [← h3, ← h2, h1, Finset.sum_apply]

-- The proof uses neither `hS_nonneg` nor `hS_memLp`; the general theorem above omits both.
set_option linter.unusedVariables false in
/-- Every finite allocation of a nonnegative square-integrable aggregate on a nonatomic
probability space admits a comonotonic allocation of the same aggregate whose coordinates
are dominated by the original coordinates in convex order. Atomlessness means that every
measurable set of positive measure contains a measurable subset of strictly smaller positive
measure. Convex order means equal expectations and smaller expected positive-part excesses
at every nonnegative retention.
Comonotonicity means equality of the joint distribution with the vector of marginal
quantiles evaluated at one common uniform random variable on the same probability space.
The quantiles are generalized inverses of the marginal cumulative distribution functions;
values outside `(0, 1)` are irrelevant to the joint distribution.

Nonnegativity and allocation identities hold almost everywhere. `MemLp` includes almost
everywhere strong measurability. The family is indexed by `Fin n`, allowing `n = 0` with
an empty sum.

Source: M. Denuit, J. Dhaene, M. Ghossoub and C. Y. Robert,
[*Comonotonicity and Pareto optimality, with application to collaborative insurance*]
(https://doi.org/10.1016/j.insmatheco.2024.11.001),
Insurance: Mathematics and Economics 120:1–16 (2025), Sections 2.1 and 2.3,
Definition 2.1 and Theorem 3.1. -/
@[nolint unusedArguments]
public theorem comonotonicImprovement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hP_atomless : ∀ A : Set Ω, MeasurableSet A → 0 < P A →
      ∃ B ⊆ A, MeasurableSet B ∧ 0 < P B ∧ P B < P A)
    (n : ℕ) (S : Ω → ℝ) (X : Fin n → Ω → ℝ)
    (hS_nonneg : ∀ᵐ ω ∂P, 0 ≤ S ω) (hS_memLp : MemLp S 2 P)
    (hX_nonneg : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω)
    (hX_memLp : ∀ i, MemLp (X i) 2 P)
    (hX_sum : ∀ᵐ ω ∂P, ∑ i, X i ω = S ω) :
    ∃ Y : Fin n → Ω → ℝ,
      (∀ i, ∀ᵐ ω ∂P, 0 ≤ Y i ω) ∧
      (∀ i, MemLp (Y i) 2 P) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = S ω) ∧
      (∃ U : Ω → ℝ,
        MeasureTheory.pdf.IsUniform U (Set.Ioo (0 : ℝ) 1) P volume ∧
        IdentDistrib (fun ω i => Y i ω)
          (fun ω i => sInf {x : ℝ | U ω ≤ cdf (P.map (Y i)) x}) P P) ∧
      (∀ i, (∫ ω, Y i ω ∂P) = (∫ ω, X i ω ∂P) ∧
        ∀ d : ℝ, 0 ≤ d →
          (∫ ω, max (Y i ω - d) 0 ∂P) ≤ (∫ ω, max (X i ω - d) 0 ∂P)) :=
  comonotonicImprovement_of_isAtomless hP_atomless hX_nonneg hX_memLp hX_sum

end WantedExt.Economics.ComonotonicImprovement
