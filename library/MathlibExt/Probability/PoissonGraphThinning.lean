/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic

/-!
# Thinning a Poisson point process by marks under a graph

Let `η` be a Poisson point process on `ℝ × ℝ` whose intensity is Lebesgue measure on the box
`[0, T] × [0, Λ̄]`, with `T, Λ̄ ≥ 0` (`poissonPointProcess`), and let `Λ` be a measurable function
with `0 ≤ Λ ≤ Λ̄` on `[0, T]`. Read each point `(u, θ)` as a time `u` with a mark `θ`, and count the
points with `u ≤ t` whose mark lies under the graph of `Λ`:
`N_t = η {(u, θ) | u ≤ t, θ ≤ Λ(u)}`.

## Main results

* `countUnderGraph_inhomogeneousPoisson`: under these assumptions, `N_0 = 0` almost surely,
  almost every path `t ↦ N_t` is nondecreasing, `N` has independent increments, and for
  `0 ≤ s ≤ t ≤ T` the increment `N_t - N_s` has the Poisson law of mean `∫ₛᵗ Λ(u) du`. These are
  the properties of an inhomogeneous Poisson process with intensity `Λ` on `[0, T]` in the form
  of `ProbabilityTheory.IsPoissonProcess.timeChange`.

Conventions: counts are `⌊η(B)⌋` as natural numbers, which is `η(B)` on counting measures, and
increments use natural subtraction.
-/

public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathlibExt.Probability.PoissonPointProcess

variable {T Λbar : ℝ≥0} {Λ : ℝ → ℝ}

-- The points of `η` with time at most `t` and mark under the graph of `Λ`.
private def under (Λ : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ t ∧ p.2 ≤ Λ p.1}

-- The points with time in `(a, b]` and mark under the graph of `Λ`.
private def slab (Λ : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 ≤ b ∧ p.2 ≤ Λ p.1}

private theorem measurableSet_under (hΛ : Measurable Λ) (t : ℝ) : MeasurableSet (under Λ t) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd (hΛ.comp measurable_fst))

private theorem measurableSet_slab (hΛ : Measurable Λ) (a b : ℝ) :
    MeasurableSet (slab Λ a b) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd (hΛ.comp measurable_fst)))

private theorem under_eq_union {a b : ℝ} (hab : a ≤ b) :
    under Λ b = under Λ a ∪ slab Λ a b := by
  ext p
  simp only [under, slab, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt p.1 a with h | h
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨-, h1, h2⟩)
    · exact ⟨h1.trans hab, h2⟩
    · exact ⟨h1, h2⟩

private theorem disjoint_under_slab (a b : ℝ) : Disjoint (under Λ a) (slab Λ a b) := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, -⟩ ⟨h2, -⟩
  linarith

-- Up to time `0` the points under the graph lie on the line `u = 0`, which has measure zero.
private theorem volume_under_zero :
    (volume : Measure (ℝ × ℝ)) (under Λ 0 ∩ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Λbar)) = 0 := by
  refine measure_mono_null (t := ({0} : Set ℝ) ×ˢ (univ : Set ℝ)) ?_ ?_
  · rintro p ⟨⟨h1, -⟩, h2, -⟩
    exact ⟨le_antisymm h1 h2.1, mem_univ _⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

-- The intensity of the points with time in `(s, t] ⊆ [0, T]` under the graph is `∫ₛᵗ Λ`.
private theorem volume_slab (hΛ : Measurable Λ) (hΛ0 : ∀ u ∈ Icc (0 : ℝ) T, 0 ≤ Λ u)
    (hΛle : ∀ u ∈ Icc (0 : ℝ) T, Λ u ≤ Λbar) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) :
    (volume : Measure (ℝ × ℝ)) (slab Λ s t ∩ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Λbar)) =
      ENNReal.ofReal (∫ u in s..t, Λ u) := by
  have hmeas : MeasurableSet (slab Λ s t ∩ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Λbar)) :=
    (measurableSet_slab hΛ s t).inter (measurableSet_Icc.prod measurableSet_Icc)
  have hIoc : ∀ u ∈ Ioc s t, u ∈ Icc (0 : ℝ) T := fun u hu =>
    ⟨hs.trans hu.1.le, hu.2.trans htT⟩
  -- Each time slice is `[0, Λ(u)]` for `u ∈ (s, t]` and empty otherwise.
  have hslice : ∀ u : ℝ, volume (Prod.mk u ⁻¹'
      (slab Λ s t ∩ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Λbar))) =
        (Ioc s t).indicator (fun u => ENNReal.ofReal (Λ u)) u := by
    intro u
    by_cases hu : u ∈ Ioc s t
    · rw [indicator_of_mem hu]
      have hset : Prod.mk u ⁻¹' (slab Λ s t ∩ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Λbar)) =
          Icc 0 (Λ u) := by
        ext θ
        simp only [slab, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
        constructor
        · rintro ⟨⟨-, -, h⟩, -, h0, -⟩
          exact ⟨h0, h⟩
        · rintro ⟨h0, h⟩
          exact ⟨⟨hu.1, hu.2, h⟩, hIoc u hu, h0, h.trans (hΛle u (hIoc u hu))⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hu]
      have hset : Prod.mk u ⁻¹' (slab Λ s t ∩ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Λbar)) = ∅ :=
        eq_empty_iff_forall_notMem.2 fun θ hθ => hu ⟨hθ.1.1, hθ.1.2.1⟩
      rw [hset, measure_empty]
  have hint : IntegrableOn Λ (Ioc s t) volume := by
    refine Measure.integrableOn_of_bounded (M := Λbar) (by simp) hΛ.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΛ0 u (hIoc u hu))]
    exact hΛle u (hIoc u hu)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hst,
    ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu =>
        hΛ0 u (hIoc u hu)))]

section Counts

variable (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]

-- Almost surely the count of a measurable set is a natural number.
private theorem ae_eq_natCast {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ∀ᵐ η ∂poissonPointProcess μ, ∃ k : ℕ, η B = (k : ℝ≥0∞) := by
  have hrange : MeasurableSet (range (Nat.cast : ℕ → ℝ≥0∞)) := (countable_range _).measurableSet
  have h := map_apply_eq_poissonMeasure μ hB
  have hlaw : ∀ᵐ x ∂(poissonPointProcess μ).map (fun η => η B),
      x ∈ range (Nat.cast : ℕ → ℝ≥0∞) := by
    rw [h]
    exact (ae_map_iff measurable_from_nat.aemeasurable hrange).2
      (Filter.Eventually.of_forall fun k => mem_range_self k)
  have h2 := (ae_map_iff (Measure.measurable_coe hB).aemeasurable hrange).1 hlaw
  filter_upwards [h2] with η hη
  obtain ⟨k, hk⟩ := hη
  exact ⟨k, hk.symm⟩

-- The count `⌊η(B)⌋` of a measurable set has the Poisson law of mean `μ(B)`.
private theorem hasLaw_floor {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    HasLaw (fun η : Measure (ℝ × ℝ) => ⌊(η B).toReal⌋₊) (poissonMeasure (μ B).toNNReal)
      (poissonPointProcess μ) where
  aemeasurable := (Measure.measurable_coe hB).ennreal_toReal.nat_floor.aemeasurable
  map_eq := by
    have hg : Measurable fun x : ℝ≥0∞ => ⌊x.toReal⌋₊ := ENNReal.measurable_toReal.nat_floor
    have hcomp : (fun η : Measure (ℝ × ℝ) => ⌊(η B).toReal⌋₊) =
        (fun x : ℝ≥0∞ => ⌊x.toReal⌋₊) ∘ fun η => η B := rfl
    rw [hcomp, ← Measure.map_map hg (Measure.measurable_coe hB), map_apply_eq_poissonMeasure μ hB,
      Measure.map_map hg (by fun_prop)]
    convert Measure.map_id
    funext k
    simp

end Counts

/-- **Thinning a Poisson point process by marks under a graph.** Let $T, \bar\Lambda \ge 0$ and
let $\eta$ be distributed as the Poisson point process on $\mathbb{R}^2$ whose intensity is Lebesgue
measure on the box $[0, T] \times [0, \bar\Lambda]$, in its explicit mixed-binomial construction: a
Poisson number of points of mean $T \bar\Lambda$, placed independently and uniformly in the box.
Its counts on pairwise disjoint measurable sets are independent, and the count of a measurable set
$B$ has the Poisson law of mean the area of $B \cap [0, T] \times [0, \bar\Lambda]$. Read each
point $(u, \theta)$ of $\eta$ as a time $u$ with a mark $\theta$. Let $\Lambda$ be a measurable real
function with $0 \le \Lambda(u) \le \bar\Lambda$ for $u \in [0, T]$, and for $t \ge 0$ let
$N_t = \eta\{(u, \theta) : u \le t,\ \theta \le \Lambda(u)\}$ be the number of points up to time $t$
whose mark lies under the graph of $\Lambda$. Then:

1. $N_0 = 0$ almost surely, and almost every path $t \mapsto N_t$ is nondecreasing;
2. $N$ has independent increments: for all times $t_0 \le t_1 \le \dots \le t_n$ the increments
   $N_{t_1} - N_{t_0}, \dots, N_{t_n} - N_{t_{n-1}}$ are independent;
3. for $0 \le s \le t \le T$ the increment $N_t - N_s$ has the Poisson law of mean
   $\int_s^t \Lambda(u)\,du$.

So $N$ is an inhomogeneous Poisson process with intensity $\Lambda$ on $[0, T]$. The count of a set
is read as the natural number $\lfloor \eta(B) \rfloor$, which is $\eta(B)$ for a counting measure,
and increments use natural subtraction, which agrees with the true increment along nondecreasing
paths.

The page's Poisson random measure on $[0, T] \times \mathbb{R}_+$ with Lebesgue intensity is read
here as its restriction to $[0, T] \times [0, \bar\Lambda]$, on which the counts depend. This
reading is introduced here; requiring $\Lambda$ to be measurable is introduced here.

Source: as stated on the repository page [Exact thinning algorithm for individual-based population
models](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/thinning-simulation-of-individual-based-population-models/exact-thinning-algorithm-for-individual-based-population-models.md),
which credits [D. Giorgi, S. Kaakai and V. Lemaire, *Efficient simulation of individual-based
population models* (the thinning proposition)][giorgi2023efficient] (not read; unverified). -/
theorem countUnderGraph_inhomogeneousPoisson (T Λbar : ℝ≥0) {Λ : ℝ → ℝ} (hΛ : Measurable Λ)
    (hΛ0 : ∀ u ∈ Icc (0 : ℝ) T, 0 ≤ Λ u) (hΛle : ∀ u ∈ Icc (0 : ℝ) T, Λ u ≤ Λbar) :
    let P := poissonPointProcess
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) Λbar)))
    let N : ℝ≥0 → Measure (ℝ × ℝ) → ℕ := fun t η =>
      ⌊(η {p : ℝ × ℝ | p.1 ≤ t ∧ p.2 ≤ Λ p.1}).toReal⌋₊
    (∀ᵐ η ∂P, N 0 η = 0) ∧ (∀ᵐ η ∂P, Monotone fun t => N t η) ∧ HasIndepIncrements N P ∧
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        HasLaw (fun η => N t η - N s η) (poissonMeasure (∫ u in (s : ℝ)..t, Λ u).toNNReal) P := by
  intro P N
  set μ := (volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) Λbar)) with hμ
  -- The intensity is Lebesgue measure restricted to the box.
  have hμbox : μ = volume.restrict (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Λbar) := by
    rw [hμ, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hN : ∀ t η, N t η = ⌊(η (under Λ t)).toReal⌋₊ := fun _ _ => rfl
  -- Almost surely `η` has finite total mass.
  have hfin : ∀ᵐ η ∂P, η univ ≠ ∞ := by
    filter_upwards [ae_eq_natCast μ MeasurableSet.univ] with η ⟨k, hk⟩
    rw [hk]
    exact ENNReal.natCast_ne_top k
  -- Almost surely each increment is the count of a slab.
  have hinc : ∀ a b : ℝ≥0, a ≤ b →
      ∀ᵐ η ∂P, N b η - N a η = ⌊(η (slab Λ a b)).toReal⌋₊ := by
    intro a b hab
    filter_upwards [ae_eq_natCast μ (measurableSet_under hΛ a),
      ae_eq_natCast μ (measurableSet_slab hΛ a b)] with η ⟨k, hk⟩ ⟨l, hl⟩
    rw [hN, hN, under_eq_union (NNReal.coe_le_coe.2 hab),
      measure_union (disjoint_under_slab _ _) (measurableSet_slab hΛ a b), hk, hl,
      ← Nat.cast_add]
    simp only [ENNReal.toReal_natCast, Nat.floor_natCast]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `N_0 = 0`: by Campbell's formula the mean count up to time `0` is the area of a segment.
    have hR := measurableSet_under hΛ 0
    have hE : ∫⁻ η, η (under Λ 0) ∂P = 0 := by
      have h := lintegral_lintegral μ (measurable_one.indicator hR)
      simp only [lintegral_indicator_one hR] at h
      rw [h, hμbox, Measure.restrict_apply hR, volume_under_zero]
    filter_upwards [(lintegral_eq_zero_iff (Measure.measurable_coe hR)).1 hE] with η hη
    have h0 : η (under Λ 0) = 0 := hη
    rw [hN, NNReal.coe_zero, h0, ENNReal.toReal_zero, Nat.floor_zero]
  · -- Monotone paths: the sets under the graph increase with `t`.
    filter_upwards [hfin] with η hη
    intro s t hst
    refine Nat.floor_mono (ENNReal.toReal_mono (measure_ne_top_of_subset (subset_univ _) hη)
      (measure_mono fun p hp => ⟨hp.1.trans (NNReal.coe_le_coe.2 hst), hp.2⟩))
  · -- Independent increments: the slabs of consecutive intervals are disjoint.
    intro n t ht
    set D : Fin n → Set (ℝ × ℝ) := fun i => slab Λ (t i.castSucc) (t i.succ)
    have hD : ∀ i, MeasurableSet (D i) := fun i => measurableSet_slab hΛ _ _
    have hdisj : Pairwise (Function.onFun Disjoint D) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [Function.onFun, Set.disjoint_left]
        rintro p ⟨-, hp, -⟩ ⟨hq, -, -⟩
        have := NNReal.coe_le_coe.2 (ht (Fin.succ_le_castSucc_iff.2 h))
        linarith
      · rw [Function.onFun, Set.disjoint_left]
        rintro p ⟨hp, -, -⟩ ⟨-, hq, -⟩
        have := NNReal.coe_le_coe.2 (ht (Fin.succ_le_castSucc_iff.2 h))
        linarith
    have hcounts : iIndepFun (fun i (η : Measure (ℝ × ℝ)) => η (D i)) P := by
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (Measure.measurable_coe (hD i)).aemeasurable),
        map_apply_pi μ D hD hdisj]
      congr 1
      funext i
      exact (map_apply_eq_poissonMeasure μ (hD i)).symm
    have hfloor := hcounts.comp (fun _ (x : ℝ≥0∞) => ⌊x.toReal⌋₊)
      (fun _ => ENNReal.measurable_toReal.nat_floor)
    refine iIndepFun_congr ?_ |>.1 hfloor
    intro i
    filter_upwards [hinc (t i.castSucc) (t i.succ) (ht (Fin.castSucc_le_succ i))] with η hη
    exact hη.symm
  · -- The law of an increment.
    intro s t hst htT
    have hlaw := hasLaw_floor μ (measurableSet_slab hΛ s t)
    have hval : (μ (slab Λ s t)).toNNReal = (∫ u in (s : ℝ)..t, Λ u).toNNReal := by
      rw [hμbox, Measure.restrict_apply (measurableSet_slab hΛ s t),
        volume_slab hΛ hΛ0 hΛle (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hst)
          (NNReal.coe_le_coe.2 htT)]
      rfl
    rw [hval] at hlaw
    exact hlaw.congr (hinc s t hst)

end MathlibExt.Probability.PoissonPointProcess
