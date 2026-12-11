/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathlibExt.InformationTheory.DobrushinContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.DownstreamDisjointness
public import Domains.Biology.Phylogenetics.BigBang.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The big bang criterion for ancestral-state reconstruction

`LineageTree.reconstructible_iff_bigBang` characterizes reconstruction from increasingly
many tips of a bounded nested tree. A finite cut gives a common positive-mass part of two
root-conditioned laws that remains common after downstream randomization. In the opposite
direction, selecting one tip per distinct early lineage makes the variance of the corrected
score average tend to zero. The functions used by the estimator do not know the root.

An affine-corrected mean of transformed leaf states need not belong to the range
of the transformation. A measurable approximate nearest point suffices even when
there is no nearest point. Bounded Brownian motion gives a finite-sample example.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators NNReal

namespace Phylogenetics.AncestralState

/-- Given a nonempty measurable state space `S`, any score `φ : S → ℝ`, and a grid width
`δ > 0`, there is a Borel-measurable decoder `d : ℝ → S`. For every input `x` and state
`ρ`, its transformed error is at most `2 dist(x, φ(ρ)) + 3δ`. No closedness of the range
or measurability of the score is required. The decoder chooses an approximate nearest
score at the left endpoint of each grid cell.

Sources: Derived here for the inverse-domain step of Vu et al., *When can we reconstruct the
ancestral state? Beyond Brownian motion*, Theorem 3.3, doi:10.1007/s00285-023-01922-8. -/
theorem exists_measurable_score_decoder {S : Type*} [MeasurableSpace S] [Nonempty S]
    (φ : S → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ → S, Measurable d ∧ ∀ x ρ, dist (φ (d x)) (φ ρ) ≤ 2 * dist x (φ ρ) + 3 * δ := by
  classical
  have hpoint (j : ℤ) : ∃ a, dist ((j : ℝ) * δ) (φ a) <
      Metric.infDist ((j : ℝ) * δ) (range φ) + δ := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (Metric.infDist_lt_iff (Set.range_nonempty φ)).mp
      (lt_add_of_pos_right (Metric.infDist ((j : ℝ) * δ) (range φ)) hδ)
    exact ⟨a, ha⟩
  choose g hg using hpoint
  refine ⟨fun x ↦ g ⌊x / δ⌋, (measurable_of_countable g).comp
    (Int.measurable_floor.comp (measurable_id.div_const δ)), ?_⟩
  intro x ρ
  let j := ⌊x / δ⌋
  let q := (j : ℝ) * δ
  have hq : q ≤ x := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
  have hx : x < q + δ := by
    simpa [q, add_mul] using (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  have hdist : dist q x < δ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq)]; linarith
  have hnear := hg j
  have hbest : Metric.infDist q (range φ) ≤ dist q (φ ρ) :=
    Metric.infDist_le_dist_of_mem (Set.mem_range_self ρ)
  change dist q (φ (g j)) < _ at hnear
  change dist (φ (g j)) (φ ρ) ≤ _
  linarith [dist_triangle (φ (g j)) q (φ ρ), dist_triangle q x (φ ρ), dist_comm (φ (g j)) q]

/-- For a metric trait space `S`, a topological embedding `φ : S → ℝ`, a measure `μ` on
`Ω`, and real statistics `X n` converging in `μ`-measure to `φ ρ`, decoding preserves
consistency. Assume for every `n` and **every real input `x`** that
`dist(φ(d n x), φ ρ) ≤ 2 dist(x, φ ρ) + e n`, with deterministic real errors `e n → 0`.

Sources: Derived here for the continuous inverse in Vu et al., Theorem 3.3,
doi:10.1007/s00285-023-01922-8. -/
theorem tendstoInMeasure_score_decoder {S Ω : Type*} [MetricSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} {φ : S → ℝ} (hφ : Topology.IsEmbedding φ) {ρ : S} {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ φ ρ)) {d : ℕ → ℝ → S} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ n x, dist (φ (d n x)) (φ ρ) ≤ 2 * dist x (φ ρ) + e n) :
    TendstoInMeasure μ (fun n ω ↦ d n (X n ω)) atTop (fun _ ↦ ρ) := by
  rw [tendstoInMeasure_iff_dist] at hX ⊢
  intro ε hε
  have ho := hφ.isInducing.nhds_eq_comap (x := ρ)
  have hb : Metric.ball ρ ε ∈ comap φ (𝓝 (φ ρ)) := by rw [← ho]; exact Metric.ball_mem_nhds _ hε
  obtain ⟨U, hU, hsub⟩ := hb
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hl := hX (r / 4) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ ↦ zero_le
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < r / 2 by positivity))] with n hn
  apply measure_mono
  intro ω hω
  change ε ≤ dist (d n (X n ω)) ρ at hω
  change r / 4 ≤ dist (X n ω) (φ ρ)
  by_contra! h
  have hlt : dist (φ (d n (X n ω))) (φ ρ) < r := by
    change e n < r / 2 at hn
    linarith [hd n (X n ω)]
  exact hω.not_gt (Metric.mem_ball.mp (hsub (hrU hlt)))

/-- For unit-variance Brownian motion reflected at `0` and `1`, the cosine-score multiplier
`exp(-π²t/2)` is `1/2` at branch length `t = 2 log(2)/π²`.

Sources: Vu et al., Theorem 4.3, doi:10.1007/s00285-023-01922-8; substitution derived here. -/
theorem boundedBrownian_multiplier_half :
    Real.exp (-(Real.pi ^ 2 * (2 * Real.log 2 / Real.pi ^ 2)) / 2) = 1 / 2 := by
  rw [show -(Real.pi ^ 2 * (2 * Real.log 2 / Real.pi ^ 2)) / 2 = -Real.log 2 by
    field_simp [Real.pi_ne_zero], Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The image of `[0,1]` under the bounded Brownian trait score `y ↦ cos(πy)` is exactly
`[-1,1]`. On this interval an inverse is `x ↦ arccos(x)/π`.

Sources: Vu et al., Section 4.3, doi:10.1007/s00285-023-01922-8; image computed here. -/
theorem boundedBrownian_cosine_image :
    (fun y : ℝ ↦ Real.cos (Real.pi * y)) '' Icc 0 1 = Icc (-1 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · intro hx
    refine ⟨Real.arccos x / Real.pi, ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩, ?_⟩
    change Real.cos (Real.pi * (Real.arccos x / Real.pi)) = x
    rw [show Real.pi * (Real.arccos x / Real.pi) = Real.arccos x by field_simp,
      Real.cos_arccos hx.1 hx.2]

/-- For a nonempty sample of `k+1` leaf states in `[0,1/3)`, the arithmetic mean of their
corrected bounded Brownian scores `cos(πy)/(1/2)` is strictly greater than one. Thus it is
outside the cosine score's range on `[0,1]`.

Sources: Derived here from the score in Vu et al., Theorems 3.3 and 4.3,
doi:10.1007/s00285-023-01922-8. -/
theorem one_lt_boundedBrownian_correctedMean {k : ℕ} (y : Fin (k + 1) → ℝ)
    (hy : ∀ i, y i ∈ Ico 0 (1 / 3 : ℝ)) :
    1 < (∑ i, Real.cos (Real.pi * y i) / (1 / 2)) / (k + 1 : ℕ) := by
  have hterm (i) : 1 < Real.cos (Real.pi * y i) / (1 / 2) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hy i).1)
      (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos])
      (show Real.pi * y i < Real.pi / 3 by nlinarith [mul_lt_mul_of_pos_left (hy i).2 Real.pi_pos])
    rw [Real.cos_pi_div_three] at h
    linarith
  apply (lt_div_iff₀ (by positivity)).mpr
  have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (k + 1))))
    Finset.univ_nonempty (fun i _ ↦ hterm i)
  simpa using h

/-- Fix any `k+1`-leaf star rooted at zero with independent unit-variance Brownian branches
of length `t = 2 log(2)/π²`. Fold each independent `N(0,t)` endpoint `x` to the reflecting
interval `[0,1]` by `y = arccos(cos(πx))/π`. With strictly positive probability, the mean
of the corrected scores `cos(πy)/(1/2)` is outside `[-1,1]`, the image of the score. Thus
the inverse on its image cannot be applied almost surely to this unmodified statistic.

Sources: Derived here using the method-of-images marginal law and score of Vu et al.,
Theorem 4.3, and the estimator in their proof of Theorem 3.3, doi:10.1007/s00285-023-01922-8. -/
theorem boundedBrownian_positiveProbability_outside (k : ℕ) :
    let t := 2 * Real.log 2 / Real.pi ^ 2
    let law := gaussianReal 0 t.toNNReal
    let fold := fun x : ℝ ↦ Real.arccos (Real.cos (Real.pi * x)) / Real.pi
    0 < Measure.pi (fun _ : Fin (k + 1) ↦ law)
      {x | (∑ i, Real.cos (Real.pi * fold (x i)) / (1 / 2)) / (k + 1 : ℕ) ∉ Icc (-1 : ℝ) 1} := by
  dsimp only
  let t := 2 * Real.log 2 / Real.pi ^ 2
  let law := gaussianReal 0 t.toNNReal
  have ht : 0 < t := div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)
  have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let U := Ioo (0 : ℝ) (1 / 3)
  have hu : law U ≠ 0 := by
    intro h
    have hvU := gaussianReal_absolutelyContinuous' 0 hv h
    have hpos : 0 < (volume : Measure ℝ) U := isOpen_Ioo.measure_pos _ ⟨1/6, by norm_num [U]⟩
    exact hpos.ne' hvU
  have hc : 0 < Measure.pi (fun _ : Fin (k+1) ↦ law) (univ.pi (fun _ ↦ U)) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hu)
  refine hc.trans_le (measure_mono ?_)
  intro x hx hmem
  have hxi (i) : x i ∈ U := hx i (mem_univ _)
  have heq (i) : Real.arccos (Real.cos (Real.pi * x i)) / Real.pi = x i := by
    rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le (hxi i).1.le)
      (by nlinarith [mul_lt_mul_of_pos_left (show x i < 1 by linarith [(hxi i).2]) Real.pi_pos])]
    field_simp
  simp only [heq] at hmem
  have hgt := one_lt_boundedBrownian_correctedMean x fun i ↦ ⟨(hxi i).1.le, (hxi i).2⟩
  exact hgt.not_ge hmem.2

open scoped ProbabilityTheory ENNReal

/-- A bounded nested rooted phylogeny in lineage coordinates. Tree `n` contains the first `n`
leaves. `path i s` is the point on lineage `i` at depth `min s (height i)` and is the leaf
itself past its tip. A leaf splits from itself at its tip. Distinct lineages agree through
their last common depth `split i j`, nonnegative and strictly below both tips. Heights are
bounded by `H`.

Sources: Vu et al., Section 2 and Definition 2.1, doi:10.1007/s00285-023-01922-8. -/
structure LineageTree (V : Type*) where
  /-- The height of every tip is at most `H`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  H : ℝ
  /-- The root-to-tip distance of each numbered leaf.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  height : ℕ → ℝ
  /-- The last common depth of two lineages, equal to tip depth on the diagonal.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  split : ℕ → ℕ → ℝ
  /-- The point on lineage `i` reached by time `s`, stopped at that leaf.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  path : ℕ → ℝ → V
  /-- Distance of a path point from the root.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  depth : V → ℝ
  /-- Every leaf has strictly positive root-to-tip distance.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  height_pos : ∀ i, 0 < height i
  /-- Every leaf lies at depth at most the common bound `H`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  height_le : ∀ i, height i ≤ H
  /-- The last common depth of any two leaves is nonnegative.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  split_nonneg : ∀ i j, 0 ≤ split i j
  /-- The last common point of a leaf with itself is its tip.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  split_self : ∀ i, split i i = height i
  /-- The last common depth is unchanged on swapping the two leaves.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  split_comm : ∀ i j, split i j = split j i
  /-- Distinct leaves diverge strictly before the first tip.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  split_lt : ∀ {i j}, i ≠ j → split i j < height i
  /-- At nonnegative time `s`, a truncated lineage has depth `min s (height i)`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  depth_path : ∀ i s, 0 ≤ s → depth (path i s) = min s (height i)
  /-- Past its tip height the lineage stays at that tip.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  stopped : ∀ i s, height i ≤ s → path i s = path i (height i)
  /-- At nonnegative time, distinct lineages agree exactly up to their last common depth.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  same_path : ∀ {i j}, i ≠ j → ∀ s, 0 ≤ s → (path i s = path j s ↔ s ≤ split i j)

variable {V S Ω : Type*}

/-- In a nested lineage tree, the big bang condition means that, at each fixed positive
cut depth `s`, the number of distinct truncated endpoints among the first `n` leaves tends
to infinity as `n → ∞`. A leaf shorter than `s` counts as its own truncated endpoint.

Sources: Vu et al., Definition 2.1, doi:10.1007/s00285-023-01922-8. -/
noncomputable def LineageTree.BigBang (T : LineageTree V) : Prop := by
  classical
  exact ∀ s : ℝ, 0 < s → Tendsto
    (fun n ↦ ((Finset.range n).image (fun i ↦ T.path i s)).card) atTop atTop

private theorem cut_growth_iff (f : ℕ → V) [DecidableEq V] :
    Tendsto (fun n ↦ ((Finset.range n).image f).card) atTop atTop ↔ (range f).Infinite := by
  classical
  constructor
  · intro h hf
    obtain ⟨n, hn⟩ := ((tendsto_atTop.1 h) (hf.toFinset.card + 1)).exists
    have hle : (Finset.image f (Finset.range n)).card ≤ hf.toFinset.card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hf.mem_toFinset.mpr (mem_range_self _)
    omega
  · intro h
    rw [tendsto_atTop]
    intro k
    obtain ⟨a, ha, hk⟩ := h.exists_subset_card_eq k
    let pick (v : V) : ℕ := if hv : v ∈ range f then hv.choose else 0
    have hp {v} (hv : v ∈ a) : f (pick v) = v := by
      have hvf : v ∈ range f := ha hv
      simpa only [pick, dite_eq_left hvf] using hvf.choose_spec
    obtain ⟨N, hN⟩ := (a.image pick).exists_nat_subset_range
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← hk]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_image.mpr ⟨pick v, Finset.range_mono hn (hN (Finset.mem_image_of_mem _ hv)),
      hp hv⟩

/-- For a bounded nested lineage tree, the big bang condition holds exactly when infinitely
many distinct lineages are represented at each fixed positive cut depth in the full sequence.

Sources: Vu et al., Definition 2.1, doi:10.1007/s00285-023-01922-8; reformulation derived here. -/
theorem LineageTree.bigBang_iff_infinite_cut (T : LineageTree V) :
    T.BigBang ↔ ∀ s : ℝ, 0 < s → (range (fun i ↦ T.path i s)).Infinite := by
  classical
  exact ⟨fun h s hs ↦ (cut_growth_iff _).mp (h s hs),
    fun h s hs ↦ (cut_growth_iff _).mpr (h s hs)⟩

/-- For a nested lineage tree, root-indexed laws `P` on a common sample space and observed
node states `Y`, a consistent reconstruction is one measurable function of the first `n`
leaf states for each `n`. Under each root `ρ` its output must converge in measure to `ρ`;
the same functions are used for all roots. The sample at `n = 0` is immaterial.

Sources: Vu et al., Section 2 and Definition 3.1, doi:10.1007/s00285-023-01922-8. -/
def LineageTree.Reconstructible [MeasurableSpace Ω] [MeasurableSpace S] [MetricSpace S]
    (T : LineageTree V) (P : S → Measure Ω) (Y : V → Ω → S) : Prop :=
  ∃ d : (n : ℕ) → (Fin n → S) → S, (∀ n, Measurable (d n)) ∧ ∀ ρ,
    TendstoInMeasure (P ρ) (fun n ω ↦ d n (fun i ↦ Y (T.path i (T.height i)) ω)) atTop
      (fun _ ↦ ρ)

/-- At each positive depth with finitely many truncated endpoints in the nested tree,
two distinct root states give cut-state laws with densities `f,g` relative to the same
measure and strictly positive common mass `∫ min(f,g)`. At each sample size, the leaf laws
are obtained from these cut-state laws by a Markov kernel independent of the root.

Sources: Vu et al., condition (A2) interpreted via Eq. (3.1), and the Markov screening in
Theorem 3.2, doi:10.1007/s00285-023-01922-8. -/
def LineageTree.OverlappingScreenedCuts [MeasurableSpace Ω] [MeasurableSpace S]
    (T : LineageTree V) (P : S → Measure Ω) (Y : V → Ω → S) : Prop :=
  ∀ s : ℝ, 0 < s → (range (fun i ↦ T.path i s)).Finite →
      let C := range (fun i ↦ T.path i s)
      let Q := fun ρ ↦ (P ρ).map (fun ω (v : C) ↦ Y v ω)
      (∃ (a b : S) (base : Measure (C → S)) (f g : (C → S) → ℝ≥0∞),
        a ≠ b ∧ Q a = base.withDensity f ∧ Q b = base.withDensity g ∧
        0 < ∫⁻ z, min (f z) (g z) ∂base) ∧
        ∀ n, ∃ K : Kernel (C → S) (Fin n → S), IsMarkovKernel K ∧ ∀ ρ,
          (P ρ).map (fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω) = K ∘ₘ Q ρ

/-- When the big bang condition fails for a nested lineage tree, assume that each node-state
map is measurable, the root-conditioned laws are probability measures, and finite cuts satisfy
`OverlappingScreenedCuts`: positive common density mass for two distinct roots and
root-independent downstream Markov screening at each sample size. Then there are a positive
cut depth, a fixed pair of distinct roots, and a single `C₀ < 1` such that leaf total
variation at **every** sample size is at most the full finite cut total variation, itself
at most `C₀`. Eventually the actual sample cut has the same bound and dominates leaf TV.
The distances displayed here divide Mathlib's `tvDist` by two (probability normalization).

Sources: Vu et al., *When can we reconstruct the ancestral state? Beyond Brownian motion*,
Theorem 3.2 and Eqs. (3.1)–(3.2), doi:10.1007/s00285-023-01922-8. -/
theorem LineageTree.exists_uniform_leaf_tv_bound_of_not_bigBang
    [MeasurableSpace Ω] [MeasurableSpace S] (T : LineageTree V) (P : S → Measure Ω)
    [∀ ρ, IsProbabilityMeasure (P ρ)] (Y : V → Ω → S) (hY : ∀ v, Measurable (Y v))
    (hc : T.OverlappingScreenedCuts P Y) (hbang : ¬ T.BigBang) :
    ∃ s : ℝ, 0 < s ∧ (range (fun i ↦ T.path i s)).Finite ∧
      let C := range (fun i ↦ T.path i s)
      let cut := fun (B : Set V) ρ ↦ (P ρ).map (fun ω (v : B) ↦ Y v ω)
      let leaf := fun n ρ ↦ (P ρ).map (fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω)
      ∃ (a b : S) (C₀ : ℝ), a ≠ b ∧ C₀ < 1 ∧ tvDist (cut C a) (cut C b) / 2 ≤ C₀ ∧
        (∀ n, tvDist (leaf n a) (leaf n b) / 2 ≤ tvDist (cut C a) (cut C b) / 2) ∧
        ∀ᶠ n in atTop, let B := range (fun i : Fin n ↦ T.path i s)
          B = C ∧ tvDist (leaf n a) (leaf n b) / 2 ≤ tvDist (cut B a) (cut B b) / 2 ∧
            tvDist (cut B a) (cut B b) / 2 ≤ C₀ := by
  classical
  rw [T.bigBang_iff_infinite_cut] at hbang
  push Not at hbang
  obtain ⟨s, hs, hfin⟩ := hbang
  let C := range (fun i ↦ T.path i s)
  let Q := fun ρ ↦ (P ρ).map (fun ω (v : C) ↦ Y v ω)
  let leaf := fun n ρ ↦ (P ρ).map (fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω)
  obtain ⟨⟨a, b, base, f, g, hab, ha, hb, hmass⟩, hK⟩ := hc s hs hfin
  change Q a = _ at ha
  change Q b = _ at hb
  have hqm : Measurable (fun ω (v : C) ↦ Y v ω) := Measurable.of_eval fun v ↦ hY v
  have (ρ : S) : IsProbabilityMeasure (Q ρ) := (Measure.isProbabilityMeasure_map_iff
    hqm.aemeasurable).mpr inferInstance
  let ν := base.withDensity (fun z ↦ min (f z) (g z))
  have hμ : ν ≤ Q a := ha ▸ withDensity_mono (ae_of_all _ fun _ ↦ min_le_left _ _)
  have hν : ν ≤ Q b := hb ▸ withDensity_mono (ae_of_all _ fun _ ↦ min_le_right _ _)
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (Q a) hμ
  have hpos : 0 < ν univ := by simpa [ν, withDensity_apply] using hmass
  have hp : 0 < ν.real univ := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hcut : tvDist (Q a) (Q b) / 2 ≤ 1 - ν.real univ := by
    have h := tvDist_triangle (Q a) ν (Q b)
    rw [tvDist_of_ge hμ, tvDist_of_le hν, probReal_univ (μ := Q a), probReal_univ (μ := Q b)] at h
    linarith
  have contract (n : ℕ) : tvDist (leaf n a) (leaf n b) / 2 ≤ tvDist (Q a) (Q b) / 2 := by
    obtain ⟨K, hmk, hk⟩ := hK n
    change ∀ ρ, leaf n ρ = K ∘ₘ Q ρ at hk
    rw [hk a, hk b,
      MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist,
      MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist]
    linarith [MathlibExt.InformationTheory.DobrushinContraction.totalVariationDist_comp_le_self
      K (Q a) (Q b)]
  refine ⟨s, hs, hfin, a, b, 1 - ν.real univ, hab, by linarith, hcut, contract, ?_⟩
  have : Finite C := hfin.to_subtype
  have eventuallySeen (v : C) :
      ∀ᶠ n : ℕ in atTop, v.val ∈ range (fun i : Fin n ↦ T.path i s) := by
    obtain ⟨i, hi⟩ := v.property
    filter_upwards [eventually_gt_atTop i] with n hn
    exact ⟨⟨i, hn⟩, hi⟩
  filter_upwards [eventually_all.mpr eventuallySeen] with n hn
  have he : range (fun i : Fin n ↦ T.path i s) = C := by
    apply Subset.antisymm
    · rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
    · intro v hv; exact hn ⟨v, hv⟩
  dsimp only
  rw [he]
  exact ⟨rfl, contract n, hcut⟩

/-- On a nested tree, assume that whenever the union of the cut endpoints at a positive
height is finite, its joint state laws for two distinct roots are not mutually singular.
Assume also that at every such cut the first `n` leaf states are obtained from the cut states
by a Markov kernel independent of the root. For probability laws `P` and measurable node
states `Y` in a metric Borel state space, the existence of a consistent estimator then
implies the big bang condition. Nonsingularity is the positive common-density-mass
interpretation of overlap in (A2); intersecting topological supports alone do not express it.

Sources: Vu et al., Theorem 3.2 and formula (3.1), doi:10.1007/s00285-023-01922-8. -/
theorem LineageTree.bigBang_of_reconstructible [MeasurableSpace Ω] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (T : LineageTree V) (P : S → Measure Ω)
    [∀ ρ, IsProbabilityMeasure (P ρ)] (Y : V → Ω → S) (hY : ∀ v, Measurable (Y v))
    (hcut : ∀ s : ℝ, 0 < s → (range (fun i ↦ T.path i s)).Finite →
      let C := range (fun i ↦ T.path i s)
      let Q := fun ρ ↦ (P ρ).map (fun ω (v : C) ↦ Y v ω)
      (∃ a b : S, a ≠ b ∧ ¬ (Q a).MutuallySingular (Q b)) ∧
        ∀ n, ∃ K : Kernel (C → S) (Fin n → S), IsMarkovKernel K ∧ ∀ ρ,
          (P ρ).map (fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω) = K ∘ₘ Q ρ)
    (h : T.Reconstructible P Y) : T.BigBang := by
  classical
  obtain ⟨d, hd, hlim⟩ := h
  intro s hs
  apply (cut_growth_iff _).mpr
  intro hfin
  obtain ⟨⟨a, b, hab, hns⟩, hK⟩ := hcut s hs hfin
  let C := range (fun i ↦ T.path i s)
  let Q := fun ρ ↦ (P ρ).map (fun ω (v : C) ↦ Y v ω)
  have hqm : Measurable (fun ω (v : C) ↦ Y v ω) := Measurable.of_eval fun v ↦ hY v
  have (ρ : S) : IsProbabilityMeasure (Q ρ) := ⟨by simp [Q, Measure.map_apply hqm]⟩
  let ν := Q a ⊓ Q b
  have hn : ν ≠ 0 := fun he ↦ hns (Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr he))
  let ε := dist a b / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hab)
  let err (ρ : S) (n : ℕ) := {z : Fin n → S | ε ≤ dist (d n z) ρ}
  have hme (ρ : S) (n : ℕ) : MeasurableSet (err ρ n) := measurableSet_le measurable_const
    ((continuous_id.dist continuous_const).measurable.comp (hd n))
  let leaf (n : ℕ) := fun ω (i : Fin n) ↦ Y (T.path i (T.height i)) ω
  have hm (n : ℕ) : Measurable (leaf n) := Measurable.of_eval fun i ↦ hY _
  have bound (n : ℕ) : ν univ ≤ P a (leaf n ⁻¹' err a n) + P b (leaf n ⁻¹' err b n) := by
    obtain ⟨K, hK₁, hmap⟩ := hK n
    have dom (ρ : S) (hle : ν ≤ Q ρ) :
        (K ∘ₘ ν) (err ρ n) ≤ P ρ (leaf n ⁻¹' err ρ n) := by
      rw [← Measure.map_apply (hm n) (hme ρ n), hmap,
        Measure.bind_apply (hme ρ n) K.aemeasurable, Measure.bind_apply (hme ρ n) K.aemeasurable]
      exact lintegral_mono' hle (fun _ ↦ le_rfl)
    have cover : univ ⊆ err a n ∪ err b n := by
      intro z _
      by_contra hz
      have ha : dist (d n z) a < ε := lt_of_not_ge (fun h ↦ hz (Or.inl h))
      have hb : dist (d n z) b < ε := lt_of_not_ge (fun h ↦ hz (Or.inr h))
      dsimp [ε] at ha hb
      linarith [dist_triangle a (d n z) b, dist_comm a (d n z)]
    calc
      ν univ = (K ∘ₘ ν) univ := by simp [Measure.bind_apply MeasurableSet.univ K.aemeasurable]
      _ ≤ (K ∘ₘ ν) (err a n ∪ err b n) := measure_mono cover
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (dom a inf_le_left) (dom b inf_le_right))
  have herr (ρ : S) : Tendsto (fun n ↦ P ρ (leaf n ⁻¹' err ρ n)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (hlim ρ) ε hε
  have hzero : ν univ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using (herr a).add (herr b)) bound
  exact hn (Measure.measure_univ_eq_zero.mp (le_antisymm hzero zero_le))

private theorem reconstructible_of_samples [MeasurableSpace Ω] [MetricSpace S]
    [MeasurableSpace S] [Nonempty S] (T : LineageTree V) (P : S → Measure Ω) (Y : V → Ω → S)
    (a : (k : ℕ) → Fin (k + 1) → ℕ) (g : (k : ℕ) → (Fin (k + 1) → S) → S)
    (hg : ∀ k, Measurable (g k)) (h : ∀ ρ, TendstoInMeasure (P ρ)
      (fun k ω ↦ g k (fun i ↦ Y (T.path (a k i) (T.height (a k i))) ω)) atTop (fun _ ↦ ρ)) :
    T.Reconstructible P Y := by
  classical
  let ok n k := ∀ i, a k i < n
  let k n := Nat.findGreatest (ok n) n
  have hor (j : ℕ) : ∀ᶠ n in atTop, ok n j := by
    rw [show (fun n ↦ ok n j) = (fun n ↦ ∀ i, a j i < n) by rfl]
    exact eventually_all.mpr fun i ↦ eventually_gt_atTop _
  have hk : Tendsto k atTop atTop := tendsto_atTop.mpr fun j ↦ by
    filter_upwards [hor j, eventually_ge_atTop j] with n hn hj
    exact Nat.le_findGreatest hj hn
  have hok : ∀ᶠ n in atTop, ok n (k n) := (hor 0).mono fun _ hn ↦
    Nat.findGreatest_spec (Nat.zero_le _) hn
  let select (n : ℕ) (z : Fin n → S) (i : Fin (k n + 1)) : S :=
    if hi : a (k n) i < n then z ⟨_, hi⟩ else Classical.arbitrary S
  refine ⟨fun n z ↦ g (k n) (select n z), fun n ↦ (hg _).comp (Measurable.of_eval fun i ↦ ?_), ?_⟩
  · by_cases hi : a (k n) i < n
    · simpa only [select, dite_eq_left hi] using (measurable_pi_apply (⟨a (k n) i, hi⟩ : Fin n))
    · simp only [select, dite_eq_right hi]; exact measurable_const
  · intro ρ
    apply ((h ρ).comp hk).congr' _ EventuallyEq.rfl
    filter_upwards [hok] with n hn
    exact ae_of_all _ fun ω ↦ by
      apply congrArg (g (k n))
      funext i
      simp [select, hn i]

private theorem consistent_mean_of_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {θ D E : ℝ} (hE : 0 ≤ E)
    (X : (k : ℕ) → Fin (k + 1) → Ω → ℝ) (hL : ∀ k i, MemLp (X k i) 2 μ)
    (hm : ∀ k i, ∫ ω, X k i ω ∂μ = θ) (hv : ∀ k i, variance (X k i) μ ≤ D)
    (hc : ∀ k i j, i ≠ j → covariance (X k i) (X k j) μ ≤ E / ((k : ℝ) + 1)) :
    TendstoInMeasure μ (fun k ω ↦ (∑ i, X k i ω) / ((k : ℝ) + 1)) atTop (fun _ ↦ θ) := by
  classical
  let Z k := fun ω ↦ (∑ i, X k i ω) / ((k : ℝ) + 1)
  have hZ (k) : MemLp (Z k) 2 μ := by
    simpa [Z, div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ fun i _ ↦ hL k i).mul_const (((k : ℝ) + 1)⁻¹)
  have hmZ (k) : ∫ ω, Z k ω ∂μ = θ := by
    simp [Z, integral_div, integral_finsetSum _ (fun i _ ↦ (hL k i).integrable (by norm_num)),
      hm, nsmul_eq_mul]
    field_simp
  have hvZ (k) : variance (Z k) μ ≤ (D + E) / ((k : ℝ) + 1) := by
    have hn : 0 < (k : ℝ) + 1 := by positivity
    have hpair (i j : Fin (k+1)) : covariance (X k i) (X k j) μ ≤
        (if i = j then D else 0) + E / ((k : ℝ) + 1) := by
      by_cases hij : i = j
      · subst j; simp only [ite_true, covariance_self (hL k i).aemeasurable]
        exact (hv k i).trans (le_add_of_nonneg_right (div_nonneg hE hn.le))
      · simpa [hij] using hc k i j hij
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun i _ ↦ Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hpair i j))
    have hs : (∑ i, ∑ j, covariance (X k i) (X k j) μ) ≤ ((k : ℝ) + 1) * D +
        ((k : ℝ) + 1) * (((k : ℝ) + 1) * (E / ((k : ℝ) + 1))) := by
      simpa [Finset.sum_add_distrib, nsmul_eq_mul] using hsum
    simp only [Z, div_eq_mul_inv, variance_mul_const, variance_fun_sum (hL k)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by field_simp
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hl : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((D + E) / ((k : ℝ) + 1)) / ε ^ 2))
      atTop (𝓝 0) := by
    have hlim := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (D+E)).div_const (ε^2)
    simpa [div_eq_mul_inv, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ ↦ zero_le)
  intro k
  have h := meas_ge_le_variance_div_sq (hZ k) hε
  rw [hmZ k] at h
  simpa only [Real.dist_eq] using h.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact hvZ k))

/-- A continuous-trait transition model on a known height interval `[0,H]`: `K t` is a
Markov kernel on the measurable trait space. Its metric and measurable structures are given
separately, without a Borel-compatibility assumption. `φ` is a topological embedding into ℝ,
`u,v` are continuous on `[0,H]` with `u>0`, and under `K t ρ` the score is square integrable
with mean `u(t) φ(ρ) + v(t)` and variance at most `C(ρ) t`. The nonnegative bound may depend
on the starting state but not on time.

Sources: Vu et al., Section 2, condition (A1), doi:10.1007/s00285-023-01922-8. -/
structure AffineTrait (S : Type*) [MetricSpace S] [MeasurableSpace S] (H : ℝ) where
  /-- The transition kernel at elapsed time `t`; only nonnegative times up to `H` are used.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  K : ℝ → Kernel S S
  /-- Every transition kernel maps each starting state to a probability measure.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  markov : ∀ t, IsMarkovKernel (K t)
  /-- The real-valued score on the state space.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  φ : S → ℝ
  /-- The score is injective, continuous, and has a continuous inverse on its range.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  embedding : Topology.IsEmbedding φ
  /-- The coefficient multiplying the initial score in its conditional mean.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  u : ℝ → ℝ
  /-- The additive term in the conditional score mean.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  v : ℝ → ℝ
  /-- The starting-state-dependent variance bound per unit time.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  C : S → ℝ
  /-- The variance coefficient at each starting state is nonnegative.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  C_nonneg : ∀ ρ, 0 ≤ C ρ
  /-- The slope of the affine conditional mean is continuous on `[0,H]`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  continuous_u : ContinuousOn u (Icc 0 H)
  /-- The intercept of the affine conditional mean is continuous on `[0,H]`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  continuous_v : ContinuousOn v (Icc 0 H)
  /-- The conditional mean slope is positive at all times in `[0,H]`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  u_pos : ∀ t ∈ Icc 0 H, 0 < u t
  /-- At every time in `[0,H]` and every starting state the score has a second moment.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  square_integrable : ∀ t ∈ Icc 0 H, ∀ ρ, MemLp φ 2 (K t ρ)
  /-- From state `ρ` at time `t ∈ [0,H]`, the mean score is `u t * φ ρ + v t`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  mean : ∀ t ∈ Icc 0 H, ∀ ρ, ∫ y, φ y ∂K t ρ = u t * φ ρ + v t
  /-- From state `ρ` at time `t ∈ [0,H]`, the score variance is at most `C ρ * t`.
  Sources: Vu et al., Section 2, doi:10.1007/s00285-023-01922-8. -/
  var_bound : ∀ t ∈ Icc 0 H, ∀ ρ, variance φ (K t ρ) ≤ C ρ * t

attribute [local instance] AffineTrait.markov

/-- For root-indexed probability laws `P`, a lineage tree `T` and its affine trait model `A`,
the two-tip branching law gives each leaf its root-to-tip transition law. For distinct tips
and every pair of square-integrable test functions, their joint product moment is obtained
by running the ancestral transition to their split, then integrating the two downstream
transitions independently. This is the product-test-function form of the Markov fork law;
it involves no asymptotic or estimation hypothesis.

Sources: Vu et al., Sections 1–2 and the branching rule in Theorem 3.3,
doi:10.1007/s00285-023-01922-8. -/
def LineageTree.ForkLaw [MeasurableSpace Ω] [MetricSpace S] [MeasurableSpace S]
    (T : LineageTree V) (A : AffineTrait S T.H) (P : S → Measure Ω) (Y : V → Ω → S) : Prop :=
  let L := fun i ↦ Y (T.path i (T.height i))
  (∀ ρ i, HasLaw (L i) (A.K (T.height i) ρ) (P ρ)) ∧
    ∀ ρ i j, i ≠ j → ∀ f g : S → ℝ, MemLp f 2 (A.K (T.height i) ρ) →
      MemLp g 2 (A.K (T.height j) ρ) →
      ∫ ω, f (L i ω) * g (L j ω) ∂P ρ =
        ∫ z, (∫ y, f y ∂A.K (T.height i - T.split i j) z) *
          (∫ y, g y ∂A.K (T.height j - T.split i j) z) ∂A.K (T.split i j) ρ

private theorem fork_score_covariance [MeasurableSpace Ω] [MetricSpace S] [MeasurableSpace S]
    (T : LineageTree V) (A : AffineTrait S T.H) (P : S → Measure Ω)
    [∀ ρ, IsProbabilityMeasure (P ρ)] (Y : V → Ω → S) (h : T.ForkLaw A P Y)
    (ρ : S) (i j : ℕ) (hij : i ≠ j) :
    let L := fun i ↦ Y (T.path i (T.height i))
    let b := T.split i j
    covariance (A.φ ∘ L i) (A.φ ∘ L j) (P ρ) =
      A.u (T.height i - b) * A.u (T.height j - b) * variance A.φ (A.K b ρ) := by
  let L := fun i ↦ Y (T.path i (T.height i))
  let b := T.split i j
  let l := T.height i - b
  let r := T.height j - b
  have hh (a) : T.height a ∈ Icc 0 T.H := ⟨(T.height_pos a).le, T.height_le a⟩
  have hi := T.split_lt hij
  have hj : b < T.height j := by simpa [b, T.split_comm j i] using T.split_lt hij.symm
  have hb : b ∈ Icc 0 T.H := ⟨T.split_nonneg i j, hi.le.trans (T.height_le i)⟩
  have hl : l ∈ Icc 0 T.H := ⟨sub_nonneg.mpr hi.le, (sub_le_self _ hb.1).trans (hh i).2⟩
  have hr : r ∈ Icc 0 T.H := ⟨sub_nonneg.mpr hj.le, (sub_le_self _ hb.1).trans (hh j).2⟩
  let F := fun z ↦ A.u l * A.φ z + A.v l
  let G := fun z ↦ A.u r * A.φ z + A.v r
  have hiL := A.square_integrable _ (hh i) ρ
  have hjL := A.square_integrable _ (hh j) ρ
  have hbL := A.square_integrable _ hb ρ
  have hFL : MemLp F 2 (A.K b ρ) := (hbL.const_mul _).add (memLp_const _)
  have hGL : MemLp G 2 (A.K b ρ) := (hbL.const_mul _).add (memLp_const _)
  have El (z : S) : (∫ y, A.φ y ∂A.K (T.height i - T.split i j) z) = F z := A.mean _ hl z
  have Er (z : S) : (∫ y, A.φ y ∂A.K (T.height j - T.split i j) z) = G z := A.mean _ hr z
  have hprod : (∫ ω, A.φ (L i ω) * A.φ (L j ω) ∂P ρ) = ∫ z, F z * G z ∂A.K b ρ := by
    simpa only [El, Er] using h.2 ρ i j hij A.φ A.φ hiL hjL
  have hmeanl : (∫ ω, A.φ (L i ω) ∂P ρ) = ∫ z, F z ∂A.K b ρ := by
    simpa [El] using h.2 ρ i j hij A.φ (fun _ ↦ 1) hiL (memLp_const _)
  have hmeanr : (∫ ω, A.φ (L j ω) ∂P ρ) = ∫ z, G z ∂A.K b ρ := by
    simpa [Er] using h.2 ρ i j hij (fun _ ↦ 1) A.φ (memLp_const _) hjL
  change covariance (A.φ ∘ L i) (A.φ ∘ L j) (P ρ) = _
  rw [covariance_eq_sub ((h.1 ρ i).memLp_comp hiL) ((h.1 ρ j).memLp_comp hjL)]
  change (∫ ω, A.φ (L i ω) * A.φ (L j ω) ∂P ρ) -
    (∫ ω, A.φ (L i ω) ∂P ρ) * (∫ ω, A.φ (L j ω) ∂P ρ) = _
  rw [hprod, hmeanl, hmeanr]
  have hid := covariance_eq_sub hFL hGL
  simp only [Pi.mul_apply] at hid
  rw [← hid]
  simp only [F, G, covariance_add_const_left ((hbL.integrable (by norm_num)).const_mul _),
    covariance_add_const_right ((hbL.integrable (by norm_num)).const_mul _),
    covariance_const_mul_left, covariance_const_mul_right, covariance_self hbL.aemeasurable]
  ring

/-- On a bounded nested lineage tree with a nonempty metric Borel trait space, suppose that
`P ρ` are probability laws, that the transformed trait satisfies (A1) as in `AffineTrait`,
and that its leaf observations satisfy the root-to-tip and independent-fork transition laws
of `ForkLaw`. Divergence of the number of truncated leaves at every positive depth yields a
single sequence of measurable leaf estimators consistent at every root. The estimator decodes
a corrected average of increasingly many shallow-split tips by approximate range projection.

Sources: Vu et al., Theorem 3.3, doi:10.1007/s00285-023-01922-8; the measurable
range projection and full-sequence indexing are derived here. -/
theorem LineageTree.reconstructible_of_bigBang [MeasurableSpace Ω] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [Nonempty S] (T : LineageTree V) (A : AffineTrait S T.H)
    (P : S → Measure Ω) [∀ ρ, IsProbabilityMeasure (P ρ)] (Y : V → Ω → S)
    (h : T.ForkLaw A P Y) (hbang : T.BigBang) : T.Reconstructible P Y := by
  classical
  let R (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hR (k) : 0 < R k := by dsimp [R]; positivity
  have hsel (k) : ∃ a : Fin (k+1) → ℕ, Function.Injective (fun i ↦ T.path (a i) (R k)) := by
    let f := fun i ↦ T.path i (R k)
    have hi := T.bigBang_iff_infinite_cut.mp hbang _ (hR k)
    let e := hi.natEmbedding (range f)
    refine ⟨fun i ↦ (e i.val).property.choose, ?_⟩
    intro i j hij
    apply Fin.ext
    apply e.injective
    apply Subtype.ext
    exact ((e i.val).property.choose_spec).symm.trans (hij.trans (e j.val).property.choose_spec)
  choose a ha using hsel
  have hsplit (k) (i j : Fin (k+1)) (hne : i ≠ j) : T.split (a k i) (a k j) < R k := by
    have hdiff := fun (he : T.path (a k i) (R k) = T.path (a k j) (R k)) ↦ hne (ha k he)
    have hleaf : a k i ≠ a k j := fun he ↦ hdiff (congrArg (fun p ↦ T.path p (R k)) he)
    exact lt_of_not_ge fun he ↦ hdiff ((T.same_path hleaf _ (hR k).le).2 he)
  have hh (i) : T.height i ∈ Icc 0 T.H := ⟨(T.height_pos i).le, T.height_le i⟩
  have hH : 0 ≤ T.H := (hh 0).1.trans (hh 0).2
  obtain ⟨lo, hlo, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hH) A.continuous_u
  obtain ⟨hi, hhi, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hH) A.continuous_u
  let m := A.u lo
  let M := A.u hi
  have hm : 0 < m := A.u_pos lo hlo
  have hM : 0 ≤ M := (A.u_pos hi hhi).le
  have lower (i) : m ≤ A.u (T.height i) := (isMinOn_iff.mp hmin) _ (hh i)
  have upper (t) (ht : t ∈ Icc 0 T.H) : A.u t ≤ M := (isMaxOn_iff.mp hmax) _ ht
  choose decode hmd hdec using fun k ↦ exists_measurable_score_decoder A.φ (hR k)
  let w (i : ℕ) (z : S) := (A.φ z - A.v (T.height i)) / A.u (T.height i)
  let stat (k : ℕ) (z : Fin (k+1) → S) := (∑ i, w (a k i) (z i)) / ((k : ℝ) + 1)
  have hφ := A.embedding.continuous.measurable
  have hme (k) : Measurable (stat k) := by dsimp [stat, w]; fun_prop
  apply reconstructible_of_samples T P Y a (fun k z ↦ decode k (stat k z))
    (fun k ↦ (hmd k).comp (hme k))
  intro ρ
  let L := fun i ↦ Y (T.path i (T.height i))
  let W := fun i ↦ w i ∘ L i
  have hraw (i) := (h.1 ρ i).memLp_comp (A.square_integrable _ (hh i) ρ)
  have hL (i) : MemLp (W i) 2 (P ρ) := by
    simpa [W, w, L, Function.comp_def, div_eq_mul_inv] using
      ((hraw i).sub (memLp_const (A.v (T.height i)))).mul_const ((A.u (T.height i))⁻¹)
  have hmean (i) : (∫ ω, W i ω ∂P ρ) = A.φ ρ := by
    change (∫ ω, ((A.φ ∘ L i) ω - A.v (T.height i)) / A.u (T.height i) ∂P ρ) = _
    rw [integral_div, integral_sub ((hraw i).integrable (by norm_num)) (integrable_const _),
      (h.1 ρ i).integral_comp hφ.aestronglyMeasurable, A.mean _ (hh i)]
    simp [mul_div_cancel_left₀, (A.u_pos _ (hh i)).ne']
  have rawvar (i) : variance (A.φ ∘ L i) (P ρ) = variance A.φ (A.K (T.height i) ρ) := by
    rw [← covariance_self (hraw i).aemeasurable, (h.1 ρ i).covariance_comp
      hφ.aemeasurable hφ.aemeasurable, covariance_self hφ.aemeasurable]
  let D := A.C ρ * T.H / m ^ 2
  let E := (M * M * A.C ρ) / m ^ 2
  have hE : 0 ≤ E := div_nonneg (mul_nonneg (mul_nonneg hM hM) (A.C_nonneg ρ)) (sq_nonneg m)
  have hv (i) : variance (W i) (P ρ) ≤ D := by
    change variance (fun ω ↦ ((A.φ ∘ L i) ω - A.v (T.height i)) / A.u (T.height i)) _ ≤ _
    simp only [div_eq_mul_inv]
    rw [variance_mul_const, variance_sub_const (hraw i).aestronglyMeasurable, rawvar,
      inv_pow, ← div_eq_mul_inv]
    apply div_le_div₀ (mul_nonneg (A.C_nonneg ρ) hH)
    · exact (A.var_bound _ (hh i) ρ).trans
        (mul_le_mul_of_nonneg_left (T.height_le i) (A.C_nonneg ρ))
    · positivity
    · gcongr; exact lower i
  have hc (k) (i j : Fin (k+1)) (hne : i ≠ j) :
      covariance (W (a k i)) (W (a k j)) (P ρ) ≤ E / ((k : ℝ) + 1) := by
    let p := a k i
    let q := a k j
    have hpq : p ≠ q := fun he ↦ hne (ha k (congrArg (fun n ↦ T.path n (R k)) he))
    let b := T.split p q
    have hb : b ∈ Icc 0 T.H := ⟨T.split_nonneg _ _, (T.split_lt hpq).le.trans (hh p).2⟩
    have hp : T.height p - b ∈ Icc 0 T.H :=
      ⟨sub_nonneg.mpr (T.split_lt hpq).le, (sub_le_self _ hb.1).trans (hh p).2⟩
    have hq : T.height q - b ∈ Icc 0 T.H := by
      refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ hb.1).trans (hh q).2⟩
      simpa [b, T.split_comm q p] using (T.split_lt hpq.symm).le
    have hbR : b ≤ R k := (hsplit k i j hne).le
    have hprod : A.u (T.height p - b) * A.u (T.height q - b) * variance A.φ (A.K b ρ) ≤
        M * M * (A.C ρ * R k) := by
      have hab := mul_le_mul (upper _ hp) (upper _ hq) (A.u_pos _ hq).le hM
      exact mul_le_mul hab
        ((A.var_bound b hb ρ).trans (mul_le_mul_of_nonneg_left hbR (A.C_nonneg ρ)))
        (variance_nonneg _ _) (mul_nonneg hM hM)
    change covariance (fun ω ↦ ((A.φ ∘ L p) ω - _) / _) (fun ω ↦ ((A.φ ∘ L q) ω - _) / _) _ ≤ _
    rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_sub_const_left ((hraw p).integrable (by norm_num)),
      covariance_sub_const_right ((hraw q).integrable (by norm_num)),
      fork_score_covariance T A P Y h ρ p q hpq, div_div]
    calc
      _ ≤ (M * M * (A.C ρ * R k)) / (m * m) := by
        apply div_le_div₀ (mul_nonneg (mul_nonneg hM hM) (mul_nonneg (A.C_nonneg ρ) (hR k).le))
          hprod
        · positivity
        · exact mul_le_mul (lower q) (lower p) hm.le (A.u_pos _ (hh q)).le
      _ = _ := by dsimp [E, R]; ring
  have hstat := consistent_mean_of_covariance (P ρ) hE (fun k i ↦ W (a k i))
    (fun k i ↦ hL _) (fun k i ↦ hmean _) (fun k i ↦ hv _) hc
  have het : Tendsto (fun k ↦ 3 * R k) atTop (𝓝 0) := by
    simpa [R] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
  exact tendstoInMeasure_score_decoder A.embedding hstat het (fun n x ↦ hdec n x ρ)

/-- Suppose a bounded nested rooted lineage tree carries root-conditioned probability laws
`P ρ` and measurable node states in a nonempty metric Borel state space. Assume (A1), namely
a continuous, continuously invertible-on-its-image score with affine conditional mean,
continuous mean coefficients with positive slope and a variance bounded linearly in time,
as recorded by `A`. Assume the independent Markov fork law. At each finite positive-depth
cut, interpret (A2) as **positive common density mass**: two distinct roots have densities
`f,g` against the same measure with `∫ min(f,g) > 0`, as in Eq. (3.1). Mere intersection
of topological supports is not this condition. Downstream leaf states at every sample size
are a root-independent Markov randomization of the cut states. Then measurable reconstruction
from the first `n` leaves is consistent for every root if and only if the number of cut
endpoints diverges at every positive depth. The estimator uses approximate range projection;
no surjectivity or closed-range hypothesis on the score is needed.

Sources: Vu et al., *When can we reconstruct the ancestral state? Beyond Brownian motion*,
Section 2 and Theorems 3.1–3.3, doi:10.1007/s00285-023-01922-8. Range correction derived here. -/
theorem LineageTree.reconstructible_iff_bigBang [MeasurableSpace Ω] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [Nonempty S] (T : LineageTree V) (A : AffineTrait S T.H)
    (P : S → Measure Ω) [∀ ρ, IsProbabilityMeasure (P ρ)] (Y : V → Ω → S)
    (hY : ∀ v, Measurable (Y v)) (hfork : T.ForkLaw A P Y)
    (hcut : T.OverlappingScreenedCuts P Y) :
    T.Reconstructible P Y ↔ T.BigBang := by
  refine ⟨T.bigBang_of_reconstructible P Y hY ?_, T.reconstructible_of_bigBang A P Y hfork⟩
  intro s hs hfin
  obtain ⟨⟨a, b, base, f, g, hab, ha, hb, hov⟩, hscreen⟩ := hcut s hs hfin
  refine ⟨⟨a, b, hab, ?_⟩, hscreen⟩
  rw [ha, hb, Measure.mutuallySingular_iff_disjoint]
  intro hd
  let ν := base.withDensity (fun z ↦ min (f z) (g z))
  have h₁ : ν ≤ base.withDensity f := withDensity_mono (ae_of_all _ fun _ ↦ min_le_left _ _)
  have h₂ : ν ≤ base.withDensity g := withDensity_mono (ae_of_all _ fun _ ↦ min_le_right _ _)
  have hz : ν = 0 := le_antisymm (hd h₁ h₂) bot_le
  have : 0 < ν univ := by simpa [ν, withDensity_apply] using hov
  simp [hz] at this

end Phylogenetics.AncestralState

/-!
# Big bang and the one-state boundary of ancestral reconstruction

We give the finite trees by their leaf addresses. Their common root is the empty word,
vertices are prefixes of leaves, and appending a child label traverses a unit edge.
Restricting to a subset of the tips retains the union of their root paths. The example has
one persistent tip `[0]` and adds tips `[1, k]` behind a common first edge. This separates
the nontrivial-state hypothesis from identifiability or positivity of transition entries.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.BigBang (IsRegularDiscrete)
open scoped Topology

namespace Phylogenetics.AncestralReconstruction

/-- For finite sets `T n` of tip addresses, require that the number of distinct prefixes of
length at most `⌈s⌉₊` obtained by truncating the tips tends to infinity for every real `s > 0`.
For prefix-free tip sets representing unit-edge trees, this counts the leaves of the cut tree:
the first `⌈s⌉₊` labels identify the cut point, and shorter leaves remain leaves.
Sources: Ho and Dinh, *When can we reconstruct the ancestral state? A unified theory*,
Theor. Popul. Biol. 148 (2022), Definition 1 (specialized to unit edges), arXiv:2111.07445. -/
def UnitEdgeBigBang (T : ℕ → Finset (List ℕ)) : Prop :=
  ∀ s : ℝ, 0 < s → Tendsto (fun n => ((T n).image (List.take ⌈s⌉₊)).card) atTop atTop

/-- At stage `n` the tip addresses are `[0]` and `[1, i]` for `0 ≤ i < n`, with unit edges.
The stage index starts at zero, so this is the tree with `n + 1` leaves.
Sources: Example constructed here using the rooted-tree and truncation conventions of
Ho and Dinh, Theor. Popul. Biol. 148 (2022), §2 and Definition 1. -/
def forkTips (n : ℕ) : Finset (List ℕ) :=
  insert [0] ((Finset.range n).image fun i => [1, i])

private theorem mem_forkTips {n : ℕ} {p : List ℕ} :
    p ∈ forkTips n ↔ p = [0] ∨ ∃ i < n, [1, i] = p := by
  simp [forkTips]

/-- Each tree in the unit-edge fork family restricts to every earlier tree on its old tips;
it has exactly `n + 1` tips at stage `n`, each of depth at most two. Within any stage no tip
is a proper prefix of another.
Sources: Derived here for the example `forkTips`, using Fan and Roch, arXiv:1707.05702v3,
§1.1, Definition 2 (restriction to old leaves). -/
theorem forkTips_geometry : Monotone forkTips ∧ ∀ n,
    (forkTips n).card = n + 1 ∧ (∀ p ∈ forkTips n, p.length ≤ 2) ∧
      ∀ p ∈ forkTips n, ∀ q ∈ forkTips n, p.IsPrefix q → p = q := by
  constructor
  · intro n m h p hp
    rcases mem_forkTips.mp hp with e | ⟨i, hi, e⟩
    · exact mem_forkTips.mpr (.inl e)
    · exact mem_forkTips.mpr (.inr ⟨i, lt_of_lt_of_le hi h, e⟩)
  intro n
  have hinj : Function.Injective (fun i : ℕ => [1, i]) := by
    intro i j hij
    simpa using hij
  refine ⟨?_, ?_, ?_⟩
  · rw [forkTips, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  · intro p hp
    rcases mem_forkTips.mp hp with rfl | ⟨i, -, rfl⟩ <;> simp
  · intro p hp q hq h
    rcases mem_forkTips.mp hp with rfl | ⟨i, -, rfl⟩ <;>
      rcases mem_forkTips.mp hq with rfl | ⟨j, -, rfl⟩ <;>
      simp_all [List.cons_prefix_cons]

/-- The unit-edge fork trees do not satisfy the big bang condition: at depth one all tips are
represented by `[0]` or `[1]`, irrespective of how many leaves have been added.
Sources: Derived here using Ho and Dinh, Theor. Popul. Biol. 148 (2022), Definition 1. -/
theorem not_unitEdgeBigBang_forkTips : ¬ UnitEdgeBigBang forkTips := by
  intro h
  obtain ⟨n, -, hn⟩ := exists_le_of_tendsto_atTop (h 1 zero_lt_one) 0 3
  rw [Nat.ceil_one] at hn
  have hsub : (forkTips n).image (List.take 1) ⊆ ({[0], [1]} : Finset (List ℕ)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rcases mem_forkTips.mp hq with rfl | ⟨i, -, rfl⟩ <;> simp
  have hle := Finset.card_le_card hsub
  have htwo : ({[0], [1]} : Finset (List ℕ)).card = 2 := by decide
  omega

/-- The zero generator on a singleton is a rate matrix whose transition-row map is injective
at every nonnegative time. The only ordered pair of states has positive transition probability
at some positive time (take `t = 1`).
Sources: Derived here from Ho and Dinh, Theor. Popul. Biol. 148 (2022), §2, “Discrete models”. -/
theorem isRegularDiscrete_singleton : IsRegularDiscrete (0 : Matrix Unit Unit ℝ) := by
  refine ⟨⟨fun _ => by simp, fun _ => by simp⟩, fun _ _ _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro i j
  obtain rfl := Subsingleton.elim i j
  exact ⟨1, zero_lt_one, by simp [ctmcTransition]⟩

/-- On the nested, bounded-height fork family with the regular one-state chain, reconstruction
succeeds in probability for every root despite failure of the big bang condition. The leaf law
is concentrated on the unique configuration; the estimator is measurable and does not receive
the root as input. This is only the single-state boundary case, not a claim about chains with
two or more states.
Sources: Boundary case derived here from Ho and Dinh, Theor. Popul. Biol. 148 (2022), §2 and
Theorem 1; cf. Fan and Roch, arXiv:1707.05702v3, Theorem 1(a) (downstream disjointness). -/
theorem singleton_consistent_without_bigBang :
    IsRegularDiscrete (0 : Matrix Unit Unit ℝ) ∧ ¬ UnitEdgeBigBang forkTips ∧
      ∃ F : (n : ℕ) → (↥(forkTips n) → Unit) → Unit,
        (∀ n, Measurable (F n)) ∧ ∀ root : Unit,
          Tendsto (fun n => (Measure.dirac (fun _ : ↥(forkTips n) => root))
            {y | F n y = root}) atTop (𝓝 1) := by
  refine ⟨isRegularDiscrete_singleton, not_unitEdgeBigBang_forkTips, fun _ _ => (),
    fun _ => measurable_const, ?_⟩
  intro root
  cases root
  simp

end Phylogenetics.AncestralReconstruction
