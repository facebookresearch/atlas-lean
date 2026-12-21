/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak convergence of continuous-path laws

For a fixed positive horizon, tightness of probability laws on
`C(Set.Icc 0 T, ℝ)` and weak convergence of every finite evaluation
pushforward imply weak convergence of the path laws in the uniform topology. Both this criterion
and the extensionality theorem behind it hold for paths with values in any complete separable
metric space `E` (`continuousPath_measure_ext_of_finset_eval_metric`,
`tendsto_continuousPath_of_tight_of_finset_eval_metric`); the real-valued statements are their
special cases.

The proof is the compactness and finite-dimensional identification argument
used in Donsker's theorem: Prokhorov compactness gives a convergent further
subsequence, while projective-limit uniqueness identifies its limit. This
module uses the corresponding public Mathlib APIs directly.
`MathlibExt.Probability.Donsker` imports this module, implements its `T = 1`
extensionality theorem as a wrapper around the generalized result, and proves
Donsker convergence through the criterion below, so the argument lives here
only.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace MathlibExt.Probability.ContinuousPathConvergence

noncomputable section

private theorem probabilityMeasure_pi_ext_of_finset_eval
    {E : Type*} [MeasurableSpace E] {ι : Type*} (μ ν : ProbabilityMeasure (ι → E))
    (h : ∀ I : Finset ι, μ.map I.restrict = ν.map I.restrict) :
    μ = ν := by
  let P := fun I : Finset ι =>
    ((μ.map I.restrict : ProbabilityMeasure (I → E)) : Measure (I → E))
  let _ (I : Finset ι) : IsProbabilityMeasure (P I) := by
    dsimp [P]
    infer_instance
  have hμ : IsProjectiveLimit (μ : Measure (ι → E)) P := by
    intro I
    rfl
  have hν : IsProjectiveLimit (ν : Measure (ι → E)) P := by
    intro I
    exact congrArg ProbabilityMeasure.toMeasure (h I).symm
  exact ProbabilityMeasure.toMeasure_injective (hμ.unique hν)

/-- Pushing a probability measure forward along a measurable `f` and then along a
measurable `g` is the same as pushing it forward along `g ∘ f`. -/
private theorem probabilityMeasure_map_map {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω''] (μ : ProbabilityMeasure Ω)
    {f : Ω → Ω'} {g : Ω' → Ω''} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

/-- **Laws of continuous paths are determined by their finite-dimensional distributions.** Let
$E$ be a complete separable metric space with its Borel $\sigma$-algebra, let $T \in \mathbb{R}$,
and give the space $C([0, T], E)$ of continuous paths the topology of uniform convergence and its
Borel $\sigma$-algebra. If two probability measures $\mu$ and $\nu$ on $C([0, T], E)$ have the
same image under the evaluation map $f \mapsto (f(t))_{t \in I}$ for every finite set
$I \subseteq [0, T]$, then $\mu = \nu$.

Source: [P. J. C. Spreij, *Weak convergence and Brownian motion* (§1)][spreij2006weakbrown], for
real-valued paths on $[0, \infty)$; the version for paths in $E$ on $[0, T]$ is derived here. -/
theorem continuousPath_measure_ext_of_finset_eval_metric
    {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (T : ℝ)
    (μ ν : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E))
    (h : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      μ.map (fun f => I.restrict (fun t => f t)) =
        ν.map (fun f => I.restrict (fun t => f t))) :
    μ = ν := by
  classical
  obtain ⟨s, hs_countable, hs_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) T)
  let _ : Countable s := hs_countable
  let e := fun f : C(Set.Icc (0 : ℝ) T, E) => fun t : s => f t
  have he : Continuous e :=
    continuous_pi fun t => continuous_eval_const (t : Set.Icc (0 : ℝ) T)
  have he_injective : Function.Injective e := by
    intro f g hfg
    apply ContinuousMap.coe_injective
    apply hs_dense.denseRange_val.equalizer f.continuous g.continuous
    simpa only [e, Function.comp_def] using hfg
  have he_embedding : MeasurableEmbedding e :=
    he.measurableEmbedding he_injective
  have hmap : μ.map e = ν.map e := by
    apply probabilityMeasure_pi_ext_of_finset_eval
    intro J
    let I := J.image fun t : s => (t : Set.Icc (0 : ℝ) T)
    have hdj (j : J) : (j : Set.Icc (0 : ℝ) T) ∈ I :=
      Finset.mem_image.2 ⟨j, j.2, rfl⟩
    let eI := fun f : C(Set.Icc (0 : ℝ) T, E) =>
      I.restrict (fun t => f t)
    let eJ := fun f : C(Set.Icc (0 : ℝ) T, E) =>
      J.restrict (fun j => f (j : Set.Icc (0 : ℝ) T))
    let r := fun x : I → E => fun j : J =>
      x ⟨(j : Set.Icc (0 : ℝ) T), hdj j⟩
    have heI : Measurable eI :=
      Measurable.of_eval fun t => ContinuousMap.measurable_eval
        (t : Set.Icc (0 : ℝ) T)
    have hr : Measurable r :=
      Measurable.of_eval fun j =>
        measurable_pi_apply
          (⟨(j : Set.Icc (0 : ℝ) T), hdj j⟩ : I)
    have hcomp : r ∘ eI = eJ := by
      funext f j
      rfl
    have hrestrict : J.restrict ∘ e = eJ := by
      funext f j
      rfl
    calc
      (μ.map e).map J.restrict = μ.map eJ := by
        rw [probabilityMeasure_map_map μ he.measurable J.measurable_restrict, hrestrict]
      _ = (μ.map eI).map r := by rw [probabilityMeasure_map_map μ heI hr, hcomp]
      _ = (ν.map eI).map r := congrArg (fun ρ => ρ.map r) (h I)
      _ = ν.map eJ := by rw [probabilityMeasure_map_map ν heI hr, hcomp]
      _ = (ν.map e).map J.restrict := by
        rw [probabilityMeasure_map_map ν he.measurable J.measurable_restrict, hrestrict]
  apply ProbabilityMeasure.toMeasure_injective
  apply he_embedding.map_injective
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg ProbabilityMeasure.toMeasure hmap

/-- Probability measures on continuous real paths over `[0, T]` are
determined by all of their finite evaluation pushforwards. The empty `Finset`
is included, and repeated coordinates are identified by `Finset`. -/
theorem continuousPath_measure_ext_of_finset_eval (T : ℝ)
    (μ ν : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
    (h : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      μ.map (fun f => I.restrict (fun t => f t)) =
        ν.map (fun f => I.restrict (fun t => f t))) :
    μ = ν :=
  continuousPath_measure_ext_of_finset_eval_metric T μ ν h

/-- **Tightness and finite-dimensional convergence give weak convergence of path laws.** Let
$E$ be a complete separable metric space with its Borel $\sigma$-algebra, let $T \in \mathbb{R}$,
and give the space $C([0, T], E)$ of continuous paths the topology of uniform convergence and its
Borel $\sigma$-algebra. Let $\mu_n$ ($n \in \mathbb{N}$) and $\mu$ be probability measures on
$C([0, T], E)$. If $\{\mu_n : n \in \mathbb{N}\}$ is tight and, for every finite set
$I \subseteq [0, T]$, the images of $\mu_n$ under the evaluation map $f \mapsto (f(t))_{t \in I}$
converge weakly to the image of $\mu$, then $\mu_n \to \mu$ weakly.

Source: [P. J. C. Spreij, *Weak convergence and Brownian motion*
(Theorem 3.1)][spreij2006weakbrown], for real-valued paths on $[0, \infty)$; the version for paths
in $E$ on $[0, T]$ with a given limit is derived here. -/
theorem tendsto_continuousPath_of_tight_of_finset_eval_metric
    {E : Type*} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (T : ℝ)
    (μs : ℕ → ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E))
    (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E))
    (htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, E)) :
        Measure C(Set.Icc (0 : ℝ) T, E)) | ν ∈ Set.range μs})
    (hfdd : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      Tendsto
        (fun n => (μs n).map
          (fun f : C(Set.Icc (0 : ℝ) T, E) =>
            I.restrict (fun t => f t)))
        atTop
        (𝓝 (μ.map
          (fun f : C(Set.Icc (0 : ℝ) T, E) =>
            I.restrict (fun t => f t))))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  have hcompact : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet htight
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmem : ∀ n, μs (ns n) ∈ closure (Set.range μs) := fun n =>
    subset_closure (Set.mem_range_self (ns n))
  obtain ⟨ν, -, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hmem
  refine ⟨φ, ?_⟩
  have hnsφ : Tendsto (fun n => ns (φ n)) atTop atTop :=
    hns.comp hφ.tendsto_atTop
  have hν : ν = μ := by
    apply continuousPath_measure_ext_of_finset_eval_metric T
    intro I
    let e := fun f : C(Set.Icc (0 : ℝ) T, E) =>
      I.restrict (fun t => f t)
    have he : Continuous e :=
      continuous_pi fun t => continuous_eval_const
        (t : Set.Icc (0 : ℝ) T)
    have hcluster : Tendsto
        (fun n => (μs (ns (φ n))).map e) atTop (𝓝 (ν.map e)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun n => μs (ns (φ n))) ν hconv he
    have hlimit : Tendsto
        (fun n => (μs (ns (φ n))).map e) atTop (𝓝 (μ.map e)) := by
      simpa only [e, Function.comp_def] using (hfdd I).comp hnsφ
    exact tendsto_nhds_unique hcluster hlimit
  simpa only [Function.comp_def, hν] using hconv

/-- Let `T > 0`. A tight sequence of probability laws on
`C(Set.Icc 0 T, ℝ)` converges weakly to `μ` in the uniform topology if every
finite evaluation pushforward converges weakly to the corresponding
pushforward of `μ`.

This is a condition-to-convergence criterion, not a process convergence
theorem: applications must separately prove tightness and all finite-dimensional
convergences for their constructed laws. -/
theorem tendsto_continuousPath_of_tight_of_finset_eval (T : ℝ) (_hT : 0 < T)
    (μs : ℕ → ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
    (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))
    (htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ)) | ν ∈ Set.range μs})
    (hfdd : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      Tendsto
        (fun n => (μs n).map
          (fun f : C(Set.Icc (0 : ℝ) T, ℝ) =>
            I.restrict (fun t => f t)))
        atTop
        (𝓝 (μ.map
          (fun f : C(Set.Icc (0 : ℝ) T, ℝ) =>
            I.restrict (fun t => f t))))) :
    Tendsto μs atTop (𝓝 μ) :=
  tendsto_continuousPath_of_tight_of_finset_eval_metric T μs μ htight hfdd

end

end MathlibExt.Probability.ContinuousPathConvergence
