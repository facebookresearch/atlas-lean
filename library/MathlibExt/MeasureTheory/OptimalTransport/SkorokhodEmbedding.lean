/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import MathlibExt.MeasureTheory.Integral.SignedMonotoneConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The optimal Skorokhod embedding problem

Let `B` be a Brownian motion started at `0` on a filtered probability space `(Ω, 𝒢, (𝒢_t), P)`
that also carries a uniformly distributed `𝒢_0`-measurable random variable independent of `B`
(`IsSkorokhodBasis`), and let `μ` be a centered probability measure on `ℝ` with finite second
moment (`IsSkorokhodTarget`). A stopping time `τ` solves the Skorokhod embedding problem (SEP)
for `μ` if `B_τ` has law `μ` and `E[τ] < ∞` (`SolvesSEP`). For a cost `γ` on the space `S` of
stopped paths `(f, s)` (`StoppedPath`), the optimal Skorokhod embedding problem asks for a
solution attaining `P_γ = inf E[γ((B_t)_{t ≤ τ}, τ)]` over the solutions (`optimalValue`,
`IsOptimalSEP`, `IsWellPosed`).

This file defines these notions, together with the metric `d_S` of stopped paths, under which
`S` is a Polish space (`StoppedPath.polishSpace`, proved here), the concatenation of stopped
paths, stop-go pairs, going paths and `γ`-monotone sets, barriers and inverse barriers.

Expectations are read with `MeasureTheory.HasExtendedLebesgueIntegral`: an expectation exists
when the random variable is measurable and one of its positive and negative parts has finite
integral, and its value is then an extended real.

## Main definitions

* `StoppedPath`: the space `S` of stopped paths, with the metric `StoppedPath.distS`;
* `StoppedPath.concat`: the concatenation `(f ⊕ h, s + u)`;
* `IsSkorokhodBasis`, `IsSkorokhodTarget`, `SolvesSEP`: the setting and (SEP);
* `optimalValue`, `IsWellPosed`, `IsOptimalSEP`: the optimal Skorokhod embedding problem;
* `stopGoPairs`, `goingPaths`, `IsGammaMonotone`: stop-go pairs, going paths, `γ`-monotonicity;
* `IsBarrier`, `IsInverseBarrier`: barriers and inverse barriers.

## Main results

* `StoppedPath.dist_of_time_le`: the metric `d_S` for `s ≤ t`;
* `StoppedPath.polishSpace`: `S` is a Polish space.

## References

* [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
  (§1, §2.1, §2.2, §3.1)][beiglbock2017optimal].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MathlibExt.MeasureTheory.OptimalTransport.SkorokhodEmbedding

/-- **Stopped paths.** A stopped path is a pair `(f, s)` of a time `s ≥ 0` and a continuous path
`f : [0, s] → ℝ` with `f 0 = 0`; their set is `S`. It carries the metric `d_S`
(`StoppedPath.distS`).

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.2, (1.2), p. 329)][beiglbock2017optimal]. -/
structure StoppedPath where
  /-- The time `s` at which the path is stopped. -/
  time : ℝ≥0
  /-- The path `f : [0, s] → ℝ`. -/
  path : C(Icc (0 : ℝ≥0) time, ℝ)
  /-- The path starts at `0`. -/
  path_zero : path ⟨0, left_mem_Icc.2 (zero_le : (0 : ℝ≥0) ≤ time)⟩ = 0

namespace StoppedPath

variable (p q r : StoppedPath)

/-- **The path held at its end.** For a stopped path `(f, s)`, the function `u ↦ f (min u s)`
on `ℝ≥0`: equal to `f` on `[0, s]` and to `f s` after `s`.

Source: defined here. -/
def extend (u : ℝ≥0) : ℝ :=
  p.path ⟨min u p.time, zero_le, min_le_right _ _⟩

lemma continuous_extend : Continuous p.extend :=
  p.path.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)

lemma extend_of_le {u : ℝ≥0} (hu : u ≤ p.time) : p.extend u = p.path ⟨u, zero_le, hu⟩ := by
  simp only [extend, min_eq_left hu]

lemma extend_of_time_le {u : ℝ≥0} (hu : p.time ≤ u) : p.extend u = p.extend p.time := by
  simp only [extend, min_eq_right hu, min_self]

lemma extend_min (u : ℝ≥0) : p.extend (min u p.time) = p.extend u := by
  simp only [extend, min_assoc, min_self]

@[simp] lemma extend_zero : p.extend 0 = 0 := by
  simpa only [extend, zero_le, min_eq_left] using p.path_zero

lemma ext_extend {p q : StoppedPath} (ht : p.time = q.time) (h : ∀ u, p.extend u = q.extend u) :
    p = q := by
  obtain ⟨s, f, hf⟩ := p
  obtain ⟨t, g, hg⟩ := q
  dsimp only at ht
  subst ht
  congr
  ext ⟨u, hu⟩
  have := h u
  rwa [extend_of_le _ hu.2, extend_of_le _ hu.2] at this

lemma abs_extend_le (u : ℝ≥0) : |p.extend u| ≤ ‖p.path‖ :=
  p.path.norm_coe_le_norm _

/-- **The path held at its end, as a bounded function.** For a stopped path `(f, s)`, the bounded
continuous function `u ↦ f (min u s)` on `ℝ≥0` (`StoppedPath.extend`).

Source: defined here. -/
noncomputable def extendBCF : ℝ≥0 →ᵇ ℝ :=
  .ofNormedAddCommGroup p.extend p.continuous_extend ‖p.path‖ p.abs_extend_le

@[simp] lemma extendBCF_apply (u : ℝ≥0) : p.extendBCF u = p.extend u := rfl

/-- **The metric on stopped paths.** For `(f, s), (g, t)` with `s ≤ t`,
`d_S((f, s), (g, t)) = max (t - s, sup_{0 ≤ u ≤ s} |f u - g u|, sup_{s ≤ u ≤ t} |g u - f s|)`,
and `d_S` is symmetric: for `t < s` it is `d_S((g, t), (f, s))`. Here `f` and `g` are read on
`[0, s]` and `[0, t]` through `StoppedPath.extend`, which agrees with them there. This is the
distance of the metric space structure on stopped paths (`StoppedPath.dist_of_time_le`).

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§3.1, (3.1), p. 344)][beiglbock2017optimal]. -/
noncomputable def distS : ℝ :=
  if p.time ≤ q.time then
    max ((q.time : ℝ) - p.time) (max (⨆ u : Icc 0 p.time, |p.extend u - q.extend u|)
      (⨆ u : Icc p.time q.time, |q.extend u - p.extend p.time|))
  else
    max ((p.time : ℝ) - q.time) (max (⨆ u : Icc 0 q.time, |q.extend u - p.extend u|)
      (⨆ u : Icc q.time p.time, |p.extend u - q.extend q.time|))

private lemma bdd_Icc (a b : ℝ≥0) (F : ℝ≥0 → ℝ) (hF : Continuous F) :
    BddAbove (range fun u : Icc a b => F u) := by
  have := (isCompact_Icc (a := a) (b := b)).bddAbove_image hF.continuousOn
  simpa only [← image_eq_range] using this

-- For `s ≤ t`, the defining maximum equals the larger of `t - s` and the distance of the paths
-- held at their ends, in the uniform metric on `ℝ≥0 →ᵇ ℝ`.
private lemma aux_eq (h : p.time ≤ q.time) :
    max ((q.time : ℝ) - p.time) (max (⨆ u : Icc 0 p.time, |p.extend u - q.extend u|)
      (⨆ u : Icc p.time q.time, |q.extend u - p.extend p.time|)) =
    max (dist p.time q.time) (dist p.extendBCF q.extendBCF) := by
  have hd : dist p.time q.time = (q.time : ℝ) - p.time := by
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
  rw [hd]
  congr 1
  set A := ⨆ u : Icc 0 p.time, |p.extend u - q.extend u|
  set C := ⨆ u : Icc p.time q.time, |q.extend u - p.extend p.time|
  have hA : ∀ u : Icc 0 p.time, |p.extend u - q.extend u| ≤ A := fun u =>
    le_ciSup (bdd_Icc _ _ _ ((p.continuous_extend.sub q.continuous_extend).abs)) u
  have hC : ∀ u : Icc p.time q.time, |q.extend u - p.extend p.time| ≤ C := fun u =>
    le_ciSup (bdd_Icc _ _ _ ((q.continuous_extend.sub continuous_const).abs)) u
  have hdist : ∀ u, |p.extend u - q.extend u| = dist (p.extendBCF u) (q.extendBCF u) := fun u =>
    (Real.dist_eq _ _).symm
  have : Nonempty (Icc 0 p.time) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have : Nonempty (Icc p.time q.time) := ⟨⟨p.time, le_rfl, h⟩⟩
  apply le_antisymm
  · refine max_le (ciSup_le fun u => (hdist u).symm ▸ BoundedContinuousFunction.dist_coe_le_dist _)
      (ciSup_le fun u => ?_)
    rw [← p.extend_of_time_le u.2.1, abs_sub_comm, hdist]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  · have h0 : 0 ≤ A := (abs_nonneg _).trans (hA ⟨0, le_rfl, zero_le⟩)
    refine (BoundedContinuousFunction.dist_le (h0.trans (le_max_left _ _))).2 fun u => ?_
    rw [← hdist]
    rcases le_total u p.time with hu | hu
    · exact (hA ⟨u, zero_le, hu⟩).trans (le_max_left _ _)
    rcases le_total u q.time with hv | hv
    · rw [p.extend_of_time_le hu, abs_sub_comm]
      exact (hC ⟨u, hu, hv⟩).trans (le_max_right _ _)
    · rw [p.extend_of_time_le hu, q.extend_of_time_le hv, abs_sub_comm]
      exact (hC ⟨q.time, h, le_rfl⟩).trans (le_max_right _ _)

lemma distS_eq : p.distS q = max (dist p.time q.time) (dist p.extendBCF q.extendBCF) := by
  unfold distS
  split_ifs with h
  · exact aux_eq p q h
  · rw [aux_eq q p (le_of_not_ge h), dist_comm, dist_comm q.extendBCF]

/-- **Stopped paths as pairs.** A stopped path `(f, s)` as the pair of its time `s` and its path
held at its end (`StoppedPath.extendBCF`), an element of `ℝ≥0 × (ℝ≥0 →ᵇ ℝ)`.

Source: defined here. -/
noncomputable def toProd : ℝ≥0 × (ℝ≥0 →ᵇ ℝ) := (p.time, p.extendBCF)

lemma toProd_injective : Function.Injective toProd := fun p q h =>
  ext_extend (congrArg Prod.fst h) fun u => by
    simpa [toProd] using DFunLike.congr_fun (congrArg Prod.snd h) u

noncomputable instance : MetricSpace StoppedPath where
  dist := distS
  dist_self p := by simp [distS_eq]
  dist_comm p q := by simp only [distS_eq, dist_comm]
  dist_triangle p q r := by
    simpa only [distS_eq, Prod.dist_eq, toProd] using dist_triangle p.toProd q.toProd r.toProd
  eq_of_dist_eq_zero {p q} h := by
    rw [distS_eq] at h
    exact toProd_injective (dist_eq_zero.1 (by rwa [Prod.dist_eq]))

lemma dist_def : dist p q = p.distS q := rfl

/-- **The metric of stopped paths, for `s ≤ t`.** If `s ≤ t`, the distance of `(f, s)` and
`(g, t)` is `max (t - s, sup_{0 ≤ u ≤ s} |f u - g u|, sup_{s ≤ u ≤ t} |g u - f s|)`, with `f` and
`g` read through `StoppedPath.extend`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§3.1, (3.1), p. 344)][beiglbock2017optimal]. -/
theorem dist_of_time_le (h : p.time ≤ q.time) :
    dist p q = max ((q.time : ℝ) - p.time) (max (⨆ u : Icc 0 p.time, |p.extend u - q.extend u|)
      (⨆ u : Icc p.time q.time, |q.extend u - p.extend p.time|)) := by
  simp only [dist_def, distS, h, ↓reduceIte]

lemma isometry_toProd : Isometry toProd :=
  Isometry.of_dist_eq fun p q => (distS_eq p q).symm

lemma range_toProd : range toProd =
    {x : ℝ≥0 × (ℝ≥0 →ᵇ ℝ) | x.2 0 = 0} ∩ ⋂ u : ℝ≥0, {x | x.2 u = x.2 (min u x.1)} := by
  ext x
  simp only [mem_range, mem_inter_iff, mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.extend_zero, fun u => (p.extend_min u).symm⟩
  · rintro ⟨h0, hu⟩
    refine ⟨⟨x.1, ⟨fun u => x.2 u, x.2.continuous.comp continuous_subtype_val⟩, h0⟩, ?_⟩
    refine Prod.ext rfl (BoundedContinuousFunction.ext fun u => ?_)
    exact (hu u).symm

lemma isClosed_range_toProd : IsClosed (range toProd) := by
  rw [range_toProd]
  refine (isClosed_eq ((continuous_eval_const 0).comp continuous_snd)
    continuous_const).inter (isClosed_iInter fun u => isClosed_eq
      ((continuous_eval_const u).comp continuous_snd) ?_)
  exact continuous_eval.comp (continuous_snd.prodMk (continuous_const.min continuous_fst))

instance : CompleteSpace StoppedPath :=
  (completeSpace_iff_isComplete_range isometry_toProd.isUniformInducing).2
    isClosed_range_toProd.isComplete

-- The stopped path `(φ, s)` of a continuous `φ : [0, n] → ℝ` with `φ 0 = 0`, stopped at `s ≤ n`.
private noncomputable def ofIcc (n : ℝ≥0)
    (x : {φ : C(Icc (0 : ℝ≥0) n, ℝ) // φ ⟨0, le_rfl, zero_le⟩ = 0} × Icc (0 : ℝ≥0) n) :
    StoppedPath :=
  ⟨x.2, ⟨fun u => x.1.1 ⟨u, u.2.1, u.2.2.trans x.2.2.2⟩,
    x.1.1.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
    x.1.2⟩

private lemma continuous_ofIcc (n : ℝ≥0) : Continuous (ofIcc n) := by
  let c : C(Icc (0 : ℝ≥0) n × Icc (0 : ℝ≥0) n, Icc (0 : ℝ≥0) n) :=
    ⟨fun y => ⟨min y.2.1 y.1.1, zero_le, (min_le_right _ _).trans y.1.2.2⟩,
      ((continuous_subtype_val.comp continuous_snd).min
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  let clamp : C(ℝ≥0, Icc (0 : ℝ≥0) n) :=
    ⟨fun u => ⟨min u n, zero_le, min_le_right _ _⟩,
      (continuous_id.min continuous_const).subtype_mk _⟩
  let H := fun x : {φ : C(Icc (0 : ℝ≥0) n, ℝ) // φ ⟨0, le_rfl, zero_le⟩ = 0} × Icc (0 : ℝ≥0) n =>
    ((ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ≥0) n) ℝ)
      (x.1.1.comp (c.curry x.2))).compContinuous clamp
  have hH : Continuous H :=
    (BoundedContinuousFunction.lipschitz_compContinuous clamp).continuous.comp
      ((ContinuousMap.isometryEquivBoundedOfCompact _ ℝ).continuous.comp
        (ContinuousMap.continuous_comp'.comp ((c.curry.continuous.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))))
  have heq : toProd ∘ ofIcc n = fun x => (x.2.1, H x) := by
    funext x
    refine Prod.ext (by rfl) (BoundedContinuousFunction.ext fun u => ?_)
    change x.1.1 ⟨min u x.2.1, zero_le, (min_le_right _ _).trans x.2.2.2⟩ =
      x.1.1 ⟨min (min u n) x.2.1, zero_le, (min_le_right _ _).trans x.2.2.2⟩
    congr 2
    rw [min_assoc, min_eq_right x.2.2.2]
  rw [isometry_toProd.isEmbedding.continuous_iff, heq]
  exact (continuous_subtype_val.comp continuous_snd).prodMk hH

private lemma mem_range_ofIcc {n : ℝ≥0} (p : StoppedPath) (hp : p.time ≤ n) :
    p ∈ range (ofIcc n) := by
  refine ⟨(⟨⟨fun u => p.extend u, p.continuous_extend.comp continuous_subtype_val⟩,
    p.extend_zero⟩, ⟨p.time, zero_le, hp⟩), ext_extend (by rfl) fun u => ?_⟩
  exact p.extend_min u

instance : TopologicalSpace.SeparableSpace StoppedPath := by
  refine TopologicalSpace.isSeparable_univ_iff.1 ?_
  have : (univ : Set StoppedPath) = ⋃ n : ℕ, range (ofIcc n) :=
    (eq_univ_of_forall fun p => mem_iUnion.2 ⟨⌈(p.time : ℝ≥0)⌉₊,
      mem_range_ofIcc p (Nat.le_ceil _)⟩).symm
  rw [this]
  exact TopologicalSpace.IsSeparable.iUnion fun n =>
    TopologicalSpace.isSeparable_range (continuous_ofIcc n)

/-- **The space of stopped paths is Polish.** With the topology of the metric `d_S`
(`StoppedPath.dist_of_time_le`), the space of stopped paths is a Polish space.

Source: stated without proof in [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport
and Skorokhod embedding* (§3.1, p. 344)][beiglbock2017optimal]; the proof is derived here:
`d_S` is complete, as `S` embeds isometrically, with closed image, into `ℝ≥0 × (ℝ≥0 →ᵇ ℝ)`,
and `S` is separable, as for every `n` the stopped paths of time at most `n` are a continuous
image of a separable space of continuous functions on `[0, n]`. -/
theorem polishSpace : PolishSpace StoppedPath := inferInstance

/-- **Concatenation of stopped paths.** For stopped paths `(f, s)` and `(h, u)`, the stopped path
`(f ⊕ h, s + u)` with `(f ⊕ h) r = f r` for `r ≤ s` and `(f ⊕ h) r = f s + h (r - s)` for
`s < r ≤ s + u` (`StoppedPath.concat_path_of_le`, `StoppedPath.concat_path_of_lt`).

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.3, p. 332)][beiglbock2017optimal]. -/
noncomputable def concat : StoppedPath where
  time := p.time + q.time
  path := ⟨fun r => p.extend r + q.extend (r - p.time),
    (p.continuous_extend.comp continuous_subtype_val).add
      (q.continuous_extend.comp (continuous_subtype_val.sub continuous_const))⟩
  path_zero := by simp

lemma concat_path_of_le (u : Icc (0 : ℝ≥0) (p.time + q.time)) (hu : (u : ℝ≥0) ≤ p.time) :
    (p.concat q).path u = p.path ⟨u, zero_le, hu⟩ := by
  change p.extend u + q.extend (u - p.time) = _
  rw [tsub_eq_zero_of_le hu, extend_zero, add_zero, p.extend_of_le hu]

lemma concat_path_of_lt (u : Icc (0 : ℝ≥0) (p.time + q.time)) (hu : p.time < u) :
    (p.concat q).path u = p.path ⟨p.time, zero_le, le_rfl⟩ +
      q.path ⟨u - p.time, zero_le, tsub_le_iff_left.2 u.2.2⟩ := by
  change p.extend u + q.extend (u - p.time) = _
  rw [p.extend_of_time_le hu.le, p.extend_of_le le_rfl,
    q.extend_of_le (tsub_le_iff_left.2 u.2.2)]

/-- **A path started at `0` and stopped at `t`.** For `x : ℝ≥0 → ℝ` and `t : ℝ≥0`, the stopped
path `((x u)_{u ≤ t}, t)` when `x` is continuous on `[0, t]` and `x 0 = 0`; otherwise the
constant path `0` stopped at `t`, a convention for the null event on which a Brownian path
fails these conditions.

Source: defined here. -/
noncomputable def ofPath (x : ℝ≥0 → ℝ) (t : ℝ≥0) : StoppedPath :=
  open Classical in if h : Continuous (fun u : Icc (0 : ℝ≥0) t => x u) ∧ x 0 = 0 then
    ⟨t, ⟨fun u => x u, h.1⟩, h.2⟩
  else ⟨t, 0, rfl⟩

lemma ofPath_time (x : ℝ≥0 → ℝ) (t : ℝ≥0) : (ofPath x t).time = t := by
  unfold ofPath
  split_ifs <;> rfl

end StoppedPath

/-- **The cost of going on after a stopped path.** For `γ : S → ℝ` and a stopped path `(f, s)`,
the cost `γ^{(f, s) ⊕}(h, u) = γ(f ⊕ h, s + u)` of the stopped paths `(h, u)`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.3, (1.5), p. 332)][beiglbock2017optimal]. -/
noncomputable def continuationCost (γ : StoppedPath → ℝ) (p : StoppedPath) : StoppedPath → ℝ :=
  fun q => γ (p.concat q)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The stopped path of a process at a random time.** For a process `B` and a random time `τ`,
the stopped path `((B_t(ω))_{t ≤ τ(ω)}, τ(ω))` (`StoppedPath.ofPath`). Where `τ(ω) = ∞`, the time
is `WithTop.untopA` of `∞`, as in Mathlib's `stoppedValue`; the stopping times used here are
finite almost surely.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.2, (OptSEP), p. 329)][beiglbock2017optimal], where it is written `((B_t)_{t ≤ τ}, τ)`; the
conventions off continuous paths and at `∞` are chosen here. -/
noncomputable def stoppedPathOf (B : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : StoppedPath :=
  StoppedPath.ofPath (fun u => B u ω) (τ ω).untopA

/-- **A stochastic basis for the Skorokhod embedding problem.** The filtered probability space
`(Ω, 𝒢, (𝒢_t)_{t ≥ 0}, P)` supports a Brownian motion `B` started at `0` and a uniformly
distributed `𝒢_0`-measurable random variable independent of `B`. Here `B` is a Brownian motion
for the filtration: `IsBrownianReal B P`, adapted to `𝒢`, with each increment `B_t - B_s`,
`s ≤ t`, independent of `𝒢_s`; every path `t ↦ B_t(ω)` is continuous and starts at `0`; and the
uniform variable takes values in `[0, 1]`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.2, p. 329; §1.7, p. 337)][beiglbock2017optimal]. The source speaks of a Brownian motion on the
basis. Reading it as one for the filtration (adapted, with increments independent of the past),
and as a process whose every path lies in `C₀(ℝ₊)`, follows its Lemma 3.11 (pp. 349–350), which
maps `ω` to the path `(B_t(ω))_{t ≥ 0} ∈ C₀(ℝ₊)` and uses that `B` is a Brownian motion for the
augmented filtration; these conditions are the reading here. With every path continuous and
started at `0`, `stoppedPathOf B τ ω` always reads the path of `B` itself, never the convention of
`StoppedPath.ofPath`. -/
structure IsSkorokhodBasis (𝒢 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- `B` is a Brownian motion (continuous paths almost surely, `B 0 = 0` almost surely). -/
  isBrownianReal : IsBrownianReal B P
  /-- `B` is adapted to `𝒢`. -/
  adapted : Adapted 𝒢 B
  /-- The increments of `B` are independent of the past of `𝒢`. -/
  indep_increment : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝒢 s) P
  /-- Every path of `B` is continuous. -/
  continuous_path : ∀ ω, Continuous fun t => B t ω
  /-- Every path of `B` starts at `0`. -/
  path_zero : ∀ ω, B 0 ω = 0
  /-- There is a `𝒢_0`-measurable uniform random variable on `[0, 1]` independent of `B`. -/
  exists_uniform : ∃ U : Ω → ℝ, Measurable[𝒢 0] U ∧ pdf.IsUniform U (Icc 0 1) P ∧
    IndepFun U (fun ω t => B t ω) P

/-- **The target measure of the Skorokhod embedding problem.** A probability measure `μ` on `ℝ`
with `∫ x dμ = 0` and `∫ x² dμ < ∞`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1, p. 328)][beiglbock2017optimal]. -/
structure IsSkorokhodTarget (μ : Measure ℝ) : Prop where
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- `μ` has finite second moment. -/
  integrable_sq : Integrable (fun x => x ^ 2) μ
  /-- `μ` is centered. -/
  integral_id : ∫ x, x ∂μ = 0

/-- **Solutions of the Skorokhod embedding problem.** A stopping time `τ` of the filtration `𝒢`
solves (SEP) for `μ` if `B_τ` has law `μ` and `E[τ] < ∞`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1, (SEP), p. 328)][beiglbock2017optimal]. -/
def SolvesSEP (𝒢 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (μ : Measure ℝ)
    (τ : Ω → WithTop ℝ≥0) : Prop :=
  IsStoppingTime 𝒢 τ ∧ HasLaw (stoppedValue B τ) μ P ∧ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞

/-- **The value of the optimal Skorokhod embedding problem.** For `γ : S → ℝ`,
`P_γ = inf {E[γ((B_t)_{t ≤ τ}, τ)] : τ solves (SEP)}`, the infimum in `EReal` of the
expectations that exist (`HasExtendedLebesgueIntegral`); when the problem is well posed
(`IsWellPosed`) every solution has one.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.2, (OptSEP), p. 329)][beiglbock2017optimal]. -/
noncomputable def optimalValue (𝒢 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (μ : Measure ℝ) (γ : StoppedPath → ℝ) : EReal :=
  ⨅ (τ : Ω → WithTop ℝ≥0) (L : EReal) (_ : SolvesSEP 𝒢 B P μ τ ∧
    HasExtendedLebesgueIntegral (fun ω => (γ (stoppedPathOf B τ ω) : EReal)) L P), L

/-- **Well-posedness of the optimal Skorokhod embedding problem.** The problem is well posed if
`E[γ((B_t)_{t ≤ τ}, τ)]` exists with a value in `(-∞, ∞]` for every solution `τ` of (SEP) and is
finite for one of them.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.2, pp. 329–330)][beiglbock2017optimal]. -/
def IsWellPosed (𝒢 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (μ : Measure ℝ)
    (γ : StoppedPath → ℝ) : Prop :=
  (∀ τ, SolvesSEP 𝒢 B P μ τ → ∃ L : EReal, L ≠ ⊥ ∧
      HasExtendedLebesgueIntegral (fun ω => (γ (stoppedPathOf B τ ω) : EReal)) L P) ∧
    ∃ τ, SolvesSEP 𝒢 B P μ τ ∧ ∃ L : ℝ,
      HasExtendedLebesgueIntegral (fun ω => (γ (stoppedPathOf B τ ω) : EReal)) L P

/-- **Optimal Skorokhod embeddings.** A solution `τ` of (SEP) solves the optimal Skorokhod
embedding problem for `γ` if `E[γ((B_t)_{t ≤ τ}, τ)]` exists and equals `P_γ`
(`optimalValue`).

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.2, (OptSEP), p. 329)][beiglbock2017optimal]. -/
def IsOptimalSEP (𝒢 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (μ : Measure ℝ)
    (γ : StoppedPath → ℝ) (τ : Ω → WithTop ℝ≥0) : Prop :=
  SolvesSEP 𝒢 B P μ τ ∧
    HasExtendedLebesgueIntegral (fun ω => (γ (stoppedPathOf B τ ω) : EReal))
      (optimalValue 𝒢 B P μ γ) P

/-- **Stop-go pairs.** A pair `((f, s), (g, t))` of stopped paths is a stop-go pair for `γ`, written
`((f, s), (g, t)) ∈ SG`, if `f s = g t` and
`E[γ^{(f, s) ⊕}((B_u)_{u ≤ σ}, σ)] + γ(g, t) > γ(f, s) + E[γ^{(g, t) ⊕}((B_u)_{u ≤ σ}, σ)]`
for every stopping time `σ` of the natural filtration of `B` with `0 < E[σ] < ∞` for which both
sides are defined and the left side is finite. A side is defined when its expectation exists
(`HasExtendedLebesgueIntegral`), and the natural filtration at time `t` is the σ-algebra
generated by the `B_u`, `u ≤ t`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.3, Definition 1.4 and (1.6), p. 332)][beiglbock2017optimal]. -/
def stopGoPairs (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (γ : StoppedPath → ℝ) :
    Set (StoppedPath × StoppedPath) :=
  {x | x.1.path ⟨x.1.time, zero_le, le_rfl⟩ = x.2.path ⟨x.2.time, zero_le, le_rfl⟩ ∧
    ∀ σ : Ω → WithTop ℝ≥0,
      (∀ t : ℝ≥0, MeasurableSet[⨆ u ≤ t, MeasurableSpace.comap (B u) inferInstance]
        {ω | σ ω ≤ t}) →
      0 < ∫⁻ ω, (σ ω : ℝ≥0∞) ∂P → ∫⁻ ω, (σ ω : ℝ≥0∞) ∂P < ∞ →
      ∀ L₁ L₂ : EReal,
        HasExtendedLebesgueIntegral
          (fun ω => (continuationCost γ x.1 (stoppedPathOf B σ ω) : EReal)) L₁ P →
        HasExtendedLebesgueIntegral
          (fun ω => (continuationCost γ x.2 (stoppedPathOf B σ ω) : EReal)) L₂ P →
        L₁ ≠ ⊥ → L₁ ≠ ⊤ → (γ x.1 : EReal) + L₂ < L₁ + γ x.2}

/-- **Going paths.** For a set `Γ` of stopped paths,
`Γ^< = {(f, s) : some (f̃, s̃) ∈ Γ has s < s̃ and f̃ = f on [0, s]}`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.3, (1.7), p. 333)][beiglbock2017optimal]. -/
def goingPaths (Γ : Set StoppedPath) : Set StoppedPath :=
  {p | ∃ q ∈ Γ, p.time < q.time ∧ ∀ u : Icc (0 : ℝ≥0) p.time, q.extend u = p.path u}

/-- **`γ`-monotone sets.** A set `Γ` of stopped paths is `γ`-monotone if `Γ^< × Γ` contains no
stop-go pair: `SG ∩ (Γ^< × Γ) = ∅`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.3, Definition 1.5 and (1.8), p. 333)][beiglbock2017optimal]. -/
def IsGammaMonotone (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (γ : StoppedPath → ℝ)
    (Γ : Set StoppedPath) : Prop :=
  stopGoPairs B P γ ∩ goingPaths Γ ×ˢ Γ = ∅

/-- **Barriers.** A barrier is a Borel set `R ⊆ ℝ₊ × ℝ` such that `(s, x) ∈ R` and `s < t` imply
`(t, x) ∈ R`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§1.1, p. 329)][beiglbock2017optimal]. The source's §2.1 (p. 338) recalls the definition for
closed sets, in Root's terminology. -/
def IsBarrier (R : Set (ℝ≥0 × ℝ)) : Prop :=
  MeasurableSet R ∧ ∀ s t : ℝ≥0, ∀ x : ℝ, (s, x) ∈ R → s < t → (t, x) ∈ R

/-- **Inverse barriers.** An inverse barrier is a set `R ⊆ ℝ₊ × ℝ` such that `(s, x) ∈ R` and
`t < s` imply `(t, x) ∈ R`.

Source: [M. Beiglböck, A. M. G. Cox and M. Huesmann, *Optimal transport and Skorokhod embedding*
(§2.2, p. 340)][beiglbock2017optimal]. -/
def IsInverseBarrier (R : Set (ℝ≥0 × ℝ)) : Prop :=
  ∀ s t : ℝ≥0, ∀ x : ℝ, (s, x) ∈ R → t < s → (t, x) ∈ R

end MathlibExt.MeasureTheory.OptimalTransport.SkorokhodEmbedding
