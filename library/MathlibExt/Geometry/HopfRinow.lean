/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Geometry/HopfRinow.lean` (leanprover/lean-eval,
https://github.com/leanprover/lean-eval), problem `hopf_rinow`, at commit
38361be884302c7edce1908c4aef8296eb2cb27e (manifest `manifests/problems/hopf_rinow.toml`, rev 1,
submitter Kim Morrison, status active): the definitions `IsGeodesic` and
`IsGeodesicallyComplete` and the statement of `hopf_rinow`, with the docstrings and comments they
had in the former wanted module `WantedExt/Geometry/HopfRinowWanted.lean`, and most of that
module's documentation.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison (problem submitter)
Licensed under the Apache License, Version 2.0 (the "License"); you may not use these portions
except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). Changes made: converted each
`@[eval_problem]` theorem into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with `Batteries.Util.ProofWanted`, inlined any
`LeanEval` helper modules, and placed the declarations in the
`MathlibExt.Geometry.HopfRinowWanted` namespace. Mathematical statements are unchanged. Later
change (ATLAS, 2026): the `theorem_wanted` was proved and the declarations moved from
`WantedExt/Geometry/HopfRinowWanted.lean` to this `MathlibExt` module with unchanged names and
statements, the link in a citation was dropped, the module documentation was edited, and the
imports of `Batteries.Util.ProofWanted` and of all of Mathlib were replaced by narrower imports.

The rest of this file is new ATLAS work, not adapted from lean-eval: the proof of `hopf_rinow`, the
private lemmas it uses and the rest of the module documentation.
-/

module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import MathlibExt.Geometry.Manifold.Riemannian.LengthSpace
import MathlibExt.Geometry.Manifold.Riemannian.ShortGeodesics
import MathlibExt.Topology.MetricSpace.CohnVossen
import MathlibExt.Topology.MetricSpace.GeodesicExtension

/-!
# Hopf–Rinow theorem

For a connected, locally compact, finite-dimensional smooth Riemannian manifold `M` without
boundary, metric completeness and geodesic completeness are equivalent.

## Main definitions and results

* `IsGeodesic`: a path with locally linear `edist`, a metric formulation of affinely parametrised
  local minimising geodesics that needs no connection.
* `IsGeodesicallyComplete`: every geodesic on a bounded open interval extends to all of `ℝ`, the
  metric analogue of "the exponential map extends to the whole tangent bundle".
* `hopf_rinow`: the Hopf–Rinow theorem.

## Hypotheses

Finite dimensionality is essential: Hopf–Rinow fails on infinite-dimensional Riemannian Hilbert
manifolds. The `IsRiemannianManifold I M` hypothesis ties `edist` to `riemannianEDist`.

Smoothness of the metric tensor is also essential, and a bare `Bundle.RiemannianBundle` does not
provide it: it equips each fibre with an inner product but imposes no regularity across base
points, so the metric may be arbitrarily rough. We therefore require
`[IsContMDiffRiemannianBundle I ∞ E …]` (with its companion `[IsContinuousRiemannianBundle E …]`).
Without it the equivalence is false: a flat metric cone of apex angle `< 2π` is topologically `ℝ²`,
hence a boundaryless smooth manifold, and is connected, proper, locally compact and complete; but a
radial geodesic running into the apex admits no extension, so it is metrically complete yet not
geodesically complete.

The `[I.Boundaryless]` hypothesis is also essential: on a manifold *with* boundary the equivalence
fails. The closed interval `[0, 1]` (modelled on `𝓡∂ 1`) is metrically complete but not
geodesically complete — a geodesic running toward an endpoint cannot extend to all of `ℝ` — so the
backward direction `CompleteSpace M → IsGeodesicallyComplete M` breaks without it.

This statement was corrected twice, both times thanks to Lorenzo Luccioli using Harmonic's
Aristotle. On 2026-06-14 the missing `[I.Boundaryless]` was added, after a formal disproof via the
`[0, 1]` counterexample. On 2026-06-18 the missing metric-smoothness hypotheses were added, after
Aristotle flagged the flat-cone counterexample described above. Thanks to both.

## Implementation notes

The definitions and the statement keep the full names they had in the former wanted module, so the
namespace still reads `HopfRinowWanted` and repeats `Geometry`; the `dupNamespace` linter is turned
off for these declarations only. The continuity of the metric, `[IsContinuousRiemannianBundle E …]`,
follows from its smoothness and is not used in the proof.

`IsGeodesic` is `Metric.IsGeodesic`, and the hypothesis on `γ` in `IsGeodesicallyComplete` is
`Metric.IsGeodesicOn γ (Set.Ioo a b)`, up to the order of the arguments of the distance on `ℝ`.
-/

@[expose] public section

namespace MathlibExt.Geometry.HopfRinowWanted
open scoped Manifold ENNReal ContDiff
open Bundle

namespace Geometry

set_option linter.dupNamespace false in
/-- **Constant-speed geodesic in a metric space.** Let $M$ be an extended metric space with
distance $d$. A path $\gamma : \mathbb{R} \to M$ is a constant-speed geodesic if there is a real
number $c \ge 0$ such that every $t_0 \in \mathbb{R}$ has a $\delta > 0$ with
$d(\gamma(s), \gamma(t)) = c\,|t - s|$ for all real $s, t$ with $|s - t_0| < \delta$ and
$|t - t_0| < \delta$. -/
def IsGeodesic {M : Type*} [EMetricSpace M] (γ : ℝ → M) : Prop :=
  ∃ c : NNReal, ∀ t₀ : ℝ, ∃ δ > (0 : ℝ),
    ∀ s t : ℝ, |s - t₀| < δ → |t - t₀| < δ →
      edist (γ s) (γ t) = (c : ℝ≥0∞) * ENNReal.ofReal |t - s|

set_option linter.dupNamespace false in
/-- **Geodesically complete metric space.** An extended metric space $M$ with distance $d$ is
geodesically complete if the following holds for all real numbers $a < b$ and every path
$\gamma : \mathbb{R} \to M$. Suppose there is a real $c \ge 0$ such that every
$t_0 \in (a, b)$ has a $\delta > 0$ with $d(\gamma(s), \gamma(t)) = c\,|t - s|$ for all $s, t$
in the interval $(a, b) \cap (t_0 - \delta, t_0 + \delta)$. Then there is a constant-speed
geodesic $\tilde\gamma : \mathbb{R} \to M$ with $\tilde\gamma(t) = \gamma(t)$ for all
$t \in (a, b)$. -/
def IsGeodesicallyComplete (M : Type*) [EMetricSpace M] : Prop :=
  ∀ (a b : ℝ) (γ : ℝ → M), a < b →
    (∃ c : NNReal, ∀ t₀ ∈ Set.Ioo a b, ∃ δ > (0 : ℝ),
      ∀ s t : ℝ,
        s ∈ Set.Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        t ∈ Set.Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) →
        edist (γ s) (γ t) = (c : ℝ≥0∞) * ENNReal.ofReal |t - s|) →
    ∃ γext : ℝ → M, IsGeodesic γext ∧ ∀ t ∈ Set.Ioo a b, γext t = γ t

private theorem edist_real_eq (s t : ℝ) : edist s t = ENNReal.ofReal |t - s| := by
  rw [edist_dist, Real.dist_eq, abs_sub_comm]

/-- The constant-speed geodesics are the local geodesics defined for all times. -/
private theorem isGeodesic_iff {M : Type*} [EMetricSpace M] {γ : ℝ → M} :
    IsGeodesic γ ↔ Metric.IsGeodesic γ := by
  refine exists_congr fun c ↦ ⟨fun h t _ ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨δ, hδ, H⟩ := h t
    exact ⟨δ, hδ, fun t₁ _ t₂ _ h₁ h₂ ↦ by rw [edist_real_eq]; exact H t₁ t₂ h₁ h₂⟩
  · obtain ⟨δ, hδ, H⟩ := h t (Set.mem_univ t)
    exact ⟨δ, hδ, fun t₁ t₂ h₁ h₂ ↦ by
      rw [← edist_real_eq]; exact H t₁ (Set.mem_univ _) t₂ (Set.mem_univ _) h₁ h₂⟩

/-- Geodesic completeness in terms of the local geodesics on bounded open intervals. -/
private theorem isGeodesicallyComplete_iff {M : Type*} [EMetricSpace M] :
    IsGeodesicallyComplete M ↔ ∀ (a b : ℝ) (γ : ℝ → M), a < b →
      Metric.IsGeodesicOn γ (Set.Ioo a b) →
        ∃ γext : ℝ → M, Metric.IsGeodesic γext ∧ Set.EqOn γext γ (Set.Ioo a b) := by
  refine forall₄_congr fun a b γ _ ↦ imp_congr (exists_congr fun c ↦ forall₂_congr fun t₀ _ ↦
    exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_) (exists_congr fun γext ↦ ?_)
  · have hmem (s : ℝ) : s ∈ Set.Ioo (max a (t₀ - δ)) (min b (t₀ + δ)) ↔
        s ∈ Set.Ioo a b ∧ |s - t₀| < δ := by
      rw [Set.mem_Ioo, Set.mem_Ioo, max_lt_iff, lt_min_iff, abs_lt]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
        exact ⟨⟨h₁, h₃⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
        exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩
    simp only [hmem, edist_real_eq]
    exact ⟨fun h t₁ h₁ t₂ h₂ h₃ h₄ ↦ h t₁ t₂ ⟨h₁, h₃⟩ ⟨h₂, h₄⟩,
      fun h t₁ t₂ h₁ h₂ ↦ h t₁ h₁.1 t₂ h₂.1 h₁.2 h₂.2⟩
  · rw [isGeodesic_iff]
    rfl

/- **Hopf–Rinow theorem.** For a connected, locally compact,
finite-dimensional smooth Riemannian manifold `M` *without boundary*,
metric completeness and geodesic completeness are equivalent. -/
set_option linter.dupNamespace false in
/-- **Hopf–Rinow theorem.** Let $M$ be a connected, locally compact smooth manifold without
boundary, modelled on a finite-dimensional real normed space, with a smooth Riemannian metric
whose Riemannian distance is the (extended) distance of $M$. Then $M$ is geodesically complete
if and only if $M$ is complete for its distance.

Source: H. Hopf and W. Rinow, *Ueber den Begriff der vollständigen differentialgeometrischen
Fläche*, Comment. Math. Helv. 3 (1931), 209-225. Listed as §93 in O. Knill, *Some Fundamental
Theorems in Mathematics*. Via leanprover/lean-eval@38361be, problem `hopf_rinow`. -/
theorem hopf_rinow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless]
    (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [LocallyCompactSpace M] [ConnectedSpace M] :
    IsGeodesicallyComplete M ↔ CompleteSpace M := by
  -- the distance is finite, since the points at finite distance from `x` form a clopen set
  have hfin (x y : M) : edist x y ≠ ⊤ := by
    have hy : y ∈ Metric.eball x ⊤ := by
      rw [Metric.isClopen_eball_top.eq_univ ⟨x, Metric.mem_eball_self (by simp)⟩]
      exact Set.mem_univ y
    rw [edist_comm]
    exact ne_of_lt hy
  let : MetricSpace M := EMetricSpace.toMetricSpace hfin
  have hX : Metric.IsLengthSpace M := Manifold.isLengthSpace I
  rw [isGeodesicallyComplete_iff]
  constructor
  · intro h
    have hproper : ProperSpace M := by
      refine ⟨fun p r ↦ hX.isCompact_closedBall
        (fun y ↦ Metric.exists_isCompact_closedBall y) p (fun R hR σ _ hσ ↦ ?_) r⟩
      -- a shortest path defined on `[0, R)` extends beyond `R`, hence has a limit at `R`
      obtain ⟨γ, ⟨c, hc⟩, heq⟩ := h 0 R σ hR ⟨1, Metric.isGeodesicOnWithSpeed_iff_dist.2
        fun t _ ↦ ⟨1, one_pos, fun t₁ h₁ t₂ h₂ _ _ ↦ by
          rw [hσ t₁ ⟨h₁.1.le, h₁.2⟩ t₂ ⟨h₂.1.le, h₂.2⟩, NNReal.coe_one, one_mul]⟩⟩
      have hcont : Continuous γ := continuousOn_univ.1 hc.continuousOn
      refine ⟨γ R, ((hcont.tendsto R).mono_left nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hR] with t ht using heq ht
    infer_instance
  · rintro _ a b γ hab ⟨c, hc⟩
    obtain ⟨γ', heq, hγ'⟩ := hc.exists_extension_univ hab hX
      (Manifold.exists_ball_dist_eq_of_isGeodesicOnWithSpeed I)
      (Manifold.exists_ball_exists_dist_eq_add I)
    exact ⟨γ', ⟨c, hγ'⟩, heq⟩

end Geometry

end MathlibExt.Geometry.HopfRinowWanted
