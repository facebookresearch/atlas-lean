/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

/-!
# Uniform convergence of iterates and the persistent image

The persistent image of a self-map of a metric space is the intersection of the ranges of its
iterates. Uniform convergence of the iterates forces every persistent point to be fixed. For a
continuous self-map of a compact metric space, the iterates converge uniformly if every persistent
point is fixed and the iterates are equicontinuous there, testing nearby points in the whole space.
-/

public section

open Function Set Filter Metric
open scoped Topology

namespace MathlibExt.UniformIterateCore

variable {X : Type*} [MetricSpace X] {f L : X → X}

/-- **Uniform convergence of iterates fixes every point in all their images.**
Let $f:X\to X$ be a self-map of a metric space and $S\subseteq X$. If its iterates converge
uniformly on $S$, then $f(y)=y$ for every $y\in\bigcap_n f^n(S)$. The set need not be invariant,
and continuity is not required.

Source: proved here. -/
theorem fixed_of_persistent_image {s : Set X}
    (h : TendstoUniformlyOn (fun n : ℕ ↦ f^[n]) L atTop s) {y : X}
    (hy : y ∈ ⋂ n : ℕ, (f^[n]) '' s) : f y = y := by
  by_contra hn
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn _ (dist_pos.mpr hn)
  obtain ⟨x, hx, eq⟩ := mem_iInter.mp hy N
  have bound := hN (N+1) (by omega) N le_rfl x hx
  rw [iterate_succ_apply', eq] at bound
  exact bound.false

private lemma equicont_of_limit (hf : Continuous f)
    (h : TendstoUniformly (fun n : ℕ ↦ f^[n]) L atTop) (y : X) :
    EquicontinuousAt (fun n : ℕ ↦ f^[n]) y := by
  have hc := h.continuous (Frequently.of_forall hf.iterate)
  apply Metric.equicontinuousAt_iff_right.mpr; intro ε he
  have third : 0 < ε/3 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp h _ third)
  have near := Metric.tendsto_nhds.mp (hc.tendsto y) (ε/3) third
  have early (n : ℕ) : ∀ᶠ x in 𝓝 y, dist ((f^[n]) x) ((f^[n]) y) < ε :=
    Metric.tendsto_nhds.mp ((hf.iterate n).tendsto y) _ he
  filter_upwards [near, (Finset.range N).eventually_all.mpr fun i _ ↦ early i] with x hx hi n
  rcases lt_or_ge n N with hn | hn
  · rw [dist_comm]; exact hi n (Finset.mem_range.mpr hn)
  · calc dist ((f^[n]) y) ((f^[n]) x)
          ≤ dist ((f^[n]) y) (L y) + dist (L y) (L x) + dist (L x) ((f^[n]) x) :=
            dist_triangle4 ..
        _ < ε := by rw [dist_comm _ (L y), dist_comm (L y) (L x)]; linarith [hN n hn y, hN n hn x]

private lemma core_cluster [CompactSpace X] (hf : Continuous f) (u : ℕ → X) :
    ∃ y ∈ ⋂ k : ℕ, range f^[k], ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j ↦ (f^[φ j]) (u (φ j))) atTop (𝓝 y) := by
  obtain ⟨y, φ, strict, conv⟩ := CompactSpace.tendsto_subseq (fun n ↦ (f^[n]) (u n))
  refine ⟨y, mem_iInter.mpr (fun k ↦ ?_), φ, strict, conv⟩
  apply (isCompact_range (hf.iterate k)).isClosed.mem_of_tendsto conv
  filter_upwards [eventually_ge_atTop k] with j hj
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hj.trans (strict.id_le j))
  exact ⟨(f^[d]) (u (φ j)), by dsimp; rw [hd, iterate_add_apply]⟩

/-- **A compact-space criterion for uniform convergence of iterates using the persistent image.**
For a continuous self-map $f$ of a compact metric space, the iterates have a uniform limit
if and only if every point in $\bigcap_n f^n(X)$ is fixed and the family of iterates is
equicontinuous at each such point.

Source: proved here. -/
theorem uniform_limit_iff_on_core [CompactSpace X] (hf : Continuous f) :
    (∃ L : X → X, TendstoUniformly (fun n : ℕ ↦ f^[n]) L atTop) ↔
      ∀ y ∈ ⋂ n : ℕ, range f^[n], f y = y ∧ EquicontinuousAt (fun n : ℕ ↦ f^[n]) y := by
  constructor
  · rintro ⟨L, h⟩ y hy
    refine ⟨fixed_of_persistent_image (tendstoUniformlyOn_univ.mpr h) ?_, equicont_of_limit hf h y⟩
    simpa only [image_univ] using hy
  · intro condition
    suffices hc : UniformCauchySeqOn (fun n : ℕ ↦ f^[n]) atTop univ by
      choose L hL using fun x : X ↦ cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ x))
      exact ⟨L, tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto fun x _ ↦ hL x)⟩
    rw [Metric.uniformCauchySeqOn_iff]; by_contra! bad
    obtain ⟨ε, he, bad⟩ := bad
    choose p hp q hq u _ hu using bad
    obtain ⟨y, hy, φ, _, conv⟩ := core_cluster hf u
    obtain ⟨fy, eqc⟩ := condition y hy
    have fixed (n : ℕ) : (f^[n]) y = y := (show IsFixedPt f y from fy).iterate n
    obtain ⟨δ, hd, near⟩ := Metric.equicontinuousAt_iff.mp eqc (ε/2) (by linarith)
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp conv δ hd).exists
    let N := φ j
    have bnd (m : ℕ) (hm : N ≤ m) : dist y ((f^[m]) (u N)) < ε/2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm N d, iterate_add_apply]; simpa only [fixed] using near _ hj d
    have lin := dist_triangle_left ((f^[p N]) (u N)) ((f^[q N]) (u N)) y
    linarith [hu N, bnd (p N) (hp N), bnd (q N) (hq N)]

/-- **The uniform limit of continuous iterates retracts onto their persistent image.**
Let $f:X\to X$ be a continuous self-map of a metric space. If its iterates converge uniformly
to $L$, the image of $L$ equals $\bigcap_n f^n(X)$. The map $L$ is continuous and idempotent,
and $L\circ f=f\circ L=L$.
No compactness is required for these conclusions.

Source: proved here. -/
theorem limit_retracts_onto_core (hf : Continuous f)
    (h : TendstoUniformly (fun n : ℕ ↦ f^[n]) L atTop) :
    Continuous L ∧ range L = ⋂ n : ℕ, range f^[n] ∧ L ∘ L = L ∧ L ∘ f = L ∧ f ∘ L = L := by
  have right (x : X) : L (f x) = L x := by
    apply tendsto_nhds_unique (h.tendsto_at (f x))
    simpa only [comp_def, iterate_succ_apply] using
      (h.tendsto_at x).comp (tendsto_add_atTop_nat 1)
  have left (x : X) : f (L x) = L x := by
    apply tendsto_nhds_unique ((hf.tendsto (L x)).comp (h.tendsto_at x))
    simpa only [comp_def, iterate_succ_apply'] using
      (h.tendsto_at x).comp (tendsto_add_atTop_nat 1)
  have stays {x : X} (hx : IsFixedPt f x) : L x = x := by
    apply tendsto_nhds_unique (h.tendsto_at x)
    exact tendsto_const_nhds.congr (fun n ↦ (hx.iterate n).symm)
  refine ⟨h.continuous (Frequently.of_forall hf.iterate), ?_,
    funext (fun x ↦ stays (left x)), funext right, funext left⟩
  ext y; constructor
  · rintro ⟨x, rfl⟩
    exact mem_iInter.mpr fun n ↦ ⟨L x, (show IsFixedPt f (L x) from left x).iterate n⟩
  · intro hy; refine ⟨y, stays (fixed_of_persistent_image (tendstoUniformlyOn_univ.mpr h) ?_)⟩
    simpa only [image_univ] using hy

end MathlibExt.UniformIterateCore
