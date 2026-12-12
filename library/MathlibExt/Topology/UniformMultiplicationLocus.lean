/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity points of multiplication for uniform convergence

The function spaces here consist of all functions, including unbounded ones. A criterion for
a coordinatewise operation to be continuous at a given function reduces the question to one
radius that works at every input coordinate. For multiplication this radius exists precisely
when both factors have bounded range.
-/

public section

open Filter Set Bornology
open scoped Topology UniformConvergence

namespace MathlibExt.UniformOperations

/-- **Continuity of a coordinatewise operation requires one radius for all coordinates.**
Let $X$ be a set and $E,F$ pseudometric spaces. Given maps $T_x:E\to F$ for $x\in X$,
let $T$ act on functions by $T(h)(x)=T_x(h(x))$. In the uniform convergence topologies,
$T$ is continuous at $f$ exactly when for every $\varepsilon>0$ some $\delta>0$ satisfies
$d_F(T_x(f(x)),T_x(y))<\varepsilon$ for all $x\in X$ and all $y$ with $d_E(f(x),y)<\delta$.

Source: proved here. For the related failure of multiplication to preserve uniform limits, see
Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.6, p. 232, https://www.jirka.org/ra/.
The criterion for a family of coordinate maps is separate from the exercise. -/
theorem continuousAt_coordinatewise_iff {X E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (T : X → E → F) (f : X →ᵤ E) :
    ContinuousAt (fun h : X →ᵤ E ↦ UniformFun.ofFun (fun x ↦ T x (h x))) f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y, dist (f x) y < δ → dist (T x (f x)) (T x y) < ε := by
  classical
  let A (h : X →ᵤ E) : X →ᵤ F := UniformFun.ofFun (fun x ↦ T x (h x))
  change Tendsto A (𝓝 f) (𝓝 (A f)) ↔ _
  rw [(UniformFun.hasBasis_nhds_of_basis X E f Metric.uniformity_basis_dist).tendsto_iff
    (UniformFun.hasBasis_nhds_of_basis X F (A f) Metric.uniformity_basis_dist)]
  change (∀ ε > 0, ∃ δ > 0, ∀ h : X →ᵤ E, (∀ x, dist (f x) (h x) < δ) →
    ∀ x, dist (T x (f x)) (T x (h x)) < ε) ↔ _
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hall⟩ := h ε hε
    refine ⟨δ, hδ, fun x y hy ↦ ?_⟩
    let v : X →ᵤ E := UniformFun.ofFun (fun z ↦ if z = x then y else f z)
    have hv : ∀ z, dist (f z) (v z) < δ := by
      intro z
      change dist (f z) (if z = x then y else f z) < δ
      by_cases hz : z = x
      · subst z; simpa using hy
      · simpa [hz] using hδ
    have vx : v x = y := by change (if x = x then y else f x) = y; simp
    simpa only [vx] using hall v hv x
  · intro h ε hε
    obtain ⟨δ, hδ, hT⟩ := h ε hε
    exact ⟨δ, hδ, fun g hg x ↦ hT x (g x) (hg x)⟩

private theorem bounded_range_iff {X : Type*} (f : X → ℝ) :
    IsBounded (range f) ↔ ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  simp only [Set.range_subset_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero]

/-- **Pointwise multiplication is continuous for uniform convergence exactly at bounded pairs.**
On the space of all real functions on a set $X$, equip each factor and the target with the
topology of uniform convergence. The map $(f,g)\mapsto fg$ is continuous at $(f,g)$ if and
only if each of $f$ and $g$ has bounded range. The functions need not be continuous, and $X$
need not have a topology.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.6, p. 232,
https://www.jirka.org/ra/, asks for a product counterexample; its hint suggests taking both
limit functions to be the identity on the real line. The full continuity locus is derived here. -/
theorem continuousAt_pointwise_mul_iff {X : Type*} (f g : X →ᵤ ℝ) :
    ContinuousAt (fun p : (X →ᵤ ℝ) × (X →ᵤ ℝ) ↦ UniformFun.ofFun (fun x ↦ p.1 x * p.2 x))
      (f, g) ↔ IsBounded (range (UniformFun.toFun f)) ∧ IsBounded (range (UniformFun.toFun g)) := by
  let fg : X →ᵤ ℝ × ℝ := UniformFun.ofFun (fun x ↦ (f x, g x))
  let mul (p : (X →ᵤ ℝ) × (X →ᵤ ℝ)) : X →ᵤ ℝ := UniformFun.ofFun (fun x ↦ p.1 x * p.2 x)
  let eqv := (UniformFun.uniformEquivProdArrow (α := X) (β := ℝ) (γ := ℝ)).toHomeomorph
  change ContinuousAt mul (eqv fg) ↔ _
  rw [← eqv.comp_continuousAt_iff' mul fg]
  change ContinuousAt (fun v : X →ᵤ ℝ × ℝ ↦ UniformFun.ofFun (fun x ↦ (v x).1 * (v x).2)) fg ↔ _
  rw [continuousAt_coordinatewise_iff (fun (_ : X) (p : ℝ × ℝ) ↦ p.1 * p.2) fg,
    bounded_range_iff, bounded_range_iff]
  change (∀ ε > 0, ∃ δ > 0, ∀ x (p : ℝ × ℝ), dist (f x, g x) p < δ →
    dist (f x * g x) (p.1 * p.2) < ε) ↔ (∃ M : ℝ, ∀ x, |f x| ≤ M) ∧ (∃ M : ℝ, ∀ x, |g x| ≤ M)
  constructor
  · intro hc
    obtain ⟨δ, hδ, h⟩ := hc 1 zero_lt_one
    let t := δ / 2
    have ht : 0 < t := half_pos hδ
    have near (a : ℝ) : dist a (a + t) < δ := by
      rw [Real.dist_eq, show a - (a + t) = -t by ring, abs_neg, abs_of_pos ht]
      exact half_lt_self hδ
    constructor
    · refine ⟨1 / t, fun x ↦ (le_div_iff₀ ht).mpr ?_⟩
      have H := h x (f x, g x + t) (by simpa using near (g x))
      rw [Real.dist_eq, show f x * g x - f x * (g x + t) = -(f x * t) by ring,
        abs_neg, abs_mul, abs_of_pos ht] at H
      exact H.le
    · refine ⟨1 / t, fun x ↦ (le_div_iff₀ ht).mpr ?_⟩
      have H := h x (f x + t, g x) (by simpa using near (f x))
      rw [Real.dist_eq, show f x * g x - (f x + t) * g x = -(g x * t) by ring,
        abs_neg, abs_mul, abs_of_pos ht] at H
      exact H.le
  · rintro ⟨⟨M, hf⟩, ⟨N, hg⟩⟩ ε hε
    let B := |M| + |N| + 2
    have hB : 0 < B := by dsimp [B]; positivity
    let δ := min 1 (ε / B)
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hB)
    refine ⟨δ, hδ, fun x p hp ↦ ?_⟩
    rcases p with ⟨a, b⟩
    rw [Prod.dist_eq] at hp
    obtain ⟨ha, hb⟩ := max_lt_iff.mp hp
    change dist (f x) a < δ at ha; change dist (g x) b < δ at hb
    rw [Real.dist_eq] at ha hb ⊢
    have hab : |a| ≤ |M| + 1 := by
      have H := abs_add_le (f x) (a - f x)
      rw [show f x + (a - f x) = a by ring, abs_sub_comm a] at H
      linarith [hf x, le_abs_self M, min_le_left (1 : ℝ) (ε / B)]
    have h1 : |f x - a| * |g x| ≤ δ * |N| :=
      mul_le_mul ha.le ((hg x).trans (le_abs_self N)) (abs_nonneg _) hδ.le
    have h2 : |a| * |g x - b| ≤ (|M| + 1) * δ :=
      mul_le_mul hab hb.le (abs_nonneg _) (by positivity)
    have hstrict : |f x - a| * |g x| + |a| * |g x - b| < δ * B := by
      dsimp [B]; nlinarith only [h1, h2, hδ]
    have he : δ * B ≤ ε := (le_div_iff₀ hB).mp (min_le_right _ _)
    calc |f x * g x - a * b| = |(f x - a) * g x + a * (g x - b)| := by ring_nf
         _ ≤ |f x - a| * |g x| + |a| * |g x - b| := by
           simpa only [abs_mul] using abs_add_le ((f x - a) * g x) (a * (g x - b))
         _ < ε := hstrict.trans_le he

end MathlibExt.UniformOperations
