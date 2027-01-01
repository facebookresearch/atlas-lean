/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.Topology.MetricSpace.PointedGromovHausdorff
public import MathlibExt.Topology.MetricSpace.MeasurableNet
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
/-!
# Pointed Gromov–Hausdorff convergence with Borel approximation maps
Gigli–Mondino–Savaré (2015), Definition pmGH,
requires Borel maps (complete separable spaces).
When every `X n` is separable, arbitrary maps
coincide with the Borel-map version;
no assumption on `Y` is needed.
Without separability the repository relation
is an extension of GMS, not GMS itself.
-/
@[expose] public section
noncomputable section
namespace GromovHausdorff
universe u v
/-- **Pointed Gromov–Hausdorff convergence with measurable maps.** Let $X_0, X_1, \dots$ be
separable pseudometric spaces, each with its Borel $\sigma$-algebra, with base points
$p_n \in X_n$, and let $Y$ be a pseudometric space with any $\sigma$-algebra and a base point
$q \in Y$. Then $(X_n, p_n)$ converges to $(Y, q)$ in the pointed Gromov–Hausdorff sense if and
only if for all $R > 0$ and $\varepsilon > 0$ there is $N$ such that for every $n \ge N$ there is
a map $f$ from the open ball $B(p_n, R)$ to $Y$, measurable for the subspace $\sigma$-algebra on
the ball, with $f(p_n) = q$, with $|d(f(x), f(y)) - d(x, y)| \le \varepsilon$ for all
$x, y \in B(p_n, R)$, and such that every point of the open ball $B(q, R - \varepsilon)$ is at
distance less than $\varepsilon$ from some point of the image of $f$.

So for separable spaces the approximating maps can be taken Borel, as Gigli–Mondino–Savaré
require. -/
theorem pointedGHConverges_iff_exists_measurable
    {X : ℕ → Type u} [∀ n, PseudoMetricSpace (X n)]
    [∀ n, TopologicalSpace.SeparableSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] {Y : Type v} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (p : ∀ n, X n) (q : Y) :
    PointedGHConverges p q ↔
      ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (_ : 0 < ε),
        ∀ᶠ n in Filter.atTop, ∃ f : ↥(Metric.ball (p n) R) → Y,
          Measurable f ∧ f ⟨p n, Metric.mem_ball_self hR⟩ = q ∧
            (∀ x y, |dist (f x) (f y) - dist (x : X n) (y : X n)| ≤ ε) ∧
            Metric.ball q (R - ε) ⊆ Metric.thickening ε (Set.range f) := by
  constructor
  · intro h R hR ε hε
    have hε4 : 0 < ε / 4 := by linarith
    have hev := h R hR (ε / 4) hε4
    refine Filter.Eventually.mono hev (fun n hn => ?_)
    obtain ⟨f, hbase, hdist, hcover⟩ := hn
    obtain ⟨u, ι, hu0, hιmeas, hι0, hclose⟩ := Metric.exists_measurable_index_dist_lt
      (⟨p n, Metric.mem_ball_self hR⟩ : ↥(Metric.ball (p n) R)) hε4
    have hfu : Measurable (f ∘ u) := measurable_from_nat
    have hsum : ε / 4 + (ε / 4 + ε / 4) ≤ ε := by linarith
    refine ⟨fun x => f (u (ι x)), hfu.comp hιmeas, ?_, ?_, ?_⟩
    · simp only [hι0, hu0, hbase]
    · intro x y
      have hnet := (dist_dist_dist_le x y (u (ι x)) (u (ι y))).trans
        (add_le_add (hclose x).le (hclose y).le)
      rw [← Real.dist_eq]
      refine (dist_triangle_right _ _ (dist (u (ι x)) (u (ι y)))).trans (le_trans ?_ hsum)
      exact add_le_add (hdist _ _) hnet
    · intro y hy
      have hle : R - ε ≤ R - ε / 4 := by linarith
      obtain ⟨_, ⟨x, rfl⟩, hlt⟩ := Metric.mem_thickening_iff.mp
        (hcover (Metric.ball_subset_ball hle hy))
      refine Metric.mem_thickening_iff.mpr ⟨_, ⟨x, rfl⟩, ?_⟩
      have hx := sub_le_iff_le_add.mp (abs_le.mp (hdist x (u (ι x)))).2
      refine (dist_triangle _ (f x) _).trans_lt (lt_of_lt_of_le ?_ hsum)
      exact add_lt_add_of_lt_of_le hlt (hx.trans (add_le_add le_rfl (hclose x).le))
  · intro h R hR ε hε
    have hev := h R hR ε hε
    refine Filter.Eventually.mono hev (fun n hn => ?_)
    obtain ⟨f, _, hbase, hdist, hcover⟩ := hn
    exact ⟨f, hbase, hdist, hcover⟩
end GromovHausdorff
