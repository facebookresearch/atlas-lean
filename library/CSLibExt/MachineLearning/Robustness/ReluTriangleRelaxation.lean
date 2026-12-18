/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Triangle convex-hull relaxation of an unstable ReLU neuron

For real numbers `l < 0 < u`, the graph `{(z, max z 0) | z ∈ [l, u]}` of the ReLU activation on
the pre-activation interval `[l, u]` has the triangle cut out of `ℝ × ℝ` by `0 ≤ y`, `z ≤ y` and
`y ≤ u / (u - l) * (z - l)` as its convex hull and as its closed convex hull. This triangle is the
convex hull of `(l, 0)`, `(0, 0)` and `(u, u)`, and these three points are its extreme points.

## Main results

* `Cslib.MachineLearning.Robustness.convexHull_reluGraph_eq_triangle`: the four statements above.

## Implementation notes

A point of the plane is a pair `(z, y) : ℝ × ℝ`, the pre-activation `z` first. The ReLU is written
`max z 0`, and its graph on `[l, u]` is Mathlib's `Set.graphOn`. Each vertex is shown extreme by an
affine function that is nonnegative on the triangle and vanishes there only at that vertex.
-/

public section

namespace Cslib.MachineLearning.Robustness

open Set

/-- The third inequality of the triangle, cleared of its positive denominator `u - l`. -/
private theorem le_div_mul_sub_iff {l u z y : ℝ} (hl : l < 0) (hu : 0 < u) :
    y ≤ u / (u - l) * (z - l) ↔ y * (u - l) ≤ u * (z - l) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]

/-- A point `(z₀, y₀)` of a set `A` in the plane is an extreme point of `A` if some affine function
`(z, y) ↦ a z + b y + c` is nonnegative on `A` and vanishes on `A` only at `(z₀, y₀)`. -/
private theorem mem_extremePoints_of_affine {A : Set (ℝ × ℝ)} {z₀ y₀ : ℝ} (a b c : ℝ)
    (h₀ : (z₀, y₀) ∈ A) (hf₀ : a * z₀ + b * y₀ + c = 0)
    (hnonneg : ∀ z y, (z, y) ∈ A → 0 ≤ a * z + b * y + c)
    (hzero : ∀ z y, (z, y) ∈ A → a * z + b * y + c = 0 → z = z₀ ∧ y = y₀) :
    (z₀, y₀) ∈ A.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨h₀, ?_⟩
  rintro ⟨z₁, y₁⟩ h₁ ⟨z₂, y₂⟩ h₂ ⟨s, t, hs, ht, hst, hp⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hp
  obtain ⟨hz, hy⟩ := hp
  have hsum : s * (a * z₁ + b * y₁ + c) + t * (a * z₂ + b * y₂ + c) = 0 := by
    linear_combination a * hz + b * hy + c * hst + hf₀
  have h₁' := mul_nonneg hs.le (hnonneg z₁ y₁ h₁)
  have h₂' := mul_nonneg ht.le (hnonneg z₂ y₂ h₂)
  have hX : s * (a * z₁ + b * y₁ + c) = 0 := le_antisymm (by linarith) h₁'
  obtain ⟨rfl, rfl⟩ := hzero z₁ y₁ h₁ ((mul_eq_zero.1 hX).resolve_left hs.ne')
  rfl

/-- **Triangle convex-hull relaxation of an unstable ReLU neuron.** Let $l < 0 < u$ be real
numbers, so that $u - l > 0$. In $\mathbb{R} \times \mathbb{R}$, let
$\mathcal{G} = \{(z, \max(z, 0)) : z \in [l, u]\}$ be the graph of the ReLU activation on
$[l, u]$, and let $\mathcal{T}$ be the set of the points $(z, y)$ with $y \ge 0$, $y \ge z$ and
$y \le \frac{u}{u - l}(z - l)$. Then:
- the convex hull of $\mathcal{G}$ is $\mathcal{T}$, so $\mathcal{T}$ is the smallest convex set
  containing $\mathcal{G}$;
- the closed convex hull of $\mathcal{G}$, the closure of its convex hull, is $\mathcal{T}$;
- $\mathcal{T}$ is the convex hull of $(l, 0)$, $(0, 0)$ and $(u, u)$;
- the extreme points (vertices) of $\mathcal{T}$ are exactly $(l, 0)$, $(0, 0)$ and $(u, u)$.

Sources:
- [R. Ehlers, *Formal verification of piece-wise linear feed-forward neural networks*
  (§3.1, Fig. 1, p. 5)][ehlers2017formal], which gives the three inequalities as a linear
  over-approximation of a ReLU node with input bounds $[l, u]$.
- [E. Wong and J. Z. Kolter, *Provable defenses against adversarial examples via the convex outer
  adversarial polytope* (§3.1, eq. (3) and Fig. 2)][wong2018provable], which calls them the upper
  convex envelopes of the ReLU on $[l, u]$. The statements on the closure, on the three vertices
  and on the extreme points are derived here. -/
theorem convexHull_reluGraph_eq_triangle {l u : ℝ} (hl : l < 0) (hu : 0 < u) :
    convexHull ℝ ((Set.Icc l u).graphOn fun z ↦ max z 0) =
        {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ u / (u - l) * (z - l)} ∧
      closure (convexHull ℝ ((Set.Icc l u).graphOn fun z ↦ max z 0)) =
        {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ u / (u - l) * (z - l)} ∧
      {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ u / (u - l) * (z - l)} =
        convexHull ℝ {(l, 0), (0, 0), (u, u)} ∧
      Set.extremePoints ℝ {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ u / (u - l) * (z - l)} =
        {(l, 0), (0, 0), (u, u)} := by
  have hul : 0 < u - l := by linarith
  set G := (Set.Icc l u).graphOn fun z ↦ max z 0 with hG
  set T : Set (ℝ × ℝ) := {(z, y) : ℝ × ℝ | 0 ≤ y ∧ z ≤ y ∧ y ≤ u / (u - l) * (z - l)} with hT
  set V : Set (ℝ × ℝ) := {(l, 0), (0, 0), (u, u)} with hV
  have memT (z y : ℝ) : (z, y) ∈ T ↔ 0 ≤ y ∧ z ≤ y ∧ y * (u - l) ≤ u * (z - l) := by
    simp only [hT, mem_ofPred_eq, le_div_mul_sub_iff hl hu]
  -- The graph lies in the triangle.
  have hGT : G ⊆ T := by
    rintro ⟨z, y⟩ hp
    simp only [hG, mem_graphOn] at hp
    obtain ⟨⟨hlz, hzu⟩, rfl⟩ := hp
    refine (memT z (max z 0)).2 ⟨le_max_right z 0, le_max_left z 0, ?_⟩
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz]
      nlinarith
    · rw [max_eq_left hz]
      nlinarith
  -- The triangle is convex.
  have hTconv : Convex ℝ T := by
    rintro ⟨z₁, y₁⟩ h₁ ⟨z₂, y₂⟩ h₂ a b ha hb hab
    obtain ⟨h₁a, h₁b, h₁c⟩ := (memT z₁ y₁).1 h₁
    obtain ⟨h₂a, h₂b, h₂c⟩ := (memT z₂ y₂).1 h₂
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine (memT _ _).2 ⟨by positivity, by nlinarith, ?_⟩
    linear_combination mul_le_mul_of_nonneg_left h₁c ha + mul_le_mul_of_nonneg_left h₂c hb -
      (u * l) * hab
  -- Each point of the triangle is a convex combination of its three vertices.
  have hTV : T ⊆ convexHull ℝ V := by
    rintro ⟨z, y⟩ hp
    obtain ⟨hy, hzy, hyz⟩ := (memT z y).1 hp
    have hl0 : l ≠ 0 := hl.ne
    have hu0 : u ≠ 0 := hu.ne'
    have hmid : 1 - (y - z) / -l - y / u = (u * (z - l) - y * (u - l)) / (-l * u) := by
      field_simp
      ring
    refine mem_convexHull_of_exists_fintype ![(y - z) / -l, 1 - (y - z) / -l - y / u, y / u]
      ![(l, 0), (0, 0), (u, u)] (fun i ↦ ?_) ?_ (fun i ↦ ?_) ?_
    · fin_cases i
      · exact div_nonneg (by linarith) (by linarith)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hmid]
        exact div_nonneg (by linarith) (mul_nonneg (by linarith) hu.le)
      · exact div_nonneg hy hu.le
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    · fin_cases i <;> simp [hV]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.smul_mk, smul_eq_mul,
        mul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq]
      constructor
      · field_simp
        ring
      · field_simp
  -- The three vertices lie on the graph.
  have hVG : V ⊆ G := by
    rintro p (rfl | rfl | rfl)
    · exact mem_graphOn.2 ⟨⟨le_rfl, by linarith⟩, max_eq_right hl.le⟩
    · exact mem_graphOn.2 ⟨⟨hl.le, hu.le⟩, max_self 0⟩
    · exact mem_graphOn.2 ⟨⟨by linarith, le_rfl⟩, max_eq_left hu.le⟩
  have hconvG : convexHull ℝ G = T :=
    (convexHull_min hGT hTconv).antisymm (hTV.trans (convexHull_mono hVG))
  have hTeq : T = convexHull ℝ V := hTV.antisymm (convexHull_min (hVG.trans hGT) hTconv)
  have hTclosed : IsClosed T := by
    have hTinter : T = {p : ℝ × ℝ | 0 ≤ p.2} ∩
        ({p | p.1 ≤ p.2} ∩ {p | p.2 ≤ u / (u - l) * (p.1 - l)}) := by
      ext ⟨z, y⟩
      rfl
    rw [hTinter]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (continuous_const.mul (continuous_fst.sub continuous_const))))
  refine ⟨hconvG, by rw [hconvG, hTclosed.closure_eq], hTeq, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rw [hTeq]
    exact extremePoints_convexHull_subset
  · rintro p (rfl | rfl | rfl)
    · -- `(l, 0)` is the only point of the triangle where `z - l` vanishes.
      refine mem_extremePoints_of_affine 1 0 (-l) ((memT l 0).2 ⟨le_rfl, hl.le, by simp⟩)
        (by ring) (fun z y hp ↦ ?_) (fun z y hp hf ↦ ?_)
      · obtain ⟨h1, -, h3⟩ := (memT z y).1 hp
        nlinarith
      · obtain ⟨h1, -, h3⟩ := (memT z y).1 hp
        have hz : z = l := by linarith
        subst hz
        exact ⟨rfl, by nlinarith⟩
    · -- `(0, 0)` is the only point of the triangle where `2 y - z` vanishes.
      refine mem_extremePoints_of_affine (-1) 2 0
        ((memT 0 0).2 ⟨le_rfl, le_rfl, by nlinarith⟩) (by ring) (fun z y hp ↦ ?_)
        (fun z y hp hf ↦ ?_)
      · obtain ⟨h1, h2, -⟩ := (memT z y).1 hp
        linarith
      · obtain ⟨h1, h2, -⟩ := (memT z y).1 hp
        constructor <;> linarith
    · -- `(u, u)` is the only point of the triangle where `u - y` vanishes.
      refine mem_extremePoints_of_affine 0 (-1) u ((memT u u).2 ⟨hu.le, le_rfl, le_rfl⟩)
        (by ring) (fun z y hp ↦ ?_) (fun z y hp hf ↦ ?_)
      · obtain ⟨-, h2, h3⟩ := (memT z y).1 hp
        nlinarith
      · obtain ⟨-, h2, h3⟩ := (memT z y).1 hp
        have hy : y = u := by linarith
        subst hy
        exact ⟨by nlinarith, rfl⟩

end Cslib.MachineLearning.Robustness
