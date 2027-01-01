/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.Combinatorics.HPolyhedronRecessionCone

/-!
# Basic solutions of a system of linear inequalities

For a finite system of linear inequalities `A r ⬝ᵥ x ≤ b r` in `ℝᴺ`, a basic solution is a point
of the polyhedron `hPolyhedron A b` at which the tight rows span `ℝᴺ`.

## Main results

* `extremePoints_subset_basicSols`: every extreme point of the polyhedron is a basic solution.
* `basicSols_finite`: there are finitely many basic solutions.
* `subset_convexHull_basicSols`: a bounded polyhedron lies in the convex hull of its basic
  solutions.
* `exists_rows_of_mem_basicSols`: at every basic solution some `N` linearly independent rows are
  tight.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.BasicSolutions

open Matrix Filter Topology
open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (hPolyhedron)

variable {m N : ℕ}

/-- **Tight rows.** For a system of $m$ linear inequalities $a_r \cdot x \le b_r$ in $\mathbb{R}^N$
and a point $x$, the set of the indices $r$ with $a_r \cdot x = b_r$. -/
def tightRows (A : Fin m → Fin N → ℝ) (b : Fin m → ℝ) (x : Fin N → ℝ) : Set (Fin m) :=
  {r | A r ⬝ᵥ x = b r}

/-- **Basic solutions.** For a system of $m$ linear inequalities $a_r \cdot x \le b_r$ in
$\mathbb{R}^N$, the set of the points $x$ that satisfy every inequality and at which the rows $a_r$
with $a_r \cdot x = b_r$ span $\mathbb{R}^N$. -/
def basicSols (A : Fin m → Fin N → ℝ) (b : Fin m → ℝ) : Set (Fin N → ℝ) :=
  {x | x ∈ hPolyhedron A b ∧ Submodule.span ℝ (A '' tightRows A b x) = ⊤}

variable (A : Fin m → Fin N → ℝ) (b : Fin m → ℝ)

private theorem hPolyhedron_eq_iInter : hPolyhedron A b = ⋂ r, {x | A r ⬝ᵥ x ≤ b r} := by
  ext x
  rw [Set.mem_iInter]
  rfl

/-- **Polyhedra are convex.** For every real $m \times N$ matrix $A$ and every $b \in \mathbb{R}^m$,
the polyhedron $\{x \in \mathbb{R}^N : A x \le b\}$ is convex. -/
theorem convex_hPolyhedron : Convex ℝ (hPolyhedron A b) := by
  rw [hPolyhedron_eq_iInter]
  exact convex_iInter fun r =>
    convex_halfSpace_le ⟨dotProduct_add (A r), fun c x => dotProduct_smul c (A r) x⟩ (b r)

private theorem isClosed_hPolyhedron : IsClosed (hPolyhedron A b) := by
  rw [hPolyhedron_eq_iInter]
  exact isClosed_iInter fun r =>
    isClosed_le (continuous_const.dotProduct continuous_id) continuous_const

/-- **Extreme points are basic solutions.** For every real $m \times N$ matrix $A$ with rows $a_r$
and every $b \in \mathbb{R}^m$, every extreme point of $\{x \in \mathbb{R}^N : A x \le b\}$ is a
basic solution: the rows $a_r$ with $a_r \cdot x = b_r$ span $\mathbb{R}^N$. -/
theorem extremePoints_subset_basicSols :
    (hPolyhedron A b).extremePoints ℝ ⊆ basicSols A b := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  by_contra hspan
  -- a nonzero direction `d` orthogonal to every tight row
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hspan)
  let d : Fin N → ℝ := fun k => f (Pi.single k 1)
  have hfd : ∀ u, f u = u ⬝ᵥ d := by
    intro u
    rw [LinearMap.pi_apply_eq_sum_univ f u, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hd0 : d ≠ 0 := by
    intro h
    apply hf0
    ext u
    simp [hfd, h]
  have htight : ∀ r, A r ⬝ᵥ x = b r → A r ⬝ᵥ d = 0 := by
    intro r hr
    have h0 := hker (Submodule.subset_span ⟨r, hr, rfl⟩ :
      A r ∈ Submodule.span ℝ (A '' tightRows A b x))
    rwa [LinearMap.mem_ker, hfd] at h0
  -- a small step along `± d` stays in the polyhedron
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r, ε * |A r ⬝ᵥ d| ≤ b r - A r ⬝ᵥ x := by
    rw [eventually_all]
    intro r
    have hr : A r ⬝ᵥ x ≤ b r := hx.1 r
    rcases (sub_nonneg.mpr hr).eq_or_lt with h | h
    · have hr : A r ⬝ᵥ x = b r := by linarith
      exact Eventually.of_forall fun ε => by rw [htight r hr, abs_zero, mul_zero]; linarith
    · have hc : Tendsto (fun ε : ℝ => ε * |A r ⬝ᵥ d|) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun ε : ℝ => ε * |A r ⬝ᵥ d|) (𝓝 0) (𝓝 (0 * |A r ⬝ᵥ d|)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact (hc.eventually (ge_mem_nhds h)).mono fun ε hε => hε
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hpos : (0 : ℝ) < ε := hεpos
  have hplus : x + ε • d ∈ hPolyhedron A b := by
    intro r
    have h1 := hε r
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (A r ⬝ᵥ d)) hpos.le
    change A r ⬝ᵥ (x + ε • d) ≤ b r
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  have hminus : x - ε • d ∈ hPolyhedron A b := by
    intro r
    have h1 := hε r
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (A r ⬝ᵥ d)) hpos.le
    change A r ⬝ᵥ (x - ε • d) ≤ b r
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have hseg : x ∈ openSegment ℝ (x - ε • d) (x + ε • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_sub, smul_add, sub_add_add_cancel, ← add_smul]
    norm_num
  have heq := ((mem_extremePoints.mp hx).2 _ hminus _ hplus hseg).1
  rw [sub_eq_self] at heq
  exact (smul_eq_zero.mp heq).elim hpos.ne' hd0

/-- **There are finitely many basic solutions.** For every real $m \times N$ matrix $A$ and every
$b \in \mathbb{R}^m$, the system $A x \le b$ has finitely many basic solutions. -/
theorem basicSols_finite : (basicSols A b).Finite := by
  refine Set.Finite.of_finite_image (f := tightRows A b) (Set.toFinite _) ?_
  intro x hx y hy hxy
  have hzero : ∀ u ∈ Submodule.span ℝ (A '' tightRows A b x), u ⬝ᵥ (x - y) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r, hr, rfl⟩ := hu
      have hry : r ∈ tightRows A b y := hxy ▸ hr
      rw [dotProduct_sub, hr, hry, sub_self]
    | zero => simp
    | add u w _ _ hu hw => rw [add_dotProduct, hu, hw, add_zero]
    | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
  have h := hzero (x - y) (by rw [hx.2]; exact Submodule.mem_top)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h)

/-- **A bounded polyhedron lies in the hull of its basic solutions.** For every real $m \times N$
matrix $A$ and every $b \in \mathbb{R}^m$ such that $\{x \in \mathbb{R}^N : A x \le b\}$ is bounded,
this set lies in the convex hull of the basic solutions of $A x \le b$. -/
theorem subset_convexHull_basicSols (hbdd : Bornology.IsBounded (hPolyhedron A b)) :
    hPolyhedron A b ⊆ convexHull ℝ (basicSols A b) := by
  have hcomp : IsCompact (hPolyhedron A b) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_hPolyhedron A b) hbdd
  rw [← closure_convexHull_extremePoints hcomp (convex_hPolyhedron A b)]
  refine closure_minimal (convexHull_mono (extremePoints_subset_basicSols A b)) ?_
  exact ((basicSols_finite A b).isCompact_convexHull (𝕜 := ℝ)).isClosed

/-- **Independent tight rows at a basic solution.** For every real $m \times N$ matrix $A$ with rows
$a_r$, every $b \in \mathbb{R}^m$ and every basic solution $x$ of $A x \le b$, there are $N$ row
indices $r_1, \dots, r_N$ such that $a_{r_1}, \dots, a_{r_N}$ are linearly independent and
$a_{r_k} \cdot x = b_{r_k}$ for every $k$. -/
theorem exists_rows_of_mem_basicSols {x : Fin N → ℝ} (hx : x ∈ basicSols A b) :
    ∃ S : Fin N → Fin m, LinearIndependent ℝ (fun k => A (S k)) ∧
      ∀ k, A (S k) ⬝ᵥ x = b (S k) := by
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ (A '' tightRows A b x)
  rw [hx.2] at hBspan
  have : Fintype B := (((Set.toFinite (tightRows A b x)).image A).subset hBsub).fintype
  let basis : Module.Basis B ℝ (Fin N → ℝ) :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe, hBspan])
  have hcard : Fintype.card B = N := by
    have := Module.finrank_eq_card_basis basis
    simpa using this.symm
  let e : B ≃ Fin N := Fintype.equivFinOfCardEq hcard
  have hpre : ∀ v : B, ∃ r ∈ tightRows A b x, A r = v := fun v => hBsub v.2
  choose R hR hRv using hpre
  refine ⟨fun k => R (e.symm k), ?_, fun k => hR _⟩
  have hfun : (fun k => A (R (e.symm k))) = (fun v : B => (v : Fin N → ℝ)) ∘ e.symm := by
    funext k
    simp [hRv]
  rw [hfun]
  exact hBli.comp _ e.symm.injective

end MathlibExt.Analysis.Convex.BasicSolutions
