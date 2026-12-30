/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Moving a vertex of a cube

In one extra dimension, a vertex of a cube can be moved arbitrarily little so that
it forms an acute triangle with every pair of distinct remaining vertices.
-/

namespace EuclideanGeometry

open Filter Real
open scoped RealInnerProductSpace Topology

variable {n : ℕ} {a : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private def corners (n : ℕ) (a : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x 0 = 0 ∧ ∀ i : Fin n, x i.succ = a ∨ x i.succ = -a}

private lemma corners_finite : (corners n a).Finite := by
  have h : {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ ({0, a, -a} : Set ℝ)}.Finite :=
    Set.Finite.pi' (t := fun _ => {0, a, -a}) fun _ => by simp
  refine (h.preimage (WithLp.ofLp_injective 2).injOn).subset ?_
  intro x hx i
  cases i using Fin.cases with
  | zero => simp [hx.1]
  | succ i => simp [hx.2 i]

-- A lift perpendicular to the cube adds a strictly positive term to the inner product
-- at the moving vertex. Every other term is nonnegative at this stage.
private lemma inner_pos_at_lift {v y z : E} (hv : v ∈ corners n a) (hy : y ∈ corners n a)
    (hz : z ∈ corners n a) {h : ℝ} (hh : 0 < h) :
    0 < ⟪y - (v + EuclideanSpace.single 0 h), z - (v + EuclideanSpace.single 0 h)⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  apply add_pos_of_pos_of_nonneg
  · simp [EuclideanSpace.single, hv.1, hy.1, hz.1, pow_pos hh]
  apply Finset.sum_nonneg
  intro i _
  simp only [Real.inner_apply, PiLp.sub_apply, PiLp.add_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte, add_zero]
  rcases hv.2 i with h₁ | h₁ <;> rcases hy.2 i with h₂ | h₂ <;> rcases hz.2 i with h₃ | h₃ <;>
    simp [h₁, h₂, h₃, mul_self_nonneg]

-- At a fixed corner, each coordinate in which the other corner differs contributes
-- strictly positively once the projection of p is in the interior of the cube.
private lemma inner_pos_at_corner {p y z : E} (hp : ∀ i : Fin n, |p i.succ| < a)
    (hy : y ∈ corners n a) (hz : z ∈ corners n a) (hne : y ≠ z) : 0 < ⟪p - y, z - y⟫ := by
  have hpos (i : Fin n) (hi : y i.succ ≠ z i.succ) :
      0 < (p i.succ - y i.succ) * (z i.succ - y i.succ) := by
    obtain ⟨hl, hu⟩ := abs_lt.mp (hp i)
    rcases hy.2 i with e | e <;> rcases hz.2 i with f | f <;> rw [e, f] at hi ⊢
    · exact (hi rfl).elim
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr (hl.trans hu))
    · exact mul_pos (sub_pos.mpr hl) (sub_pos.mpr (hl.trans hu))
    · exact (hi rfl).elim
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [Real.inner_apply, PiLp.sub_apply, hy.1, hz.1, sub_self, mul_zero, zero_add]
  apply Finset.sum_pos'
  · intro i _
    by_cases he : y i.succ = z i.succ
    · simp [he]
    exact (hpos i he).le
  · have hd : ∃ i : Fin n, y i.succ ≠ z i.succ := by
      by_contra! he
      exact hne (PiLp.ext (Fin.cases (hy.1.trans hz.1.symm) he))
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, Finset.mem_univ _, hpos i hi⟩

/-- **Moving one cube vertex to make its triangles acute.** In dimension $d=n+1$, let $V$
be the vertices of an $n$-cube. We use the coordinates $0,\pm a,\ldots,\pm a$ with independent
signs and $a>0$, followed by an arbitrary affine isometry, so the side length $2a$ and placement
are unrestricted. Given $v\in V$ and $\varepsilon>0$, there is a point $p$ within distance
$\varepsilon$ of $v$ such that for any distinct $y,z\in V\setminus\{v\}$ all three angles of
$p,y,z$ are less than $\pi/2$. For $n=0$ or $n=1$ there is no such pair $y,z$.

Source: [B. Gerencsér and V. Harangi, *Acute sets of exponentially optimal size*
(§2.1, Lemma 3, pp. 2–3) (not read; unverified)][gerencserHarangi2019acute]. -/
public theorem exists_acute_cube_vertex_perturbation (ha : 0 < a) (f : E →ᵃⁱ[ℝ] E)
    {V : Set E} (hV : V = f '' {x : E | x 0 = 0 ∧ ∀ i : Fin n, x i.succ = a ∨ x i.succ = -a})
    {v : E} (hv : v ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E, dist p v ≤ ε ∧ ∀ y ∈ V \ {v}, ∀ z ∈ V \ {v}, y ≠ z →
      ∠ y p z < π / 2 ∧ ∠ p y z < π / 2 ∧ ∠ p z y < π / 2 := by
  change V = f '' corners n a at hV
  subst V
  obtain ⟨v, hv, rfl⟩ := hv
  -- Lift by half the allowance, then contract the horizontal coordinates by a factor t
  -- just below one. Finiteness lets one choice of t work for all pairs.
  let q : ℝ → E := fun t => t • v + EuclideanSpace.single 0 (ε / 2)
  have hq : Continuous q := by unfold q; fun_prop
  have hdist : ∀ᶠ t in 𝓝 (1 : ℝ), dist (q t) v < ε := by
    refine (hq.dist continuous_const).continuousAt.eventually_lt continuousAt_const ?_
    simpa [q, dist_eq_norm, EuclideanSpace.single, PiLp.norm_single, abs_of_pos hε] using
      half_lt_self hε
  have hinner : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ y ∈ corners n a, ∀ z ∈ corners n a,
      0 < ⟪y - q t, z - q t⟫ := by
    refine corners_finite.eventually_all.mpr fun y hy =>
      corners_finite.eventually_all.mpr fun z hz => ?_
    refine continuousAt_const.eventually_lt
      (((continuous_const.sub hq).inner (continuous_const.sub hq)).continuousAt) ?_
    simpa [q] using inner_pos_at_lift hv hy hz (half_pos hε)
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  have hpos : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := eventually_gt_nhds zero_lt_one
  obtain ⟨t, ht₁, ht₀, hd, hi⟩ :=
    (ht.and ((hpos.and (hdist.and hinner)).filter_mono nhdsWithin_le_nhds)).exists
  have hp (i : Fin n) : |q t i.succ| < a := by
    have he := (abs_eq ha.le).mpr (hv.2 i)
    simpa [q, EuclideanSpace.single, abs_mul, abs_of_pos ht₀, he] using
      mul_lt_mul_of_pos_right ht₁ ha
  refine ⟨f (q t), by rw [f.dist_map]; exact hd.le, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, _⟩ _ ⟨⟨z, hz, rfl⟩, _⟩ hne
  have hyz : y ≠ z := fun h => hne (congrArg f h)
  simp only [f.angle_map]
  simp only [angle, vsub_eq_sub, ← not_le,
    ← InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
  exact ⟨not_le.mpr (hi y hy z hz), not_le.mpr (inner_pos_at_corner hp hy hz hyz),
    not_le.mpr (inner_pos_at_corner hp hz hy hyz.symm)⟩

end EuclideanGeometry
