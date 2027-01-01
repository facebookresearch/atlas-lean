/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.ViscositySolutions

/-!
# Normalized planar central configurations

The positions lie in the Euclidean plane, the type underlying
`MathlibExt.Dynamics.LaiSangYoungWanted.Dynamics.EucPlane`. We number bodies from zero, so
bodies 0 and 1 are the pair used to fix the horizontal line.
-/

open Finset
open MathlibExt.Analysis.ViscositySolutionsWanted

@[expose] public section

namespace HorizontalCentral

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {n : ℕ}

/-- The distance between two bodies in the plane, using `ViscositySolutions.r` on the tuple
of positions with its Euclidean product norm. -/
noncomputable abbrev gap (q : Fin n → Plane) (i j : Fin n) : ℝ :=
  ViscositySolutions.r (WithLp.toLp 2 q) i j

/-- For real masses $m_j$ and planar positions $q_j$, the vector at body $i$ is the sum of
$m_j(q_i-q_j)/\lVert q_i-q_j\rVert^3$ over $j \ne i$. Division by zero gives zero in Lean;
normalized configurations exclude such collisions. -/
noncomputable def force (m : Fin n → ℝ) (q : Fin n → Plane) (i : Fin n) : Plane :=
  ∑ j ∈ univ.erase i, (m j / gap q i j ^ 3) • (q i - q j)

private theorem force_apply (m : Fin n → ℝ) (q : Fin n → Plane) (i : Fin n) (k : Fin 2) :
    force m q i k = ∑ j ∈ univ.erase i, m j / ‖q i - q j‖ ^ 3 * (q i k - q j k) := by
  change EuclideanSpace.projₗ k (force m q i) = _
  rw [force, map_sum]
  apply sum_congr rfl
  intro j _
  rw [show gap q i j = ‖q i - q j‖ from dist_eq_norm _ _]
  rfl

/-- **Normalized planar central configuration.** For $n \ge 2$ bodies with positive real
masses $m_i$ and planar positions $q_i$, write $r_{ij}=\lVert q_i-q_j\rVert$. All distances
between distinct bodies must be positive. The first two bodies have equal second coordinates,
with no restriction on which lies farther right. With multiplier one, the equation for each
body is $q_i = \sum_{j \ne i} (m_j/r_{ij}^3)(q_i-q_j)$.

The hypothesis `_hm` restricts the masses to be positive, although the equations themselves
make sense for arbitrary real masses.

Source: [Alain Albouy and Vadim Kaloshin, *Finiteness of central configurations of five bodies
in the plane* (§1, equations (1)–(2) and Definition 1, pp. 535–536)][albouy2012finiteness]
(not read; unverified) -/
def normalized (hn : 2 ≤ n) (m : Fin n → ℝ) (_hm : ∀ i, 0 < m i) (q : Fin n → Plane) : Prop :=
  (∀ i j, i ≠ j → 0 < gap q i j) ∧ q ⟨0, by omega⟩ 1 = q ⟨1, hn⟩ 1 ∧ ∀ i, q i = force m q i

/-- **Coordinate test for normalization.** For $n \ge 2$ positive masses and planar positions,
each gap is the norm of the position difference. Normalization is equivalent to injectivity
of the position map, equal heights for bodies 0 and 1, and the two scalar equations obtained
by projecting each vector equation. In a normalized configuration all cubed gaps between
distinct bodies are nonzero.

The distance and injectivity tests use `dist_eq_norm`, `dist_pos`, and
`Function.injective_iff_pairwise_ne`. The coordinate test uses `EuclideanSpace.projₗ`, `map_sum`,
and `PiLp.ext`. The nonvanishing assertion uses `pow_ne_zero`. -/
theorem rules (hn : 2 ≤ n) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (q : Fin n → Plane) :
    (∀ i j, gap q i j = ‖q i - q j‖) ∧
    (normalized hn m hm q ↔ Function.Injective q ∧ q ⟨0, by omega⟩ 1 = q ⟨1, hn⟩ 1 ∧
      ∀ i k, q i k = ∑ j ∈ univ.erase i, m j / ‖q i - q j‖ ^ 3 * (q i k - q j k)) ∧
    (normalized hn m hm q → ∀ i j, i ≠ j → gap q i j ^ 3 ≠ 0) := by
  refine ⟨fun i j => dist_eq_norm _ _, ?_, fun h i j hij => pow_ne_zero _ (h.1 i j hij).ne'⟩
  have hinj : (∀ i j, i ≠ j → 0 < gap q i j) ↔ Function.Injective q :=
    ⟨fun h => Function.injective_iff_pairwise_ne.mpr fun i j hij => dist_pos.mp (h i j hij),
      fun h _ _ hij => dist_pos.mpr (h.ne hij)⟩
  rw [normalized, hinj]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  simp_rw [← force_apply m q]
  exact ⟨fun h k => congrArg (fun v : Plane => v k) h, PiLp.ext⟩

end HorizontalCentral
