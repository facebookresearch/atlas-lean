/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Directions with a distant electron

A unit vector in a product of three-dimensional Euclidean spaces has a block
whose squared norm is at least the average of the squared block norms.
-/

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

namespace PiLp

/-- **Directions with a distant electron.** For $N\ge 1$, use the Euclidean norm
$\|x\|^2=\sum_j\|x_j\|^2$ on configurations of $N$ points in $\mathbb R^3$.
For $0<C<1/\sqrt N$, each set of unit directions with $\|x_j\|>C$ is open
in the unit sphere $S^{3N-1}$, and these $N$ sets cover the sphere. In fact,
every direction has some block of norm at least $1/\sqrt N$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed.,
§11.2, proof of Lemma 11.4, pp. 279–280)][teschl2014mathematical] for the open
cover. The quantitative block bound is derived here by comparing sums. -/
public theorem distant_electron_directions {N : ℕ} (hN : 0 < N) {C : ℝ}
    (hC : 0 < C) (hsmall : C < 1 / Real.sqrt N) :
    let S := Metric.sphere (0 : PiLp 2 (fun _ : Fin N => Rn 3)) 1
    let U := fun j : Fin N => {ω : S | C < ‖ω.val j‖}
    (∀ j, IsOpen (U j)) ∧ (⋃ j, U j) = Set.univ ∧
      ∀ ω : S, ∃ j : Fin N, 1 / Real.sqrt N ≤ ‖ω.val j‖ := by
  intro S U
  have large (ω : S) : ∃ j : Fin N, 1 / Real.sqrt N ≤ ‖ω.val j‖ := by
    have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hunit : ‖ω.val‖ = 1 := norm_eq_of_mem_sphere ω
    have heq : (∑ _j : Fin N, (1 / Real.sqrt N) ^ 2) =
        ∑ j : Fin N, ‖ω.val j‖ ^ 2 := by
      rw [← PiLp.norm_sq_eq_of_L2 _ ω.val, hunit, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
        Real.sq_sqrt hn.le, mul_one_div, div_self hn.ne']
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne heq.le
    exact ⟨j, (sq_le_sq₀ (hC.trans hsmall).le (norm_nonneg _)).mp hj⟩
  refine ⟨?_, ?_, large⟩
  · intro j
    have hj : Continuous (fun ω : S => ω.val j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N => Rn 3) j).comp continuous_subtype_val
    exact isOpen_lt continuous_const hj.norm
  · apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨j, hj⟩ := large ω
    exact Set.mem_iUnion.mpr ⟨j, hsmall.trans_le hj⟩

end PiLp
