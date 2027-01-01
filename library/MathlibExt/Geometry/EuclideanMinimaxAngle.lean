/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AngleBound

/-!
# Minimax angle in Euclidean dimension `d`

`euclideanMinimaxAngle d n` is the infimum, over all sets `P` of exactly `n` points of
`EuclideanSpace ℝ (Fin d)`, of the angle bound of `P`: the least `θ ∈ [0, π]` bounding every
angle formed by three distinct points of `P`. The source's Theorem A.1 fixes `d ≥ 2` and
`n ≥ 3`. The definition takes the same infimum for every `d` and `n`; it is `0` when no set of
`n` points exists, since `sInf ∅ = 0` in `ℝ`.

## References

* [T. Lim and R. J. McCann, *On the Cardinality of Sets in $\mathbb{R}^d$ Obeying a Slightly
  Obtuse Angle Bound* (Appendix A, p. 8, and Theorem A.1, p. 10)][limMcCann2022angle]
-/

public section

namespace MathlibExt.Geometry.EuclideanMinimaxAngle

open WantedExt.Geometry.AngleBoundWanted

/-- **Minimax angle in Euclidean dimension `d`.** For natural numbers `d` and `n`, the infimum
of the angle bounds `angleBound P` over all sets `P` of exactly `n` points of
`EuclideanSpace ℝ (Fin d)`; the angle bound of `P` is the least `θ ∈ [0, π]` bounding every
angle formed by three distinct points of `P`, whichever of the three is the vertex. The
source's Theorem A.1 fixes `d ≥ 2` and `n ≥ 3`. For other `d` and `n` the same infimum is
taken, and it is `0` when no set of `n` points exists.

Source: [T. Lim and R. J. McCann, *On the Cardinality of Sets in $\mathbb{R}^d$ Obeying a
Slightly Obtuse Angle Bound* (Appendix A, p. 8, and Theorem A.1, p. 10)][limMcCann2022angle]. -/
noncomputable def euclideanMinimaxAngle (d n : ℕ) : ℝ :=
  sInf ((fun P : Finset (EuclideanSpace ℝ (Fin d)) =>
    (angleBound (P : Set (EuclideanSpace ℝ (Fin d)))).val) '' {P | P.card = n})

/-- **The minimax angle as an infimum.** `euclideanMinimaxAngle d n` is the infimum of the
values `angleBound P` over the sets `P` of exactly `n` points of `EuclideanSpace ℝ (Fin d)`.

Source: [T. Lim and R. J. McCann, *On the Cardinality of Sets in $\mathbb{R}^d$ Obeying a
Slightly Obtuse Angle Bound* (Appendix A, p. 8)][limMcCann2022angle]. -/
theorem euclideanMinimaxAngle_eq (d n : ℕ) :
    euclideanMinimaxAngle d n =
      sInf ((fun P : Finset (EuclideanSpace ℝ (Fin d)) =>
        (angleBound (P : Set (EuclideanSpace ℝ (Fin d)))).val) '' {P | P.card = n}) := by
  rw [euclideanMinimaxAngle]

/-- **The minimax angle is at most the angle bound of each set of `n` points.** For every set
`P` of exactly `n` points of `EuclideanSpace ℝ (Fin d)`, `euclideanMinimaxAngle d n` is at most
`angleBound P`.

Source: derived here. -/
theorem euclideanMinimaxAngle_le {d n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.card = n) :
    euclideanMinimaxAngle d n ≤ (angleBound (P : Set (EuclideanSpace ℝ (Fin d)))).val := by
  rw [euclideanMinimaxAngle_eq]
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨Q, -, rfl⟩
  exact (angleBound (Q : Set (EuclideanSpace ℝ (Fin d)))).property.1

/-- **The minimax angle lies in `[0, π]`.** For all natural numbers `d` and `n`,
`0 ≤ euclideanMinimaxAngle d n ≤ π`.

Source: derived here. -/
theorem euclideanMinimaxAngle_mem_Icc (d n : ℕ) :
    euclideanMinimaxAngle d n ∈ Set.Icc 0 Real.pi := by
  rw [euclideanMinimaxAngle_eq]
  set S := (fun P : Finset (EuclideanSpace ℝ (Fin d)) =>
    (angleBound (P : Set (EuclideanSpace ℝ (Fin d)))).val) '' {P | P.card = n}
  have hS : ∀ θ ∈ S, 0 ≤ θ ∧ θ ≤ Real.pi := by
    rintro _ ⟨Q, -, rfl⟩
    exact ⟨(angleBound (Q : Set (EuclideanSpace ℝ (Fin d)))).property.1,
      (angleBound (Q : Set (EuclideanSpace ℝ (Fin d)))).property.2.1⟩
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact ⟨le_csInf h fun θ hθ => (hS θ hθ).1,
      (csInf_le ⟨0, fun θ hθ => (hS θ hθ).1⟩ h.some_mem).trans (hS _ h.some_mem).2⟩

end MathlibExt.Geometry.EuclideanMinimaxAngle
