/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Extr
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.Geometry.LinearProgrammingHalfspace

/-!
# A violated constraint contains the new optimum

In an incremental maximization of a linear objective in `ℝ^d`, suppose every subsystem
containing the first `d` closed halfspaces (with nonzero normals) has objective values bounded
above and, if feasible, a unique maximizer. The general-position hypothesis says that each such
maximizer is an extreme point on exactly `d` constraint hyperplanes of its subsystem.

If the old prefix optimum violates the next halfspace and adding it leaves a feasible system,
the new optimum is on that halfspace's bounding hyperplane. Otherwise, moving from the new
optimum toward the old one up to the hyperplane gives a feasible point with larger objective value.
The boundary argument uses uniqueness of the old maximizer and attainment of the new maximum,
not global boundedness or general position; uniqueness of the new maximizer gives the
uniqueness clause.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
  Spring 2020, Lecture 7, p. 45 ("Feasible" and "Unbounded") and the unnumbered incremental LP
  lemma on p. 47 (Figure 43(c)).
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

public section

namespace MathlibExt.Geometry.LinearProgramming

open Set

/-- **A violated constraint contains the new optimum.** Let the $n$ closed halfspaces in
$\mathbb{R}^d$ be $A_j \cdot x \le b_j$, with $A_j \ne 0$, and maximize $c \cdot x$.
For every subset of constraints containing the first $d$, the objective is bounded above on
its feasible region. If the region is nonempty, it has a unique maximizing point, not a
maximizer chosen by tie-breaking. The general-position hypothesis is stated at that point:
it is an extreme point of the region on exactly $d$ of the subset's bounding hyperplanes,
counted by constraint index.

For a zero-based index `i` with `d ≤ i.val`, let `old` be the feasible maximizer for the
constraints with indices strictly below `i`. If $b_i < A_i \cdot \mathrm{old}$ and the system
through `i` is feasible, then its unique feasible maximizer `new` satisfies
$A_i \cdot \mathrm{new}=b_i$. Boundedness is of the objective values, not of the feasible region
as a set. The boundary argument uses uniqueness of the old maximizer and attainment of the new
maximum, not global boundedness or general position; uniqueness of the new maximizer gives the
uniqueness clause.

Source: David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 7, p. 45 ("Feasible" and "Unbounded") and the unnumbered lemma on p. 47. -/
theorem dot_product_eq_of_violated_constraint {d n : ℕ}
    (A : Matrix (Fin n) (Fin d) ℝ) (b : Fin n → ℝ) (c : Fin d → ℝ)
    {i : Fin n} (hi : d ≤ i.val) (_hnormal : ∀ j, A j ≠ 0) (old : Fin d → ℝ) :
    let P (s : Set (Fin n)) : Set (Fin d → ℝ) := ⋂ j ∈ s, {x | A j ⬝ᵥ x ≤ b j}
    (∀ s : Set (Fin n), {j | j.val < d} ⊆ s →
      BddAbove (dotProduct c '' P s) ∧
        ((P s).Nonempty → ∃! x, x ∈ P s ∧ IsMaxOn (dotProduct c) (P s) x) ∧
        ∀ x ∈ P s, IsMaxOn (dotProduct c) (P s) x →
          x ∈ (P s).extremePoints ℝ ∧ {j ∈ s | A j ⬝ᵥ x = b j}.ncard = d) →
    old ∈ P (Iio i) → IsMaxOn (dotProduct c) (P (Iio i)) old →
    b i < A i ⬝ᵥ old → (P (Iic i)).Nonempty →
    ∃ new ∈ P (Iic i), IsMaxOn (dotProduct c) (P (Iic i)) new ∧ A i ⬝ᵥ new = b i ∧
      ∀ x ∈ P (Iic i), IsMaxOn (dotProduct c) (P (Iic i)) x → x = new := by
  intro P hprogram hold holdMax hviol hfeas
  have hfirst : {j : Fin n | j.val < d} ⊆ Iio i := fun _ hj => Nat.lt_of_lt_of_le hj hi
  have hsub : P (Iic i) ⊆ P (Iio i) := fun _ hx =>
    mem_iInter₂.2 fun j hj => mem_iInter₂.1 hx j (Iio_subset_Iic_self hj)
  obtain ⟨_, _, hunique⟩ := (hprogram _ hfirst).2.1 ⟨old, hold⟩
  obtain ⟨new, ⟨hnew, hnewMax⟩, hnewUnique⟩ :=
    (hprogram _ (hfirst.trans Iio_subset_Iic_self)).2.1 hfeas
  have hregion : P (Iic i) = P (Iio i) ∩ {x | A i ⬝ᵥ x ≤ b i} := by
    ext x
    refine ⟨fun hx => ⟨hsub hx, mem_iInter₂.1 hx i (mem_Iic.mpr le_rfl)⟩, fun hx => ?_⟩
    refine mem_iInter₂.2 fun j hj => ?_
    rcases lt_or_eq_of_le (mem_Iic.mp hj) with hlt | rfl
    · exact mem_iInter₂.1 hx.1 j hlt
    · exact hx.2
  have hconv : Convex ℝ (P (Iio i)) := convex_iInter₂ fun j _ =>
    (convex_Iic (𝕜 := ℝ) (b j)).linear_preimage (dotProductBilin ℝ ℝ (A j))
  have hboundary := dot_product_eq_of_isMaxOn_inter_halfspace hconv c (A i) hold holdMax
    (fun x hx hm => (hunique x ⟨hx, hm⟩).trans (hunique old ⟨hold, holdMax⟩).symm) hviol
    (hregion ▸ hnew) (hregion ▸ hnewMax)
  exact ⟨new, hnew, hnewMax, hboundary, fun x hx hmax => hnewUnique x ⟨hx, hmax⟩⟩

end MathlibExt.Geometry.LinearProgramming
