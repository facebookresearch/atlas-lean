/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.SimultaneousCuts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Regular pairs of affine coordinates

Once one coordinate separates all input points, degeneracy of an ordered triple forbids one
nonzero direction for the linear part of the next coordinate.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- **Regular pair of coordinates.** For each triple of distinct indices, the two successive
projected differences have nonzero determinant in the plane. -/
@[expose] public def RegularPair {A : Type*} (u : A → Space) (F G : Space →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (F (u j) - F (u i)) * (G (u k) - G (u j)) ≠ (G (u j) - G (u i)) * (F (u k) - F (u j))

/-- **Coordinate symmetry.** Interchanging a regular pair of affine coordinates leaves every
projected triangle nondegenerate. -/
public theorem RegularPair.symm {A : Type*} {u : A → Space} {F G : Space →ᵃ[ℝ] ℝ}
    (h : RegularPair u F G) : RegularPair u G F :=
  fun i j k hij hik hjk ↦ (h i j k hij hik hjk).symm

private theorem triple_independent {A : Type*} {u : A → Space} (hg : IsGeneralPosition ℝ 3 u)
    {i j k : A} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    AffineIndependent ℝ ![u i, u j, u k] := by
  let e : Fin 3 ↪ A := ⟨![i, j, k], by
    intro l m h
    fin_cases l <;> fin_cases m <;> simp_all⟩
  let w : Fin 3 → Space := ![u i, u j, u k]
  have hew : u ∘ e = w := by funext l; fin_cases l <;> rfl
  have hs := generalPosition_comp hg e
  rw [hew] at hs
  let a : Fin 3 ↪ (Finset.univ : Finset (Fin 3)) :=
    ⟨fun l ↦ ⟨l, Finset.mem_univ _⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  exact (hs Finset.univ (by decide)).comp_embedding a

/-- **Nonzero direction excluded by a projected triple.** Let $x,y,z$ have distinct indices
in a general-position family in real three-space. If an affine functional $F$ takes distinct
values at $x,y$, then $(F(y)-F(x))(z-y)-(F(z)-F(y))(y-x)$ is nonzero. -/
public theorem projected_turn_vector_ne_zero {A : Type*} {u : A → Space}
    (hg : IsGeneralPosition ℝ 3 u) (F : Space →ᵃ[ℝ] ℝ) {i j k : A}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hF : F (u i) ≠ F (u j)) :
    (F (u j) - F (u i)) • (u k - u j) - (F (u k) - F (u j)) • (u j - u i) ≠ 0 := by
  let a := F (u j) - F (u i)
  let b := F (u k) - F (u j)
  intro hzero
  have hv : b • u i + (-a - b) • u j + a • u k = 0 := by
    calc
      _ = a • (u k - u j) - b • (u j - u i) := by module
      _ = 0 := hzero
  have hi := triple_independent hg hij hik hjk
  have h := affineIndependent_iff.mp hi Finset.univ ![b, -a - b, a]
    (by simp [Fin.sum_univ_three]) (by simpa [Fin.sum_univ_three] using hv) 2 (Finset.mem_univ _)
  exact sub_ne_zero.mpr hF.symm (show a = 0 from h)

end MathlibExt.Combinatorics.ConvexPosition3D
