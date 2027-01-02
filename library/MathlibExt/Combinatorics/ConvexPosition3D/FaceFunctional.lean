/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.TransversalOrientation
import Mathlib.Tactic.FinCases

/-!
# An affine plane functional from an oriented tetrahedron

With three points fixed, the augmented determinant is affine in the fourth. Moving that point
to the front of the ordering changes its sign once per transposition.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private noncomputable def augRow : Space →ᵃ[ℝ] (Fin 4 → ℝ) :=
  AffineMap.pi (Fin.cases (AffineMap.const ℝ _ 1) fun i ↦
    (AffineMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toAffineMap)

private theorem augRow_apply (x : Space) : augRow x = Fin.cons 1 x.ofLp := by
  funext j
  refine Fin.cases rfl (fun _ ↦ rfl) j

/-- **Plane functional of three ordered points.** For $a,b,c\in\mathbb R^3$, this affine
functional sends $x$ to the augmented determinant of $(x,a,b,c)$, with ones in the first
column. It is zero when the four points are coplanar. -/
public noncomputable def faceFunctional (a b c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
  let rows := fun i : Fin 4 ↦ augRow (![0, a, b, c] i)
  (Matrix.detRowAlternating.toMultilinearMap.toLinearMap rows 0).toAffineMap.comp augRow

/-- **Evaluation of the plane functional.** At $x\in\mathbb R^3$ the functional of $a,b,c$
equals the augmented determinant with the rows ordered $x,a,b,c$. -/
public theorem faceFunctional_apply (a b c x : EuclideanSpace ℝ (Fin 3)) :
    faceFunctional a b c x = augmentedDet ![x, a, b, c] := by
  have hr : Function.update (fun i : Fin 4 ↦ augRow (![0, a, b, c] i)) 0 (augRow x) =
      fun i ↦ Fin.cons 1 ((![x, a, b, c] i).ofLp) := by
    funext i
    fin_cases i <;> simp [augRow_apply, Function.update]
  simp only [faceFunctional, AffineMap.comp_apply, LinearMap.coe_toAffineMap,
    MultilinearMap.toLinearMap_apply, hr]
  rfl

private theorem swap_augmentedDet {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    {i j : Fin (d + 1)} (hne : i ≠ j) : augmentedDet (p ∘ Equiv.swap i j) = -augmentedDet p := by
  unfold augmentedDet
  change ((Matrix.of fun i ↦ Fin.cons 1 (p i).ofLp).submatrix (Equiv.swap i j) id).det = _
  simp [Matrix.det_permute, Equiv.Perm.sign_swap hne]

/-- **Sign when a tetrahedron vertex is moved to the front.** For four ordered points of
$\mathbb R^3$, placing the second, third, or fourth point first without changing the order of
the other three multiplies the augmented determinant by $-1,+1,-1$, respectively. -/
public theorem augmentedDet_move_to_front (a b c z : EuclideanSpace ℝ (Fin 3)) :
    augmentedDet ![b, a, c, z] = -augmentedDet ![a, b, c, z] ∧
    augmentedDet ![c, a, b, z] = augmentedDet ![a, b, c, z] ∧
    augmentedDet ![z, a, b, c] = -augmentedDet ![a, b, c, z] := by
  have swap (p : Fin 4 → Space) {i j : Fin 4} (h : i ≠ j) (q : Fin 4 → Space)
      (hq : ∀ k, q k = p (Equiv.swap i j k)) : augmentedDet q = -augmentedDet p :=
    (congrArg augmentedDet (funext hq)).trans (swap_augmentedDet p h)
  have s0 (u v w t : Space) : augmentedDet ![v, u, w, t] = -augmentedDet ![u, v, w, t] := by
    apply swap _ (i := 0) (j := 1) (by decide); intro k; fin_cases k <;> rfl
  have s1 (u v w t : Space) : augmentedDet ![u, w, v, t] = -augmentedDet ![u, v, w, t] := by
    apply swap _ (i := 1) (j := 2) (by decide); intro k; fin_cases k <;> rfl
  have s2 (u v w t : Space) : augmentedDet ![u, v, t, w] = -augmentedDet ![u, v, w, t] := by
    apply swap _ (i := 2) (j := 3) (by decide); intro k; fin_cases k <;> rfl
  refine ⟨s0 .., ?_, ?_⟩
  · rw [s0 a c b z, s1 a b c z, neg_neg]
  · rw [s0 a z b c, s1 a b z c, s2 a b c z, neg_neg]

end MathlibExt.Combinatorics.ConvexPosition3D
