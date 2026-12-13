/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.SheetSum
import Mathlib.Tactic

/-!
# Contracting the tree in the subdivided circle
-/

public noncomputable section
namespace CellularTopology.CircleMonodromy
variable {A : Type} [AddCommGroup A] (T : A ≃ₗ[ℤ] A) (d : ℕ)

lemma fixed_rotate (x : Fin (d + 1) → A) : x ∈ (rotate T d).toLinearMap.fixedSubmodule ↔
    x 0 ∈ (T ^ (d + 1)).toLinearMap.fixedSubmodule ∧ ∀ r, x r = x 0 := by
  rw [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_fixedSubmodule_iff]
  change rotate T d x = x ↔ (T ^ (d + 1)) (x 0) = x 0 ∧ _; constructor
  · intro h
    have c (r : Fin (d + 1)) : x r = x 0 := by
      induction r using Fin.inductionOn with
      | zero => rfl
      | succ i hi => exact ((rotate_cast T d x i).symm.trans (congrFun h i.castSucc)).trans hi
    have eq := ((rotate_last T d x).symm.trans (congrFun h (Fin.last d))).trans (c _)
    exact ⟨eq, c⟩
  · rintro ⟨h, c⟩; funext r; induction r using Fin.lastCases with
    | last => exact (rotate_last ..).trans (h.trans (c _).symm)
    | cast i => exact (rotate_cast ..).trans ((c _).trans (c _).symm)

private lemma primitive_last (x : Fin (d + 1) → A) :
    Fin.partialSum (fun i : Fin d => x i.castSucc) (Fin.last d) + x (Fin.last d) =
      foldVertices (A := A) d x := by
  have le : (List.ofFn (fun i : Fin d => x i.castSucc)).length ≤ d := by simp
  simp only [Fin.partialSum, Fin.val_last, List.take_of_length_le le, List.sum_ofFn,
    foldVertices, LinearMap.sum_apply, LinearMap.proj_apply]
  exact (Fin.sum_univ_castSucc x).symm

/-- **Summing the fine vertex coefficients detects boundaries in the contracted cover.**
For a circle divided into $d+1$ edges with monodromy $T^{d+1}$, a vertex vector is a
cellular boundary exactly when its total lies in $(T^{d+1}-1)A$.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the nontrivial integral line. -/
theorem range_rotate (x : Fin (d + 1) → A) : x ∈ (stepMap (rotate T d)).range ↔
    foldVertices (A := A) d x ∈ (stepMap (T ^ (d + 1))).range := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y 0, (fold_step ..).symm⟩
  · rintro ⟨b, hb⟩
    let s := Fin.partialSum (fun i : Fin d => x i.castSucc)
    let y : Fin (d + 1) → A := fun i => b + s i
    refine ⟨y, funext fun i => ?_⟩
    change rotate T d y i - y i = x i
    induction i using Fin.lastCases with
    | last =>
      rw [rotate_last]; have hz : y 0 = b := by simp [y, s]
      rw [hz]; change (T ^ (d + 1)) b - (b + s (Fin.last d)) = x (Fin.last d)
      have eq := primitive_last d x
      change (T ^ (d + 1)) b - b = foldVertices (A := A) d x at hb
      rw [← eq] at hb; change _ = s (Fin.last d) + x (Fin.last d) at hb
      calc _ = ((T ^ (d + 1)) b - b) - s (Fin.last d) := by abel
           _ = _ := by rw [hb]; abel
    | cast i => rw [rotate_cast]; change b + Fin.partialSum _ i.succ - (b + s i.castSucc) = _
                rw [Fin.partialSum_succ]; dsimp [s]; abel

end CellularTopology.CircleMonodromy
