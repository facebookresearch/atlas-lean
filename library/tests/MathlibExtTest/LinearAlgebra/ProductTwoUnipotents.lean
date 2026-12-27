/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ProductTwoUnipotents
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete regression tests for the split criterion on the rational plane. -/

open Module LinearMap

namespace UnipotentPairExamples

private abbrev Plane := ℚ × ℚ
private abbrev Op := End ℚ Plane
private abbrev HasPair (A : Opˣ) : Prop :=
  ∃ N M : Op, N ^ 2 = 0 ∧ M ^ 2 = 0 ∧ (1 + N) * (1 + M) = (A : Op)

/-- Apply a rational two-by-two matrix in row order. -/
private def mat (a b c d : ℚ) : Op where
  toFun x := (a * x.1 + b * x.2, c * x.1 + d * x.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' r x := by apply Prod.ext <;> dsimp <;> ring

private lemma mat_apply (a b c d : ℚ) (x : Plane) :
    mat a b c d x = (a * x.1 + b * x.2, c * x.1 + d * x.2) := rfl

/-- The scalar `-I` on a two-dimensional space. -/
private def negOnes : Opˣ := -1

/-- One Jordan block of size two at `-1`, with upper off-diagonal `1`. -/
private def negJordan : Opˣ where
  val := mat (-1) 1 0 (-1)
  inv := mat (-1) (-1) 0 (-1)
  val_inv := by ext <;> simp [mat_apply]
  inv_val := by ext <;> simp [mat_apply]

/-- Two distinct reciprocal eigenvalues. -/
private def reciprocal : Opˣ where
  val := mat 2 0 0 (1/2)
  inv := mat (1/2) 0 0 2
  val_inv := by ext <;> simp [mat_apply]
  inv_val := by ext <;> simp [mat_apply]

/-- Two chains with no successor (block size one). -/
private abbrev singles : Fin 2 → ℕ := fun _ => 0
/-- One chain with one successor (block size two). -/
private abbrev doubleBlock : Fin 1 → ℕ := fun _ => 1
private abbrev minusOne {k : ℕ} : Fin k → ℚ := fun _ => -1
private abbrev recipValues : Fin 2 → ℚ := fun i => if i = 0 then 2 else 1/2

/-- Count the blocks at eigenvalue `-1` of the specified size. -/
private def negBlockCount {k : ℕ} (d : Fin k → ℕ) (a : Fin k → ℚ) (size : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => a i = -1 ∧ d i + 1 = size)).card

private noncomputable def singlesBasis : Basis (Σ i, Fin (singles i + 1)) ℚ Plane :=
  (Basis.finTwoProd ℚ).reindex
    { toFun := fun i => ⟨i, 0⟩, invFun := fun p => p.1, left_inv := fun _ => rfl,
      right_inv := by
        rintro ⟨i, j⟩
        have : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
        subst j; rfl }

private noncomputable def doubleBasis : Basis (Σ i, Fin (doubleBlock i + 1)) ℚ Plane :=
  (Basis.finTwoProd ℚ).reindex
    { toFun := fun j => ⟨0, j⟩, invFun := fun p => p.2, left_inv := fun _ => rfl,
      right_inv := by rintro ⟨i, j⟩; have : i = 0 := Subsingleton.elim _ _; subst i; rfl }

private lemma singlesBasis_apply (i : Fin 2) : singlesBasis ⟨i, 0⟩ = Basis.finTwoProd ℚ i := by
  rw [singlesBasis, Basis.reindex_apply]; rfl

private lemma doubleBasis_apply (i : Fin 1) (j : Fin 2) :
    doubleBasis ⟨i, j⟩ = Basis.finTwoProd ℚ j := by
  rw [doubleBasis, Basis.reindex_apply]; rfl

-- Even multiplicity and being one's own inverse do not rescue odd block sizes.
example :
    negBlockCount singles minusOne 1 = 2 ∧ negOnes⁻¹ = negOnes ∧ ¬ HasPair negOnes := by
  refine ⟨by decide, rfl, ?_⟩
  intro h
  have hc := End.exists_mul_unipotents_iff_of_jordanBasis negOnes singles minusOne singlesBasis (by
    intro i; simp [negOnes, minusOne]) (fun _ j => Fin.elim0 j)
  have he := (hc.mp h).2 0 rfl
  exact (by decide : ¬ Even 1) he

-- One size-two block succeeds. Reflection in the second coordinate reverses the block.
example :
    negBlockCount doubleBlock minusOne 2 = 1 ∧ HasPair negJordan := by
  refine ⟨by decide, ?_⟩
  apply (End.exists_mul_unipotents_iff_of_jordanBasis negJordan doubleBlock minusOne
    doubleBasis ?_ ?_).mpr
  · refine ⟨⟨(LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.neg ℚ), ?_⟩, fun _ _ => ⟨1, rfl⟩⟩
    intro x
    change ((-1) * x.1 + 1 * x.2, -(0 * x.1 + (-1) * x.2)) =
      ((-1) * x.1 + (-1) * (-x.2), 0 * x.1 + (-1) * (-x.2))
    apply Prod.ext <;> dsimp <;> ring
  · intro i
    rw [doubleBasis_apply, Basis.finTwoProd_zero]
    apply Prod.ext <;> norm_num [negJordan, mat, minusOne]
  · intro i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [doubleBasis_apply, doubleBasis_apply]
    change (negJordan : Op) (Basis.finTwoProd ℚ 1) =
      (-1 : ℚ) • Basis.finTwoProd ℚ 1 + Basis.finTwoProd ℚ 0
    rw [Basis.finTwoProd_one, Basis.finTwoProd_zero]
    apply Prod.ext <;> norm_num [negJordan, mat]

-- Swap, not the identity, interchanges the two reciprocal eigenspaces.
example :
    reciprocal⁻¹ ≠ reciprocal ∧
    (∀ x, (LinearEquiv.prodComm ℚ ℚ ℚ) ((reciprocal : Op) x) =
      (↑(reciprocal⁻¹) : Op) ((LinearEquiv.prodComm ℚ ℚ ℚ) x)) ∧ HasPair reciprocal := by
  have hswap : ∀ x, (LinearEquiv.prodComm ℚ ℚ ℚ) ((reciprocal : Op) x) =
      (↑(reciprocal⁻¹) : Op) ((LinearEquiv.prodComm ℚ ℚ ℚ) x) := by
    intro x
    change (0 * x.1 + (1/2) * x.2, 2 * x.1 + 0 * x.2) =
      ((1/2) * x.2 + 0 * x.1, 0 * x.2 + 2 * x.1)
    simp
  refine ⟨?_, hswap, ?_⟩
  · intro h
    have hh := congrArg (fun A : Opˣ => ((A : Op) (1, 0)).1) h
    change (1/2 : ℚ) * 1 + 0 * 0 = 2 * 1 + 0 * 0 at hh
    norm_num at hh
  · apply (End.exists_mul_unipotents_iff_of_jordanBasis reciprocal singles recipValues
      singlesBasis ?_ (fun _ j => Fin.elim0 j)).mpr
    · refine ⟨⟨_, hswap⟩, ?_⟩
      intro i hi
      unfold recipValues at hi
      split at hi <;> norm_num at hi
    · intro i; rw [singlesBasis_apply]; fin_cases i
      · change (reciprocal : Op) (Basis.finTwoProd ℚ 0) = (2 : ℚ) • Basis.finTwoProd ℚ 0
        rw [Basis.finTwoProd_zero]; apply Prod.ext <;> norm_num [reciprocal, mat]
      · change (reciprocal : Op) (Basis.finTwoProd ℚ 1) = (1/2 : ℚ) • Basis.finTwoProd ℚ 1
        rw [Basis.finTwoProd_one]; apply Prod.ext <;> norm_num [reciprocal, mat]

end UnipotentPairExamples
