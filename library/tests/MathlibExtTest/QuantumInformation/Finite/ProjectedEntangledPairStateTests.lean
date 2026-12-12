/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.ProjectedEntangledPairState
import Mathlib.Tactic.NormNum

/-! # Tests for projected entangled pair states -/

open Module MathlibExt.QuantumInformation.Finite
open scoped BigOperators TensorProduct

private noncomputable abbrev productCoordinates (ι : Type) [Finite ι] (n : ℕ) :
    (⨂[ℂ] _ : ι, Fin n → ℂ) ≃ₗ[ℂ] (ι → Fin n) → ℂ :=
  (Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin n)).equivFun

private theorem repr_fromCoordinates (ι : Type) [Finite ι] (n : ℕ)
    (b : (ι → Fin n) → ℂ) (a : ι → Fin n) :
    (Basis.piTensorProduct fun _ ↦ Pi.basisFun ℂ (Fin n)).repr
      ((productCoordinates ι n).symm b) a = b a :=
  congrFun ((productCoordinates ι n).apply_symm_apply b) a

private abbrev Boundary (h w : ℕ) := Fin h ⊕ Fin w ⊕ Fin h ⊕ Fin w

/-- In left/up/right/down order, the supported assignments are `0101` and `1001`. -/
private def oneSiteLabels (k : Fin 2) : Boundary 1 1 → Fin 2
  | .inl _ => k
  | .inr (.inl _) => 1 - k
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr _)) => 1

-- This boundary superposes 2 |0101⟩ + i |1001⟩, not a product across the first two legs.
private noncomputable def oneSiteBoundary := (productCoordinates (Boundary 1 1) 2).symm
  fun a ↦ (if a = oneSiteLabels 0 then 2 else 0) + (if a = oneSiteLabels 1 then Complex.I else 0)

private noncomputable def oneSiteTensor (i l u r d : Fin 2) : ℂ :=
  if i = l then (if u = 1 then 2 else 3) * (if r = 0 then 5 else 7) *
    (if d = 1 then 11 else 13) else 0

-- No internal bonds. Each physical label selects exactly one of the two boundary terms.
-- The surviving contributions are 2·(2·5·11) and i·(3·5·11), respectively.
example :
    let ψ := projectedEntangledPairState (h := 0) (w := 0) (d := 2) (D := 2)
      oneSiteTensor oneSiteBoundary
    (productCoordinates (Fin 1 × Fin 1) 2) ψ (fun _ ↦ 0) = 220 ∧
      (productCoordinates (Fin 1 × Fin 1) 2) ψ (fun _ ↦ 1) = 165 * Complex.I := by
  dsimp only
  constructor <;> rw [Basis.equivFun_apply, repr_projectedEntangledPairState] <;>
    simp only [oneSiteBoundary, repr_fromCoordinates,
      Nat.reduceAdd, Fintype.sum_unique, Fintype.prod_prod_type, Fin.prod_univ_one,
      Fin.cons_zero, Fin.snoc_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] <;>
    norm_num [oneSiteTensor, oneSiteLabels, mul_comm]

private noncomputable def zeroLabelBoundary (h w : ℕ) : ⨂[ℂ] _ : Boundary h w, Fin 3 → ℂ :=
  (productCoordinates (Boundary h w) 3).symm fun a ↦ if a = (fun _ ↦ 0) then 1 else 0

-- Zero labels terminate the strip. A site next to a zero uses internal label i+1 on its
-- other side, with weight 2 at the incoming boundary and weight 3 at the outgoing boundary.
private noncomputable def stripTensor (i : Fin 2) (incoming outgoing : Fin 3) : ℂ :=
  if incoming = 0 ∧ outgoing = i.succ then 2
  else if incoming = i.succ ∧ outgoing = 0 then 3 else 0

private theorem snoc_one {α : Type*} (x : Fin 1 → α) (a : α) :
    Fin.snoc (α := fun _ ↦ α) x a 1 = a :=
  Fin.snoc_last (α := fun _ ↦ α) a x

-- With independent labels at the two ends of the bond the mismatched coefficient would be 6.
-- The matching coefficient is 6 even when the shared label is 2, not 0 or 1.
example :
    let ψ := projectedEntangledPairState (h := 0) (w := 1) (d := 2) (D := 3)
      (fun i l _ r _ ↦ stripTensor i l r) (zeroLabelBoundary 1 2)
    (productCoordinates (Fin 1 × Fin 2) 2) ψ (fun p ↦ p.2) = 0 ∧
      (productCoordinates (Fin 1 × Fin 2) 2) ψ (fun _ ↦ 1) = 6 := by
  dsimp only
  let : Unique (Fin 1 × Fin 1) := uniqueOfSubsingleton (0, 0)
  constructor <;> rw [Basis.equivFun_apply, repr_projectedEntangledPairState] <;>
    simp only [Nat.reduceAdd, zeroLabelBoundary, repr_fromCoordinates,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul,
      Fintype.sum_unique, Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_two,
      Fin.cons_zero, Fin.cons_one, Fin.snoc_apply_zero, snoc_one] <;>
    rw [← (Equiv.funUnique (Fin 1 × Fin 1) (Fin 3)).symm.sum_comp] <;>
    norm_num [stripTensor, Fin.sum_univ_three]

-- The vertical strip also shares one label, now between down and up.
example :
    let ψ := projectedEntangledPairState (h := 1) (w := 0) (d := 2) (D := 3)
      (fun i _ u _ d ↦ stripTensor i u d) (zeroLabelBoundary 2 1)
    (productCoordinates (Fin 2 × Fin 1) 2) ψ (fun p ↦ p.1) = 0 ∧
      (productCoordinates (Fin 2 × Fin 1) 2) ψ (fun _ ↦ 0) = 6 := by
  dsimp only
  let : Unique (Fin 1 × Fin 1) := uniqueOfSubsingleton (0, 0)
  constructor <;> rw [Basis.equivFun_apply, repr_projectedEntangledPairState] <;>
    simp only [Nat.reduceAdd, zeroLabelBoundary, repr_fromCoordinates,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul,
      Fintype.sum_unique, Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_two,
      Fin.cons_zero, Fin.cons_one, Fin.snoc_apply_zero, snoc_one] <;>
    rw [← (Equiv.funUnique (Fin 1 × Fin 1) (Fin 3)).symm.sum_comp] <;>
    norm_num [stripTensor, Fin.sum_univ_three]

-- The zero boundary forces the labels 1 and 2 in the two rows, and likewise 1 and 2 in
-- the two columns. That unique assignment contributes (2·3)^4; sharing labels across
-- rows or across columns would leave no contributing assignment.
example :
    let siteIndex := finProdFinEquiv (m := 2) (n := 2)
    let ψ := projectedEntangledPairState (h := 1) (w := 1) (d := 4) (D := 3)
      (fun i l u r d ↦ stripTensor (siteIndex.symm i).1 l r *
        stripTensor (siteIndex.symm i).2 u d) (zeroLabelBoundary 2 2)
    (productCoordinates (Fin 2 × Fin 2) 4) ψ siteIndex = 1296 := by
  dsimp only
  rw [Basis.equivFun_apply, repr_projectedEntangledPairState]
  simp only [zeroLabelBoundary, repr_fromCoordinates,
    Nat.reduceAdd, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul,
    Fintype.prod_prod_type, Fin.prod_univ_two, Equiv.symm_apply_apply,
    Fin.cons_zero, Fin.cons_one, Fin.snoc_apply_zero, snoc_one]
  let rows : Fin 3 × Fin 3 ≃ (Fin 2 × Fin 1 → Fin 3) :=
    (finTwoArrowEquiv (Fin 3)).symm.trans
      (Equiv.arrowCongr (Equiv.prodUnique (Fin 2) (Fin 1)).symm (Equiv.refl _))
  let cols : Fin 3 × Fin 3 ≃ (Fin 1 × Fin 2 → Fin 3) :=
    (finTwoArrowEquiv (Fin 3)).symm.trans
      (Equiv.arrowCongr (Equiv.uniqueProd (Fin 2) (Fin 1)).symm (Equiv.refl _))
  simp_rw [← rows.sum_comp, ← cols.sum_comp]
  norm_num [rows, cols, Equiv.arrowCongr_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    stripTensor]

-- With one physical label there is a single coefficient. The four independent bonds in
-- this 2 × 2 grid each have two choices, and every choice contributes 2·3⁴.
example :
    (productCoordinates (Fin 2 × Fin 2) 1)
      (projectedEntangledPairState (h := 1) (w := 1) (d := 1) (D := 2)
        (fun _ _ _ _ _ ↦ 3) ((productCoordinates (Boundary 2 2) 2).symm
          fun a ↦ if a = (fun _ ↦ 0) then 2 else 0))
      (fun _ ↦ 0) = 2592 := by
  rw [Basis.equivFun_apply, repr_projectedEntangledPairState]
  simp only [repr_fromCoordinates, Nat.reduceAdd, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.prod_prod_type,
    Fin.prod_univ_two, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin]
  norm_num [nsmul_eq_mul]

private def topBottomLabels : Boundary 1 2 → Fin 2
  | .inr (.inl c) => c
  | .inr (.inr (.inr c)) => 1 - c
  | _ => 0

private def leftRightLabels : Boundary 2 1 → Fin 2
  | .inl r => r
  | .inr (.inr (.inl r)) => 1 - r
  | _ => 0

private noncomputable def boundaryReadout (i near far other₁ other₂ : Fin 2) : ℂ :=
  if i = near ∧ far = 1 - i ∧ other₁ = 0 ∧ other₂ = 0 then 1 else 0

-- Top labels (0, 1) and bottom labels (1, 0) force the physical string (0, 1).
-- The shared horizontal bond contributes once (at label 0); reversing the string gives zero.
example :
    let b := (productCoordinates (Boundary 1 2) 2).symm
      fun a ↦ if a = topBottomLabels then 1 else 0
    let ψ := projectedEntangledPairState (h := 0) (w := 1) (d := 2) (D := 2)
      (fun i l u r d ↦ boundaryReadout i u d l r) b
    (productCoordinates (Fin 1 × Fin 2) 2) ψ Prod.snd = 1 ∧
      (productCoordinates (Fin 1 × Fin 2) 2) ψ (fun p ↦ 1 - p.2) = 0 := by
  dsimp only
  let : Unique (Fin 1 × Fin 1) := uniqueOfSubsingleton (0, 0)
  constructor <;> rw [Basis.equivFun_apply, repr_projectedEntangledPairState] <;>
    simp only [Nat.reduceAdd, repr_fromCoordinates, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, one_mul, Fintype.sum_unique, Fintype.prod_prod_type,
      Fin.prod_univ_one, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Fin.snoc_apply_zero,
      Fin.snoc_zero, snoc_one] <;>
    rw [← (Equiv.funUnique (Fin 1 × Fin 1) (Fin 2)).symm.sum_comp] <;>
    norm_num [topBottomLabels, boundaryReadout, Fin.sum_univ_two]

-- The same readout on a column checks left labels (0, 1) and right labels (1, 0).
example :
    let b := (productCoordinates (Boundary 2 1) 2).symm
      fun a ↦ if a = leftRightLabels then 1 else 0
    let ψ := projectedEntangledPairState (h := 1) (w := 0) (d := 2) (D := 2)
      (fun i l u r d ↦ boundaryReadout i l r u d) b
    (productCoordinates (Fin 2 × Fin 1) 2) ψ Prod.fst = 1 ∧
      (productCoordinates (Fin 2 × Fin 1) 2) ψ (fun p ↦ 1 - p.1) = 0 := by
  dsimp only
  let : Unique (Fin 1 × Fin 1) := uniqueOfSubsingleton (0, 0)
  constructor <;> rw [Basis.equivFun_apply, repr_projectedEntangledPairState] <;>
    simp only [Nat.reduceAdd, repr_fromCoordinates, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, one_mul, Fintype.sum_unique, Fintype.prod_prod_type,
      Fin.prod_univ_one, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Fin.snoc_apply_zero,
      Fin.snoc_zero, snoc_one] <;>
    rw [← (Equiv.funUnique (Fin 1 × Fin 1) (Fin 2)).symm.sum_comp] <;>
    norm_num [leftRightLabels, boundaryReadout, Fin.sum_univ_two]

-- With d = 0 there is no physical assignment, even on a one-site patch.
example (A : Fin 0 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    projectedEntangledPairState (h := 0) (w := 0) A (zeroLabelBoundary 1 1) = 0 := by
  apply (productCoordinates (Fin 1 × Fin 1) 0).injective
  funext i
  exact Fin.elim0 (i (0, 0))

-- With D = 0 the left boundary leg alone makes the boundary labeling type empty.
example (A : Fin 2 → Fin 0 → Fin 0 → Fin 0 → Fin 0 → ℂ)
    (b : ⨂[ℂ] _ : Boundary 1 1, Fin 0 → ℂ) :
    projectedEntangledPairState (h := 0) (w := 0) A b = 0 := by
  apply (productCoordinates (Fin 1 × Fin 1) 2).injective
  rw [map_zero]
  funext i
  rw [Basis.equivFun_apply, repr_projectedEntangledPairState]
  let : IsEmpty (Boundary 1 1 → Fin 0) := ⟨fun a ↦ Fin.elim0 (a (.inl 0))⟩
  exact Fintype.sum_empty _

-- A nonzero boundary does not rule out the zero state. The client uses the public coefficient
-- formula to verify the whole output tensor, not just a selected coefficient.
example :
    projectedEntangledPairState (h := 1) (w := 1) (d := 2) (D := 3)
      (fun _ _ _ _ _ ↦ 0) (zeroLabelBoundary 2 2) = 0 := by
  apply (productCoordinates (Fin 2 × Fin 2) 2).injective
  rw [map_zero]
  funext i
  rw [Basis.equivFun_apply, repr_projectedEntangledPairState]
  simp
