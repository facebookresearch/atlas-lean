/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InverseFaces
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.CubicalLowDegrees
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# The free cubical chain complex with inverse-split coefficients

The difference of the two faces in any one direction satisfies the simplicial
interchange law. In the square of the alternating sum, terms cancel in pairs:
a term using directions `i` then `j` is paired with the term using `j+1` then `i`.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical

open ThompsonPL

/-- The free left group-ring module on increasing `n`-tuples. -/
abbrev Chains (n : ℕ) := Label n →₀ GroupRing

/-- Extend the face of each cell by left group-ring linearity. -/
def faceMap {n : ℕ} (i : Fin (n + 1)) (a : Bool) : Chains (n + 1) →ₗ[GroupRing] Chains n :=
  Finsupp.linearCombination GroupRing fun σ ↦
    Finsupp.single (faceLabel σ i a) (MonoidAlgebra.of ℤ splitGroup (faceCoeff σ i a))

private theorem faceMap_interchange {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (a b : Bool) :
    (faceMap i a).comp (faceMap j.succ b) = (faceMap j b).comp (faceMap i.castSucc a) := by
  apply Finsupp.lhom_ext
  intro σ r
  have e := congrArg Prod.fst (face_interchange (1, σ) h a b)
  simp only [face, one_mul] at e
  simp only [faceMap, LinearMap.comp_apply, Finsupp.linearCombination_single, Finsupp.smul_single,
    smul_eq_mul, mul_assoc, ← map_mul, e, faceLabel_interchange σ h]

/-- The one face minus the zero face in a fixed direction. -/
def diffFace {n : ℕ} (i : Fin (n + 1)) : Chains (n + 1) →ₗ[GroupRing] Chains n :=
  faceMap i true - faceMap i false

private theorem diffFace_interchange {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    (diffFace i).comp (diffFace j.succ) = (diffFace j).comp (diffFace i.castSucc) := by
  simp only [diffFace, LinearMap.comp_sub, LinearMap.sub_comp, faceMap_interchange h]
  abel

/-- Pair the two orders of deletion in adjacent finite ordinals. -/
private theorem triangular_cancel {A : Type*} [AddCommGroup A] (n : ℕ)
    (f : Fin (n + 1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f i.castSucc j = -f j.succ i) : ∑ i, ∑ j, f i j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (fun j ↦ f (Fin.succ _) j)]
    rw [Finset.sum_add_distrib]
    have tail := ih (fun i j ↦ f i.succ j.succ)
      (fun i j hij ↦ h i.succ j.succ (Nat.succ_le_succ hij))
    rw [tail, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ eq_neg_iff_add_eq_zero.mp (h 0 i (Fin.zero_le _))

/-- The alternating cubical boundary from degree `n+1` to degree `n`. -/
def boundary (n : ℕ) : Chains (n + 1) →ₗ[GroupRing] Chains n :=
  ∑ i, (-1 : ℤ) ^ i.val • diffFace i

/-- Consecutive alternating boundaries compose to zero in every degree. -/
theorem boundary_squared (n : ℕ) : (boundary n).comp (boundary (n + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  change boundary n (boundary (n + 1) c) = 0
  rw [show boundary (n + 1) c = ∑ i, (-1 : ℤ) ^ i.val • diffFace i c by
    simp [boundary, LinearMap.sum_apply]]
  simp only [map_sum, map_zsmul, boundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  apply triangular_cancel
  intro i j hij
  have e := DFunLike.congr_fun (diffFace_interchange hij) c
  simp only [LinearMap.comp_apply] at e
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul, neg_neg, e]
  rw [mul_comm]

/-- The chain complex of free left group-ring modules on the flipped cubes. -/
def inverseComplex : ChainComplex (ModuleCat GroupRing) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of GroupRing (Chains n)) (fun n ↦ ModuleCat.ofHom (boundary n))
    (fun n ↦ by rw [← ModuleCat.ofHom_comp, boundary_squared]; rfl)

end ThompsonCubical
