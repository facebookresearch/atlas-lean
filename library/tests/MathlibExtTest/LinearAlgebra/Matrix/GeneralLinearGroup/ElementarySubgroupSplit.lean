/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroupSplit
import Mathlib.Algebra.Ring.Prod
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.NormNum

/-! # Integer diagonal tests for elementary membership reflection -/

namespace Matrix.GeneralLinearGroup

private abbrev diagonal : ℤ →+* ℤ × ℤ := (RingHom.id ℤ).prod (RingHom.id ℤ)

private lemma retract_diagonal : (RingHom.fst ℤ ℤ).comp diagonal = RingHom.id ℤ :=
  RingHom.ext fun _ => rfl

private noncomputable def firstShear {A : Type*} [Ring A] (a : A) : GL (Fin 3) A :=
  elementary 0 1 (by decide) a

private noncomputable def secondShear {A : Type*} [Ring A] (b : A) : GL (Fin 3) A :=
  elementary 1 2 (by decide) b

private lemma word_mem {A : Type*} [Ring A] (a b : A) :
    firstShear a * secondShear b ∈ elementarySubgroup (Fin 3) A :=
  (elementarySubgroup (Fin 3) A).mul_mem
    (elementary_mem_elementarySubgroup 0 1 (by decide) a)
    (elementary_mem_elementarySubgroup 1 2 (by decide) b)

private lemma word_entry {A : Type*} [Ring A] (a b : A) :
    ((firstShear a * secondShear b : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) 0 2 = a * b := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [firstShear, secondShear, Units.val_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_apply, h02, h12]

-- Establish target membership using its two generators, without a source membership proof.
example : firstShear (2 : ℤ) * secondShear 3 ∈ elementarySubgroup (Fin 3) ℤ ∧
    ((firstShear (2 : ℤ) * secondShear 3 : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 6 := by
  have htarget : mapRingHom diagonal (firstShear (2 : ℤ) * secondShear 3) ∈
      elementarySubgroup (Fin 3) (ℤ × ℤ) := by
    simpa only [map_mul, firstShear, secondShear, mapRingHom_elementary] using
      (word_mem (diagonal 2) (diagonal 3))
  exact ⟨(mapRingHom_mem_elementarySubgroup_iff_of_split diagonal (RingHom.fst ℤ ℤ)
    retract_diagonal _).mp htarget, (word_entry (2 : ℤ) 3).trans (by decide)⟩

-- Product coefficients can vary independently: this elementary word has unequal entries
-- in its two coordinates at (0, 2), so it is not a diagonal coefficient image.
example : firstShear ((2, 3) : ℤ × ℤ) * secondShear (3, 4) ∈
      elementarySubgroup (Fin 3) (ℤ × ℤ) ∧
    ¬ ∃ g : GL (Fin 3) ℤ, mapRingHom diagonal g =
      firstShear ((2, 3) : ℤ × ℤ) * secondShear (3, 4) := by
  refine ⟨word_mem (2, 3) (3, 4), ?_⟩
  rintro ⟨g, hg⟩
  have he := congrArg (fun x : GL (Fin 3) (ℤ × ℤ) => x.val 0 2) hg
  change diagonal (g.val 0 2) = _ at he
  rw [word_entry] at he
  have h6 : g.val 0 2 = 6 := congrArg Prod.fst he
  have h12 : g.val 0 2 = 12 := congrArg Prod.snd he
  exact (by decide : (6 : ℤ) ≠ 12) (h6.symm.trans h12)

private noncomputable def negativeIdentity : GL (Fin 3) ℤ := -(1 : GL (Fin 3) ℤ)

-- In rank three the negative identity is separated by the stock determinant, not by rank bounds.
example : negativeIdentity ∉ elementarySubgroup (Fin 3) ℤ ∧
    mapRingHom diagonal negativeIdentity ∉ elementarySubgroup (Fin 3) (ℤ × ℤ) := by
  let d := GeneralLinearGroup.det (n := Fin 3) (R := ℤ)
  have hker : elementarySubgroup (Fin 3) ℤ ≤ d.ker := by
    rw [elementarySubgroup, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, a, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [elementary_eq_transvection]
    exact Matrix.det_transvection_of_ne i j hij a
  have hnot : negativeIdentity ∉ elementarySubgroup (Fin 3) ℤ := by
    intro hg
    have he := congrArg (fun u : ℤˣ => (u : ℤ)) (MonoidHom.mem_ker.mp (hker hg))
    change Matrix.det (-(1 : Matrix (Fin 3) (Fin 3) ℤ)) = 1 at he
    norm_num [Matrix.det_neg, Matrix.det_one] at he
  exact ⟨hnot, fun hg => hnot ((mapRingHom_mem_elementarySubgroup_iff_of_split diagonal
    (RingHom.fst ℤ ℤ) retract_diagonal negativeIdentity).mp hg)⟩

end Matrix.GeneralLinearGroup
