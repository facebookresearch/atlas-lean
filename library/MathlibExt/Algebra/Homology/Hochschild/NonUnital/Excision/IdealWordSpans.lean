/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.NonUnitalSubalgebra.TwoSided
public import MathlibExt.Algebra.Homology.Hochschild.Basic

/-!
# Ideal-entry counts and tensor word spans

The ideal-entry count counts the positions of a word lying in a nonunital subalgebra I.
If I is two-sided, multiplying adjacent entries lowers this count by at most one.
The tensor-word span imposes a lower bound on the count and can carry an arbitrary
passive ground coefficient.
-/

@[expose] public section

noncomputable section

open CategoryTheory Category Limits HomologicalComplex
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.NonUnital

open ModuleCat.Algebra.Hochschild

variable (k : Type u) [CommRing k] (A : Type v) [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] (I : NonUnitalSubalgebra k A) [I.IsTwoSided]

/-- Let k be commutative, A a nonunital ring with a k-module structure and I a nonunital
k-subalgebra. For a : Fin n → A, idealEntryCount k A I a is the number of i : Fin n with a_i ∈
I.toSubmodule. -/
def idealEntryCount {n : ℕ} (a : Fin n → A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => a i ∈ I.toSubmodule)).card

omit [IsScalarTower k A A] [SMulCommClass k A A] in
/-- Let k be commutative, A a nonunital ring with a k-module structure and I a nonunital
k-subalgebra. Assume I is two-sided. For a : Fin (n + 1) → A and i : Fin n, idealEntryCount a
− 1 ≤ idealEntryCount (hochschildMulAdjacent i a), with natural-number subtraction.
Two-sidedness keeps the product in I whenever either multiplied entry is in I. -/
theorem idealEntryCount_mulAdjacent {n : ℕ} (i : Fin n) (a : Fin (n + 1) → A) :
    idealEntryCount k A I a - 1 ≤ idealEntryCount k A I (hochschildMulAdjacent i a) := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => a j ∈ I.toSubmodule)
  let T : Finset (Fin n) :=
    Finset.univ.filter (fun j => hochschildMulAdjacent i a j ∈ I.toSubmodule)
  have hRestore (j : Fin (n + 1)) (hj : j ≠ i.succ) :
      i.succ.succAbove (i.predAbove j) = j :=
    Fin.succ_succAbove_predAbove hj
  have hMap : Set.MapsTo i.predAbove (S.erase i.succ) T := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hne, hmem⟩
    have hjI : a j ∈ I.toSubmodule := (Finset.mem_filter.mp hmem).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hji : i.predAbove j = i
    · have hleft : i.castSucc = j := by
        simpa only [hji, Fin.succAbove_succ_self] using hRestore j hne
      rw [hochschildMulAdjacent, if_pos hji]
      apply (NonUnitalSubalgebra.mem_toSubmodule I).mpr
      exact NonUnitalSubalgebra.IsTwoSided.mul_mem_right
        ((NonUnitalSubalgebra.mem_toSubmodule I).mp
          (by simpa only [hleft] using hjI)) _
    · rw [hochschildMulAdjacent, if_neg hji, hRestore j hne]
      exact hjI
  have hInj : Set.InjOn i.predAbove (S.erase i.succ) := by
    intro j hj l hl hjl
    have h := congrArg (fun r : Fin n => i.succ.succAbove r) hjl
    exact (hRestore j (Finset.mem_erase.mp hj).1).symm.trans
      (h.trans (hRestore l (Finset.mem_erase.mp hl).1))
  change S.card - 1 ≤ T.card
  exact (Finset.pred_card_le_card_erase (s := S) (a := i.succ)).trans
    (Finset.card_le_card_of_injOn i.predAbove hMap hInj)

/-- Let k be commutative, A a nonunital ring with a k-module structure and I a nonunital
k-subalgebra. For n, r : ℕ, idealWordSpan k A I n r is the k-submodule of A^⊗n spanned by
tprod a for tuples a : Fin n → A satisfying r ≤ idealEntryCount a. -/
def idealWordSpan (n required : ℕ) : Submodule k (TensorPower k n A) :=
  Submodule.span k {x | ∃ a : Fin n → A,
    required ≤ idealEntryCount k A I a ∧ x = PiTensorProduct.tprod k a}

omit [IsScalarTower k A A] [SMulCommClass k A A] [I.IsTwoSided] in
/-- Let k be commutative, A a nonunital ring with a k-module structure and I a nonunital
k-subalgebra. For n : ℕ and s ≤ r, idealWordSpan k A I n r ≤ idealWordSpan k A I n s. -/
theorem idealWordSpan_antitone (n : ℕ) {r s : ℕ} (h : s ≤ r) :
    idealWordSpan k A I n r ≤ idealWordSpan k A I n s := by
  apply Submodule.span_mono
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, h.trans ha, rfl⟩

variable (V : Type w) [AddCommGroup V] [Module k V]

/-- Let k be commutative, A a nonunital ring with a k-module structure and I a nonunital
k-subalgebra. Let V be a k-module. coefficientIdealWordSpan n r is the span in V ⊗[k] A^⊗n of
v ⊗ tprod a with at least r entries of a in I. The coefficient v is unrestricted. -/
def coefficientIdealWordSpan (n required : ℕ) : Submodule k (V ⊗[k] TensorPower k n A) :=
  Submodule.span k {x | ∃ v : V, ∃ a : Fin n → A,
    required ≤ idealEntryCount k A I a ∧ x = v ⊗ₜ[k] PiTensorProduct.tprod k a}

omit [IsScalarTower k A A] [SMulCommClass k A A] [I.IsTwoSided] in
theorem coefficientIdealWordSpan_antitone (n : ℕ) {r s : ℕ} (h : s ≤ r) :
    coefficientIdealWordSpan k A I V n r ≤ coefficientIdealWordSpan k A I V n s := by
  apply Submodule.span_mono
  rintro x ⟨v, a, ha, rfl⟩
  exact ⟨v, a, h.trans ha, rfl⟩

end ModuleCat.Algebra.Hochschild.NonUnital
