/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.List

/-!
# The matrix mortality problem

At fixed positive dimension, the inputs are finite sets of square integer matrices. A yes
instance admits a nonempty product of generators equal to zero. We give the subsemigroup
characterization, the restriction to a fixed number of generators, and a decision procedure
in dimension one.

## References

* Christian Choffrut and Juhani Karhumäki, *Some decision problems on integer matrices*,
  RAIRO – Theoretical Informatics and Applications 39(1), 2005, pp. 125–131, §2.1, p. 126.
* Turlough Neary, *Undecidability in binary tag systems and the Post correspondence problem for
  five pairs of words*, STACS 2015, LIPIcs 30, pp. 649–661, §1, p. 650.
-/

public section

namespace Cslib.Decidability

variable {d : ℕ}

/-- **The matrix mortality problem.** Fix a positive dimension `d`. A finite set `E` of
`d × d` integer matrices is mortal if some nonempty ordered list of elements of `E` has
product zero. Repetitions are allowed. The empty set is not mortal, and any set containing zero
is mortal. See Choffrut and Karhumäki, §2.1, p. 126, and Neary, §1, p. 650. -/
def MatrixMortal [NeZero d] (E : Finset (Matrix (Fin d) (Fin d) ℤ)) : Prop :=
  ∃ w : List (Matrix (Fin d) (Fin d) ℤ), w ≠ [] ∧ (∀ M ∈ w, M ∈ E) ∧ w.prod = 0

/-- **Matrix mortality at fixed cardinality.** At fixed positive dimension `d` and fixed
cardinality `k`, yes instances are the mortal sets of exactly `k` integer matrices. Other
cardinalities are rejected. See Neary, §1, p. 650. -/
def MatrixMortalityAt [NeZero d] (k : ℕ) (E : Finset (Matrix (Fin d) (Fin d) ℤ)) : Prop :=
  E.card = k ∧ MatrixMortal E

/-- **Generated subsemigroup criterion for mortality.** A finite set of square integer matrices
of positive dimension is mortal exactly when zero belongs to the subsemigroup it generates. -/
theorem matrixMortal_iff_zero_mem_closure [NeZero d] (E : Finset (Matrix (Fin d) (Fin d) ℤ)) :
    MatrixMortal E ↔ (0 : Matrix (Fin d) (Fin d) ℤ) ∈ Subsemigroup.closure (↑E : Set _) := by
  constructor
  · rintro ⟨w, hw, hE, hprod⟩
    rw [← hprod]
    clear hprod
    induction w with
    | nil => exact (hw rfl).elim
    | cons M w ih =>
      cases w with
      | nil => simpa using Subsemigroup.subset_closure (hE M (by simp))
      | cons N w =>
        rw [List.prod_cons]
        exact mul_mem (Subsemigroup.subset_closure (hE M (by simp)))
          (ih (by simp) (fun X hX ↦ hE X (List.mem_cons_of_mem _ hX)))
  · intro h
    refine Subsemigroup.closure_induction
      (p := fun X _ ↦ ∃ w : List (Matrix (Fin d) (Fin d) ℤ),
        w ≠ [] ∧ (∀ M ∈ w, M ∈ E) ∧ w.prod = X) ?_ ?_ h
    · intro X hX
      exact ⟨[X], by simp, by simpa, by simp⟩
    · rintro X Y _ _ ⟨u, hu, hEu, rfl⟩ ⟨v, -, hEv, rfl⟩
      exact ⟨u ++ v, by simp [hu], fun M hM ↦ (List.mem_append.mp hM).elim (hEu M) (hEv M),
        List.prod_append⟩

/-- **Fixed-cardinality subsemigroup criterion.** At positive dimension, the fixed-cardinality
problem has answer yes exactly when the set has the specified size and its generated
subsemigroup contains zero. -/
theorem matrixMortalityAt_iff_card_and_zero_mem_closure [NeZero d] (k : ℕ)
    (E : Finset (Matrix (Fin d) (Fin d) ℤ)) :
    MatrixMortalityAt k E ↔ E.card = k ∧
      (0 : Matrix (Fin d) (Fin d) ℤ) ∈ Subsemigroup.closure (↑E : Set _) :=
  and_congr_right fun _ ↦ matrixMortal_iff_zero_mem_closure E

/-- **Mortality in dimension one.** A finite set of `1 × 1` integer matrices is mortal if and
only if it contains the zero matrix. -/
theorem matrixMortal_one_iff (E : Finset (Matrix (Fin 1) (Fin 1) ℤ)) :
    MatrixMortal E ↔ (0 : Matrix (Fin 1) (Fin 1) ℤ) ∈ E := by
  rw [matrixMortal_iff_zero_mem_closure]
  have zero_of_entry (X : Matrix (Fin 1) (Fin 1) ℤ) (h : X 0 0 = 0) : X = 0 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa using h
  constructor
  · intro h
    refine Subsemigroup.closure_induction (p := fun X _ ↦ X = 0 → 0 ∈ E)
      (fun X hX h0 ↦ h0 ▸ hX) ?_ h rfl
    intro X Y _ _ hX hY hXY
    have hentry : X 0 0 * Y 0 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) hXY
    exact (mul_eq_zero.mp hentry).elim (fun h₀ ↦ hX (zero_of_entry X h₀))
      (fun h₀ ↦ hY (zero_of_entry Y h₀))
  · intro hz
    exact Subsemigroup.subset_closure (s := (↑E : Set (Matrix (Fin 1) (Fin 1) ℤ))) hz

/-- **Decision procedure for one-dimensional mortality.** Given a list of the integer entries
of `1 × 1` generators, with duplicate entries discarded when forming the input set, mortality
of that set is decidable by a multi-stack machine. Every finite set of `1 × 1` integer matrices
can be represented this way. -/
theorem tm2Decidable_matrixMortal_one :
    TM2Decidable (fun xs : List ℤ ↦
      MatrixMortal (d := 1) ((xs.map (fun x ↦ Matrix.of fun _ _ ↦ x)).toFinset)) := by
  rw [tm2Decidable_iff_computablePred]
  have h : PrimrecPred (fun x : ℤ ↦ x = 0) := Primrec.eq.comp Primrec.id (Primrec.const 0)
  refine ComputablePred.of_eq h.exists_mem_list.computablePred fun xs ↦ ?_
  rw [matrixMortal_one_iff, List.mem_toFinset, List.mem_map]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun hx ↦ by
    subst x
    rfl, fun hx ↦ by
    simpa using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℤ ↦ M 0 0) hx⟩

end Cslib.Decidability
