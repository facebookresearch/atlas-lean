/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PermanentCounting
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Fibers of finite diagonalization under reassignment of rows -/

@[expose] public section
namespace DiagonalFibers
open Finset Equiv

/-- **A row assignment selects one entry per coordinate and complements it.**
Coordinates and rows have the same index type. A permutation assigns a different row to
each coordinate, so every row is used exactly once.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.6.2, binary diagonalization, pp. 181–182,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source treats
binary diagonalization. At the identity permutation this is the source's diagonal word from
the proof of Lemma 5.6.2, p. 182; the permuted version is defined here. -/
def output {I : Type*} (T : I → I → Bool) (p : Perm I) (i : I) := !(T (p i) i)

/-- **The disagreement matrix records the entries that would give a specified output.**
A one in row $a$ and column $i$ means that selecting that row at this coordinate produces
the requested output bit. Zero indicates the opposite.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.6.2, binary diagonalization, pp. 181–182,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source treats
binary diagonalization. Defined here. -/
def disagree {I : Type*} (T : I → I → Bool) (y : I → Bool) : Matrix I I Nat :=
  Matrix.of (fun a i => if T a i≠y i then 1 else 0)

/-- **The disagreement permanent is the exact multiplicity of each permuted diagonal output.**
For a finite square Boolean table, an output is possible precisely when it has a bijection
assigning to each coordinate a row with a different bit there. Every such output differs
from every input row. Over all words, multiplicities sum to the factorial of the number
of rows. Swapping two assigned rows preserves the output exactly if the two original
rows agree at both of the exchanged coordinates.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§5.6.2, binary diagonalization, pp. 181–182,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source treats
binary diagonalization. That every attainable output differs from every input row is
Cantor's diagonal argument from the proof of Lemma 5.6.2, p. 182, applied to the reordered
rows. The permanent count of each fiber, the nonemptiness criterion, the factorial sum and the
swap criterion are proved here. -/
theorem census {I : Type*} [Fintype I] [DecidableEq I] (T : I → I → Bool) :
    (∀ y : I → Bool, (disagree T y).permanent=(univ.filter (fun p : Perm I => output T p=y)).card ∧
      ((0<(disagree T y).permanent) ↔ ∃ p : Perm I, ∀ i, T (p i) i≠y i)) ∧
    (∑ y : I → Bool, (disagree T y).permanent)=(Fintype.card I).factorial ∧
    (∀ p : Perm I, ∀ a : I, output T p≠T a) ∧
    ∀ (p : Perm I) (i j : I), output T ((swap i j).trans p)=output T p ↔
      T (p i) i=T (p j) i ∧ T (p i) j=T (p j) j := by
  classical
  have eq (y : I → Bool) (p : Perm I) : (∀ i, T (p i) i≠y i) ↔ output T p=y := by
    rw [funext_iff]; simp only [output]; apply forall_congr'; intro i
    cases T (p i) i <;> cases y i <;> decide
  have count (y : I → Bool) : (disagree T y).permanent=
      (univ.filter fun p : Perm I => output T p=y).card := by
    unfold disagree; rw [MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card]
    simp only [eq,Nat.cast_id]
  refine ⟨fun y => ⟨count y,?_⟩,?_,?_,?_⟩
  · rw [count,card_pos]; simp [Finset.Nonempty,eq]
  · simp_rw [count]; rw [sum_card_fiberwise_eq_card_filter]; simp [Fintype.card_perm]
  · intro p a equal; have clash := congrFun equal (p.symm a); simp [output] at clash
  · intro p i j; constructor
    · intro h
      exact ⟨by simpa [output] using (congrFun h i).symm,by simpa [output] using congrFun h j⟩
    · rintro ⟨x,y⟩; ext k; by_cases ki : k=i <;> by_cases kj : k=j <;>
        simp_all [output,Equiv.swap_apply_def]

end DiagonalFibers
