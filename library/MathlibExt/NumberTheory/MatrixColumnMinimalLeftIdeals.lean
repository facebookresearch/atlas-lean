/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.Order.Atoms
import Mathlib.Tactic

/-!
# Minimal left ideals supported in one matrix column

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter IV, Example 1.11.
-/

namespace Matrix

/-- **Column-supported left ideals and the minimal single-column ideals.**
In a square matrix algebra over a division ring, matrices vanishing outside a specified set of
columns form a left ideal. For a single column $j$ this left ideal is minimal and nonzero:
each nonzero matrix in it generates the entire ideal by left multiplication.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, Chapter IV, Example 1.11, p. 123. The multiplier constructed in the proof is derived here. -/
public theorem matrix_column_minimal_left_ideals (k ι : Type*) [DivisionRing k] [Fintype ι]
    [DecidableEq ι] :
    ∃ L : Set ι → Ideal (Matrix ι ι k),
      (∀ S A, A ∈ L S ↔ ∀ i j, j ∉ S → A i j = 0) ∧
      ∀ j, IsAtom (L {j}) ∧ ∀ B ∈ L {j}, B ≠ 0 → L {j} = Ideal.span {B} := by
  classical
  let L (S : Set ι) : Ideal (Matrix ι ι k) := {
    carrier := {A | ∀ i j, j ∉ S → A i j=0}
    zero_mem' := by simp
    add_mem' := by intro A B hA hB i j hj; simp [hA i j hj,hB i j hj]
    smul_mem' := by
      intro A B hB i j hj; change (A*B) i j=0; simp [Matrix.mul_apply,fun l => hB l j hj] }
  have gen (j : ι) (B : Matrix ι ι k) (hb : B ∈ L {j}) (h0 : B≠0) :
      L {j}=Ideal.span {B} := by
    obtain ⟨r,hr⟩ : ∃ r, B r j≠0 := by
      by_contra! h; apply h0; ext i c
      by_cases hc : c=j
      · simpa [hc] using h i
      · exact hb i c hc
    apply le_antisymm
    · intro A hA
      let M : Matrix ι ι k := Matrix.of fun i l => if l=r then A i j/B r j else 0
      have eqn : M*B=A := by
        ext i c; rw [Matrix.mul_apply]; simp only [M,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ,ite_true]
        by_cases hc : c=j
        · subst c; exact div_mul_cancel₀ _ hr
        · rw [hb r c hc,hA i c hc,mul_zero]
      rw [←eqn]; exact (Ideal.span {B}).mul_mem_left M (Ideal.subset_span (by simp))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)
  refine ⟨L,fun _ _ => Iff.rfl,fun j => ⟨?_,fun B hb h0 => gen j B hb h0⟩⟩
  have nz : L {j} ≠ ⊥ := by
    let S : Matrix ι ι k := Matrix.single j j 1
    have hs : S ∈ L {j} := by intro i c hc; simp [S,Ne.symm hc]
    intro h; rw [h,Ideal.mem_bot] at hs
    have := congrArg (fun A : Matrix ι ι k => A j j) hs; simp [S] at this
  refine isAtom_iff_le_of_ge.mpr ⟨nz,?_⟩; intro J hJ hle
  obtain ⟨B,hb,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  rw [gen j B (hle hb) hn]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)

end Matrix
