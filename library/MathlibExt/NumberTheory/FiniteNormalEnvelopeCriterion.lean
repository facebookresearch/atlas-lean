/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Finite normal envelopes in an algebraic extension

Inside an algebraic closure, taking the normal closure of a finite subextension leaves
it inside a given normal intermediate field. Conversely, an embedding sends each element
into its finite normal envelope, so it preserves the intermediate field.

## References

* Brian Conrad, Math 210B, *Normal field extensions*, §1, p. 1,
  <https://math.stanford.edu/~conrad/210BPage/handouts/normalextn.pdf>.
-/

namespace MathlibExt.NumberTheory

open IntermediateField
open scoped IntermediateField

/-- **An algebraic field is normal exactly when its finite normal subextensions are cofinal.**
Realize the algebraic extension inside an algebraic closure. Its base-field embeddings
into that closure all have the same image precisely when every finite intermediate
field is contained in a finite normal intermediate field inside the given extension.
No separability or finiteness assumption on the whole extension is needed.

Source: Brian Conrad, Math 210B, *Normal field extensions*, §1, p. 1, equivalence of
(i) and (ii), <https://math.stanford.edu/~conrad/210BPage/handouts/normalextn.pdf>. -/
public theorem finite_normal_envelope_criterion (K C : Type*) [Field K] [Field C] [Algebra K C]
    [IsAlgClosure K C] (E : IntermediateField K C) :
    (∀ σ τ : E →ₐ[K] C, σ.fieldRange = τ.fieldRange) ↔
      ∀ F : IntermediateField K C, F ≤ E → FiniteDimensional K F →
        ∃ N : IntermediateField K C, F ≤ N ∧ N ≤ E ∧ FiniteDimensional K N ∧ Normal K N := by
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  let : Algebra.IsAlgebraic K C := IsAlgClosure.isAlgebraic
  constructor
  · intro same F sub hF
    have norm : Normal K E := normal_iff_forall_fieldRange_eq.mpr (fun σ ↦
      (same σ E.val).trans E.fieldRange_val)
    exact ⟨normalClosure K F C,le_normalClosure F,(normalClosure_mono F E sub).trans_eq
      (normalClosure_of_normal E),inferInstance,inferInstance⟩
  · intro cofinal
    suffices norm : Normal K E from fun σ τ ↦
      (normal_iff_forall_fieldRange_eq.mp norm σ).trans
        (normal_iff_forall_fieldRange_eq.mp norm τ).symm
    apply normal_iff_forall_fieldRange_le.mpr
    rintro σ _ ⟨x,rfl⟩
    let F := K⟮(x:C)⟯
    have fi : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) (x:C))
    obtain ⟨N,small,big,_,hn⟩ := cofinal F (adjoin_simple_le_iff.mpr x.prop) fi
    let y : N := ⟨x,small (mem_adjoin_simple_self K (x:C))⟩
    have inR : σ x ∈ (σ.comp (inclusion big)).fieldRange := ⟨y,rfl⟩
    rw [normal_iff_forall_fieldRange_eq.mp hn] at inR
    exact big inR

end MathlibExt.NumberTheory
