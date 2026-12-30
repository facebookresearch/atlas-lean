/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.VerificationModuloAxioms

/-!
# Associativity of one function symbol in an uninterpreted program

`associativityTheory S R f` is a theory for `verificationModuloAxioms S R`.
-/

@[expose] public section

universe u v w

namespace UninterpretedPrograms.ModuloAxioms

open FirstOrder FirstOrder.Language

variable {V : Type v} (S : Signature.{u, v} V) (R : ℕ → Type u) (f : S.language.Functions 2)

/-- The singleton theory asserting $f(x,f(y,z)) = f(f(x,y),z)$ for all data values $x,y,z$.
The binary symbol $f$ belongs to the program signature $S$; the other functions and the
relations $R$ are unrestricted.

Source: Umang Mathur, P. Madhusudan and Mahesh Viswanathan, *What’s Decidable About Program
Verification Modulo Axioms?*, TACAS 2020, Part II, LNCS 12079, pp. 158–177, §§3.1 and 3.3
(signature and models), §6.1, equation (4), p. 171. -/
def associativityTheory : (relationalLanguage S R).Theory :=
  let op := Functions.apply₂ (L := relationalLanguage S R) (α := Empty ⊕ Fin 3) f
  {∀' ∀' ∀' (op (&0) (op (&1) (&2)) =' op (op (&0) (&1)) (&2))}

/-- For any interpretation of the functions and relations on $M$, the model condition for
`associativityTheory S R f` is exactly associativity of the operation interpreting $f$ on $M$. -/
theorem axiomModel_associativityTheory_iff (M : Type w) [S.language.Structure M]
    (relations : RelationalInterpretation R M) :
    AxiomModel S R (associativityTheory S R f) M relations ↔
      let op := fun x y : M => Structure.funMap (L := S.language) f ![x, y]
      ∀ x y z : M, op x (op y z) = op (op x y) z := by
  let _ : (relationalLanguage S R).Structure M :=
    { funMap := Structure.funMap (L := S.language), RelMap := relations }
  simp [AxiomModel, associativityTheory, Sentence.Realize, Formula.Realize,
    Term.realize_functions_apply₂ (L := relationalLanguage S R) (f := f) (M := M), Fin.snoc]
  rfl

end UninterpretedPrograms.ModuloAxioms
