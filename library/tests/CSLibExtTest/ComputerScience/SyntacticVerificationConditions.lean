/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SyntacticVerificationConditions

/-!
# Tests for the unique syntactic verification-condition generator

The generator exists and is unique on the empty language with variable type `ℕ → ℕ`,
which has no computable equality so classical decidability supplies `Function.update`.
Each of the five recursive clauses is exercised on a non-degenerate instance: an
assignment whose postcondition mentions the assigned variable, a conditional with two
distinct assignment branches, an annotated sequence whose tail is a conditional, a
sequence ending in an assignment with a double substitution, and a while loop with an
assignment body. Existence and uniqueness are the corresponding corollaries of
`Cslib.IMP.SyntacticVCG.exists_unique_conditions`.

## References

* Mike Gordon, *Background reading on Hoare Logic*, University of Cambridge Computer Laboratory,
  2016, §§3.3–3.4. <https://www.cl.cam.ac.uk/archive/mjcg/HL/Notes/Notes.pdf>
* Tobias Nipkow and Gerwin Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014, §12.4,
  pp. 208–209, for the semantic counterpart (`Cslib.IMP.ACmd.vc` in ATLAS), not the syntactic rules
  for intermediate assertions. <https://concrete-semantics.org/concrete-semantics-brick.pdf>
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.SyntacticVerificationConditions

open FirstOrder FirstOrder.Language Cslib.IMP.SyntacticVCG

/-- Test variable type with no computable equality, so classical decidability is used. -/
abbrev TestVar := ℕ → ℕ

/-- The empty first-order language, with no function or relation symbols. -/
def testLang : Language := Language.empty

/-- First test variable: the constant-zero function. -/
def varZero : TestVar := fun _ => 0

/-- Second test variable: the constant-one function. -/
def varOne : TestVar := fun _ => 1

/-- Term naming `varZero`. -/
def termZero : testLang.Term TestVar := Term.var varZero

/-- Term naming `varOne`. -/
def termOne : testLang.Term TestVar := Term.var varOne

/-- Precondition `⊥`. -/
def preBot : testLang.Formula TestVar := ⊥

/-- Postcondition `termZero = termOne`, mentioning both test variables. -/
def postEq : testLang.Formula TestVar := Term.equal termZero termOne

/-- Guard `termOne = termZero`, the symmetric counterpart of `postEq`. -/
def guardEq : testLang.Formula TestVar := Term.equal termOne termZero

/-- Cut formula `termOne = termOne`, distinct from `postEq` and `guardEq`. -/
def invEq : testLang.Formula TestVar := Term.equal termOne termOne

/-- Assignment `varZero := termOne`. -/
def cmdAssign : AnnotatedCmd testLang TestVar true := .assign varZero termOne

/-- Then-branch assignment `varZero := termOne`. -/
def cmdThen : AnnotatedCmd testLang TestVar true := .assign varZero termOne

/-- Else-branch assignment `varOne := termZero`. -/
def cmdElse : AnnotatedCmd testLang TestVar true := .assign varOne termZero

/-- Conditional on `guardEq` with two distinct assignment branches. -/
def cmdIte : AnnotatedCmd testLang TestVar false := .ite guardEq cmdThen cmdElse

/-- Prefix assignment for the annotated sequence. -/
def cmdSeqFirst : AnnotatedCmd testLang TestVar true := .assign varZero termOne

/-- Nonassignment tail of the annotated sequence: a conditional. -/
def cmdSeqLast : AnnotatedCmd testLang TestVar false := .ite guardEq cmdThen cmdElse

/-- Annotated sequence `cmdSeqFirst; {invEq} cmdSeqLast`. -/
def cmdSeq : AnnotatedCmd testLang TestVar false := .seq cmdSeqFirst invEq cmdSeqLast

/-- Prefix assignment for the trailing-assignment sequence. -/
def cmdSeqAssignFirst : AnnotatedCmd testLang TestVar true := .assign varOne termZero

/-- Sequence ending in an assignment: `cmdSeqAssignFirst; varZero := termOne`. -/
def cmdSeqAssign : AnnotatedCmd testLang TestVar false :=
  .seqAssign cmdSeqAssignFirst varZero termOne

/-- Loop body assignment `varZero := termOne`. -/
def cmdWhileBody : AnnotatedCmd testLang TestVar true := .assign varZero termOne

/-- While loop with guard `guardEq`, invariant `invEq` and assignment body. -/
def cmdWhile : AnnotatedCmd testLang TestVar false := .whileLoop guardEq invEq cmdWhileBody

open Classical in
/-- A verification-condition generator exists on the test instance. -/
theorem fun_exists_test :
    ∃ f : testLang.Formula TestVar → {b : Bool} →
      AnnotatedCmd testLang TestVar b → testLang.Formula TestVar → List (testLang.Formula TestVar),
      (∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
        f P (.assign V E) Q =
          [P.imp (Q.subst (Function.update Term.var V E))]) ∧
      (∀ (P Q : testLang.Formula TestVar) (b₁ b₂ : Bool) (S : testLang.Formula TestVar)
          (C₁ : AnnotatedCmd testLang TestVar b₁) (C₂ : AnnotatedCmd testLang TestVar b₂),
        f P (.ite S C₁ C₂) Q =
          f (P ⊓ S) C₁ Q ++ f (P ⊓ S.not) C₂ Q) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
          (R : testLang.Formula TestVar) (B : AnnotatedCmd testLang TestVar false),
        f P (.seq A R B) Q = f P A R ++ f R B Q) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
          (V : TestVar) (E : testLang.Term TestVar),
        f P (.seqAssign A V E) Q =
          f P A (Q.subst (Function.update Term.var V E))) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (S R : testLang.Formula TestVar)
          (C : AnnotatedCmd testLang TestVar b),
        f P (.whileLoop S R C) Q =
          P.imp R :: (R ⊓ S.not).imp Q :: f (R ⊓ S) C R) :=
  (exists_unique_conditions testLang TestVar).exists

open Classical in
/-- Any two generators satisfying the five clauses on the test instance agree. -/
theorem fun_unique_test
    (f g : testLang.Formula TestVar → {b : Bool} →
      AnnotatedCmd testLang TestVar b → testLang.Formula TestVar → List (testLang.Formula TestVar))
    (hf : (∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
        f P (.assign V E) Q =
          [P.imp (Q.subst (Function.update Term.var V E))]) ∧
      (∀ (P Q : testLang.Formula TestVar) (b₁ b₂ : Bool) (S : testLang.Formula TestVar)
          (C₁ : AnnotatedCmd testLang TestVar b₁) (C₂ : AnnotatedCmd testLang TestVar b₂),
        f P (.ite S C₁ C₂) Q =
          f (P ⊓ S) C₁ Q ++ f (P ⊓ S.not) C₂ Q) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
          (R : testLang.Formula TestVar) (B : AnnotatedCmd testLang TestVar false),
        f P (.seq A R B) Q = f P A R ++ f R B Q) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
          (V : TestVar) (E : testLang.Term TestVar),
        f P (.seqAssign A V E) Q =
          f P A (Q.subst (Function.update Term.var V E))) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (S R : testLang.Formula TestVar)
          (C : AnnotatedCmd testLang TestVar b),
        f P (.whileLoop S R C) Q =
          P.imp R :: (R ⊓ S.not).imp Q :: f (R ⊓ S) C R))
    (hg : (∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
        g P (.assign V E) Q =
          [P.imp (Q.subst (Function.update Term.var V E))]) ∧
      (∀ (P Q : testLang.Formula TestVar) (b₁ b₂ : Bool) (S : testLang.Formula TestVar)
          (C₁ : AnnotatedCmd testLang TestVar b₁) (C₂ : AnnotatedCmd testLang TestVar b₂),
        g P (.ite S C₁ C₂) Q =
          g (P ⊓ S) C₁ Q ++ g (P ⊓ S.not) C₂ Q) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
          (R : testLang.Formula TestVar) (B : AnnotatedCmd testLang TestVar false),
        g P (.seq A R B) Q = g P A R ++ g R B Q) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
          (V : TestVar) (E : testLang.Term TestVar),
        g P (.seqAssign A V E) Q =
          g P A (Q.subst (Function.update Term.var V E))) ∧
      (∀ (P Q : testLang.Formula TestVar) (b : Bool) (S R : testLang.Formula TestVar)
          (C : AnnotatedCmd testLang TestVar b),
        g P (.whileLoop S R C) Q =
          P.imp R :: (R ⊓ S.not).imp Q :: g (R ⊓ S) C R)) :
    f = g :=
  (exists_unique_conditions testLang TestVar).unique hf hg

open Classical in
/-- Assignment case: the postcondition mentions the assigned variable. -/
theorem assign_computes
    (f : testLang.Formula TestVar → {b : Bool} →
      AnnotatedCmd testLang TestVar b → testLang.Formula TestVar → List (testLang.Formula TestVar))
    (hA : ∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
      f P (.assign V E) Q = [P.imp (Q.subst (Function.update Term.var V E))]) :
    f preBot cmdAssign postEq =
      [preBot.imp (postEq.subst (Function.update Term.var varZero termOne))] :=
  hA preBot postEq varZero termOne

open Classical in
/-- Conditional case: both branches contribute one substituted implication each. -/
theorem ite_computes
    (f : testLang.Formula TestVar → {b : Bool} →
      AnnotatedCmd testLang TestVar b → testLang.Formula TestVar → List (testLang.Formula TestVar))
    (hA : ∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
      f P (.assign V E) Q = [P.imp (Q.subst (Function.update Term.var V E))])
    (hI : ∀ (P Q : testLang.Formula TestVar) (b₁ b₂ : Bool) (S : testLang.Formula TestVar)
        (C₁ : AnnotatedCmd testLang TestVar b₁) (C₂ : AnnotatedCmd testLang TestVar b₂),
      f P (.ite S C₁ C₂) Q = f (P ⊓ S) C₁ Q ++ f (P ⊓ S.not) C₂ Q) :
    f preBot cmdIte postEq =
      [(preBot ⊓ guardEq).imp (postEq.subst (Function.update Term.var varZero termOne))] ++
      [(preBot ⊓ guardEq.not).imp (postEq.subst (Function.update Term.var varOne termZero))] := by
  have h1 : f preBot cmdIte postEq =
      f (preBot ⊓ guardEq) cmdThen postEq ++ f (preBot ⊓ guardEq.not) cmdElse postEq :=
    hI preBot postEq true true guardEq cmdThen cmdElse
  have hThen : f (preBot ⊓ guardEq) cmdThen postEq =
      [(preBot ⊓ guardEq).imp (postEq.subst (Function.update Term.var varZero termOne))] :=
    hA (preBot ⊓ guardEq) postEq varZero termOne
  have hElse : f (preBot ⊓ guardEq.not) cmdElse postEq =
      [(preBot ⊓ guardEq.not).imp (postEq.subst (Function.update Term.var varOne termZero))] :=
    hA (preBot ⊓ guardEq.not) postEq varOne termZero
  rw [h1, hThen, hElse]

open Classical in
/-- Annotated-sequence case: the prefix yields one condition and the conditional tail two. -/
theorem seq_computes
    (f : testLang.Formula TestVar → {b : Bool} →
      AnnotatedCmd testLang TestVar b → testLang.Formula TestVar → List (testLang.Formula TestVar))
    (hA : ∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
      f P (.assign V E) Q = [P.imp (Q.subst (Function.update Term.var V E))])
    (hI : ∀ (P Q : testLang.Formula TestVar) (b₁ b₂ : Bool) (S : testLang.Formula TestVar)
        (C₁ : AnnotatedCmd testLang TestVar b₁) (C₂ : AnnotatedCmd testLang TestVar b₂),
      f P (.ite S C₁ C₂) Q = f (P ⊓ S) C₁ Q ++ f (P ⊓ S.not) C₂ Q)
    (hS : ∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
        (R : testLang.Formula TestVar) (B : AnnotatedCmd testLang TestVar false),
      f P (.seq A R B) Q = f P A R ++ f R B Q) :
    f preBot cmdSeq postEq =
      [preBot.imp (invEq.subst (Function.update Term.var varZero termOne))] ++
      ([(invEq ⊓ guardEq).imp (postEq.subst (Function.update Term.var varZero termOne))] ++
      [(invEq ⊓ guardEq.not).imp (postEq.subst (Function.update Term.var varOne termZero))]) := by
  have hSeq : f preBot cmdSeq postEq =
      f preBot cmdSeqFirst invEq ++ f invEq cmdSeqLast postEq :=
    hS preBot postEq true cmdSeqFirst invEq cmdSeqLast
  have hFirst : f preBot cmdSeqFirst invEq =
      [preBot.imp (invEq.subst (Function.update Term.var varZero termOne))] :=
    hA preBot invEq varZero termOne
  have hLast : f invEq cmdSeqLast postEq =
      f (invEq ⊓ guardEq) cmdThen postEq ++ f (invEq ⊓ guardEq.not) cmdElse postEq :=
    hI invEq postEq true true guardEq cmdThen cmdElse
  have hThen : f (invEq ⊓ guardEq) cmdThen postEq =
      [(invEq ⊓ guardEq).imp (postEq.subst (Function.update Term.var varZero termOne))] :=
    hA (invEq ⊓ guardEq) postEq varZero termOne
  have hElse : f (invEq ⊓ guardEq.not) cmdElse postEq =
      [(invEq ⊓ guardEq.not).imp (postEq.subst (Function.update Term.var varOne termZero))] :=
    hA (invEq ⊓ guardEq.not) postEq varOne termZero
  rw [hSeq, hFirst, hLast, hThen, hElse]

open Classical in
/-- Trailing-assignment case: the postcondition passes through two substitutions. -/
theorem seqAssign_computes
    (f : testLang.Formula TestVar → {b : Bool} →
      AnnotatedCmd testLang TestVar b → testLang.Formula TestVar → List (testLang.Formula TestVar))
    (hA : ∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
      f P (.assign V E) Q = [P.imp (Q.subst (Function.update Term.var V E))])
    (hSA : ∀ (P Q : testLang.Formula TestVar) (b : Bool) (A : AnnotatedCmd testLang TestVar b)
        (V : TestVar) (E : testLang.Term TestVar),
      f P (.seqAssign A V E) Q = f P A (Q.subst (Function.update Term.var V E))) :
    f preBot cmdSeqAssign postEq =
      [preBot.imp ((postEq.subst (Function.update Term.var varZero termOne)).subst
        (Function.update Term.var varOne termZero))] := by
  have hSAh : f preBot cmdSeqAssign postEq =
      f preBot cmdSeqAssignFirst (postEq.subst (Function.update Term.var varZero termOne)) :=
    hSA preBot postEq true cmdSeqAssignFirst varZero termOne
  have hFirst : f preBot cmdSeqAssignFirst
      (postEq.subst (Function.update Term.var varZero termOne)) =
      [preBot.imp ((postEq.subst (Function.update Term.var varZero termOne)).subst
        (Function.update Term.var varOne termZero))] :=
    hA preBot (postEq.subst (Function.update Term.var varZero termOne)) varOne termZero
  rw [hSAh, hFirst]

open Classical in
/-- While-loop case: entry, exit and one body condition from the assignment body. -/
theorem while_computes
    (f : testLang.Formula TestVar → {b : Bool} →
      AnnotatedCmd testLang TestVar b → testLang.Formula TestVar → List (testLang.Formula TestVar))
    (hA : ∀ (P Q : testLang.Formula TestVar) (V : TestVar) (E : testLang.Term TestVar),
      f P (.assign V E) Q = [P.imp (Q.subst (Function.update Term.var V E))])
    (hW : ∀ (P Q : testLang.Formula TestVar) (b : Bool) (S R : testLang.Formula TestVar)
        (C : AnnotatedCmd testLang TestVar b),
      f P (.whileLoop S R C) Q =
        P.imp R :: (R ⊓ S.not).imp Q :: f (R ⊓ S) C R) :
    f preBot cmdWhile postEq =
      preBot.imp invEq :: (invEq ⊓ guardEq.not).imp postEq ::
      [(invEq ⊓ guardEq).imp (invEq.subst (Function.update Term.var varZero termOne))] := by
  have hWh : f preBot cmdWhile postEq = preBot.imp invEq ::
      (invEq ⊓ guardEq.not).imp postEq :: f (invEq ⊓ guardEq) cmdWhileBody invEq :=
    hW preBot postEq true guardEq invEq cmdWhileBody
  have hBody : f (invEq ⊓ guardEq) cmdWhileBody invEq =
      [(invEq ⊓ guardEq).imp (invEq.subst (Function.update Term.var varZero termOne))] :=
    hA (invEq ⊓ guardEq) invEq varZero termOne
  rw [hWh, hBody]

end CSLibExtTest.ComputerScience.SyntacticVerificationConditions
