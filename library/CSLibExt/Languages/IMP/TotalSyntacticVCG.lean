/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.ArithmeticSignature

/-!
# Total-correctness verification conditions with variants

For total correctness, every while loop of a properly annotated command also carries a variant: a
term of first-order integer arithmetic that the loop body must decrease while it stays
nonnegative. `VariantCmd` is the type of properly annotated while commands with variants, and
`totalConditions P C Q` is the list of verification conditions of the total-correctness
specification `[P] C [Q]`. Assignments, conditionals and sequences generate their conditions by
the rules for partial correctness (`Cslib.IMP.SyntacticVCG.conditions`). A loop
`while S do {R}[E] C` generates `P ⇒ R`, `R ∧ ¬S ⇒ Q`, `R ∧ S ⇒ E ≥ 0` and the conditions of
`[R ∧ S ∧ E = n] C [R ∧ E < n]` for an auxiliary variable `n`.

## Implementation notes

* Terms, guards and assertions are terms and formulas of Cook's arithmetic
  (`Cslib.IMP.ArithmeticLanguage`), with natural-number variable names, whose standard model is
  the integers. Its only relation symbol is `<`, so `E ≥ 0` is the formula `¬(E < 0)`, and
  `E = n` is logical equality.
* The auxiliary variable of a loop is one more than the largest variable occurring in that loop's
  own `P`, `C`, `S`, `R`, `E` and `Q`, so it occurs in none of them, as Gordon requires. A nested
  loop whose pre- or postcondition mentions the enclosing loop's auxiliary variable gets another
  one; otherwise it may get the same one, which is harmless, since each verification condition is
  a separate formula.
* The clauses for assignments, conditionals and sequences are those of
  `Cslib.IMP.SyntacticVCG.conditions`, with the same order of the conditions.

## References

* [M. Gordon, *Background reading on Hoare Logic* (§5.3, §5.5 and §5.6)][gordon2016hoare]
-/

@[expose] public section

namespace Cslib.IMP.SyntacticVCG

open FirstOrder FirstOrder.Language

/-- **Properly annotated while commands with variants.** Terms, guards and assertions are terms
and formulas of first-order integer arithmetic, the language with the constants $0$ and $1$, the
binary functions $+$ and $\cdot$, the binary relation $<$ and equality, with variables named by
natural numbers. An assignment $V := E$ stores a variable $V$ and a term $E$. A conditional
$\mathtt{if}\ S\ \mathtt{then}\ C_1\ \mathtt{else}\ C_2$ has a formula $S$ as its guard and two
commands. A while loop $\mathtt{while}\ S\ \mathtt{do}\ \{R\}[E]\, C$ has a formula $S$ as its
guard, a formula $R$ as its invariant, a term $E$ as its variant and a body $C$. A sequence starts
with a command and appends either an assignment $V := E$ without an assertion, or a command
$\{R\}\, C$ other than an assignment, preceded by an assertion $R$. There is no empty sequence and
no skip. A Boolean index records whether the command is a single assignment.

Source: [M. Gordon, *Background reading on Hoare Logic* (§3.4 and §5.5)][gordon2016hoare]. -/
inductive VariantCmd : Bool → Type where
  | assign (name : ℕ) (value : ArithmeticLanguage.Term ℕ) : VariantCmd true
  | ite {b₁ b₂ : Bool} (guard : ArithmeticLanguage.Formula ℕ) (thenBranch : VariantCmd b₁)
      (elseBranch : VariantCmd b₂) : VariantCmd false
  | whileLoop {b : Bool} (guard invariant : ArithmeticLanguage.Formula ℕ)
      (variant : ArithmeticLanguage.Term ℕ) (body : VariantCmd b) : VariantCmd false
  | seqAssign {b : Bool} (first : VariantCmd b) (name : ℕ) (value : ArithmeticLanguage.Term ℕ) :
      VariantCmd false
  | seq {b : Bool} (first : VariantCmd b) (cut : ArithmeticLanguage.Formula ℕ)
      (last : VariantCmd false) : VariantCmd false

/-- **Variables of a command with variants.** For a properly annotated while command $C$ with
variants, over first-order integer arithmetic with variables named by natural numbers, the
variables occurring in $C$ form the finite set of its assigned variables, the variables of its
assigned terms and variants, and the free variables of its guards, invariants and assertions.

Source: introduced here, for the variables "occurring in" a command of
[M. Gordon, *Background reading on Hoare Logic* (§5.3)][gordon2016hoare]. -/
def VariantCmd.vars : {b : Bool} → VariantCmd b → Finset ℕ
  | _, .assign V E => insert V E.varFinset
  | _, .ite S C₁ C₂ => S.freeVarFinset ∪ C₁.vars ∪ C₂.vars
  | _, .whileLoop S R E C => S.freeVarFinset ∪ R.freeVarFinset ∪ E.varFinset ∪ C.vars
  | _, .seqAssign C V E => C.vars ∪ insert V E.varFinset
  | _, .seq C₁ R C₂ => C₁.vars ∪ R.freeVarFinset ∪ C₂.vars

/-- **Total-correctness verification conditions with variants.** Work with first-order integer
arithmetic, the language with the constants $0$ and $1$, the binary functions $+$ and $\cdot$,
the binary relation $<$ and equality, whose terms and formulas over variables named by natural
numbers serve as integer expressions, guards and assertions. Write $Q[E/V]$ for the
capture-avoiding substitution of the term $E$ for the free occurrences of the variable $V$ in
$Q$, and $E \ge 0$ for the formula $\neg(E < 0)$. For assertions $P$ and $Q$ and a properly
annotated while command $C$ in which every while loop also carries a variant, a term, the list
of verification conditions of the total-correctness specification $[P]\, C\, [Q]$ is defined by
recursion on $C$, in the order displayed and retaining repetitions:

* for $[P]\ V := E\ [Q]$: the single condition $P \Rightarrow Q[E/V]$;
* for $[P]\ \mathtt{if}\ S\ \mathtt{then}\ C_1\ \mathtt{else}\ C_2\ [Q]$: those of
  $[P \wedge S]\, C_1\, [Q]$ and then those of $[P \wedge \neg S]\, C_2\, [Q]$;
* for $[P]\ C_1;\ \{R\}\, C_2\ [Q]$ with $C_2$ not an assignment: those of $[P]\, C_1\, [R]$ and
  then those of $[R]\, C_2\, [Q]$;
* for $[P]\ C_1;\ V := E\ [Q]$: those of $[P]\, C_1\, [Q[E/V]]$;
* for $[P]\ \mathtt{while}\ S\ \mathtt{do}\ \{R\}[E]\, C\ [Q]$, with invariant $R$ and variant $E$:
  $P \Rightarrow R$, $R \wedge \neg S \Rightarrow Q$, $R \wedge S \Rightarrow E \ge 0$, and then
  those of $[R \wedge S \wedge (E = n)]\, C\, [R \wedge (E < n)]$, where the auxiliary variable
  $n$ is one more than the largest variable occurring in $P$, $C$, $S$, $R$, $E$ or $Q$ (or $1$ if
  none occurs), so that $n$ occurs in none of them.

Here the variables occurring in an assertion are its free variables, and those occurring in a
command are its assigned variables, the variables of its terms and variants, and the free
variables of its guards, invariants and assertions. The conditions are formulas; no command
occurs in them.

Source: [M. Gordon, *Background reading on Hoare Logic* (§5.3, §5.5 and §5.6)][gordon2016hoare],
stated there with any auxiliary variable not occurring in $P$, $C$, $S$, $R$, $E$ or $Q$. -/
def totalConditions : ArithmeticLanguage.Formula ℕ → {b : Bool} → VariantCmd b →
    ArithmeticLanguage.Formula ℕ → List (ArithmeticLanguage.Formula ℕ)
  | P, _, .assign V E, Q => [P.imp (Q.subst (Function.update Term.var V E))]
  | P, _, .ite S C₁ C₂, Q =>
      totalConditions (P ⊓ S) C₁ Q ++ totalConditions (P ⊓ S.not) C₂ Q
  | P, _, .whileLoop S R E C, Q =>
      let n := (P.freeVarFinset ∪ C.vars ∪ S.freeVarFinset ∪ R.freeVarFinset ∪ E.varFinset ∪
        Q.freeVarFinset).sup id + 1
      P.imp R :: (R ⊓ S.not).imp Q :: (R ⊓ S).imp (Relations.formula₂ default E 0).not ::
        totalConditions (R ⊓ S ⊓ E.equal (Term.var n)) C
          (R ⊓ Relations.formula₂ default E (Term.var n))
  | P, _, .seqAssign C V E, Q => totalConditions P C (Q.subst (Function.update Term.var V E))
  | P, _, .seq C₁ R C₂, Q => totalConditions P C₁ R ++ totalConditions R C₂ Q
termination_by structural _ _ C _ => C

end Cslib.IMP.SyntacticVCG
