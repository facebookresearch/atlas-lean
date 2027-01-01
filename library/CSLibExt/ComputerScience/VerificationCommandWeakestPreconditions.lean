/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.VerificationCommandExecutions

/-!
# Weakest preconditions of verification commands

`Cslib.ProgramLogic.VerificationCommands.wp` is the weakest precondition of a loop-free
verification command with respect to a first-order postcondition, defined by recursion on the
command, with one equation lemma per command (`wp_assign`, `wp_havoc`, `wp_assert`, `wp_assume`,
`wp_seq`, `wp_choice`). For every postcondition, the weakest precondition of `assume ⊥` holds in
every integer store (`realize_wp_assume_bot`), and that of `assert ⊥` holds in none
(`not_realize_wp_assert_bot`).
-/

public section

namespace Cslib.ProgramLogic.VerificationCommands

open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language} {Var : Type*} [DecidableEq Var]

/-- **Weakest preconditions of verification commands.** For a loop-free verification command $C$
and a first-order postcondition $Q$, the weakest precondition $W(C, Q)$ is the first-order formula
defined by recursion on $C$:

$$
\begin{aligned}
W(x := e, Q) &= Q[e/x],\\
W(\mathsf{havoc}\ x, Q) &= \forall x.\, Q,\\
W(\mathsf{assert}\ B, Q) &= B \land Q,\\
W(\mathsf{assume}\ B, Q) &= B \Rightarrow Q,\\
W(C; D, Q) &= W(C, W(D, Q)),\\
W(C \sqcup D, Q) &= W(C, Q) \land W(D, Q).
\end{aligned}
$$

Here $x := e$ assigns the value of the term $e$ to the variable $x$, $\mathsf{havoc}\ x$ gives $x$
an arbitrary integer value, $\mathsf{assert}\ B$ and $\mathsf{assume}\ B$ check and assume the
formula $B$, $C; D$ runs $C$ and then $D$, and $C \sqcup D$ runs either $C$ or $D$. The formula
$Q[e/x]$ replaces the free occurrences of $x$ in $Q$ by $e$, and in the interpretation on the
integers the quantifier $\forall x$ ranges over all integers. Terms and formulas are total, since
the language is interpreted by total integer operations and predicates.

Conventions: bound variables are indexed by their binders, so the substitution never captures a
variable of $e$ and no bound variable needs renaming; $\forall x.\, Q$ turns the free variable $x$
of $Q$ into a new bound variable.

Source: as defined on the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md),
which gives no full reference for its first source and credits Peter Müller, *Building Deductive
Program Verifiers*, §2.1 (not read; unverified), and Frank Pfenning, *Weakest Preconditions and
Strongest Postconditions*, CMU 15-414, lecture 11 (2022), §3, “Assignment”, pp. L11.4–L11.5 (not
read; unverified). -/
def wp : Command L Var → L.Formula Var → L.Formula Var
  | .assign x e, Q => BoundedFormula.subst Q (Function.update Term.var x e)
  | .havoc x, Q =>
      BoundedFormula.all
        (BoundedFormula.relabel (n := 1) (k := 0)
          (fun y => if y = x then Sum.inr 0 else Sum.inl y) Q)
  | .assert B, Q => B ⊓ Q
  | .assume B, Q => BoundedFormula.imp B Q
  | .seq C D, Q => wp C (wp D Q)
  | .choice C D, Q => wp C Q ⊓ wp D Q

/-- **Weakest precondition of an assignment.** For a first-order language $L$, a variable $x$, a
term $e$ over $L$ and a first-order formula $Q$ over $L$, the weakest precondition of the
assignment $x := e$ with respect to $Q$ is $Q[e/x]$, the formula obtained from $Q$ by replacing the
free occurrences of $x$ by $e$ and leaving its other free variables unchanged.

Source: as stated on the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md),
which gives no full reference for its first source and credits Peter Müller, *Building Deductive
Program Verifiers*, §2.1 (not read; unverified), and Frank Pfenning, *Weakest Preconditions and
Strongest Postconditions*, CMU 15-414, lecture 11 (2022), §3, “Assignment”, pp. L11.4–L11.5 (not
read; unverified). -/
theorem wp_assign (x : Var) (e : L.Term Var) (Q : L.Formula Var) :
    wp (.assign x e) Q = BoundedFormula.subst Q (Function.update Term.var x e) := by
  simp only [wp]

/-- **Weakest precondition of a havoc command.** For a first-order language $L$, a variable $x$
and a first-order formula $Q$ over $L$, the weakest precondition of $\mathsf{havoc}\ x$ with respect
to $Q$ is the universal formula $\forall x.\, Q$, obtained by turning the free variable $x$ of $Q$
into a new universally quantified bound variable and keeping the other free variables of $Q$.

Source: as stated on the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md),
which gives no full reference for its source and credits Peter Müller, *Building Deductive Program
Verifiers*, §2.1 (not read; unverified). -/
theorem wp_havoc (x : Var) (Q : L.Formula Var) :
    wp (.havoc x) Q =
      BoundedFormula.all
        (BoundedFormula.relabel (n := 1) (k := 0)
          (fun y => if y = x then Sum.inr 0 else Sum.inl y) Q) := by
  simp only [wp]

/-- **Weakest precondition of an assertion.** For a first-order language $L$ and first-order
formulas $B$ and $Q$ over $L$, the weakest precondition of $\mathsf{assert}\ B$ with respect to $Q$
is the conjunction $B \land Q$.

Source: as stated on the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md),
which gives no full reference for its source and credits Peter Müller, *Building Deductive Program
Verifiers*, §2.1 (not read; unverified). -/
theorem wp_assert (B Q : L.Formula Var) : wp (.assert B) Q = B ⊓ Q := by
  simp only [wp]

/-- **Weakest precondition of an assumption.** For a first-order language $L$ and first-order
formulas $B$ and $Q$ over $L$, the weakest precondition of $\mathsf{assume}\ B$ with respect to $Q$
is the implication $B \Rightarrow Q$.

Source: as stated on the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md),
which gives no full reference for its source and credits Peter Müller, *Building Deductive Program
Verifiers*, §2.1 (not read; unverified). -/
theorem wp_assume (B Q : L.Formula Var) : wp (.assume B) Q = BoundedFormula.imp B Q := by
  simp only [wp]

/-- **Weakest precondition of a sequential composition.** For a first-order language $L$,
verification commands $C$ and $D$ over $L$ and a first-order formula $Q$ over $L$, the weakest
precondition of $C; D$ with respect to $Q$ is the weakest precondition of $C$ with respect to the
weakest precondition of $D$ with respect to $Q$, that is, $W(C; D, Q) = W(C, W(D, Q))$.

Source: as stated on the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md),
which gives no full reference for its source and credits Peter Müller, *Building Deductive Program
Verifiers*, §2.1 (not read; unverified). -/
theorem wp_seq (C D : Command L Var) (Q : L.Formula Var) : wp (.seq C D) Q = wp C (wp D Q) := by
  simp only [wp]

/-- **Weakest precondition of a nondeterministic choice.** For a first-order language $L$,
verification commands $C$ and $D$ over $L$ and a first-order formula $Q$ over $L$, the weakest
precondition of $C \sqcup D$ with respect to $Q$ is the conjunction of the weakest preconditions of
the two branches, that is, $W(C \sqcup D, Q) = W(C, Q) \land W(D, Q)$.

Source: as stated on the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md),
which gives no full reference for its source and credits Peter Müller, *Building Deductive Program
Verifiers*, §2.1 (not read; unverified). -/
theorem wp_choice (C D : Command L Var) (Q : L.Formula Var) :
    wp (.choice C D) Q = wp C Q ⊓ wp D Q := by
  simp only [wp]

/-- **Truth of the weakest precondition of a havoc command.** Let $L$ be a first-order language
interpreted on the integers, let $x$ be a variable, let $Q$ be a first-order formula over $L$ and
let $s$ be an integer store, that is, an assignment of integers to the program variables. The
weakest precondition of $\mathsf{havoc}\ x$ with respect to $Q$ holds in $s$ exactly when, for
every integer $n$, the formula $Q$ holds in the store that agrees with $s$ except that it assigns
$n$ to $x$.

Source: derived here from the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md). -/
theorem realize_wp_havoc [L.Structure ℤ] (x : Var) (Q : L.Formula Var) (s : Store Var) :
    (wp (.havoc x) Q).Realize s ↔ ∀ n : ℤ, Q.Realize (Function.update s x n) := by
  unfold Formula.Realize
  rw [wp_havoc]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_relabel]
  refine forall_congr' fun n => Iff.of_eq ?_
  congr 1
  · funext y
    by_cases hy : y = x
    · subst hy
      simp [Fin.snoc]
    · simp [hy]
  · exact Subsingleton.elim _ _

/-- **The weakest precondition of assuming false is equivalent to true.** Let $L$ be a first-order
language interpreted on the integers and let $Q$ be a first-order formula over $L$ whose free
variables are program variables. The weakest precondition $W(\mathsf{assume}\ \bot, Q)$ of the
command that assumes the false formula $\bot$ is the implication $\bot \Rightarrow Q$, and it holds
in every integer store, that is, under every assignment of integers to the program variables.

Source: derived here from the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md). -/
theorem realize_wp_assume_bot [L.Structure ℤ] (Q : L.Formula Var) (s : Store Var) :
    (wp (.assume ⊥) Q).Realize s := by
  simp [wp_assume]

/-- **The weakest precondition of asserting false is equivalent to false.** Let $L$ be a
first-order language interpreted on the integers and let $Q$ be a first-order formula over $L$
whose free variables are program variables. The weakest precondition $W(\mathsf{assert}\ \bot, Q)$
of the command that asserts the false formula $\bot$ is the conjunction $\bot \land Q$, and it
holds in no integer store, that is, under no assignment of integers to the program variables.

Source: derived here from the repository page
[Weakest preconditions of verification commands](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/ComputerScience/program-logics-and-verification/hoare-style-program-logics-and-verification-conditions/verification-condition-generation/verification-commands/weakest-preconditions.md). -/
theorem not_realize_wp_assert_bot [L.Structure ℤ] (Q : L.Formula Var) (s : Store Var) :
    ¬ (wp (.assert ⊥) Q).Realize s := by
  simp [wp_assert]

end Cslib.ProgramLogic.VerificationCommands
