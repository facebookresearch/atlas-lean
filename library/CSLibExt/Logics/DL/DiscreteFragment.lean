/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.DL.Basic

@[expose] public section

namespace Cslib.DL

universe u

namespace Internal

-- **Variables of a polynomial term.** The variable set of $x$ is $\{x\}$,
-- that of a rational constant is $\varnothing$, and that of a sum $a+b$ or
-- product $ab$ is the union of the variable sets of $a$ and $b$.
def termVars {V : Type u} : Term V → Set V
  | .var x => {x}
  | .const _ => ∅
  | .add a b => termVars a ∪ termVars b
  | .mul a b => termVars a ∪ termVars b

-- **Possible and definite assignment targets.** On the discrete fragment,
-- the false flag selects variables assigned on some syntactic path through a
-- program, and the true flag those assigned on every path. The assignment
-- $x:=e$ gives $\{x\}$, and a sequence takes the union of its two target sets.
-- A choice takes the union for possible targets and the intersection for
-- definite targets. Iteration keeps its body's possible targets and has no
-- definite targets. Tests give $\varnothing$, as do the excluded constructors
-- for nondeterministic assignment and differential equations.
def targets {V : Type u} (every : Bool) : Program V → Set V
  | .assign x _ => {x}
  | .seq a b => targets every a ∪ targets every b
  | .choice a b =>
    if every then targets every a ∩ targets every b
    else targets every a ∪ targets every b
  | .loop a => if every then ∅ else targets every a
  | _ => ∅

-- **Partial replacement in a polynomial term.** Given a partial replacement
-- $L$ of variables by terms, replace each variable $x$ by $L(x)$ and preserve
-- rational constants, sums, and products. There is no result if a required
-- replacement is undefined.
def mapTerm {V : Type u} (leaf : V → Option (Term V)) :
    Term V → Option (Term V)
  | .var x => leaf x
  | .const c => some (.const c)
  | .add a b => Term.add <$> mapTerm leaf a <*> mapTerm leaf b
  | .mul a b => Term.mul <$> mapTerm leaf a <*> mapTerm leaf b

mutual
-- **Partial replacement in a box formula.** Given a partial replacement
-- $L(M,D,x)$ with possibly and definitely bound sets $M$ and $D$, use it at
-- each variable in a comparison. Preserve the propositional connectives. A
-- quantifier binding $y$ adds $y$ to both sets for its body. In $[\alpha]P$,
-- transform $\alpha$ with the entry sets, then transform $P$ with the possible
-- targets of $\alpha$ added to $M$ and its definite targets added to $D$.
-- Rebuild the formula with these results; a diamond or an undefined component
-- gives no result.
def mapFormula {V : Type u}
    (leaf : Set V → Set V → V → Option (Term V)) (may must : Set V) :
    Formula V → Option (Formula V)
  | .eq a b => Formula.eq <$> mapTerm (leaf may must) a <*> mapTerm (leaf may must) b
  | .ge a b => Formula.ge <$> mapTerm (leaf may must) a <*> mapTerm (leaf may must) b
  | .not P => Formula.not <$> mapFormula leaf may must P
  | .and P Q => Formula.and <$> mapFormula leaf may must P <*> mapFormula leaf may must Q
  | .or P Q => Formula.or <$> mapFormula leaf may must P <*> mapFormula leaf may must Q
  | .imp P Q => Formula.imp <$> mapFormula leaf may must P <*> mapFormula leaf may must Q
  | .all y P => Formula.all y <$> mapFormula leaf (insert y may) (insert y must) P
  | .ex y P => Formula.ex y <$> mapFormula leaf (insert y may) (insert y must) P
  | .box a P =>
    Formula.box <$> mapProgram leaf may must a <*>
      mapFormula leaf (may ∪ targets false a) (must ∪ targets true a) P
  | .dia _ _ => none

-- **Partial replacement in a discrete program.** With possibly and
-- definitely bound sets $M$ and $D$, transform only the right-hand side of
-- $x:=e$ using the partial replacement $L(M,D,y)$ at a variable $y$. Transform
-- the formula of a test and both branches of a choice with the entry sets.
-- In $\alpha;\beta$, transform $\alpha$ with the entry sets and add its
-- possible and definite targets to $M$ and $D$, respectively, for $\beta$.
-- In $\alpha^*$, add the possible targets of $\alpha$ to $M$ alone for its
-- body. Rebuild each constructor; a nondeterministic assignment, a differential
-- equation, or an undefined component gives no result.
def mapProgram {V : Type u}
    (leaf : Set V → Set V → V → Option (Term V)) (may must : Set V) :
    Program V → Option (Program V)
  | .assign y t => Program.assign y <$> mapTerm (leaf may must) t
  | .test Q => Program.test <$> mapFormula leaf may must Q
  | .seq a b =>
    Program.seq <$> mapProgram leaf may must a <*>
      mapProgram leaf (may ∪ targets false a) (must ∪ targets true a) b
  | .choice a b => Program.choice <$> mapProgram leaf may must a <*> mapProgram leaf may must b
  | .loop a => Program.loop <$> mapProgram leaf (may ∪ targets false a) must a
  | .assignAny _ => none
  | .ode _ _ => none
end

end Internal

/-- **Discrete programs.** A program belongs to the fragment generated by
assignments $x:=e$, tests $?Q$ of fragment formulas, sequential compositions
$\alpha;\beta$, choices $\alpha\cup\beta$, and iterations $\alpha^*$.
In particular, nondeterministic assignment and differential equations are
excluded, including inside tests. -/
def IsDiscreteProgram {V : Type u} (α : Program V) : Prop :=
  Internal.mapProgram (fun _ _ x => some (.var x)) ∅ ∅ α = some α

/-- **Discrete box formulas.** A fragment formula is generated from polynomial
comparisons $e=f$ and $e\ge f$ by negation, conjunction, disjunction,
implication, real quantification, and boxes $[\alpha]P$ over discrete
programs. Terms are built from variables and rational constants by addition
and multiplication. -/
def IsDiscreteFormula {V : Type u} (P : Formula V) : Prop :=
  Internal.mapFormula (fun _ _ x => some (.var x)) ∅ ∅ P = some P

open scoped Classical in
/-- **Admissible substitution.** For a discrete box formula $P$, the formula
$R=P[e/x]$ is obtained by literal substitution at term occurrences, including
in tests and assignment right-hand sides. On a syntactic path to an occurrence,
enclosing quantifiers and preceding assignments in the surrounding program
prefix bind their variables. Paths allow either branch of a choice and any
finite number of loop iterations, irrespective of test outcomes. If $e=x$,
then $R=P$. Otherwise, an occurrence of $x$ bound on every path is left
unchanged; one bound on no path is replaced by $e$ provided no variable of $e$
is bound on any path to it. In all other cases the substitution is inadmissible.
All other variables, assignment targets, quantifier names, and constructors
are unchanged. -/
def AdmissibleSubst {V : Type u} (x : V) (e : Term V) (P R : Formula V) : Prop :=
  Internal.mapFormula (fun may must y =>
    if y ≠ x ∨ x ∈ must ∨ e = .var x then some (.var y)
    else if x ∉ may ∧ Disjoint (Internal.termVars e) may then some e
    else none) ∅ ∅ P = some R

end Cslib.DL
