/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.RobinsonR

/-!
# Relational Robinson arithmetic over QL₀

Terms contain only variables, zero and successor. Addition and multiplication occur as
ternary predicates. The deduction system treats equality by explicit axioms. Classical
evaluation belongs to the interpretation on the natural numbers.
-/

@[expose] public section

namespace Cslib.Logic.FOL.QL0

/-- Terms of the relational language, with variables named by natural numbers. -/
inductive Term where
  | var (x : ℕ)
  | zero
  | succ (t : Term)

/-- The same term in the functional language of arithmetic. -/
def Term.toArithmetic : Term → ArithmeticLanguage.Term ℕ
  | .var x => .var x
  | .zero => Arithmetic.zeroTerm
  | .succ t => .func .succ ![t.toArithmetic]

/-- Replace precisely the occurrences of variable `x` by `t`. -/
def Term.replace (u : Term) (x : ℕ) (t : Term) : Term :=
  match u with
  | .var y => if y = x then t else .var y
  | .zero => .zero
  | .succ u => .succ (u.replace x t)

/-- Replacing one variable translates to simultaneous substitution with only its image changed. -/
theorem Term.toArithmetic_replace (u : Term) (x : ℕ) (t : Term) :
    (u.replace x t).toArithmetic =
      u.toArithmetic.subst (Function.update FirstOrder.Language.Term.var x t.toArithmetic) := by
  induction u with
  | var y => by_cases h : y = x <;> simp [replace, toArithmetic, h]
  | zero =>
    exact congrArg (FirstOrder.Language.Term.func (L := ArithmeticLanguage) .zero)
      (Subsingleton.elim _ _)
  | succ u ih =>
    refine congrArg (FirstOrder.Language.Term.func (L := ArithmeticLanguage) .succ) ?_
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ih

/-- The numeral for `n` consists of `n` successors applied to zero. -/
def numeral : ℕ → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- Translating a numeral gives the closed numeral of `Arithmetic` in a context of named
variables. -/
theorem toArithmetic_numeral (n : ℕ) :
    (numeral n).toArithmetic = (Arithmetic.numeral n).relabel (Empty.elim : Empty → ℕ) := by
  induction n with
  | zero =>
    exact congrArg (FirstOrder.Language.Term.func (L := ArithmeticLanguage) .zero)
      (Subsingleton.elim _ _)
  | succ n ih =>
    refine congrArg (FirstOrder.Language.Term.func (L := ArithmeticLanguage) .succ) ?_
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ih

/-- Named first-order formulas with four arithmetic predicates and primitive falsity,
implication, conjunction, disjunction and both quantifiers. -/
inductive Formula where
  | eq (s t : Term)
  | le (s t : Term)
  | add (s t u : Term)
  | mul (s t u : Term)
  | bot
  | imp (A B : Formula)
  | conj (A B : Formula)
  | disj (A B : Formula)
  | all (x : ℕ) (A : Formula)
  | ex (x : ℕ) (A : Formula)

namespace Formula

/-- Negation is implication to falsity. -/
def neg (A : Formula) := imp A bot

/-- Equivalence is the conjunction of the two implications. -/
def iff (A B : Formula) := conj (imp A B) (imp B A)

/-- Inequality abbreviates negated equality. -/
def neq (s t : Term) := neg (eq s t)

/-- The variables with at least one free occurrence. -/
def freeVars : Formula → Finset ℕ
  | .eq s t | .le s t => s.toArithmetic.varFinset ∪ t.toArithmetic.varFinset
  | .add s t u | .mul s t u =>
    s.toArithmetic.varFinset ∪ t.toArithmetic.varFinset ∪ u.toArithmetic.varFinset
  | .bot => ∅
  | .imp A B | .conj A B | .disj A B => A.freeVars ∪ B.freeVars
  | .all x A | .ex x A => A.freeVars.erase x

/-- The replacement of free `x` by `t` captures no variable of `t`. A binder matters only
where the replacement reaches a free occurrence. -/
def FreeFor (x : ℕ) (t : Term) : Formula → Prop
  | .imp A B | .conj A B | .disj A B => A.FreeFor x t ∧ B.FreeFor x t
  | .all y A | .ex y A => y = x ∨ x ∉ A.freeVars ∨
      (y ∉ t.toArithmetic.varFinset ∧ A.FreeFor x t)
  | _ => True

/-- Replace free occurrences of `x` by `t`, stopping at a binder for `x`. The inference
schemata require `FreeFor` wherever this operation is used. -/
def replace (x : ℕ) (t : Term) : Formula → Formula
  | .eq u v => .eq (u.replace x t) (v.replace x t)
  | .le u v => .le (u.replace x t) (v.replace x t)
  | .add u v w => .add (u.replace x t) (v.replace x t) (w.replace x t)
  | .mul u v w => .mul (u.replace x t) (v.replace x t) (w.replace x t)
  | .bot => .bot
  | .imp A B => .imp (A.replace x t) (B.replace x t)
  | .conj A B => .conj (A.replace x t) (B.replace x t)
  | .disj A B => .disj (A.replace x t) (B.replace x t)
  | .all y A => .all y (if y = x then A else A.replace x t)
  | .ex y A => .ex y (if y = x then A else A.replace x t)

end Formula

open Formula

/-- Finite QL₀ derivations from any set of formulas, including open ones. The five equality
schemata are explicit. Substitution instances must avoid capture, and quantifier introduction
leaves a side formula in which the quantified variable must not be free.

Source: Guillermo Badia, Petr Cintula, Petr Hájek, and Andrew Tedder, "How Much Propositional
Logic Suffices for Rosser’s Essential Undecidability Theorem?", arXiv:2006.12275v1,
<https://arxiv.org/abs/2006.12275v1>, Section 3 (the propositional and first-order schemata)
and Section 4 before Proposition 3 (the language, bounded formulas, axioms of $\mathrm R^{\sim}$,
and standard model) (not read; unverified). -/
inductive Derives (T : Set Formula) : Formula → Prop where
  | hyp {A} : A ∈ T → Derives T A
  | ident (A) : Derives T (imp A A)
  | conjLeft (A B) : Derives T (imp (conj A B) A)
  | conjRight (A B) : Derives T (imp (conj A B) B)
  | disjLeft (A B) : Derives T (imp A (disj A B))
  | disjRight (A B) : Derives T (imp B (disj A B))
  | prefixing {A} (B) : Derives T A → Derives T (imp B A)
  | mp {A B} : Derives T A → Derives T (imp A B) → Derives T B
  | flip {A} (B) : Derives T A → Derives T (imp (imp A B) B)
  | comp {A B C} : Derives T (imp A B) → Derives T (imp B C) → Derives T (imp A C)
  | deMorgan {A B} : Derives T (disj A.neg B.neg) → Derives T (neg (conj A B))
  | pair {A B C} : Derives T (imp C A) → Derives T (imp C B) → Derives T (imp C (conj A B))
  | casesDisj {A B C} : Derives T (imp A C) → Derives T (imp B C) → Derives T (imp (disj A B) C)
  | allElim {x A t} : FreeFor x t A → Derives T (imp (all x A) (A.replace x t))
  | exIntro {x A t} : FreeFor x t A → Derives T (imp (A.replace x t) (ex x A))
  | allIntro {x A C} : x ∉ freeVars C → Derives T (imp C A) → Derives T (imp C (all x A))
  | exElim {x A C} : x ∉ freeVars C → Derives T (imp A C) → Derives T (imp (ex x A) C)
  | refl (x) : Derives T (eq (.var x) (.var x))
  | symm (x y) : Derives T (imp (eq (.var x) (.var y)) (eq (.var y) (.var x)))
  | trans (x y z) : Derives T (imp (eq (.var x) (.var y))
      (imp (eq (.var y) (.var z)) (eq (.var x) (.var z))))
  | termCongr (x y) (t : Term) :
      Derives T (imp (eq (.var x) (.var y)) (eq t (t.replace x (.var y))))
  | formulaCongr (x y A) : FreeFor x (.var y) A →
      Derives T (imp (eq (.var x) (.var y)) (imp A (A.replace x (.var y))))

/-- The right-associated disjunction of equations of variable `x` with the numerals from
`k` through `k + n`. For `n = 0` this is just the equation with the numeral for `k`. -/
def numeralDisj (x k : ℕ) : ℕ → Formula
  | 0 => eq (.var x) (numeral k)
  | n + 1 => disj (eq (.var x) (numeral k)) (numeralDisj x (k + 1) n)

/-- The six axiom schemata of relational Robinson arithmetic. The free variable is left open,
and the inequality schema applies only to numerals with different indices.

Source: Guillermo Badia, Petr Cintula, Petr Hájek, and Andrew Tedder, "How Much Propositional
Logic Suffices for Rosser’s Essential Undecidability Theorem?", arXiv:2006.12275v1,
<https://arxiv.org/abs/2006.12275v1>, Section 3 (the propositional and first-order schemata)
and Section 4 before Proposition 3 (the language, bounded formulas, axioms of $\mathrm R^{\sim}$,
and standard model) (not read; unverified). -/
inductive IsRobinsonAxiom : Formula → Prop where
  | add (m n x) : IsRobinsonAxiom (iff (.add (numeral m) (numeral n) (.var x))
      (eq (numeral (m + n)) (.var x)))
  | mul (m n x) : IsRobinsonAxiom (iff (.mul (numeral m) (numeral n) (.var x))
      (eq (numeral (m * n)) (.var x)))
  | distinct {m n} : m ≠ n → IsRobinsonAxiom (neq (numeral m) (numeral n))
  | segment (x n) : IsRobinsonAxiom (iff (le (.var x) (numeral n)) (numeralDisj x 0 n))
  | total (x n) : IsRobinsonAxiom (disj (le (.var x) (numeral n)) (le (numeral n) (.var x)))
  | decides (x n) : IsRobinsonAxiom (disj (le (.var x) (numeral n)) (neg (le (.var x) (numeral n))))

/-- The theory of all instances of the six relational arithmetic schemata, with free
variables permitted. -/
def Robinson : Set Formula := {A | IsRobinsonAxiom A}

/-- A bounded universal uses a disjunction with the negated order guard. The inequality
restricts the abbreviation to distinct names even though forming the expression needs no proof. -/
def boundedAll (x y : ℕ) (_h : x ≠ y) (A : Formula) : Formula :=
  all x (disj (neg (le (.var x) (.var y))) A)

/-- A bounded existential uses a conjunction with the order guard. The inequality restricts
the abbreviation to distinct names even though forming the expression needs no proof. -/
def boundedEx (x y : ℕ) (_h : x ≠ y) (A : Formula) : Formula :=
  ex x (conj (le (.var x) (.var y)) A)

/-- The Δ₀ formulas use only bounded quantifiers. Free parameters are permitted. -/
inductive IsDeltaZero : Formula → Prop where
  | eq (s t) : IsDeltaZero (.eq s t)
  | le (s t) : IsDeltaZero (.le s t)
  | add (s t u) : IsDeltaZero (.add s t u)
  | mul (s t u) : IsDeltaZero (.mul s t u)
  | bot : IsDeltaZero .bot
  | imp {A B} : IsDeltaZero A → IsDeltaZero B → IsDeltaZero (.imp A B)
  | conj {A B} : IsDeltaZero A → IsDeltaZero B → IsDeltaZero (.conj A B)
  | disj {A B} : IsDeltaZero A → IsDeltaZero B → IsDeltaZero (.disj A B)
  | all {x y A} (h : x ≠ y) : IsDeltaZero A → IsDeltaZero (boundedAll x y h A)
  | ex {x y A} (h : x ≠ y) : IsDeltaZero A → IsDeltaZero (boundedEx x y h A)

/-- A Σ₁ formula consists of one existential prefix on a Δ₀ matrix, possibly with parameters. -/
def IsSigmaOne (A : Formula) : Prop := ∃ x B, IsDeltaZero B ∧ A = ex x B

/-- Evaluate a term using the standard structure on the natural numbers. -/
def Term.eval (s : ℕ → ℕ) (t : Term) : ℕ := t.toArithmetic.realize s

/-- Classical satisfaction under assignment `s` in the natural numbers, interpreting the
ternary predicates by the graphs of addition and multiplication. -/
def Formula.Realize (s : ℕ → ℕ) : Formula → Prop
  | .eq a b => a.eval s = b.eval s
  | .le a b => a.eval s ≤ b.eval s
  | .add a b c => a.eval s + b.eval s = c.eval s
  | .mul a b c => a.eval s * b.eval s = c.eval s
  | .bot => False
  | .imp A B => A.Realize s → B.Realize s
  | .conj A B => A.Realize s ∧ B.Realize s
  | .disj A B => A.Realize s ∨ B.Realize s
  | .all x A => ∀ n, A.Realize (Function.update s x n)
  | .ex x A => ∃ n, A.Realize (Function.update s x n)

private theorem eval_numeral (s : ℕ → ℕ) (n : ℕ) : (numeral n).eval s = n := by
  rw [Term.eval, toArithmetic_numeral, FirstOrder.Language.Term.realize_relabel,
    Arithmetic.realize_numeral]

private theorem eval_var (s : ℕ → ℕ) (x : ℕ) : (Term.var x).eval s = s x := rfl

private theorem realize_interval (s : ℕ → ℕ) (x k n : ℕ) :
    (numeralDisj x k n).Realize s ↔ k ≤ s x ∧ s x ≤ k + n := by
  induction n generalizing k with
  | zero => simp only [numeralDisj, Realize, eval_var, eval_numeral]; omega
  | succ n ih => rw [numeralDisj, Realize, ih, Realize, eval_var, eval_numeral]; omega

/-- The right-associated disjunction starting at zero agrees in the standard model with the
left-associated `Arithmetic.eqNumeralDisj` of Robinson's functional theory R. -/
theorem realize_numeralDisj_iff (s : ℕ → ℕ) (x n : ℕ) :
    (numeralDisj x 0 n).Realize s ↔
      (Arithmetic.eqNumeralDisj (Arithmetic.bvar 0) n).Realize Empty.elim ![s x] := by
  simp [realize_interval, Arithmetic.realize_eqNumeralDisj, Arithmetic.realize_bvar]

/-- The primitive order predicate agrees in the standard model with `Arithmetic.leF` on
the two argument values. This specializes `Arithmetic.realize_leF` to two bound variables. -/
theorem realize_le_iff (s : ℕ → ℕ) (a b : Term) :
    (le a b).Realize s ↔ (Arithmetic.leF (Arithmetic.bvar 0) (Arithmetic.bvar 1)).Realize
      Empty.elim ![a.eval s, b.eval s] :=
  (Arithmetic.realize_leF (Arithmetic.bvar 0) (Arithmetic.bvar 1)
    Empty.elim ![a.eval s, b.eval s]).symm

/-- Every axiom of relational Robinson arithmetic holds in the standard natural numbers under
every assignment to its free variables. -/
theorem realize_robinson (s : ℕ → ℕ) {A : Formula} (h : A ∈ Robinson) : A.Realize s := by
  change IsRobinsonAxiom A at h
  cases h <;> simp [iff, neq, neg, Realize, eval_numeral, eval_var, realize_interval] <;> omega

end Cslib.Logic.FOL.QL0
