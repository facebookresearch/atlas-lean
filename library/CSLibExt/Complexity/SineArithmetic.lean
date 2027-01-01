/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.ModelTheory.Encoding
public import Mathlib.ModelTheory.Semantics

/-!
# Existential sine arithmetic and flat sine constraints

`eSinDec` is the decision problem $E_{\sin}$ of the true existential sentences of the ordered real
field with sine, $(\mathbb R, +, \times, <, =, 0, 1, \sin)$. Terms are the first-order terms of
the language `sinLanguage`, built from real variables, $0$ and $1$ by addition, multiplication and
sine, and are evaluated in the structure `instStructureSinLanguageReal` on $\mathbb R$. Formulas
(`SinFormula`) are built from equations and strict inequalities between terms by conjunction,
disjunction and existential quantification. A sentence is a formula with no free variables.
`SinFormula` has exactly these connectives and names its variables; Mathlib's
`FirstOrder.Language.BoundedFormula` also has falsity, implication and universal quantification.

`fSinDec` is the decision problem $F_{\sin}$ of real feasibility of finite systems of flat
constraints (`FlatConstraint`) of the forms $x = 1$, $x + y + z = 0$, $xy + 1 = 0$ and
$x + \sin(y) = 0$, over variables $x$, $y$, $z$ that need not be distinct. A system is feasible
when one assignment of real numbers to the variables satisfies all of its constraints, so the
empty system is feasible (`fSinDec_bitEncode_nil`).

Encoding: an instance of $E_{\sin}$ is a list of tokens, a formula written in prefix order
(`SinFormula.tokens`, with terms written by `termTokens`), and an instance of $F_{\sin}$ is
a list of quadruples of natural numbers, one for each constraint (`FlatConstraint.toRaw`). Both
lists are decoded from bitstrings with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings whose list does not
encode a sentence or a system of flat constraints, are no-instances.

## References

* [T. Hankala, M. Hannula, J. Kontinen and J. Virtema, *Complexity of Neural Network Training and
  ETR: Extensions with Effectively Continuous Functions*][hankala2024training], Proceedings of the
  AAAI Conference on Artificial Intelligence 38 (2024) (not read; unverified); read in
  arXiv:2305.11833v1, whose numbering and pages are used: §II, grammar (1), its numerical terms and
  the extension by function symbols (p. 3); §IV, Definition 21 (p. 9).
-/

public section

namespace CSLibExt.Complexity.SineArithmetic

open FirstOrder FirstOrder.Language

/-- **Function symbols of real arithmetic with sine.** The constants $0$ and $1$, the unary sine
function, and the binary addition and multiplication, indexed by their arities.

Source: [Hankala, Hannula, Kontinen and Virtema (arXiv v1, §II, the numerical terms of
grammar (1) and their extension by function symbols, p. 3)][hankala2024training]. -/
inductive SinFunc : ℕ → Type where
  /-- The constant $0$. -/
  | zero : SinFunc 0
  /-- The constant $1$. -/
  | one : SinFunc 0
  /-- The sine function. -/
  | sin : SinFunc 1
  /-- Addition. -/
  | add : SinFunc 2
  /-- Multiplication. -/
  | mul : SinFunc 2

/-- **The language of real arithmetic with sine.** The first-order language whose function
symbols are those of `SinFunc` and which has no relation symbols. Its terms over the variables
$x_i$ ($i \in \mathbb N$), of type `sinLanguage.Term ℕ`, are built from the variables and the
constants $0$ and $1$ by addition, multiplication and sine. -/
abbrev sinLanguage : Language where
  Functions := SinFunc
  Relations _ := Empty

/-- **The reals as a structure for the language with sine.** The function symbols `SinFunc.zero`,
`SinFunc.one`, `SinFunc.sin`, `SinFunc.add` and `SinFunc.mul` are read in $\mathbb R$ as $0$,
$1$, $\sin$, $+$ and $\times$. -/
noncomputable instance instStructureSinLanguageReal : sinLanguage.Structure ℝ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .sin, x => Real.sin (x 0)
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap r := r.elim

/-- The number naming a function symbol in the token encoding. -/
private def SinFunc.code : {n : ℕ} → SinFunc n → ℕ
  | _, .zero => 0
  | _, .one => 1
  | _, .sin => 2
  | _, .add => 3
  | _, .mul => 4

/-- **Prefix encoding of a term.** A term written as a list of tokens, each a pair of natural
numbers, by Mathlib's prefix encoding `Term.listEncode`: $(0, i)$ for the variable $x_i$, and
$(1, 0)$, $(1, 1)$, $(1, 2)$, $(1, 3)$ and $(1, 4)$ for $0$, $1$, sine, addition and
multiplication, each function symbol followed by the tokens of its arguments in order. -/
noncomputable def termTokens (t : sinLanguage.Term ℕ) : List (ℕ × ℕ) :=
  t.listEncode.map (Sum.elim (fun i => (0, i)) fun f => (1, SinFunc.code (n := f.1) f.2))

/-- **Existential formulas of real arithmetic with sine.** Formulas are built from the equations
$s = t$ and the strict inequalities $s < t$ between terms of `sinLanguage` by conjunction,
disjunction and existential quantification $\exists x_i$ over a variable; there is no negation and
no universal quantification.

Source: [Hankala, Hannula, Kontinen and Virtema (arXiv v1, §II, grammar (1) without universal
quantification, extended by function symbols, p. 3)][hankala2024training]. -/
inductive SinFormula : Type where
  /-- The equation $s = t$. -/
  | eq (s t : sinLanguage.Term ℕ)
  /-- The strict inequality $s < t$. -/
  | lt (s t : sinLanguage.Term ℕ)
  /-- The conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : SinFormula)
  /-- The disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : SinFormula)
  /-- The existential quantification $\exists x_i\, \varphi$. -/
  | ex (i : ℕ) (φ : SinFormula)

namespace SinFormula

/-- **Truth of a formula.** Truth of a formula in $(\mathbb R, +, \times, <, =, 0, 1, \sin)$
under an assignment $v$ of real numbers to the variables, with terms evaluated by `Term.realize`
in the structure `instStructureSinLanguageReal`. The formula $\exists x_i\, \varphi$ holds under
$v$ when $\varphi$ holds under the assignment that sends $i$ to some real number and agrees with
$v$ elsewhere. -/
def Holds : (ℕ → ℝ) → SinFormula → Prop
  | v, eq s t => s.realize v = t.realize v
  | v, lt s t => s.realize v < t.realize v
  | v, and φ ψ => Holds v φ ∧ Holds v ψ
  | v, or φ ψ => Holds v φ ∨ Holds v ψ
  | v, ex i φ => ∃ r : ℝ, Holds (Function.update v i r) φ

/-- **Free variables of a formula.** The set of the indices $i$ for which $x_i$ occurs, in the
sense of `Term.varFinset`, in an equation or strict inequality of the formula outside the scope of
every quantifier $\exists x_i$ over the same variable. -/
def freeVars : SinFormula → Finset ℕ
  | eq s t => s.varFinset ∪ t.varFinset
  | lt s t => s.varFinset ∪ t.varFinset
  | and φ ψ => freeVars φ ∪ freeVars ψ
  | or φ ψ => freeVars φ ∪ freeVars ψ
  | ex i φ => (freeVars φ).erase i

/-- **Prefix encoding of a formula.** The formula written in prefix order as a list of tokens,
with terms written by `termTokens`: $(2, 0)$ for an equation, $(2, 1)$ for a strict inequality,
$(2, 2)$ for a conjunction and $(2, 3)$ for a disjunction, each followed by the tokens of its two
arguments in order, and $(3, i)$ for $\exists x_i$, followed by the tokens of its body. -/
noncomputable def tokens : SinFormula → List (ℕ × ℕ)
  | eq s t => (2, 0) :: (termTokens s ++ termTokens t)
  | lt s t => (2, 1) :: (termTokens s ++ termTokens t)
  | and φ ψ => (2, 2) :: (tokens φ ++ tokens ψ)
  | or φ ψ => (2, 3) :: (tokens φ ++ tokens ψ)
  | ex i φ => (3, i) :: tokens φ

end SinFormula

/-- **True existential sentences with sine, as token lists.** A list of tokens is a yes-instance
of $E_{\sin}$ when it is the prefix encoding (`SinFormula.tokens`) of a sentence, a formula with
no free variables, that is true in $(\mathbb R, +, \times, <, =, 0, 1, \sin)$: it holds under
every assignment of real numbers to the variables.

Source: [Hankala, Hannula, Kontinen and Virtema (arXiv v1, §II, the sentences used in the
definition of $\exists\mathbb R_\tau$, with sine as the only added function,
p. 3)][hankala2024training]. -/
def IsTrueSentence (l : List (ℕ × ℕ)) : Prop :=
  ∃ φ : SinFormula, φ.tokens = l ∧ φ.freeVars = ∅ ∧ ∀ v : ℕ → ℝ, φ.Holds v

open Classical in
/-- **The decision problem $E_{\sin}$.** Existential sine arithmetic as a decision problem over
bitstrings: a bitstring is a yes-instance when it decodes, with the canonical bitstring encoding,
to a list of tokens that satisfies `IsTrueSentence`. -/
noncomputable def eSinDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List (ℕ × ℕ)) x with
  | some l => decide (IsTrueSentence l)
  | none => false

/-- **Flat sine constraints.** The four forms of the constraints of $F_{\sin}$ over the variables
$x_i$ ($i \in \mathbb N$); the variables of one constraint need not be distinct.

Source: [Hankala, Hannula, Kontinen and Virtema (arXiv v1, §IV, Definition 21, with sine as the
only function symbol, p. 9)][hankala2024training]. -/
inductive FlatConstraint : Type where
  /-- The unit constraint $x_i = 1$. -/
  | unit (i : ℕ)
  /-- The addition constraint $x_i + x_j + x_k = 0$. -/
  | add (i j k : ℕ)
  /-- The inversion constraint $x_i x_j + 1 = 0$. -/
  | inv (i j : ℕ)
  /-- The sine constraint $x_i + \sin(x_j) = 0$. -/
  | sin (i j : ℕ)

namespace FlatConstraint

/-- **Satisfaction of a flat constraint.** The assignment $v$ of real numbers to the variables
satisfies the constraint, with $x_i$ read as $v(i)$. -/
def Holds (v : ℕ → ℝ) : FlatConstraint → Prop
  | unit i => v i = 1
  | add i j k => v i + v j + v k = 0
  | inv i j => v i * v j + 1 = 0
  | sin i j => v i + Real.sin (v j) = 0

/-- **Encoding of a flat constraint.** The constraint as a quadruple of natural numbers:
$(0, i, 0, 0)$ for $x_i = 1$, $(1, i, j, k)$ for $x_i + x_j + x_k = 0$, $(2, i, j, 0)$ for
$x_i x_j + 1 = 0$ and $(3, i, j, 0)$ for $x_i + \sin(x_j) = 0$. -/
def toRaw : FlatConstraint → ℕ × ℕ × ℕ × ℕ
  | unit i => (0, i, 0, 0)
  | add i j k => (1, i, j, k)
  | inv i j => (2, i, j, 0)
  | sin i j => (3, i, j, 0)

end FlatConstraint

/-- **Feasible flat sine systems, as lists of quadruples.** A list of quadruples is a yes-instance
of $F_{\sin}$ when it encodes, entry by entry with `FlatConstraint.toRaw`, a finite system of flat
constraints that one assignment of real numbers to the variables satisfies. In particular the
empty list, which encodes the empty system, is a yes-instance.

Source: [Hankala, Hannula, Kontinen and Virtema (arXiv v1, §IV, Definition 21, with sine as the
only function symbol, p. 9)][hankala2024training]. -/
def IsFeasibleSystem (l : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∃ cs : List FlatConstraint, cs.map FlatConstraint.toRaw = l ∧
    ∃ v : ℕ → ℝ, ∀ c ∈ cs, c.Holds v

open Classical in
/-- **The decision problem $F_{\sin}$.** Real feasibility of flat sine systems as a decision
problem over bitstrings: a bitstring is a yes-instance when it decodes, with the canonical
bitstring encoding, to a list of quadruples that satisfies `IsFeasibleSystem`. -/
noncomputable def fSinDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List (ℕ × ℕ × ℕ × ℕ)) x with
  | some l => decide (IsFeasibleSystem l)
  | none => false

/-- **The empty system is feasible.** The empty list of quadruples, which encodes the empty system
of flat constraints, is a yes-instance of $F_{\sin}$.

Source: the ATLAS roadmap page *Flat sine constraints capture existential sine arithmetic*. -/
theorem fSinDec_bitEncode_nil :
    fSinDec (MetaMathlibExt.BitstringEncoding.bitEncode ([] : List (ℕ × ℕ × ℕ × ℕ))) = true := by
  simp only [fSinDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨[], rfl, fun _ => 0, by simp⟩

end CSLibExt.Complexity.SineArithmetic
