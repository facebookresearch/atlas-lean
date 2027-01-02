/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The problem ETR and the class ∃ℝ

First-order formulas over the reals, written with the alphabet
$\{X_1, X_2, \dots, \forall, \exists, \wedge, \vee, \neg, 0, 1, +, -, \cdot, (, ), =, <, \le\}$,
their meaning on the real numbers, their length (the number of symbols in their written form),
sentences and existential sentences; the decision problem ETR, whose yes-instances are the true
existential sentences; and the class $\exists\mathbb{R}$ of decision problems with a
polynomial-time many-one reduction to ETR, with $\exists\mathbb{R}$-hardness and
$\exists\mathbb{R}$-completeness.

Formulas are given as syntax trees, and their written form is a list of symbols in which
every binary operation and every binary connective is enclosed in parentheses. Mathlib's
first-order syntax (`FirstOrder.Language.BoundedFormula` over `FirstOrder.Language.ring` and
`FirstOrder.Language.order`) has other primitives (only the connectives `⊥` and `→` and the
quantifier `∀`, a unary `-`, and `≤` without `<`), so formulas over this alphabet, and their
lengths in its symbols, use a dedicated syntax here. As a decision
problem on bitstrings, ETR reads the canonical bitstring encoding of the written form of a
formula; bitstrings that encode no true existential sentence are rejected.

The variable $X_{i+1}$ is written `var i`, so that the existential prefix
$(\exists X_1) \cdots (\exists X_n)$ quantifies `var 0`, …, `var (n - 1)`, outermost first.
-/

@[expose] public section

namespace Cslib.Complexity.ETR

open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-- **Symbols of real first-order formulas.** The alphabet consists of the variables
$X_1, X_2, \dots$ (the variable $X_{i+1}$ is `var i`), the quantifiers $\forall$ and $\exists$,
the connectives $\wedge$, $\vee$ and $\neg$, the constant symbols $0$ and $1$, the operations
$+$, $-$ and $\cdot$, the two parentheses and the relations $=$, $<$ and $\le$.

Source: M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is
∃ℝ-complete*, arXiv:1704.06969v4, §1.2, p. 4 (the alphabet). -/
inductive Symbol where
  /-- The variable $X_{i+1}$. -/
  | var (i : ℕ)
  /-- The universal quantifier $\forall$. -/
  | all
  /-- The existential quantifier $\exists$. -/
  | ex
  /-- The conjunction $\wedge$. -/
  | conj
  /-- The disjunction $\vee$. -/
  | disj
  /-- The negation $\neg$. -/
  | neg
  /-- The constant $0$. -/
  | zero
  /-- The constant $1$. -/
  | one
  /-- The addition symbol $+$. -/
  | plus
  /-- The subtraction symbol $-$. -/
  | minus
  /-- The multiplication symbol $\cdot$. -/
  | times
  /-- The opening parenthesis. -/
  | lparen
  /-- The closing parenthesis. -/
  | rparen
  /-- The relation symbol $=$. -/
  | eq
  /-- The relation symbol $<$. -/
  | lt
  /-- The relation symbol $\le$. -/
  | le
  deriving DecidableEq

/-- **Terms.** A term is a variable, the constant $0$, the constant $1$, or the sum, difference
or product of two terms.

Source: M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is
∃ℝ-complete*, arXiv:1704.06969v4, §1.2, p. 4; J. Matoušek, *Intersection graphs of segments
and ∃ℝ*, arXiv:1406.2636v1, §2, p. 5. -/
inductive Term where
  /-- The variable $X_{i+1}$. -/
  | var (i : ℕ)
  /-- The constant $0$. -/
  | zero
  /-- The constant $1$. -/
  | one
  /-- The sum $(s + t)$. -/
  | add (s t : Term)
  /-- The difference $(s - t)$. -/
  | sub (s t : Term)
  /-- The product $(s \cdot t)$. -/
  | mul (s t : Term)
  deriving DecidableEq

/-- **Real first-order formulas.** A formula is an equation $s = t$ or an
inequality $s < t$ or $s \le t$ between terms, the conjunction, disjunction or negation of
formulas, or a formula preceded by a quantifier $\forall X_{i+1}$ or $\exists X_{i+1}$.

Source: M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is
∃ℝ-complete*, arXiv:1704.06969v4, §1.2, p. 4; J. Matoušek, *Intersection graphs of segments
and ∃ℝ*, arXiv:1406.2636v1, §2, p. 5. -/
inductive Formula where
  /-- The equation $s = t$. -/
  | eq (s t : Term)
  /-- The strict inequality $s < t$. -/
  | lt (s t : Term)
  /-- The inequality $s \le t$. -/
  | le (s t : Term)
  /-- The conjunction $(\varphi \wedge \psi)$. -/
  | conj (φ ψ : Formula)
  /-- The disjunction $(\varphi \vee \psi)$. -/
  | disj (φ ψ : Formula)
  /-- The negation $\neg(\varphi)$. -/
  | neg (φ : Formula)
  /-- The universally quantified formula $(\forall X_{i+1})\,\varphi$. -/
  | all (i : ℕ) (φ : Formula)
  /-- The existentially quantified formula $(\exists X_{i+1})\,\varphi$. -/
  | ex (i : ℕ) (φ : Formula)
  deriving DecidableEq

namespace Term

/-- **Value of a term.** Under an assignment $v$ of a real number $v(i)$ to each variable
$X_{i+1}$, a term takes its usual value in $\mathbb{R}$: variables take their assigned values,
$0$ and $1$ are the real numbers $0$ and $1$, and $+$, $-$ and $\cdot$ are the operations of
$\mathbb{R}$.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §2, p. 5
(variables range over the reals; the operations are the usual ones on $\mathbb{R}$). -/
noncomputable def eval (v : ℕ → ℝ) : Term → ℝ
  | var i => v i
  | zero => 0
  | one => 1
  | add s t => s.eval v + t.eval v
  | sub s t => s.eval v - t.eval v
  | mul s t => s.eval v * t.eval v

/-- **Written form of a term.** The list of symbols in which a term is written: a variable or a
constant is its own symbol, and a sum, difference or product is written
$(s + t)$, $(s - t)$ or $(s \cdot t)$, with the written forms of $s$ and $t$.

Source: derived here (a choice of parenthesization of the syntax of M. Abrahamsen,
A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*, arXiv:1704.06969v4,
§1.2, p. 4). -/
def symbols : Term → List Symbol
  | var i => [Symbol.var i]
  | zero => [Symbol.zero]
  | one => [Symbol.one]
  | add s t => [Symbol.lparen] ++ s.symbols ++ [Symbol.plus] ++ t.symbols ++ [Symbol.rparen]
  | sub s t => [Symbol.lparen] ++ s.symbols ++ [Symbol.minus] ++ t.symbols ++ [Symbol.rparen]
  | mul s t => [Symbol.lparen] ++ s.symbols ++ [Symbol.times] ++ t.symbols ++ [Symbol.rparen]

/-- **Variables of a term.** The set of indices $i$ such that the variable $X_{i+1}$ occurs in
the term.

Source: derived here. -/
def vars : Term → Finset ℕ
  | var i => {i}
  | zero => ∅
  | one => ∅
  | add s t => s.vars ∪ t.vars
  | sub s t => s.vars ∪ t.vars
  | mul s t => s.vars ∪ t.vars

/-- **The value of a term depends only on its variables.** If two assignments agree on every
variable occurring in a term, the term has the same value under both.

Source: derived here. -/
theorem eval_congr : ∀ (t : Term) {v w : ℕ → ℝ}, (∀ i ∈ t.vars, v i = w i) →
    t.eval v = t.eval w
  | var i, v, w, h => by simpa [eval, vars] using h
  | zero, _, _, _ => rfl
  | one, _, _, _ => rfl
  | add s t, v, w, h => by
    simp only [eval]
    rw [eval_congr s fun i hi => h i (by simp [vars, hi]),
      eval_congr t fun i hi => h i (by simp [vars, hi])]
  | sub s t, v, w, h => by
    simp only [eval]
    rw [eval_congr s fun i hi => h i (by simp [vars, hi]),
      eval_congr t fun i hi => h i (by simp [vars, hi])]
  | mul s t, v, w, h => by
    simp only [eval]
    rw [eval_congr s fun i hi => h i (by simp [vars, hi]),
      eval_congr t fun i hi => h i (by simp [vars, hi])]

/-- **Binary-expansion term of a natural number.** The term for $0$ is $0$ and the term for $1$
is $1$; for $n \ge 2$, with $m = \lfloor n/2 \rfloor$ and $T$ the term for $m$, the term for
$n$ is $((1 + 1) \cdot T)$ when $n$ is even and $(((1 + 1) \cdot T) + 1)$ when $n$ is odd.

Source: derived here (the binary expansion of J. Matoušek, *Intersection graphs of segments and
∃ℝ*, arXiv:1406.2636v1, §2, p. 6). -/
def binary (n : ℕ) : Term :=
  if h : n < 2 then (if n = 0 then zero else one)
  else
    if n % 2 = 0 then mul (add one one) (binary (n / 2))
    else add (mul (add one one) (binary (n / 2))) one
termination_by n
decreasing_by all_goals omega

/-- **Value of the binary-expansion term.** The term `Term.binary n` has the value $n$ under every
assignment.

Source: derived here. -/
theorem eval_binary (v : ℕ → ℝ) (n : ℕ) : (binary n).eval v = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [binary]
    by_cases h : n < 2
    · interval_cases n <;> simp [eval]
    · have hlt : n / 2 < n := by omega
      have hdm := Nat.div_add_mod n 2
      by_cases hpar : n % 2 = 0
      · simp only [h, dite_false, hpar, ite_true, eval, ih _ hlt]
        have hn : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
          rw [hpar, add_zero] at hdm
          exact_mod_cast hdm.symm
        rw [hn]
        ring
      · have hodd : n % 2 = 1 := by omega
        simp only [h, dite_false, hpar, ite_false, eval, ih _ hlt]
        have hn : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
          rw [hodd] at hdm
          exact_mod_cast hdm.symm
        rw [hn]
        ring

/-- **Length of the binary-expansion term.** The written form of `Term.binary n` has at most
$12 \lfloor \log_2 n \rfloor + 1$ symbols, with $\lfloor \log_2 0 \rfloor$ read as $0$.

Source: derived here. -/
theorem length_symbols_binary (n : ℕ) : (binary n).symbols.length ≤ 12 * Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [binary]
    by_cases h : n < 2
    · interval_cases n <;> simp [symbols]
    · have hlt : n / 2 < n := by omega
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      have ih' := ih _ hlt
      by_cases hpar : n % 2 = 0
      · simp only [h, dite_false, hpar, ite_true, symbols, List.length_append,
          List.length_cons, List.length_nil]
        omega
      · simp only [h, dite_false, hpar, ite_false, symbols, List.length_append,
          List.length_cons, List.length_nil]
        omega

/-- **Integer constants in $O(\log k)$ symbols.** There is a constant $C$ such that every integer
$k \ge 2$ is the value, under every assignment, of a term written with at most
$C \log_2 k$ symbols.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §2, p. 6;
M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*,
arXiv:1704.06969v4, §1.2, p. 4. -/
theorem exists_symbols_length_le_mul_log :
    ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
      ∃ t : Term, (∀ v : ℕ → ℝ, t.eval v = k) ∧ t.symbols.length ≤ C * Nat.log 2 k := by
  refine ⟨13, fun k hk => ⟨binary k, fun v => eval_binary v k, ?_⟩⟩
  have h1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
  have h2 := length_symbols_binary k
  omega

end Term

namespace Formula

/-- **Meaning of a formula.** Under an assignment $v$ of a real number $v(i)$ to each variable
$X_{i+1}$: the relations $=$, $<$ and $\le$ compare the values of the two terms in
$\mathbb{R}$; $\wedge$, $\vee$ and $\neg$ are conjunction, disjunction and negation; and
$(\forall X_{i+1})\,\varphi$ (respectively $(\exists X_{i+1})\,\varphi$) holds when $\varphi$
holds for every (respectively some) real value of $X_{i+1}$, the other variables keeping their
values.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §2, p. 5
(variables range over the reals; operations and relations are the usual ones on
$\mathbb{R}$). -/
def Holds (v : ℕ → ℝ) : Formula → Prop
  | eq s t => s.eval v = t.eval v
  | lt s t => s.eval v < t.eval v
  | le s t => s.eval v ≤ t.eval v
  | conj φ ψ => φ.Holds v ∧ ψ.Holds v
  | disj φ ψ => φ.Holds v ∨ ψ.Holds v
  | neg φ => ¬φ.Holds v
  | all i φ => ∀ x : ℝ, φ.Holds (Function.update v i x)
  | ex i φ => ∃ x : ℝ, φ.Holds (Function.update v i x)

/-- **Written form of a formula.** The list of symbols in which a formula is written: an
equation or inequality is $s = t$, $s < t$ or $s \le t$ with the written forms of the terms; a
conjunction or disjunction is $(\varphi \wedge \psi)$ or $(\varphi \vee \psi)$; a negation is
$\neg(\varphi)$; and a quantified formula is $(\forall X_{i+1})\,\varphi$ or
$(\exists X_{i+1})\,\varphi$.

Source: derived here (a choice of parenthesization of the syntax of M. Abrahamsen,
A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*, arXiv:1704.06969v4,
§1.2, p. 4). -/
def symbols : Formula → List Symbol
  | eq s t => s.symbols ++ [Symbol.eq] ++ t.symbols
  | lt s t => s.symbols ++ [Symbol.lt] ++ t.symbols
  | le s t => s.symbols ++ [Symbol.le] ++ t.symbols
  | conj φ ψ => [Symbol.lparen] ++ φ.symbols ++ [Symbol.conj] ++ ψ.symbols ++ [Symbol.rparen]
  | disj φ ψ => [Symbol.lparen] ++ φ.symbols ++ [Symbol.disj] ++ ψ.symbols ++ [Symbol.rparen]
  | neg φ => [Symbol.neg, Symbol.lparen] ++ φ.symbols ++ [Symbol.rparen]
  | all i φ => [Symbol.lparen, Symbol.all, Symbol.var i, Symbol.rparen] ++ φ.symbols
  | ex i φ => [Symbol.lparen, Symbol.ex, Symbol.var i, Symbol.rparen] ++ φ.symbols

/-- **Length of a formula.** The number of symbols in its written form. In particular an
integer constant or a power must be written out with the symbols of the alphabet, and a
polynomial counts with the symbols it is written with.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §2, p. 6
(the length of a formula is the number of its symbols). -/
def length (φ : Formula) : ℕ :=
  φ.symbols.length

/-- **Free variables of a formula.** The set of indices $i$ such that the variable $X_{i+1}$
occurs in the formula outside the scope of every quantifier on $X_{i+1}$.

Source: derived here. -/
def freeVars : Formula → Finset ℕ
  | eq s t => s.vars ∪ t.vars
  | lt s t => s.vars ∪ t.vars
  | le s t => s.vars ∪ t.vars
  | conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | disj φ ψ => φ.freeVars ∪ ψ.freeVars
  | neg φ => φ.freeVars
  | all i φ => φ.freeVars.erase i
  | ex i φ => φ.freeVars.erase i

/-- **Sentences.** A sentence is a formula without free variables: each of its variables lies in
the scope of a quantifier on that variable.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §2, p. 5;
M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*,
arXiv:1704.06969v4, §1.2, p. 4. -/
def IsSentence (φ : Formula) : Prop :=
  φ.freeVars = ∅

/-- **Quantifier-free formulas.** A formula is quantifier-free when it contains no quantifier.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §2, p. 5. -/
def IsQuantifierFree : Formula → Prop
  | eq _ _ => True
  | lt _ _ => True
  | le _ _ => True
  | conj φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | disj φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | neg φ => φ.IsQuantifierFree
  | all _ _ => False
  | ex _ _ => False

/-- **Truth of a formula.** A formula is true when it holds under the assignment of $0$ to every
variable; for a sentence this is independent of the assignment
(`Formula.isTrue_iff_forall_holds`).

Source: derived here. -/
def IsTrue (φ : Formula) : Prop :=
  φ.Holds fun _ => 0

/-- **The meaning of a formula depends only on its free variables.** If two assignments agree on
every free variable of a formula, the formula holds under one exactly when it holds under the
other.

Source: derived here. -/
theorem holds_congr : ∀ (φ : Formula) {v w : ℕ → ℝ}, (∀ i ∈ φ.freeVars, v i = w i) →
    (φ.Holds v ↔ φ.Holds w)
  | eq s t, v, w, h => by
    simp only [Holds]
    rw [s.eval_congr fun i hi => h i (by simp [freeVars, hi]),
      t.eval_congr fun i hi => h i (by simp [freeVars, hi])]
  | lt s t, v, w, h => by
    simp only [Holds]
    rw [s.eval_congr fun i hi => h i (by simp [freeVars, hi]),
      t.eval_congr fun i hi => h i (by simp [freeVars, hi])]
  | le s t, v, w, h => by
    simp only [Holds]
    rw [s.eval_congr fun i hi => h i (by simp [freeVars, hi]),
      t.eval_congr fun i hi => h i (by simp [freeVars, hi])]
  | conj φ ψ, v, w, h => by
    simp only [Holds]
    rw [holds_congr φ fun i hi => h i (by simp [freeVars, hi]),
      holds_congr ψ fun i hi => h i (by simp [freeVars, hi])]
  | disj φ ψ, v, w, h => by
    simp only [Holds]
    rw [holds_congr φ fun i hi => h i (by simp [freeVars, hi]),
      holds_congr ψ fun i hi => h i (by simp [freeVars, hi])]
  | neg φ, v, w, h => by
    simp only [Holds]
    rw [holds_congr φ fun i hi => h i (by simpa [freeVars] using hi)]
  | all i φ, v, w, h => by
    simp only [Holds]
    refine forall_congr' fun x => holds_congr φ fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [Function.update_of_ne hji]
      exact h j (by simp [freeVars, hji, hj])
  | ex i φ, v, w, h => by
    simp only [Holds]
    refine exists_congr fun x => holds_congr φ fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      simp
    · simp only [Function.update_of_ne hji]
      exact h j (by simp [freeVars, hji, hj])

/-- **Truth of a sentence.** A sentence is true exactly when it holds under every assignment of
real numbers to the variables.

Source: derived here. -/
theorem isTrue_iff_forall_holds {φ : Formula} (hφ : φ.IsSentence) :
    φ.IsTrue ↔ ∀ v : ℕ → ℝ, φ.Holds v := by
  refine ⟨fun h v => (holds_congr φ fun i hi => ?_).mp h, fun h => h _⟩
  simp [IsSentence] at hφ
  simp [hφ] at hi

end Formula

/-- **The existential prefix.** For a natural number $n$ and a formula $\Phi$, the formula
$(\exists X_1)(\exists X_2) \cdots (\exists X_n)\,\Phi$, with $(\exists X_1)$ outermost; for
$n = 0$ it is $\Phi$.

Source: M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is
∃ℝ-complete*, arXiv:1704.06969v4, §1.2, p. 4. -/
def existsPrefix (n : ℕ) (Φ : Formula) : Formula :=
  (List.range n).foldr Formula.ex Φ

/-- **The existential prefix with one more quantifier.** Prefixing $n + 1$ existential
quantifiers to $\Phi$ is prefixing $n$ of them to $(\exists X_{n+1})\,\Phi$.

Source: derived here. -/
theorem existsPrefix_succ (n : ℕ) (Φ : Formula) :
    existsPrefix (n + 1) Φ = existsPrefix n (Formula.ex n Φ) := by
  simp [existsPrefix, List.range_succ, List.foldr_append]

/-- **A point of $\mathbb{R}^n$ as an assignment.** The assignment that gives $X_{i+1}$ the
value $x_i$ for $i < n$ and keeps the value $v(i)$ for $i \ge n$.

Source: derived here. -/
def extend {n : ℕ} (x : Fin n → ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun i => if h : i < n then x ⟨i, h⟩ else v i

/-- **Updating the next variable of a point.** Giving $X_{n+1}$ the value $y$ in the assignment
of a point $x \in \mathbb{R}^n$ yields the assignment of the point $(x, y) \in \mathbb{R}^{n+1}$.

Source: derived here. -/
theorem update_extend {n : ℕ} (x : Fin n → ℝ) (v : ℕ → ℝ) (y : ℝ) :
    Function.update (extend x v) n y = extend (Fin.snoc x y) v := by
  funext i
  rcases lt_trichotomy i n with hi | rfl | hi
  · have hin : i ≠ n := hi.ne
    have hi' : i < n + 1 := Nat.lt_succ_of_lt hi
    rw [Function.update_of_ne hin]
    simp only [extend, hi, hi', dite_true]
    exact (Fin.snoc_castSucc (α := fun _ => ℝ) (p := x) (x := y) ⟨i, hi⟩).symm
  · simp only [Function.update_self, extend, Nat.lt_succ_self, dite_true]
    exact (Fin.snoc_last (α := fun _ => ℝ) (p := x) (x := y)).symm
  · have hin : i ≠ n := hi.ne'
    have h1 : ¬i < n := by omega
    have h2 : ¬i < n + 1 := by omega
    rw [Function.update_of_ne hin]
    simp only [extend, h1, h2, dite_false]

/-- **Meaning of an existential prefix.** The formula $(\exists X_1) \cdots (\exists X_n)\,\Phi$
holds under an assignment $v$ exactly when $\Phi$ holds under the assignment of some point
$x \in \mathbb{R}^n$ to $X_1, \dots, X_n$, the other variables keeping their values.

Source: derived here. -/
theorem holds_existsPrefix_iff (n : ℕ) (Φ : Formula) (v : ℕ → ℝ) :
    (existsPrefix n Φ).Holds v ↔ ∃ x : Fin n → ℝ, Φ.Holds (extend x v) := by
  induction n generalizing Φ with
  | zero =>
    have hv : ∀ x : Fin 0 → ℝ, extend x v = v := fun x => by
      funext i
      simp [extend]
    simp only [existsPrefix, List.range_zero, List.foldr_nil, hv]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ n ih =>
    rw [existsPrefix_succ, ih]
    simp only [Formula.Holds, update_extend]
    constructor
    · rintro ⟨x, y, h⟩
      exact ⟨Fin.snoc x y, h⟩
    · rintro ⟨x, h⟩
      refine ⟨Fin.init x, x (Fin.last n), ?_⟩
      rwa [Fin.snoc_init_self]

namespace Formula

/-- **Existential sentences.** An existential sentence is a sentence of the form
$(\exists X_1)(\exists X_2) \cdots (\exists X_n)\,\Phi$ with $\Phi$ quantifier-free.

Source: M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is
∃ℝ-complete*, arXiv:1704.06969v4, §1.2, p. 4; J. Matoušek, *Intersection graphs of segments
and ∃ℝ*, arXiv:1406.2636v1, §2, p. 7. -/
def IsExistentialSentence (φ : Formula) : Prop :=
  φ.IsSentence ∧ ∃ (n : ℕ) (Φ : Formula), Φ.IsQuantifierFree ∧ φ = existsPrefix n Φ

end Formula

/-- **Truth of an existential prefix.** The formula $(\exists X_1) \cdots (\exists X_n)\,\Phi$ is
true exactly when some point $x \in \mathbb{R}^n$ satisfies $\Phi$: $\Phi$ holds when
$X_1, \dots, X_n$ take the values $x_1, \dots, x_n$ and every other variable takes the value $0$.

Source: derived here. -/
theorem isTrue_existsPrefix_iff (n : ℕ) (Φ : Formula) :
    (existsPrefix n Φ).IsTrue ↔ ∃ x : Fin n → ℝ, Φ.Holds (extend x fun _ => 0) :=
  holds_existsPrefix_iff n Φ fun _ => 0

/-- **Numeric codes of symbols.** The fifteen symbols other than variables get the codes
$0, \dots, 14$, and the variable $X_{i+1}$ gets the code $i + 15$.

Source: derived here (an encoding choice). -/
def Symbol.code : Symbol → ℕ
  | Symbol.all => 0
  | Symbol.ex => 1
  | Symbol.conj => 2
  | Symbol.disj => 3
  | Symbol.neg => 4
  | Symbol.zero => 5
  | Symbol.one => 6
  | Symbol.plus => 7
  | Symbol.minus => 8
  | Symbol.times => 9
  | Symbol.lparen => 10
  | Symbol.rparen => 11
  | Symbol.eq => 12
  | Symbol.lt => 13
  | Symbol.le => 14
  | Symbol.var i => i + 15

/-- **Symbol of a numeric code.** The inverse of `Symbol.code`: the codes $0, \dots, 14$ name
the fifteen symbols other than variables, and $i + 15$ names the variable $X_{i+1}$.

Source: derived here (an encoding choice). -/
def Symbol.ofCode : ℕ → Symbol
  | 0 => Symbol.all
  | 1 => Symbol.ex
  | 2 => Symbol.conj
  | 3 => Symbol.disj
  | 4 => Symbol.neg
  | 5 => Symbol.zero
  | 6 => Symbol.one
  | 7 => Symbol.plus
  | 8 => Symbol.minus
  | 9 => Symbol.times
  | 10 => Symbol.lparen
  | 11 => Symbol.rparen
  | 12 => Symbol.eq
  | 13 => Symbol.lt
  | 14 => Symbol.le
  | i + 15 => Symbol.var i

/-- **Decoding a code recovers the symbol.**

Source: derived here. -/
@[simp]
theorem Symbol.ofCode_code (s : Symbol) : Symbol.ofCode s.code = s := by
  cases s <;> rfl

/-- **Bitstring encoding of symbols.** A symbol is encoded as the binary encoding of its numeric
code (`Symbol.code`); a list of symbols then uses the canonical encoding of lists, the
concatenation of self-delimiting blocks.

Source: derived here (an encoding choice; J. Matoušek, *Intersection graphs of segments and
∃ℝ*, arXiv:1406.2636v1, §2, footnote 2 on p. 6, notes that a variable symbol needs about
$\log n$ bits in a formula with $n$ variables). -/
instance instBitstringEncodingSymbol : BitstringEncoding Symbol where
  encode s := bitEncode s.code
  decode l := (bitDecode (α := ℕ) l).map Symbol.ofCode
  decode_encode s := by
    show Option.map Symbol.ofCode (bitDecode (α := ℕ) (bitEncode s.code)) = some s
    rw [bitDecode_bitEncode]
    simp

open Classical in
/-- **The decision problem ETR.** ETR, short for existential theory of the reals, asks whether an
existential sentence is true: its instances are the existential sentences and its
yes-instances are the true ones. As a
decision problem on bitstrings, a bitstring is accepted exactly when it is the bitstring
encoding of the written form of a true existential sentence; every other bitstring is
rejected.

Source: M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is
∃ℝ-complete*, arXiv:1704.06969v4, §1.2, p. 4; J. Matoušek, *Intersection graphs of segments
and ∃ℝ*, arXiv:1406.2636v1, §2, p. 7. -/
noncomputable def etr : DecisionProblem := fun x =>
  decide (∃ φ : Formula, φ.IsExistentialSentence ∧ φ.IsTrue ∧ bitEncode φ.symbols = x)

/-- **Yes-instances of ETR.** A bitstring is accepted by ETR exactly when it encodes the written
form of a true existential sentence.

Source: derived here. -/
theorem etr_eq_true_iff (x : List Bool) :
    etr x = true ↔
      ∃ φ : Formula, φ.IsExistentialSentence ∧ φ.IsTrue ∧ bitEncode φ.symbols = x := by
  classical
  simp [etr]

/-- **The class ∃ℝ.** The class $\exists\mathbb{R}$ consists of the decision problems with a
polynomial-time many-one reduction to ETR.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §3, p. 8;
M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is ∃ℝ-complete*,
arXiv:1704.06969v4, §1.2, p. 4. -/
def ExistsR : DecisionComplexityClass :=
  {A | PolyManyOneRed A etr}

/-- **∃ℝ-hardness.** A decision problem $B$ is $\exists\mathbb{R}$-hard when ETR has a
polynomial-time many-one reduction to $B$.

Source: M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is
∃ℝ-complete*, arXiv:1704.06969v4, §3, p. 11 (∃ℝ-hardness shown by polynomial-time reductions
from ETR). -/
def ExistsRHard (B : DecisionProblem) : Prop :=
  PolyManyOneRed etr B

/-- **∃ℝ-completeness.** A decision problem is $\exists\mathbb{R}$-complete when it is
$\exists\mathbb{R}$-hard and belongs to $\exists\mathbb{R}$.

Source: J. Matoušek, *Intersection graphs of segments and ∃ℝ*, arXiv:1406.2636v1, §3, p. 8. -/
def ExistsRComplete (B : DecisionProblem) : Prop :=
  ExistsRHard B ∧ B ∈ ExistsR

end Cslib.Complexity.ETR
