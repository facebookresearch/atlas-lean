/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Order.OmegaCompletePartialOrder.FlatDomain
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Relation

/-!
# Constructive circuits versus logical correctness

A circuit is a system of Boolean equations `X = e`, one for each variable `X`, whose right-hand
sides are built from input names, variables, `not` and `or` (`CircuitExpr`, `Circuit`); equations
may be cyclic. For an input assignment `I`:

* `Circuit.IsLogicallyCorrect`: the equations have exactly one Boolean solution, that is, the
  circuit is reactive (`Circuit.IsReactive`) and deterministic (`Circuit.IsDeterministic`).
* `Circuit.IsConstructive`: every variable gets a Boolean value by the derivation rules of
  `Circuit.Derives`, which propagate known values and never guess.
* `Circuit.IsConstructiveByRewriting`: every variable rewrites to a constant by the oriented
  equations and constant folding (`Circuit.RewriteStep`).
* `Circuit.IsConstructiveByLfp`: the least fixed point
  (`OmegaCompletePartialOrder.ContinuousHom.lfp`) of the map `Circuit.scottStep` on assignments of
  Scott Booleans `Part Bool` has no `⊥` component. There `not` and `or` are `scottNot` and the
  parallel or `scottOr`, the least monotone functions satisfying the constant-folding equations
  (`isLeast_scottNot`, `isLeast_scottOr`).

The three formulations agree variable by variable (`Circuit.derives_var_iff_reflTransGen`,
`Circuit.derives_var_iff_mem_lfp`), and as predicates
(`Circuit.isConstructive_iff_isConstructiveByRewriting`,
`Circuit.isConstructive_iff_isConstructiveByLfp`). A constructive circuit is logically correct
(`Circuit.isLogicallyCorrect_of_isConstructive`), and its solutions are the assignments of derived
values (`Circuit.isSolution_iff_of_isConstructive`): the derived values form the unique solution.

The converse fails. `Circuit.hamlet` (`X = X or not X`) has the unique solution `X = 1`
(`Circuit.hamlet_isSolution_iff`) but is not constructive (`Circuit.not_isConstructive_hamlet`),
and `Circuit.strange` (`X = X`, `Y = X and not Y`) has the unique solution `X = Y = 0`
(`Circuit.strange_isSolution_iff`) but is not constructive (`Circuit.not_isConstructive_strange`).
Cycles as such are allowed: in the cyclic `Circuit.goodCycle1` both variables get the value `0`
for each value of the input (`Circuit.goodCycle1_derives`). The circuit
`Circuit.negationLoop` (`X = not X`) is not reactive, and `Circuit.identityLoop` (`X = X`) is not
deterministic.

With these `not` and `or`, the Scott Booleans are the truth values of Kleene's strong
three-valued logic: CSLib's `Cslib.Logic.Kleene.Value`, whose complement and join are this negation
and the parallel or, ordered by its information order `⊑`. This module uses the flat domain
`Part Bool` instead, whose order is the information order, so that `ContinuousHom.lfp` applies.

## References

* The ATLAS roadmap page *Constructive circuits versus logical correctness*, which cites works of
  G. Berry (not read; unverified), of T. R. Shiple, G. Berry and H. Touati (not read; unverified),
  and of T. R. Shiple (not read; unverified).
-/

public section

namespace Cslib.Languages.Synchronous

open OmegaCompletePartialOrder

variable {ι ν : Type*}

/-- **Expressions of a Boolean circuit.** Over input names in a type $\iota$ and variables in a
type $\nu$, an expression is an input name, a variable, the negation $\mathtt{not}\,e$ of an
expression $e$, or the disjunction $e \mathbin{\mathtt{or}} e'$ of two expressions $e$ and $e'$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
inductive CircuitExpr (ι ν : Type*) where
  /-- An input name. -/
  | input (i : ι)
  /-- A variable. -/
  | var (x : ν)
  /-- The negation $\mathtt{not}\,e$. -/
  | not (e : CircuitExpr ι ν)
  /-- The disjunction $e \mathbin{\mathtt{or}} e'$. -/
  | or (e e' : CircuitExpr ι ν)

namespace CircuitExpr

/-- **Conjunction in a circuit expression**: $e \mathbin{\mathtt{and}} e'$ abbreviates
$\mathtt{not}(\mathtt{not}\,e \mathbin{\mathtt{or}} \mathtt{not}\,e')$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def and (e e' : CircuitExpr ι ν) : CircuitExpr ι ν := not (or (not e) (not e'))

/-- **Boolean value of a circuit expression.** For an input assignment $I$ and an assignment
$\sigma$ of Booleans to the variables, an input name has its value under $I$, a variable its value
under $\sigma$, and $\mathtt{not}$ and $\mathtt{or}$ are Boolean negation and disjunction.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def eval (I : ι → Bool) (σ : ν → Bool) : CircuitExpr ι ν → Bool
  | input i => I i
  | var x => σ x
  | not e => !e.eval I σ
  | or e e' => e.eval I σ || e'.eval I σ

/-- **Conjunction, unfolded.** The conjunction $e \mathbin{\mathtt{and}} e'$ is the expression
$\mathtt{not}(\mathtt{not}\,e \mathbin{\mathtt{or}} \mathtt{not}\,e')$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `CircuitExpr.and` unfolded. -/
theorem and_def (e e' : CircuitExpr ι ν) : e.and e' = not (or (not e) (not e')) := by
  simp only [CircuitExpr.and]

/-- **Value of an input name.** For an input assignment $I$ and an assignment $\sigma$ of Booleans
to the variables, an input name $i$ has the value $I(i)$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of `CircuitExpr.eval`.
-/
@[simp] theorem eval_input (I : ι → Bool) (σ : ν → Bool) (i : ι) :
    (input i : CircuitExpr ι ν).eval I σ = I i := by simp only [CircuitExpr.eval]

/-- **Value of a variable.** For an input assignment $I$ and an assignment $\sigma$ of Booleans to
the variables, a variable $X$ has the value $\sigma(X)$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of `CircuitExpr.eval`.
-/
@[simp] theorem eval_var (I : ι → Bool) (σ : ν → Bool) (x : ν) :
    (var x : CircuitExpr ι ν).eval I σ = σ x := by simp only [CircuitExpr.eval]

/-- **Value of a negation.** For an input assignment $I$ and an assignment $\sigma$ of Booleans to
the variables, the value of $\mathtt{not}\,e$ is the negation of the value of $e$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of `CircuitExpr.eval`.
-/
@[simp] theorem eval_not (I : ι → Bool) (σ : ν → Bool) (e : CircuitExpr ι ν) :
    (not e).eval I σ = !e.eval I σ := by simp only [CircuitExpr.eval]

/-- **Value of a disjunction.** For an input assignment $I$ and an assignment $\sigma$ of Booleans
to the variables, the value of $e \mathbin{\mathtt{or}} e'$ is the disjunction of the values of
$e$ and $e'$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of `CircuitExpr.eval`.
-/
@[simp] theorem eval_or (I : ι → Bool) (σ : ν → Bool) (e e' : CircuitExpr ι ν) :
    (or e e').eval I σ = (e.eval I σ || e'.eval I σ) := by simp only [CircuitExpr.eval]

/-- **Value of a conjunction.** For an input assignment $I$ and an assignment $\sigma$ of Booleans
to the variables, the value of $e \mathbin{\mathtt{and}} e'$ is the conjunction of the values of
$e$ and $e'$.

Source: derived here. -/
@[simp] theorem eval_and (I : ι → Bool) (σ : ν → Bool) (e e' : CircuitExpr ι ν) :
    (e.and e').eval I σ = (e.eval I σ && e'.eval I σ) := by
  simp only [and_def, eval_not, eval_or, Bool.not_or, Bool.not_not]

end CircuitExpr

/-- **Boolean circuit.** A circuit $C$ over input names in a type $\iota$ and variables in a type
$\nu$ is a system of equations $X = C(X)$, one for each variable $X$, where the defining expression
$C(X)$ of $X$ is an expression over $\iota$ and $\nu$. Equations may be cyclic.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
abbrev Circuit (ι ν : Type*) := ν → CircuitExpr ι ν

namespace Circuit

/-- **Solution of a circuit.** An assignment $\sigma$ of Booleans to the variables is a solution of
a circuit $C$ for an input assignment $I$ when every equation $X = C(X)$ of $C$ holds: for every
variable $X$, $\sigma(X)$ is the value of $C(X)$ for $I$ and $\sigma$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def IsSolution (C : Circuit ι ν) (I : ι → Bool) (σ : ν → Bool) : Prop :=
  ∀ x, σ x = (C x).eval I σ

/-- **Solutions, unfolded.** An assignment $\sigma$ of Booleans to the variables is a solution of a
circuit $C$ for an input assignment $I$ if and only if, for every variable $X$, $\sigma(X)$ is the
value of $C(X)$ for $I$ and $\sigma$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.IsSolution` unfolded. -/
theorem isSolution_iff (C : Circuit ι ν) (I : ι → Bool) (σ : ν → Bool) :
    C.IsSolution I σ ↔ ∀ x, σ x = (C x).eval I σ := Iff.rfl

/-- **Reactive circuit.** A circuit $C$ is reactive for an input assignment $I$ if its equations
have a Boolean solution.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def IsReactive (C : Circuit ι ν) (I : ι → Bool) : Prop :=
  ∃ σ, C.IsSolution I σ

/-- **Reactivity, unfolded.** A circuit $C$ is reactive for an input assignment $I$ if and only if
some assignment of Booleans to the variables is a solution of $C$ for $I$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.IsReactive` unfolded. -/
theorem isReactive_iff (C : Circuit ι ν) (I : ι → Bool) :
    C.IsReactive I ↔ ∃ σ, C.IsSolution I σ := Iff.rfl

/-- **Deterministic circuit.** A circuit $C$ is deterministic for an input assignment $I$ if its
equations have at most one Boolean solution.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def IsDeterministic (C : Circuit ι ν) (I : ι → Bool) : Prop :=
  ∀ σ τ, C.IsSolution I σ → C.IsSolution I τ → σ = τ

/-- **Determinism, unfolded.** A circuit $C$ is deterministic for an input assignment $I$ if and
only if any two solutions of $C$ for $I$ are equal.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.IsDeterministic`
unfolded. -/
theorem isDeterministic_iff (C : Circuit ι ν) (I : ι → Bool) :
    C.IsDeterministic I ↔ ∀ σ τ, C.IsSolution I σ → C.IsSolution I τ → σ = τ := Iff.rfl

/-- **Logically correct circuit.** A circuit $C$ is logically correct for an input assignment $I$
if its equations have exactly one Boolean solution.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple, G. Berry and H. Touati
(not read; unverified). -/
def IsLogicallyCorrect (C : Circuit ι ν) (I : ι → Bool) : Prop :=
  ∃! σ, C.IsSolution I σ

/-- **Logical correctness, unfolded.** A circuit $C$ is logically correct for an input assignment
$I$ if and only if exactly one assignment of Booleans to the variables is a solution of $C$ for $I$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.IsLogicallyCorrect`
unfolded. -/
theorem isLogicallyCorrect_iff_existsUnique (C : Circuit ι ν) (I : ι → Bool) :
    C.IsLogicallyCorrect I ↔ ∃! σ, C.IsSolution I σ := Iff.rfl

/-- **Logical correctness is reactivity and determinism.** A circuit is logically correct for an
input assignment if and only if it is reactive and deterministic for it.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem isLogicallyCorrect_iff (C : Circuit ι ν) (I : ι → Bool) :
    C.IsLogicallyCorrect I ↔ C.IsReactive I ∧ C.IsDeterministic I :=
  ⟨fun ⟨σ, hσ, h⟩ => ⟨⟨σ, hσ⟩, fun τ ρ hτ hρ => (h τ hτ).trans (h ρ hρ).symm⟩,
    fun ⟨⟨σ, hσ⟩, h⟩ => ⟨σ, hσ, fun τ hτ => h τ σ hτ hσ⟩⟩

/-- **Derivations in a circuit.** For a circuit $C$ and an input assignment $I$, the derivation
rules give expressions Boolean values: an input name has its value under $I$; a variable $X$ has
value $b$ if its defining expression $C(X)$ does; $\mathtt{not}\,e$ has value $\bar b$ if $e$ has
value $b$; and $e \mathbin{\mathtt{or}} e'$ has value $1$ if $e$ or $e'$ has value $1$, and value
$0$ if both have value $0$. An expression gets the value $b$ when finitely many applications of the
rules give it $b$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
inductive Derives (C : Circuit ι ν) (I : ι → Bool) : CircuitExpr ι ν → Bool → Prop
  /-- An input name has its value under $I$. -/
  | input (i : ι) : Derives C I (.input i) (I i)
  /-- A variable has the value of its defining expression. -/
  | var {x : ν} {b : Bool} : Derives C I (C x) b → Derives C I (.var x) b
  /-- Negation flips a derived value. -/
  | not {e : CircuitExpr ι ν} {b : Bool} : Derives C I e b → Derives C I (.not e) (!b)
  /-- A disjunction has value $1$ if its left side does. -/
  | or_left {e e' : CircuitExpr ι ν} : Derives C I e true → Derives C I (.or e e') true
  /-- A disjunction has value $1$ if its right side does. -/
  | or_right {e e' : CircuitExpr ι ν} : Derives C I e' true → Derives C I (.or e e') true
  /-- A disjunction has value $0$ if both sides do. -/
  | or_false {e e' : CircuitExpr ι ν} :
      Derives C I e false → Derives C I e' false → Derives C I (.or e e') false

/-- **Constructive circuit.** A circuit $C$ is constructive for an input assignment $I$ if every
variable gets a Boolean value by the derivation rules: an input name has its value under $I$; a
variable $X$ has value $b$ if its defining expression $C(X)$ does; $\mathtt{not}\,e$ has value
$\bar b$ if $e$ has value $b$; and $e \mathbin{\mathtt{or}} e'$ has value $1$ if $e$ or $e'$ has
value $1$, and value $0$ if both have value $0$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def IsConstructive (C : Circuit ι ν) (I : ι → Bool) : Prop :=
  ∀ x, ∃ b, C.Derives I (.var x) b

/-- **Constructiveness, unfolded.** A circuit $C$ is constructive for an input assignment $I$ if and
only if every variable $X$ gets some Boolean value $b$ by the derivation rules (`Circuit.Derives`).

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.IsConstructive` unfolded.
-/
theorem isConstructive_iff (C : Circuit ι ν) (I : ι → Bool) :
    C.IsConstructive I ↔ ∀ x, ∃ b, C.Derives I (.var x) b := Iff.rfl

section Derives

variable {C : Circuit ι ν} {I : ι → Bool}

/-- **Derived values are unique.** For a circuit $C$ and an input assignment $I$, an expression
gets at most one Boolean value by the derivation rules: if it gets the values $b$ and $b'$, then
$b = b'$.

Source: derived here. -/
theorem Derives.unique {e : CircuitExpr ι ν} {b b' : Bool} (h : C.Derives I e b)
    (h' : C.Derives I e b') : b = b' := by
  induction h generalizing b' with
  | input i => cases h'; rfl
  | var _ ih => cases h' with | var h' => exact ih h'
  | not _ ih => cases h' with | not h' => rw [ih h']
  | or_left _ ih =>
    cases h' with
    | or_left _ => rfl
    | or_right _ => rfl
    | or_false h' _ => exact ih h'
  | or_right _ ih =>
    cases h' with
    | or_left _ => rfl
    | or_right _ => rfl
    | or_false _ h' => exact ih h'
  | or_false _ _ ih₁ ih₂ =>
    cases h' with
    | or_left h' => exact ih₁ h'
    | or_right h' => exact ih₂ h'
    | or_false _ _ => rfl

/-- Derived values are the values under any assignment that gives each variable its derived
value. -/
private theorem Derives.eval_eq {σ : ν → Bool} (hσ : ∀ x b, C.Derives I (.var x) b → σ x = b)
    {e : CircuitExpr ι ν} {b : Bool} (h : C.Derives I e b) : e.eval I σ = b := by
  induction h with
  | input i => rfl
  | var h _ => exact hσ _ _ (.var h)
  | not _ ih => simp [CircuitExpr.eval, ih]
  | or_left _ ih => simp [CircuitExpr.eval, ih]
  | or_right _ ih => simp [CircuitExpr.eval, ih]
  | or_false _ _ ih₁ ih₂ => simp [CircuitExpr.eval, ih₁, ih₂]

/-- Derived values are the values under every Boolean solution. -/
private theorem Derives.eval_eq_of_isSolution {σ : ν → Bool} (hσ : C.IsSolution I σ)
    {e : CircuitExpr ι ν} {b : Bool} (h : C.Derives I e b) : e.eval I σ = b := by
  induction h with
  | input i => rfl
  | var _ ih => exact (hσ _).trans ih
  | not _ ih => simp [CircuitExpr.eval, ih]
  | or_left _ ih => simp [CircuitExpr.eval, ih]
  | or_right _ ih => simp [CircuitExpr.eval, ih]
  | or_false _ _ ih₁ ih₂ => simp [CircuitExpr.eval, ih₁, ih₂]

end Derives

/-- **Constructiveness implies logical correctness.** If a circuit $C$ is constructive for an input
assignment $I$, then its equations have exactly one Boolean solution.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem isLogicallyCorrect_of_isConstructive {C : Circuit ι ν} {I : ι → Bool}
    (h : C.IsConstructive I) : C.IsLogicallyCorrect I := by
  choose σ hσ using h
  have hd : ∀ x b, C.Derives I (.var x) b → σ x = b := fun x b hb => (hσ x).unique hb
  refine ⟨σ, fun x => ?_, fun τ hτ => funext fun x => ?_⟩
  · cases hσ x with | var h => exact (Derives.eval_eq hd h).symm
  · exact Derives.eval_eq_of_isSolution hτ (hσ x)

/-- **The solutions of a constructive circuit are its derived values.** If a circuit $C$ is
constructive for an input assignment $I$, then an assignment $\sigma$ of Booleans to the variables
is a solution of $C$ for $I$ if and only if every variable $X$ gets the value $\sigma(X)$ by the
derivation rules.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem isSolution_iff_of_isConstructive {C : Circuit ι ν} {I : ι → Bool}
    (h : C.IsConstructive I) (σ : ν → Bool) :
    C.IsSolution I σ ↔ ∀ x, C.Derives I (.var x) (σ x) := by
  constructor
  · intro hσ x
    obtain ⟨b, hb⟩ := h x
    have hx : σ x = b := Derives.eval_eq_of_isSolution hσ hb
    rw [hx]
    exact hb
  · intro hd x
    cases hd x with
    | var hx => exact (Derives.eval_eq (fun y b hb => (hd y).unique hb) hx).symm

end Circuit

/-! ### Constructiveness by rewriting -/

/-- **Terms of constant folding.** Over input names in a type $\iota$ and variables in a type
$\nu$, a term is a constant $0$ or $1$, an input name, a variable, or the negation
$\mathtt{not}\,t$ or disjunction $t \mathbin{\mathtt{or}} t'$ of terms: the expressions of a
circuit together with the two constants.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
inductive CircuitTerm (ι ν : Type*) where
  /-- The constant $0$ (false) or $1$ (true). -/
  | const (b : Bool)
  /-- An input name. -/
  | input (i : ι)
  /-- A variable. -/
  | var (x : ν)
  /-- The negation $\mathtt{not}\,t$. -/
  | not (t : CircuitTerm ι ν)
  /-- The disjunction $t \mathbin{\mathtt{or}} t'$. -/
  | or (t t' : CircuitTerm ι ν)

/-- **A circuit expression as a term**: the same expression, read as a term of constant folding.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def CircuitExpr.toTerm : CircuitExpr ι ν → CircuitTerm ι ν
  | .input i => .input i
  | .var x => .var x
  | .not e => .not e.toTerm
  | .or e e' => .or e.toTerm e'.toTerm

/-- **An input name as a term** is the term input name.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.toTerm`. -/
@[simp] theorem CircuitExpr.toTerm_input (i : ι) :
    (CircuitExpr.input i : CircuitExpr ι ν).toTerm = .input i := by simp only [CircuitExpr.toTerm]

/-- **A variable as a term** is the term variable.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.toTerm`. -/
@[simp] theorem CircuitExpr.toTerm_var (x : ν) :
    (CircuitExpr.var x : CircuitExpr ι ν).toTerm = .var x := by simp only [CircuitExpr.toTerm]

/-- **A negation as a term** is the negation of the term of its argument.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.toTerm`. -/
@[simp] theorem CircuitExpr.toTerm_not (e : CircuitExpr ι ν) :
    (CircuitExpr.not e).toTerm = .not e.toTerm := by simp only [CircuitExpr.toTerm]

/-- **A disjunction as a term** is the disjunction of the terms of its arguments.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.toTerm`. -/
@[simp] theorem CircuitExpr.toTerm_or (e e' : CircuitExpr ι ν) :
    (CircuitExpr.or e e').toTerm = .or e.toTerm e'.toTerm := by simp only [CircuitExpr.toTerm]

namespace Circuit

/-- **Rewriting steps in a circuit.** Terms are the expressions of a circuit together with the
constants $0$ and $1$. For a circuit $C$ and an input assignment $I$, a term $t$ rewrites to a term
$t'$ in one step if $t'$ arises from $t$ by rewriting one subterm, anywhere inside $t$ ($t$ itself
included): an input name to its value under $I$; a variable $X$ to its defining expression $C(X)$
(the oriented equation $X \to C(X)$); or by constant folding, $\mathtt{not}\,0 \to 1$,
$\mathtt{not}\,1 \to 0$, $1 \mathbin{\mathtt{or}} u \to 1$, $u \mathbin{\mathtt{or}} 1 \to 1$ and
$0 \mathbin{\mathtt{or}} 0 \to 0$ for every term $u$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); the step from an input name to its value under $I$ is added
here. -/
inductive RewriteStep (C : Circuit ι ν) (I : ι → Bool) : CircuitTerm ι ν → CircuitTerm ι ν → Prop
  /-- An input name rewrites to its value under $I$. -/
  | input (i : ι) : RewriteStep C I (.input i) (.const (I i))
  /-- A variable rewrites to its defining expression. -/
  | var (x : ν) : RewriteStep C I (.var x) (C x).toTerm
  /-- $\mathtt{not}\,0 \to 1$. -/
  | not_false : RewriteStep C I (.not (.const false)) (.const true)
  /-- $\mathtt{not}\,1 \to 0$. -/
  | not_true : RewriteStep C I (.not (.const true)) (.const false)
  /-- $1 \mathbin{\mathtt{or}} t \to 1$. -/
  | or_true_left (t : CircuitTerm ι ν) : RewriteStep C I (.or (.const true) t) (.const true)
  /-- $t \mathbin{\mathtt{or}} 1 \to 1$. -/
  | or_true_right (t : CircuitTerm ι ν) : RewriteStep C I (.or t (.const true)) (.const true)
  /-- $0 \mathbin{\mathtt{or}} 0 \to 0$. -/
  | or_false : RewriteStep C I (.or (.const false) (.const false)) (.const false)
  /-- A step under a negation. -/
  | not_congr {t t' : CircuitTerm ι ν} : RewriteStep C I t t' → RewriteStep C I (.not t) (.not t')
  /-- A step in the left side of a disjunction. -/
  | or_congr_left {t t' u : CircuitTerm ι ν} :
      RewriteStep C I t t' → RewriteStep C I (.or t u) (.or t' u)
  /-- A step in the right side of a disjunction. -/
  | or_congr_right {t u u' : CircuitTerm ι ν} :
      RewriteStep C I u u' → RewriteStep C I (.or t u) (.or t u')

/-- **Constructive circuit, by rewriting.** Terms are the expressions of a circuit together with
the constants $0$ and $1$. A circuit $C$ is constructive by rewriting for an input assignment $I$
if every variable rewrites to a constant in finitely many steps, each rewriting one subterm of the
current term, anywhere inside it: an input name to its value under $I$; a variable $X$ to its
defining expression $C(X)$ (the oriented equations); or by the constant-folding rules
$\mathtt{not}\,0 \to 1$, $\mathtt{not}\,1 \to 0$, $1 \mathbin{\mathtt{or}} u \to 1$,
$u \mathbin{\mathtt{or}} 1 \to 1$ and $0 \mathbin{\mathtt{or}} 0 \to 0$ for every term $u$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def IsConstructiveByRewriting (C : Circuit ι ν) (I : ι → Bool) : Prop :=
  ∀ x, ∃ b, Relation.ReflTransGen (C.RewriteStep I) (.var x) (.const b)

/-- **Constructiveness by rewriting, unfolded.** A circuit $C$ is constructive by rewriting for an
input assignment $I$ if and only if every variable $X$ rewrites to some constant $b$ in finitely
many steps of `Circuit.RewriteStep`.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of
`Circuit.IsConstructiveByRewriting` unfolded. -/
theorem isConstructiveByRewriting_iff (C : Circuit ι ν) (I : ι → Bool) :
    C.IsConstructiveByRewriting I ↔
      ∀ x, ∃ b, Relation.ReflTransGen (C.RewriteStep I) (.var x) (.const b) := Iff.rfl

/-- The derivation rules on terms, with a constant having its own value. -/
private inductive TermDerives (C : Circuit ι ν) (I : ι → Bool) : CircuitTerm ι ν → Bool → Prop
  | const (b : Bool) : TermDerives C I (.const b) b
  | input (i : ι) : TermDerives C I (.input i) (I i)
  | var {x : ν} {b : Bool} : TermDerives C I (C x).toTerm b → TermDerives C I (.var x) b
  | not {t : CircuitTerm ι ν} {b : Bool} : TermDerives C I t b → TermDerives C I (.not t) (!b)
  | or_left {t t' : CircuitTerm ι ν} : TermDerives C I t true → TermDerives C I (.or t t') true
  | or_right {t t' : CircuitTerm ι ν} : TermDerives C I t' true → TermDerives C I (.or t t') true
  | or_false {t t' : CircuitTerm ι ν} :
      TermDerives C I t false → TermDerives C I t' false → TermDerives C I (.or t t') false

section Rewriting

variable {C : Circuit ι ν} {I : ι → Bool}

private theorem termDerives_toTerm {e : CircuitExpr ι ν} {b : Bool} (h : C.Derives I e b) :
    TermDerives C I e.toTerm b := by
  induction h with
  | input i => exact .input i
  | var _ ih => exact .var ih
  | not _ ih => exact .not ih
  | or_left _ ih => exact .or_left ih
  | or_right _ ih => exact .or_right ih
  | or_false _ _ ih₁ ih₂ => exact .or_false ih₁ ih₂

private theorem derives_of_termDerives {t : CircuitTerm ι ν} {b : Bool}
    (h : TermDerives C I t b) : ∀ e : CircuitExpr ι ν, e.toTerm = t → C.Derives I e b := by
  induction h with
  | const b => intro e he; cases e <;> cases he
  | input i => intro e he; cases e <;> cases he; exact .input i
  | var _ ih => intro e he; cases e <;> cases he; exact .var (ih _ rfl)
  | not _ ih => intro e he; cases e <;> cases he; exact .not (ih _ rfl)
  | or_left _ ih => intro e he; cases e <;> cases he; exact .or_left (ih _ rfl)
  | or_right _ ih => intro e he; cases e <;> cases he; exact .or_right (ih _ rfl)
  | or_false _ _ ih₁ ih₂ =>
    intro e he; cases e <;> cases he; exact .or_false (ih₁ _ rfl) (ih₂ _ rfl)

/-- A rewriting step preserves derived values backwards. -/
private theorem termDerives_of_rewriteStep {t t' : CircuitTerm ι ν} (hs : C.RewriteStep I t t') :
    ∀ {b : Bool}, TermDerives C I t' b → TermDerives C I t b := by
  induction hs with
  | input i => intro b h; cases h; exact .input i
  | var x => intro b h; exact .var h
  | not_false => intro b h; cases h; exact .not (.const false)
  | not_true => intro b h; cases h; exact .not (.const true)
  | or_true_left t => intro b h; cases h; exact .or_left (.const true)
  | or_true_right t => intro b h; cases h; exact .or_right (.const true)
  | or_false => intro b h; cases h; exact .or_false (.const false) (.const false)
  | not_congr _ ih => intro b h; cases h with | not h => exact .not (ih h)
  | or_congr_left _ ih =>
    intro b h
    cases h with
    | or_left h => exact .or_left (ih h)
    | or_right h => exact .or_right h
    | or_false h h' => exact .or_false (ih h) h'
  | or_congr_right _ ih =>
    intro b h
    cases h with
    | or_left h => exact .or_left h
    | or_right h => exact .or_right (ih h)
    | or_false h h' => exact .or_false h (ih h')

/-- A derivation gives a rewriting of the expression to its derived value. -/
private theorem reflTransGen_of_derives {e : CircuitExpr ι ν} {b : Bool} (h : C.Derives I e b) :
    Relation.ReflTransGen (C.RewriteStep I) e.toTerm (.const b) := by
  induction h with
  | input i => exact .single (.input i)
  | var _ ih => exact .head (.var _) ih
  | @not e b _ ih =>
    refine (ih.lift CircuitTerm.not fun _ _ => RewriteStep.not_congr).tail ?_
    cases b
    · exact .not_false
    · exact .not_true
  | @or_left e e' _ ih =>
    exact (ih.lift (fun t => CircuitTerm.or t e'.toTerm) fun _ _ => RewriteStep.or_congr_left).tail
      (.or_true_left _)
  | @or_right e e' _ ih =>
    exact (ih.lift (fun t => CircuitTerm.or e.toTerm t) fun _ _ => RewriteStep.or_congr_right).tail
      (.or_true_right _)
  | @or_false e e' _ _ ih₁ ih₂ =>
    have h₁ := ih₁.lift (fun t => CircuitTerm.or t e'.toTerm) fun _ _ => RewriteStep.or_congr_left
    have h₂ := ih₂.lift (fun t => CircuitTerm.or (.const false) t) fun _ _ =>
      RewriteStep.or_congr_right
    exact (h₁.trans h₂).tail .or_false

/-- A term that rewrites to a constant gets that constant's value. -/
private theorem termDerives_of_reflTransGen {t : CircuitTerm ι ν} {b : Bool}
    (h : Relation.ReflTransGen (C.RewriteStep I) t (.const b)) : TermDerives C I t b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .const b
  | head hs _ ih => exact termDerives_of_rewriteStep hs ih

/-- **A variable's derived value is the constant it rewrites to.** For a circuit $C$, an input
assignment $I$, a variable $X$ and a Boolean $b$, the derivation rules give $X$ the value $b$ if
and only if $X$ rewrites to the constant $b$ in finitely many rewriting steps: input names to their
values under $I$, the oriented equations $Y \to C(Y)$ and constant folding, each step anywhere
inside a term.

Source: derived here. -/
theorem derives_var_iff_reflTransGen {x : ν} {b : Bool} :
    C.Derives I (.var x) b ↔ Relation.ReflTransGen (C.RewriteStep I) (.var x) (.const b) := by
  constructor
  · intro h
    exact reflTransGen_of_derives h
  · intro h
    exact derives_of_termDerives (termDerives_of_reflTransGen h) (.var x) rfl

end Rewriting

/-- **Constructiveness by derivations and by rewriting agree.** A circuit $C$ is constructive for
an input assignment $I$, every variable getting a Boolean value by the derivation rules, if and
only if every variable rewrites to a constant in finitely many rewriting steps: input names to
their values under $I$, the oriented equations and constant folding, each step anywhere inside a
term.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem isConstructive_iff_isConstructiveByRewriting (C : Circuit ι ν) (I : ι → Bool) :
    C.IsConstructive I ↔ C.IsConstructiveByRewriting I :=
  forall_congr' fun _ => exists_congr fun _ => derives_var_iff_reflTransGen

end Circuit

/-! ### Constructiveness by least fixed points -/

/-- **Negation of Scott Booleans.** On the Scott Booleans $\{\bot, 0, 1\}$, ordered by information
($\bot$ below $0$ and below $1$; $0$ and $1$ incomparable), negation sends $0$ to $1$, $1$ to $0$
and $\bot$ to $\bot$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def scottNot (x : Part Bool) : Part Bool := x.map (!·)

/-- **Negation of Scott Booleans, unfolded.** The negation of a Scott Boolean $x$ is the image of
$x$ under Boolean negation (`Part.map`).

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `scottNot` unfolded. -/
theorem scottNot_def (x : Part Bool) : scottNot x = x.map (!·) := by simp only [scottNot]

open Classical in
/-- **Parallel or of Scott Booleans.** On the Scott Booleans $\{\bot, 0, 1\}$, ordered by
information ($\bot$ below $0$ and below $1$; $0$ and $1$ incomparable), the parallel or has
$1 \mathbin{\mathtt{or}} x = x \mathbin{\mathtt{or}} 1 = 1$ for every $x$ and
$0 \mathbin{\mathtt{or}} 0 = 0$, and is $\bot$ on the remaining pairs $(0, \bot)$, $(\bot, 0)$ and
$(\bot, \bot)$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple (not read; unverified). -/
noncomputable def scottOr (x y : Part Bool) : Part Bool :=
  if true ∈ x ∨ true ∈ y then Part.some true
  else if false ∈ x ∧ false ∈ y then Part.some false else Part.none

open Classical in
/-- **Parallel or of Scott Booleans, unfolded.** The parallel or of Scott Booleans $x$ and $y$ is
$1$ if $1 \in x$ or $1 \in y$; otherwise it is $0$ if $0 \in x$ and $0 \in y$; otherwise it is
$\bot$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `scottOr` unfolded. -/
theorem scottOr_def (x y : Part Bool) :
    scottOr x y = if true ∈ x ∨ true ∈ y then Part.some true
      else if false ∈ x ∧ false ∈ y then Part.some false else Part.none := by simp only [scottOr]

/-- **Negation of a Boolean Scott value.** For a Boolean $b$, the negation of the Scott Boolean $b$
is the Scott Boolean $\lnot b$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, a corollary of Mathlib's `Part.map_some`. -/
@[simp]
theorem scottNot_some (b : Bool) : scottNot (Part.some b) = Part.some (!b) :=
  Part.map_some _ _

/-- **Negation keeps $\bot$.** The negation of the Scott Boolean $\bot$ is $\bot$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, a corollary of Mathlib's `Part.map_none`. -/
@[simp]
theorem scottNot_none : scottNot Part.none = Part.none := Part.map_none _

@[simp] theorem scottOr_true_left (y : Part Bool) :
    scottOr (Part.some true) y = Part.some true := by
  simp [scottOr]

@[simp] theorem scottOr_true_right (x : Part Bool) :
    scottOr x (Part.some true) = Part.some true := by
  simp [scottOr]

@[simp] theorem scottOr_false_false :
    scottOr (Part.some false) (Part.some false) = Part.some false := by
  simp [scottOr]

@[simp] theorem scottOr_false_none : scottOr (Part.some false) Part.none = Part.none := by
  simp [scottOr, Part.notMem_none]

@[simp] theorem scottOr_none_false : scottOr Part.none (Part.some false) = Part.none := by
  simp [scottOr, Part.notMem_none]

@[simp] theorem scottOr_none_none : scottOr Part.none Part.none = Part.none := by
  simp [scottOr, Part.notMem_none]

/-- **Negation of Scott Booleans lies below every function satisfying the constant-folding
equations.** For every function $f$ on the Scott Booleans $\{\bot, 0, 1\}$ with $f(0) = 1$ and
$f(1) = 0$, monotone or not, and every Scott Boolean $x$, the negation of $x$ (which sends $0$,
$1$, $\bot$ to $1$, $0$, $\bot$) lies below $f(x)$ in the information order, where $\bot$ lies
below $0$ and below $1$, and $0$ and $1$ are incomparable.

Source: derived here. -/
theorem scottNot_le {f : Part Bool → Part Bool} (h₀ : f (Part.some false) = Part.some true)
    (h₁ : f (Part.some true) = Part.some false) (x : Part Bool) : scottNot x ≤ f x := by
  rcases Part.eq_none_or_eq_some x with rfl | ⟨b, rfl⟩
  · rw [scottNot_none]
    exact bot_le
  · cases b
    · rw [scottNot_some, h₀]
      exact le_rfl
    · rw [scottNot_some, h₁]
      exact le_rfl

/-- **The parallel or lies below every function satisfying the constant-folding equations.** For
every function $f$ of two Scott Booleans with $f(1, x) = f(x, 1) = 1$ for every Scott Boolean $x$
and $f(0, 0) = 0$, monotone or not, and all Scott Booleans $x$ and $y$, the parallel or of $x$ and
$y$ ($1$ if one of them is $1$, $0$ if both are $0$, and $\bot$ otherwise) lies below $f(x, y)$ in
the information order on $\{\bot, 0, 1\}$, where $\bot$ lies below $0$ and below $1$, and $0$ and
$1$ are incomparable.

Source: derived here. -/
theorem scottOr_le {f : Part Bool → Part Bool → Part Bool}
    (h₁ : ∀ x, f (Part.some true) x = Part.some true)
    (h₂ : ∀ x, f x (Part.some true) = Part.some true)
    (h₃ : f (Part.some false) (Part.some false) = Part.some false) (x y : Part Bool) :
    scottOr x y ≤ f x y := by
  unfold scottOr
  split_ifs with ht hf
  · rcases ht with ht | ht
    · rw [Part.eq_some_iff.mpr ht, h₁]
    · rw [Part.eq_some_iff.mpr ht, h₂]
  · rw [Part.eq_some_iff.mpr hf.1, Part.eq_some_iff.mpr hf.2, h₃]
  · exact bot_le

/-- **Negation of Scott Booleans is monotone** for the information order on the Scott Booleans
$\{\bot, 0, 1\}$, where $\bot$ lies below $0$ and below $1$, and $0$ and $1$ are incomparable;
negation sends $0$, $1$, $\bot$ to $1$, $0$, $\bot$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, a corollary of Mathlib's `Monotone.partMap`. -/
theorem monotone_scottNot : Monotone scottNot := monotone_id.partMap

/-- The parallel or is monotone in each argument. -/
private theorem scottOr_mono {x x' y y' : Part Bool} (hx : x ≤ x') (hy : y ≤ y') :
    scottOr x y ≤ scottOr x' y' := by
  intro b hb
  unfold scottOr at hb ⊢
  split_ifs at hb with ht hf
  · rw [Part.mem_some_iff.mp hb, ite_eq_left (ht.imp (hx _) (hy _))]
    exact Part.mem_some _
  · have hf' : false ∈ x' ∧ false ∈ y' := ⟨hx _ hf.1, hy _ hf.2⟩
    have ht' : ¬(true ∈ x' ∨ true ∈ y') := by
      rintro (h | h)
      · exact absurd (Part.mem_unique h hf'.1) (by decide)
      · exact absurd (Part.mem_unique h hf'.2) (by decide)
    rw [Part.mem_some_iff.mp hb, ite_eq_right ht', ite_eq_left hf']
    exact Part.mem_some _
  · exact absurd hb (Part.notMem_none _)

/-- **The parallel or of Scott Booleans is monotone** for the information order on the Scott
Booleans $\{\bot, 0, 1\}$, where $\bot$ lies below $0$ and below $1$, and $0$ and $1$ are
incomparable, taken componentwise on pairs; the parallel or is $1$ if one of its arguments is $1$,
$0$ if both are $0$, and $\bot$ otherwise.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple (not read; unverified). -/
theorem monotone_scottOr : Monotone fun p : Part Bool × Part Bool => scottOr p.1 p.2 :=
  fun _ _ h => scottOr_mono h.1 h.2

/-- **Negation of Scott Booleans is the least monotone function satisfying the constant-folding
equations.** Consider the functions $f$ on the Scott Booleans $\{\bot, 0, 1\}$ that are monotone
for the information order ($\bot$ below $0$ and below $1$; $0$ and $1$ incomparable) and satisfy
$f(0) = 1$ and $f(1) = 0$. Negation, which sends $0$, $1$, $\bot$ to $1$, $0$, $\bot$, is one of
them and lies below each of them in the pointwise information order.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem isLeast_scottNot :
    IsLeast {f : Part Bool → Part Bool | Monotone f ∧ f (Part.some false) = Part.some true ∧
      f (Part.some true) = Part.some false} scottNot := by
  refine ⟨⟨monotone_scottNot, scottNot_some false, scottNot_some true⟩, ?_⟩
  rintro f ⟨-, h₀, h₁⟩ x
  exact scottNot_le h₀ h₁ x

/-- **The parallel or is the least monotone function satisfying the constant-folding equations.**
Consider the functions $f$ of two Scott Booleans that are monotone for the information order on
$\{\bot, 0, 1\}$ ($\bot$ below $0$ and below $1$; $0$ and $1$ incomparable), taken componentwise on
pairs, and satisfy $f(1, x) = f(x, 1) = 1$ for every Scott Boolean $x$ and $f(0, 0) = 0$. The
parallel or, which is $1$ if one of its arguments is $1$, $0$ if both are $0$, and $\bot$
otherwise, is one of them and lies below each of them in the pointwise information order.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem isLeast_scottOr :
    IsLeast {f : Part Bool → Part Bool → Part Bool |
      Monotone (fun p : Part Bool × Part Bool => f p.1 p.2) ∧
        (∀ x, f (Part.some true) x = Part.some true) ∧
        (∀ x, f x (Part.some true) = Part.some true) ∧
        f (Part.some false) (Part.some false) = Part.some false} scottOr := by
  refine ⟨⟨monotone_scottOr, scottOr_true_left, scottOr_true_right, scottOr_false_false⟩, ?_⟩
  rintro f ⟨-, h₁, h₂, h₃⟩ x y
  exact scottOr_le h₁ h₂ h₃ x y

/-- The parallel or as a Scott-continuous map of two arguments. -/
private noncomputable def scottOrHom : Part Bool →𝒄 (Part Bool →𝒄 Part Bool) :=
  ContinuousHom.ofFun
    (fun x => ContinuousHom.ofFun (scottOr x)
      (flat_ωScottContinuous fun _ _ h => scottOr_mono le_rfl h))
    (ContinuousHom.ωScottContinuous_of_apply fun _ =>
      flat_ωScottContinuous fun _ _ h => scottOr_mono h le_rfl)

/-- **Scott-Boolean value of a circuit expression.** Let the Scott Booleans be $\{\bot, 0, 1\}$,
ordered by information: $\bot$ lies below $0$ and below $1$, and $0$ and $1$ are incomparable. For
an input assignment $I$ and an assignment $\sigma$ of Scott Booleans to the variables, an input name
has its value under $I$, a variable $X$ the value $\sigma(X)$, $\mathtt{not}$ sends $0$, $1$,
$\bot$ to $1$, $0$, $\bot$, and $\mathtt{or}$ is the parallel or: $1$ if one of its arguments is
$1$, $0$ if both are $0$, and $\bot$ otherwise.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
noncomputable def CircuitExpr.evalScott (I : ι → Bool) (σ : ν → Part Bool) :
    CircuitExpr ι ν → Part Bool
  | .input i => Part.some (I i)
  | .var x => σ x
  | .not e => scottNot (e.evalScott I σ)
  | .or e e' => scottOr (e.evalScott I σ) (e'.evalScott I σ)

/-- **Scott-Boolean value of an input name.** For an input assignment $I$ and an assignment
$\sigma$ of Scott Booleans to the variables, an input name $i$ has the value $I(i)$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.evalScott`. -/
@[simp] theorem CircuitExpr.evalScott_input (I : ι → Bool) (σ : ν → Part Bool) (i : ι) :
    (CircuitExpr.input i : CircuitExpr ι ν).evalScott I σ = Part.some (I i) := by
  simp only [CircuitExpr.evalScott]

/-- **Scott-Boolean value of a variable.** For an input assignment $I$ and an assignment $\sigma$
of Scott Booleans to the variables, a variable $X$ has the value $\sigma(X)$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.evalScott`. -/
@[simp] theorem CircuitExpr.evalScott_var (I : ι → Bool) (σ : ν → Part Bool) (x : ν) :
    (CircuitExpr.var x : CircuitExpr ι ν).evalScott I σ = σ x := by
  simp only [CircuitExpr.evalScott]

/-- **Scott-Boolean value of a negation.** For an input assignment $I$ and an assignment $\sigma$
of Scott Booleans to the variables, the value of $\mathtt{not}\,e$ is the negation of Scott
Booleans (`scottNot`) of the value of $e$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.evalScott`. -/
@[simp] theorem CircuitExpr.evalScott_not (I : ι → Bool) (σ : ν → Part Bool)
    (e : CircuitExpr ι ν) : (CircuitExpr.not e).evalScott I σ = scottNot (e.evalScott I σ) := by
  simp only [CircuitExpr.evalScott]

/-- **Scott-Boolean value of a disjunction.** For an input assignment $I$ and an assignment
$\sigma$ of Scott Booleans to the variables, the value of $e \mathbin{\mathtt{or}} e'$ is the
parallel or (`scottOr`) of the values of $e$ and $e'$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, an equation of the definition of
`CircuitExpr.evalScott`. -/
@[simp] theorem CircuitExpr.evalScott_or (I : ι → Bool) (σ : ν → Part Bool)
    (e e' : CircuitExpr ι ν) :
    (CircuitExpr.or e e').evalScott I σ = scottOr (e.evalScott I σ) (e'.evalScott I σ) := by
  simp only [CircuitExpr.evalScott]

/-- **The Scott-Boolean value of a circuit expression is Scott-continuous.** Let the Scott Booleans
be $\{\bot, 0, 1\}$, ordered by information: $\bot$ lies below $0$ and below $1$, and $0$ and $1$
are incomparable. For an input assignment $I$ and a circuit expression $e$, the value of $e$ under
an assignment $\sigma$ of Scott Booleans to the variables (an input name has its value under $I$, a
variable $X$ the value $\sigma(X)$, $\mathtt{not}$ sends $0$, $1$, $\bot$ to $1$, $0$, $\bot$, and
$\mathtt{or}$ is the parallel or) is Scott-continuous in $\sigma$ for the pointwise information
order: it is monotone and preserves suprema of increasing sequences.

Source: derived here. -/
theorem ωScottContinuous_evalScott (I : ι → Bool) (e : CircuitExpr ι ν) :
    ωScottContinuous fun σ : ν → Part Bool => e.evalScott I σ := by
  induction e with
  | input i => exact ωScottContinuous.const
  | var x => exact ωScottContinuous.apply x
  | not e ih => exact (flat_ωScottContinuous monotone_scottNot).comp ih
  | or e e' ih ih' =>
    exact ContinuousHom.ωScottContinuous_apply
      ((ContinuousHom.ωScottContinuous scottOrHom).comp ih) ih'

namespace Circuit

/-- **The map of a circuit on Scott-Boolean assignments.** Let the Scott Booleans be
$\{\bot, 0, 1\}$, ordered by information: $\bot$ lies below $0$ and below $1$, and $0$ and $1$
are incomparable. For a circuit $C$ and an input assignment $I$, the map $C_I$ sends an assignment
$\sigma$ of Scott Booleans to the variables to the assignment giving each variable $X$ the value of
its defining expression $C(X)$, where an input name has its value under $I$, a variable $Y$ the
value $\sigma(Y)$, $\mathtt{not}$ sends $0$, $1$, $\bot$ to $1$, $0$, $\bot$, and $\mathtt{or}$ is
the parallel or: $1$ if one of its arguments is $1$, $0$ if both are $0$, and $\bot$ otherwise.
The map is Scott-continuous for the pointwise information order on assignments: it is monotone and
preserves suprema of increasing sequences.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); its Scott-continuity is derived here. -/
noncomputable def scottStep (C : Circuit ι ν) (I : ι → Bool) :
    (ν → Part Bool) →𝒄 (ν → Part Bool) :=
  ContinuousHom.ofFun (fun σ x => (C x).evalScott I σ)
    (ωScottContinuous.of_apply₂ fun x =>
      ωScottContinuous_evalScott I (C x))

/-- **The map of a circuit on Scott-Boolean assignments, unfolded.** For a circuit $C$, an input
assignment $I$, an assignment $\sigma$ of Scott Booleans to the variables and a variable $X$, the
map $C_I$ gives $X$ the Scott-Boolean value of $C(X)$ for $I$ and $\sigma$
(`CircuitExpr.evalScott`).

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.scottStep` unfolded. -/
@[simp] theorem scottStep_apply (C : Circuit ι ν) (I : ι → Bool) (σ : ν → Part Bool) (x : ν) :
    C.scottStep I σ x = (C x).evalScott I σ := by rw [scottStep]; rfl

/-- **Constructive circuit, by least fixed points.** Let the Scott Booleans be $\{\bot, 0, 1\}$,
ordered by information: $\bot$ lies below $0$ and below $1$, and $0$ and $1$ are incomparable. For
a circuit $C$ and an input assignment $I$, let $C_I$ be the map on assignments $\sigma$ of Scott
Booleans to the variables that gives each variable $X$ the value of its defining expression $C(X)$,
where an input name has its value under $I$, a variable $Y$ the value $\sigma(Y)$, $\mathtt{not}$
sends $0$, $1$, $\bot$ to $1$, $0$, $\bot$, and $\mathtt{or}$ is the parallel or: $1$ if one of its
arguments is $1$, $0$ if both are $0$, and $\bot$ otherwise. The circuit $C$ is constructive by
least fixed points for $I$ if the least fixed point of $C_I$, in the pointwise information order on
assignments, gives no variable the value $\bot$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple, G. Berry and H. Touati
(not read; unverified). -/
def IsConstructiveByLfp (C : Circuit ι ν) (I : ι → Bool) : Prop :=
  ∀ x, (ContinuousHom.lfp (C.scottStep I) x).Dom

/-- **Constructiveness by least fixed points, unfolded.** A circuit $C$ is constructive by least
fixed points for an input assignment $I$ if and only if the least fixed point of the map $C_I$
(`Circuit.scottStep`) gives every variable a value other than $\bot$ (`Part.Dom`).

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.IsConstructiveByLfp`
unfolded. -/
theorem isConstructiveByLfp_iff (C : Circuit ι ν) (I : ι → Bool) :
    C.IsConstructiveByLfp I ↔ ∀ x, (ContinuousHom.lfp (C.scottStep I) x).Dom := Iff.rfl

section Lfp

variable {C : Circuit ι ν} {I : ι → Bool}

/-- A derived value is the value of the expression under the least fixed point. -/
private theorem evalScott_lfp_of_derives {e : CircuitExpr ι ν} {b : Bool} (h : C.Derives I e b) :
    e.evalScott I (ContinuousHom.lfp (C.scottStep I)) = Part.some b := by
  induction h with
  | input i => rfl
  | @var x b _ ih =>
    change ContinuousHom.lfp (C.scottStep I) x = _
    rw [← ContinuousHom.lfp_eq]
    exact ih
  | not _ ih => simp [CircuitExpr.evalScott, ih]
  | or_left _ ih => simp [CircuitExpr.evalScott, ih]
  | or_right _ ih => simp [CircuitExpr.evalScott, ih]
  | or_false _ _ ih₁ ih₂ => simp [CircuitExpr.evalScott, ih₁, ih₂]

/-- The assignment of derived values, `⊥` at the variables that get no value. -/
private noncomputable def derived (C : Circuit ι ν) (I : ι → Bool) : ν → Part Bool :=
  fun x => ⟨∃ b, C.Derives I (.var x) b, fun h => h.choose⟩

private theorem mem_derived {x : ν} {b : Bool} : b ∈ derived C I x ↔ C.Derives I (.var x) b :=
  ⟨fun ⟨h, hb⟩ => hb ▸ h.choose_spec, fun h => ⟨⟨b, h⟩, (Exists.choose_spec ⟨b, h⟩).unique h⟩⟩

/-- A value of an expression under the assignment of derived values is derived. -/
private theorem derives_of_mem_evalScott {e : CircuitExpr ι ν} {b : Bool}
    (h : b ∈ e.evalScott I (derived C I)) : C.Derives I e b := by
  induction e generalizing b with
  | input i => rw [Part.mem_some_iff.mp h]; exact .input i
  | var x => exact mem_derived.mp h
  | not e ih =>
    obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff _).mp h
    exact .not (ih ha)
  | or e e' ih ih' =>
    simp only [CircuitExpr.evalScott, scottOr] at h
    split_ifs at h with ht hf
    · rw [Part.mem_some_iff.mp h]
      rcases ht with ht | ht
      · exact .or_left (ih ht)
      · exact .or_right (ih' ht)
    · rw [Part.mem_some_iff.mp h]
      exact .or_false (ih hf.1) (ih' hf.2)
    · exact absurd h (Part.notMem_none _)

/-- The least fixed point lies below the assignment of derived values. -/
private theorem lfp_le_derived : ContinuousHom.lfp (C.scottStep I) ≤ derived C I :=
  ContinuousHom.lfp_le _ fun y _ hb =>
    mem_derived.mpr (.var (derives_of_mem_evalScott (e := C y) hb))

/-- **A variable's derived value is its value in the least fixed point.** Let the Scott Booleans
be $\{\bot, 0, 1\}$, ordered by information: $\bot$ lies below $0$ and below $1$, and $0$ and $1$
are incomparable. For a circuit $C$, an input assignment $I$, a variable $X$ and a Boolean $b$,
the derivation rules give $X$ the value $b$ if and only if the least fixed point of the map $C_I$,
in the pointwise information order on assignments of Scott Booleans to the variables, gives $X$
the value $b$. Here $C_I$ gives each variable $Y$ the Scott-Boolean value of its defining
expression $C(Y)$, with input names valued under $I$, $\mathtt{not}$ sending $0$, $1$, $\bot$ to
$1$, $0$, $\bot$, and $\mathtt{or}$ the parallel or ($1$ if one of its arguments is $1$, $0$ if
both are $0$, and $\bot$ otherwise).

Source: derived here. -/
theorem derives_var_iff_mem_lfp {x : ν} {b : Bool} :
    C.Derives I (.var x) b ↔ b ∈ ContinuousHom.lfp (C.scottStep I) x := by
  constructor
  · intro h
    have hx : ContinuousHom.lfp (C.scottStep I) x = Part.some b := evalScott_lfp_of_derives h
    rw [hx]
    exact Part.mem_some b
  · intro h
    exact mem_derived.mp (lfp_le_derived x b h)

end Lfp

/-- **Constructiveness by derivations and by least fixed points agree.** Let the Scott Booleans be
$\{\bot, 0, 1\}$, ordered by information: $\bot$ lies below $0$ and below $1$, and $0$ and $1$ are
incomparable. A circuit $C$ is constructive for an input assignment $I$, every variable getting a
Boolean value by the derivation rules, if and only if the least fixed point of its map $C_I$, in
the pointwise information order on assignments of Scott Booleans to the variables, gives no
variable the value $\bot$. Here $C_I$ gives each variable $X$ the Scott-Boolean value of its
defining expression $C(X)$, with input names valued under $I$, $\mathtt{not}$ sending $0$, $1$,
$\bot$ to $1$, $0$, $\bot$, and $\mathtt{or}$ the parallel or ($1$ if one of its arguments is $1$,
$0$ if both are $0$, and $\bot$ otherwise).

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple, G. Berry and H. Touati
(not read; unverified). -/
theorem isConstructive_iff_isConstructiveByLfp (C : Circuit ι ν) (I : ι → Bool) :
    C.IsConstructive I ↔ C.IsConstructiveByLfp I :=
  forall_congr' fun _ =>
    (exists_congr fun _ => derives_var_iff_mem_lfp).trans Part.dom_iff_mem.symm

/-! ### Examples -/

/-- **Hamlet**, the circuit $X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$ with one variable and no
inputs.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple, G. Berry and H. Touati
(not read; unverified). -/
def hamlet : Circuit Empty Unit := fun _ => .or (.var ()) (.not (.var ()))

/-- **The equation of Hamlet.** The defining expression of the variable $X$ of Hamlet is
$X \mathbin{\mathtt{or}} \mathtt{not}\,X$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.hamlet` unfolded. -/
theorem hamlet_apply (x : Unit) : hamlet x = .or (.var ()) (.not (.var ())) := by simp only [hamlet]

/-- **Hamlet has the unique solution $X = 1$.** An assignment of a Boolean to the variable $X$ of
Hamlet, the circuit $X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$ with no inputs, solves its
equation if and only if it gives $X$ the value $1$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple, G. Berry and H. Touati
(not read; unverified). -/
theorem hamlet_isSolution_iff (I : Empty → Bool) (σ : Unit → Bool) :
    hamlet.IsSolution I σ ↔ σ = fun _ => true := by
  constructor
  · intro hσ
    have h : σ () = (σ () || !σ ()) := hσ ()
    rw [Bool.or_not_self] at h
    funext x
    exact h
  · rintro rfl x
    rfl

/-- **Hamlet is logically correct**: its equation $X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$
has exactly one Boolean solution.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple, G. Berry and H. Touati
(not read; unverified). -/
theorem hamlet_isLogicallyCorrect (I : Empty → Bool) : hamlet.IsLogicallyCorrect I :=
  ⟨fun _ => true, (hamlet_isSolution_iff I _).mpr rfl,
    fun _ hτ => (hamlet_isSolution_iff I _).mp hτ⟩

/-- **Hamlet is not constructive**: the derivation rules give the variable $X$ of
$X = X \mathbin{\mathtt{or}} \mathtt{not}\,X$ no value.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified) and to T. R. Shiple, G. Berry and H. Touati
(not read; unverified). -/
theorem not_isConstructive_hamlet (I : Empty → Bool) : ¬hamlet.IsConstructive I := by
  have key : ∀ e b, hamlet.Derives I e b →
      e ≠ .var () ∧ e ≠ .or (.var ()) (.not (.var ())) ∧ e ≠ .not (.var ()) := by
    intro e b h
    induction h with
    | input i => exact i.elim
    | var _ ih => exact ⟨fun _ => ih.2.1 rfl, by simp, by simp⟩
    | not _ ih => exact ⟨by simp, by simp, fun he => ih.1 (CircuitExpr.not.inj he)⟩
    | or_left _ ih => exact ⟨by simp, fun he => ih.1 (CircuitExpr.or.inj he).1, by simp⟩
    | or_right _ ih => exact ⟨by simp, fun he => ih.2.2 (CircuitExpr.or.inj he).2, by simp⟩
    | or_false _ _ ih _ => exact ⟨by simp, fun he => ih.1 (CircuitExpr.or.inj he).1, by simp⟩
  intro h
  obtain ⟨b, hb⟩ := h ()
  exact (key _ _ hb).1 rfl

/-- **Strange**, the circuit $X = X$, $Y = X \mathbin{\mathtt{and}} \mathtt{not}\,Y$ with two
variables, $X$ and $Y$, numbered $0$ and $1$, and no inputs.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def strange : Circuit Empty (Fin 2) := ![.var 0, .and (.var 0) (.not (.var 1))]

/-- **The first equation of Strange.** The defining expression of the variable $X$ (numbered $0$)
of Strange is $X$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.strange` unfolded. -/
theorem strange_zero : strange 0 = .var 0 := by simp [strange]

/-- **The second equation of Strange.** The defining expression of the variable $Y$ (numbered $1$)
of Strange is $X \mathbin{\mathtt{and}} \mathtt{not}\,Y$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.strange` unfolded. -/
theorem strange_one : strange 1 = .and (.var 0) (.not (.var 1)) := by simp [strange]

/-- **Strange has the unique solution $X = Y = 0$.** An assignment of Booleans to the variables
$X$ and $Y$ of Strange, the circuit $X = X$, $Y = X \mathbin{\mathtt{and}} \mathtt{not}\,Y$ with
no inputs, solves its equations if and only if it gives both $X$ and $Y$ the value $0$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem strange_isSolution_iff (I : Empty → Bool) (σ : Fin 2 → Bool) :
    strange.IsSolution I σ ↔ σ = fun _ => false := by
  constructor
  · intro hσ
    have h₁ : σ 1 = !(!σ 0 || !!σ 1) := hσ 1
    have h₀ : σ 0 = false := by
      cases h0 : σ 0
      · rfl
      · rw [h0] at h₁
        cases h1 : σ 1 <;> simp [h1] at h₁
    funext x
    match x with
    | 0 => exact h₀
    | 1 => simpa [h₀] using h₁
  · rintro rfl x
    match x with
    | 0 => rfl
    | 1 => rfl

/-- **Strange is logically correct**: its equations $X = X$,
$Y = X \mathbin{\mathtt{and}} \mathtt{not}\,Y$ have exactly one Boolean solution.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem strange_isLogicallyCorrect (I : Empty → Bool) : strange.IsLogicallyCorrect I :=
  ⟨fun _ => false, (strange_isSolution_iff I _).mpr rfl,
    fun _ hτ => (strange_isSolution_iff I _).mp hτ⟩

/-- **Strange is not constructive**: for the circuit $X = X$,
$Y = X \mathbin{\mathtt{and}} \mathtt{not}\,Y$, not every variable gets a value by the derivation
rules.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem not_isConstructive_strange (I : Empty → Bool) : ¬strange.IsConstructive I := by
  have key : ∀ e b, strange.Derives I e b → e ≠ .var 0 := by
    intro e b h
    induction h with
    | input i => exact i.elim
    | @var x _ _ ih =>
      intro he
      cases CircuitExpr.var.inj he
      exact ih rfl
    | not _ _ => simp
    | or_left _ _ => simp
    | or_right _ _ => simp
    | or_false _ _ _ _ => simp
  intro h
  obtain ⟨b, hb⟩ := h 0
  exact key _ _ hb rfl

/-- **GoodCycle1**, the cyclic circuit $X = (\mathtt{not}\,I) \mathbin{\mathtt{and}} Y$,
$Y = I \mathbin{\mathtt{and}} X$ with one input $I$ and two variables, $X$ and $Y$, numbered $0$
and $1$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def goodCycle1 : Circuit Unit (Fin 2) :=
  ![.and (.not (.input ())) (.var 1), .and (.input ()) (.var 0)]

/-- **The first equation of GoodCycle1.** The defining expression of the variable numbered $0$ of
GoodCycle1 is $\mathtt{not}\,I \mathbin{\mathtt{and}} Y$, where $Y$ is the variable numbered $1$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.goodCycle1` unfolded. -/
theorem goodCycle1_zero : goodCycle1 0 = .and (.not (.input ())) (.var 1) := by simp [goodCycle1]

/-- **The second equation of GoodCycle1.** The defining expression of the variable numbered $1$ of
GoodCycle1 is $I \mathbin{\mathtt{and}} X$, where $X$ is the variable numbered $0$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.goodCycle1` unfolded. -/
theorem goodCycle1_one : goodCycle1 1 = .and (.input ()) (.var 0) := by simp [goodCycle1]

/-- **Both variables of GoodCycle1 get the value $0$.** For either value of the input $I$ of
GoodCycle1, the circuit $X = (\mathtt{not}\,I) \mathbin{\mathtt{and}} Y$,
$Y = I \mathbin{\mathtt{and}} X$, the derivation rules give both $X$ and $Y$ the value $0$.

Source: derived here. -/
theorem goodCycle1_derives (b : Bool) (x : Fin 2) :
    goodCycle1.Derives (fun _ => b) (.var x) false := by
  cases b
  · -- `I = 0`: `Y = 0` since `not I = 1`, then `X = 0` since `not Y = 1`.
    have hY : goodCycle1.Derives (fun _ => false) (.var 1) false :=
      .var (.not (.or_left (.not (.input ()))))
    match x with
    | 0 => exact .var (.not (.or_right (.not hY)))
    | 1 => exact hY
  · -- `I = 1`: `X = 0` since `not (not I) = 1`, then `Y = 0` since `not X = 1`.
    have hX : goodCycle1.Derives (fun _ => true) (.var 0) false :=
      .var (.not (.or_left (.not (.not (.input ())))))
    match x with
    | 0 => exact hX
    | 1 => exact .var (.not (.or_right (.not hX)))

/-- **GoodCycle1 is constructive for both values of its input**: for either value of its input
$I$, every variable of the circuit $X = (\mathtt{not}\,I) \mathbin{\mathtt{and}} Y$,
$Y = I \mathbin{\mathtt{and}} X$ gets a Boolean value by the derivation rules.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem goodCycle1_isConstructive (b : Bool) : goodCycle1.IsConstructive fun _ => b :=
  fun x => ⟨false, goodCycle1_derives b x⟩

/-- **The circuit $X = \mathtt{not}\,X$**, with one variable and no inputs.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def negationLoop : Circuit Empty Unit := fun _ => .not (.var ())

/-- **The equation of the negation loop.** The defining expression of its variable $X$ is
$\mathtt{not}\,X$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.negationLoop` unfolded.
-/
theorem negationLoop_apply (x : Unit) : negationLoop x = .not (.var ()) := by
  simp only [negationLoop]

/-- **$X = \mathtt{not}\,X$ is not reactive**: its equation has no Boolean solution.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem not_isReactive_negationLoop (I : Empty → Bool) : ¬negationLoop.IsReactive I := by
  rintro ⟨σ, hσ⟩
  have h := hσ ()
  simp only [negationLoop, CircuitExpr.eval] at h
  cases hx : σ () <;> simp_all

/-- **The circuit $X = X$**, with one variable and no inputs.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
def identityLoop : Circuit Empty Unit := fun _ => .var ()

/-- **The equation of the identity loop.** The defining expression of its variable $X$ is $X$.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified); in Lean, the definition of `Circuit.identityLoop` unfolded.
-/
theorem identityLoop_apply (x : Unit) : identityLoop x = .var () := by simp only [identityLoop]

/-- **$X = X$ is not deterministic**: both $X = 0$ and $X = 1$ solve its equation.

Source: the ATLAS roadmap page *Constructive circuits versus logical correctness*, which attributes
it to G. Berry (not read; unverified). -/
theorem not_isDeterministic_identityLoop (I : Empty → Bool) : ¬identityLoop.IsDeterministic I :=
  fun h => absurd (congrFun (h (fun _ => false) (fun _ => true) (fun _ => rfl) fun _ => rfl) ())
    (by decide)

end Circuit

end Cslib.Languages.Synchronous
