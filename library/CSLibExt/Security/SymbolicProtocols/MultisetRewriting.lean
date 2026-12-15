/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Set.Basic

/-!
# Many-sorted multiset rewriting with trace-fresh constants

Ordinary constants are nullary function symbols. Additional constants have a sort and a natural
number name. A rule application uses a common multiset frame for the facts it leaves alone.
The trace records old names even when all their occurrences have been removed.

## Reference

- N. Durgin, P. Lincoln, J. Mitchell, and A. Scedrov, *Multiset rewriting and the complexity of
  bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311,
  <https://doi.org/10.3233/JCS-2004-12203>, §§2.1, 2.3, and 2.5, Definition 2.1.
-/

@[expose] public section

namespace Cslib.MultisetRewriting

/-- **Many-sorted signature.** A many-sorted first-order signature with finite, sorted argument
lists for function and predicate symbols.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1, pp. 251–252. -/
structure Signature where
  /-- The sorts. -/
  Sorts : Type*
  /-- Function symbols, including ordinary constants when the arity is zero. -/
  Fn : Type*
  /-- Predicate symbols. -/
  Pred : Type*
  /-- The arity of a function symbol. -/
  fnArity : Fn → ℕ
  /-- The sort of each argument of a function symbol. -/
  fnArg : (f : Fn) → Fin (fnArity f) → Sorts
  /-- The result sort of a function symbol. -/
  fnResult : Fn → Sorts
  /-- The arity of a predicate symbol. -/
  predArity : Pred → ℕ
  /-- The sort of each argument of a predicate symbol. -/
  predArg : (p : Pred) → Fin (predArity p) → Sorts

variable {S : Signature}

/-- **Well-sorted terms with additional named constants.** A well-sorted term, over the variable
family $V$ and the original signature extended with additional constant symbols indexed by a natural
number at each sort.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
inductive Term (S : Signature) (V : S.Sorts → Type*) : S.Sorts → Type _
  /-- A variable of its declared sort. -/
  | var {s} (v : V s) : Term S V s
  /-- An additional named constant of the given sort. -/
  | name (s : S.Sorts) (n : ℕ) : Term S V s
  /-- Function application to a tuple matching the argument sorts. -/
  | app (f : S.Fn) (args : (i : Fin (S.fnArity f)) → Term S V (S.fnArg f i)) :
      Term S V (S.fnResult f)

/-- **Ground terms.** A ground term has no variables.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1. -/
abbrev GroundTerm (S : Signature) := Term S (fun _ => Empty)

/-- **Substitution in a term.** Substitute terms for variables without changing their sorts or any
function or constant symbol.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1, pp. 252–253. -/
def Term.subst {V W : S.Sorts → Type*} (σ : ∀ s, V s → Term S W s) {s : S.Sorts}
    (t : Term S V s) : Term S W s :=
  match t with
  | .var v => σ _ v
  | .name s n => .name s n
  | .app f args => .app f (fun i => (args i).subst σ)
termination_by structural t

/-- **A name occurring in a term.** A name occurs if it is the constant at the root or occurs in
some argument. A name includes its sort; ordinary nullary function symbols are not additional names.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
inductive Term.Mentions {V : S.Sorts → Type*} (a : S.Sorts × ℕ) :
    {s : S.Sorts} → Term S V s → Prop
  /-- The additional constant itself. -/
  | here : Mentions a (.name a.1 a.2)
  /-- An occurrence in an argument. -/
  | arg {f : S.Fn} {args : (i : Fin (S.fnArity f)) → Term S V (S.fnArg f i)}
      (i : Fin (S.fnArity f)) : Mentions a (args i) → Mentions a (.app f args)

/-- **Atomic formulas and facts.** A well-sorted atomic formula consists of a predicate $P$ and its
sorted arguments $\vec t$, written $P(\vec t)$. Facts are such formulae with no variables.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1. -/
structure Atom (S : Signature) (V : S.Sorts → Type*) where
  /-- The predicate symbol. -/
  pred : S.Pred
  /-- The terms in its argument positions. -/
  args : (i : Fin (S.predArity pred)) → Term S V (S.predArg pred i)

/-- **Substitution in an atomic formula.** Apply the same sorted substitution to every argument of
an atom.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1. -/
def Atom.subst {V W : S.Sorts → Type*} (σ : ∀ s, V s → Term S W s)
    (p : Atom S V) : Atom S W := ⟨p.pred, fun i => (p.args i).subst σ⟩

/-- **A name occurring in an atomic formula.** An atom mentions a name if an argument contains it.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
def Atom.Mentions {V : S.Sorts → Type*} (a : S.Sorts × ℕ) (p : Atom S V) : Prop :=
  ∃ i, (p.args i).Mentions a

/-- **States of multiset rewriting.** A state is a finite multiset of ground atoms; duplicates are
allowed.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1. -/
abbrev State (S : Signature) := Multiset (Atom S (fun _ => Empty))

/-- **A name occurring in a multiset of atomic formulas.** A multiset of atoms mentions a name if
some member mentions it.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
def mentionsName {V : S.Sorts → Type*} (a : S.Sorts × ℕ) (l : Multiset (Atom S V)) : Prop :=
  ∃ p ∈ l, p.Mentions a

/-- **Sorted rule variables.** Index the variables of sort $s$ by their positions in a finite list
of binder sorts.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1, for the sorted rule variables. -/
abbrev Variables (sorts : List S.Sorts) (s : S.Sorts) := {i : Fin sorts.length // sorts.get i = s}

/-- **Multiset rewriting rules with existential quantification.** A rule
$F_1, \dots, F_k \longrightarrow \exists x_1 \cdots \exists x_j.\ G_1, \dots, G_n$ has multisets of
premises $F_i$ and conclusions $G_i$ and two finite lists of sorted variables. The existential
variables $x_1, \dots, x_j$ can occur only in the conclusions.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1, pp. 252–253. -/
structure Rule (S : Signature) where
  /-- Sorts of the universally quantified variables. -/
  universals : List S.Sorts
  /-- Sorts of the existentially quantified variables. -/
  existentials : List S.Sorts
  /-- The left multiset, referring only to the universal variables. -/
  left : Multiset (Atom S (Variables universals))
  /-- The right multiset, referring to either kind of variable. -/
  right : Multiset (Atom S (fun s => Variables universals s ⊕ Variables existentials s))

/-- **Instances of a rule.** A rule instance gives ground terms for the universals and a different
additional name for each existential of a given sort. Freshness against a particular history is
checked at the application.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
structure InstanceOf (r : Rule S) where
  /-- The ground substitution for the universal variables. -/
  ground : ∀ s, Variables r.universals s → GroundTerm S s
  /-- The new name chosen for each existential variable. -/
  fresh : ∀ s, Variables r.existentials s → ℕ
  /-- Existentials of the same sort cannot choose the same name. -/
  fresh_injective : ∀ s, Function.Injective (fresh s)

/-- **Premises of a rule instance.** Ground premises of a rule instance.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1. -/
def InstanceOf.premises {r : Rule S} (a : InstanceOf r) : State S :=
  r.left.map (Atom.subst a.ground)

/-- **Conclusions of a rule instance.** Ground conclusions, extending the universal substitution by
the chosen constants.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1. -/
def InstanceOf.conclusions {r : Rule S} (a : InstanceOf r) : State S :=
  r.right.map (Atom.subst fun s => Sum.elim (a.ground s) (Term.name s ∘ a.fresh s))

/-- **Names introduced by a rule instance.** The typed names assigned to the existential variables,
including unused binders.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.3, p. 255. -/
def InstanceOf.introduced {r : Rule S} (a : InstanceOf r) : Set (S.Sorts × ℕ) :=
  {c | ∃ v : Variables r.existentials c.1, a.fresh c.1 v = c.2}

/-- **Names in the substitution of a rule instance.** All names occurring in terms of the chosen
ground substitution, before it is extended with new constants.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
def InstanceOf.substitutionNames {r : Rule S} (a : InstanceOf r) : Set (S.Sorts × ℕ) :=
  {c | ∃ s, ∃ v : Variables r.universals s, (a.ground s v).Mentions c}

/-- **Multiset rewriting theories.** A multiset rewriting theory consists of rules over one
signature.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.1, p. 253. -/
structure Theory (S : Signature) where
  /-- The set of rules of the theory. -/
  rules : Set (Rule S)

/-- **Names occurring in the rules of a theory.** Names that appear on either side of a rule of the
theory.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
def Theory.ruleNames (T : Theory S) : Set (S.Sorts × ℕ) :=
  {c | ∃ r ∈ T.rules, mentionsName c r.left ∨ mentionsName c r.right}

/-- **One multiset rewriting step with fresh names.** A step consumes one instance of the premises
and adds the conclusions, keeping the same multiset frame. Newly introduced names avoid the theory,
the accumulated history, the current state and the universal substitution. The next history retains
`used` and adds the introduced names, names in universal substitutions and names in the next state.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
def Theory.Step (T : Theory S) (used : Set (S.Sorts × ℕ)) (before : State S)
    (used' : Set (S.Sorts × ℕ)) (after : State S) : Prop :=
  ∃ (r : Rule S) (_ : r ∈ T.rules) (a : InstanceOf r) (frame : State S),
    before = a.premises + frame ∧ after = a.conclusions + frame ∧
    (∀ c ∈ a.introduced, c ∉ used ∧ c ∉ T.ruleNames ∧ ¬mentionsName c before ∧
      c ∉ a.substitutionNames) ∧
    used' = used ∪ a.introduced ∪ a.substitutionNames ∪ {c | mentionsName c after}

/-- **Continuations of a trace.** The finite suffix of a trace after a state, threading the names
already used.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
inductive Theory.Follows (T : Theory S) : Set (S.Sorts × ℕ) → State S → List (State S) → Prop
  /-- A trace can stop at the current state. -/
  | nil (used : Set (S.Sorts × ℕ)) (state : State S) : Follows T used state []
  /-- Append one step, passing the enlarged set of used names to the rest of the trace. -/
  | cons {used used' : Set (S.Sorts × ℕ)} {state next : State S} {tail : List (State S)} :
      T.Step used state used' next → Follows T used' next tail →
      Follows T used state (next :: tail)

/-- **Finite traces of a multiset rewriting theory.** A finite trace from an initial state lists the
subsequent states. Its initial history contains exactly the names occurring in the initial state.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
def Theory.IsTrace (T : Theory S) (initial : State S) (tail : List (State S)) : Prop :=
  T.Follows {c | mentionsName c initial} initial tail

/-- **Infinite traces of a multiset rewriting theory.** An infinite trace has one step at each index
with a coherent history of used names.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §§2.1 and 2.3. -/
def Theory.IsInfiniteTrace (T : Theory S) (states : ℕ → State S) : Prop :=
  ∃ used : ℕ → Set (S.Sorts × ℕ), used 0 = {c | mentionsName c (states 0)} ∧
    ∀ n, T.Step (used n) (states n) (used (n + 1)) (states (n + 1))

/-- **The left side of a rule in all of its variables.** The left side with its variables embedded
into the common space of quantified variables. This is used when comparing syntactic multiplicities,
before any substitution.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.5, Definition 2.1. -/
def Rule.leftInContext (r : Rule S) :
    Multiset (Atom S (fun s => Variables r.universals s ⊕ Variables r.existentials s)) :=
  r.left.map (Atom.subst fun _ v => .var (.inl v))

open Classical in
/-- **A rule creates facts of a predicate.** Some atom of predicate $P$ has strictly greater
multiplicity on the right than on the left.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.5, Definition 2.1. -/
noncomputable def Rule.Creates (r : Rule S) (p : S.Pred) : Prop :=
  ∃ a, a.pred = p ∧ r.leftInContext.count a < r.right.count a

open Classical in
/-- **A rule preserves facts of a predicate.** Every atom of predicate $P$ has the same multiplicity
on both sides.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.5, Definition 2.1. -/
noncomputable def Rule.Preserves (r : Rule S) (p : S.Pred) : Prop :=
  ∀ a, a.pred = p → r.leftInContext.count a = r.right.count a

open Classical in
/-- **A rule consumes facts of a predicate.** Some atom of predicate $P$ has strictly greater
multiplicity on the left than on the right.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.5, Definition 2.1. -/
noncomputable def Rule.Consumes (r : Rule S) (p : S.Pred) : Prop :=
  ∃ a, a.pred = p ∧ r.right.count a < r.leftInContext.count a

/-- **Persistent predicates.** The literal creates-or-preserves condition: every rule mentioning
predicate $P$ either creates a $P$ atom or preserves all $P$ atom counts. Creation and consumption
are not mutually exclusive; this definition does not assert that no rule consumes a $P$ atom.

Source: N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, *Multiset rewriting and the complexity of bounded security protocols*, J. Comput. Secur. 12 (2004), 247–311, <https://doi.org/10.3233/JCS-2004-12203>, §2.5, Definition 2.1. -/
noncomputable def Theory.Persistent (T : Theory S) (p : S.Pred) : Prop :=
  ∀ r ∈ T.rules, ((∃ a ∈ r.leftInContext, a.pred = p) ∨ (∃ a ∈ r.right, a.pred = p)) →
    r.Creates p ∨ r.Preserves p

end Cslib.MultisetRewriting
