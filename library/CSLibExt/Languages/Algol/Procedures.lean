/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Encoding

/-!
# Algol-like programs with procedure parameters

Clarke's language has first-order expressions, local variables, recursive local procedures, and
calls that pass variable identifiers and procedure identifiers. We implement his fresh renaming
of block-local identifiers with lexical bindings to fresh storage locations and to procedure
closures. A closure retains the bindings at its declaration; a call resolves its actual
parameters at the call site, then evaluates its body in the declaration's bindings extended by
those actuals and its recursive self-binding. Thus a variable formal aliases the caller's
location, not a copy of its value. A procedure formal aliases the actual procedure, including
its lexical bindings.

Source: Edmund M. Clarke, “Programming Language Constructs for Which It Is Impossible to
Obtain Good Hoare Axiom Systems,” *J. ACM* 26(1), 1979, pp. 129–147,
[§2, clauses (1)–(8) and Definitions 2.1–2.3](https://doi.org/10.1145/322108.322121).
-/

@[expose] public section

namespace Cslib.Algol

open FirstOrder FirstOrder.Language

universe u v w

/-- A quantifier-free formula over program identifiers, used as a conditional or loop guard. -/
abbrev Guard (L : Language) := {b : L.Formula ℕ // b.IsQF}

/-- **Algol-like programs with procedure parameters.** Over a first-order expression language,
statements are assignments, conditionals, loops, compounds (built from empty and sequential
blocks), blocks declaring a local variable or a recursive local procedure, and calls. A
procedure declaration lists its variable and procedure formals separately. A call supplies
lists of identifiers, not evaluated expressions. Clarke (1979), §2, pp. 131–132. -/
inductive Stmt (L : Language) where
  | skip
  | seq (first second : Stmt L)
  | assign (x : ℕ) (term : L.Term ℕ)
  | ite (guard : Guard L) (yes no : Stmt L)
  | while (guard : Guard L) (body : Stmt L)
  | localVar (x : ℕ) (body : Stmt L)
  | localProc (q : ℕ) (vars procs : List ℕ) (body scope : Stmt L)
  | call (q : ℕ) (vars procs : List ℕ)

/-- The names used as procedures or procedure actuals that are not bound in a statement. -/
def Stmt.freeProcedures {L : Language} : Stmt L → List ℕ
  | .skip | .assign .. => []
  | .seq first second | .ite _ first second => first.freeProcedures ++ second.freeProcedures
  | .while _ body | .localVar _ body => body.freeProcedures
  | .localProc q _ procs body scope =>
    body.freeProcedures.filter (fun r => r != q && !procs.contains r) ++
      scope.freeProcedures.filter (· != q)
  | .call q _ procs => q :: procs

/-- A procedure declaration, with identifiers for its two kinds of formal parameters. -/
structure Procedure (L : Language) where
  vars : List ℕ
  procs : List ℕ
  body : Stmt L

/-- A finite environment of named procedure declarations, with unique names. The declarations
are all in force at the outermost scope of an execution. -/
structure Environment (L : Language) where
  declarations : List (ℕ × Procedure L)
  uniqueNames : (declarations.map Prod.fst).Nodup

/-- An ordered association list of variable identifiers and values. The first binding of an
identifier gives its value. -/
abbrev State (D : Type*) := List (ℕ × D)

/-- Global identifiers and the fresh names allocated to block-local variables occupy disjoint
address spaces. -/
inductive Location where
  | global (x : ℕ)
  | local (slot : ℕ)
  deriving DecidableEq

/-- The captured variable and procedure bindings of a declaration, before the declaration's
own name is added for recursion. -/
inductive Closure (L : Language) where
  | mk (name : ℕ) (declaration : Procedure L) (varBindings : List (ℕ × Location))
      (procBindings : List (ℕ × Closure L))

/-- The lexical bindings at the current point of execution. -/
structure Bindings (L : Language) where
  varBindings : List (ℕ × Location)
  procBindings : List (ℕ × Closure L)

/-- Resolve an identifier to a local location if bound, otherwise to its global location. -/
def Bindings.variable {L : Language} (b : Bindings L) (x : ℕ) : Location :=
  (b.varBindings.lookup x).getD (.global x)

/-- Resolve a procedure using lexical bindings first, then the outermost declarations. -/
def Bindings.procedure {L : Language} (b : Bindings L) (e : Environment L) (q : ℕ) :
    Option (Closure L) :=
  (b.procBindings.lookup q).orElse fun () =>
    (e.declarations.lookup q).map fun d => .mk q d [] []

/-- The live association list and the next fresh local name. -/
structure Store (D : Type*) where
  values : List (Location × D)
  next : ℕ

/-- Update a location by removing its first binding and prepending its new binding. -/
def Store.write {D : Type*} (s : Store D) (x : Location) (d : D) : Store D :=
  {s with values := (x, d) :: s.values.eraseP (fun p => p.1 == x)}

/-- Remove the first binding of a location. -/
def Store.drop {D : Type*} (s : Store D) (x : Location) : Store D :=
  {s with values := s.values.eraseP (fun p => p.1 == x)}

/-- Read the first binding of a lexical location; an unbound global identifier still has its
initial value `init` (Clarke's $a_0$). Programs cannot test whether a binding has been stored. -/
def Store.valuation {L : Language} {D : Type*} (s : Store D) (b : Bindings L) (init : D) : ℕ → D :=
  fun x => (s.values.lookup (b.variable x)).getD init

variable {L : Language} {D : Type*} [L.Structure D]

/-- Terminating big-step execution with Clarke's assignment, block, conditional, loop and call
rules. Missing variable bindings read as `init`. A variable block allocates a fresh location
initialized to `init` and removes it on exit. A procedure block captures the current bindings,
with the new procedure in scope in the continuation and recursively in its own body. A call
requires that the callee and procedure actuals resolve, both arities match, and each list of
formals has distinct names so that simultaneous substitution is defined. The formals bind to
variable locations and procedure closures, respectively. A diverging or stuck execution has no
output in this relation. -/
inductive Exec (init : D) (e : Environment L) : Bindings L → Stmt L → Store D → Store D → Prop
  | skip {b s} : Exec init e b .skip s s
  | seq {b first second s t r} (h₁ : Exec init e b first s t)
      (h₂ : Exec init e b second t r) : Exec init e b (.seq first second) s r
  | assign {b x term s} :
      Exec init e b (.assign x term) s (s.write (b.variable x) (term.realize (s.valuation b init)))
  | iteTrue {b guard yes no s t} (hg : guard.1.Realize (s.valuation b init))
      (h : Exec init e b yes s t) : Exec init e b (.ite guard yes no) s t
  | iteFalse {b guard yes no s t} (hg : ¬ guard.1.Realize (s.valuation b init))
      (h : Exec init e b no s t) : Exec init e b (.ite guard yes no) s t
  | whileFalse {b guard body s} (hg : ¬ guard.1.Realize (s.valuation b init)) :
      Exec init e b (.while guard body) s s
  | whileTrue {b guard body s t r} (hg : guard.1.Realize (s.valuation b init))
      (h₁ : Exec init e b body s t) (h₂ : Exec init e b (.while guard body) t r) :
      Exec init e b (.while guard body) s r
  | localVar {b x body s t}
      (h : Exec init e {b with varBindings := (x, .local s.next) :: b.varBindings} body
        ⟨(.local s.next, init) :: s.values, s.next + 1⟩ t) :
      Exec init e b (.localVar x body) s (t.drop (.local s.next))
  | localProc {b q vars procs body scope s t}
      (h : Exec init e {b with procBindings :=
          (q, .mk q ⟨vars, procs, body⟩ b.varBindings b.procBindings) :: b.procBindings}
        scope s t) : Exec init e b (.localProc q vars procs body scope) s t
  | call {b q actualVars actualProcs s t self decl capturedVars capturedProcs values}
      (hq : b.procedure e q = some (.mk self decl capturedVars capturedProcs))
      (hv : actualVars.length = decl.vars.length) (hp : actualProcs.length = decl.procs.length)
      (hdv : decl.vars.Nodup) (hdp : decl.procs.Nodup)
      (ha : actualProcs.mapM (b.procedure e) = some values)
      (h : Exec init e
        ⟨decl.vars.zip (actualVars.map b.variable) ++ capturedVars,
          decl.procs.zip values ++
            ((self, .mk self decl capturedVars capturedProcs) :: capturedProcs)⟩
        decl.body s t) : Exec init e b (.call q actualVars actualProcs) s t

/-- The meaning relation of a statement on ordered states, starting with the given environment
and no block-local bindings. Only global bindings are returned. Clarke (1979), §2, p. 132. -/
def Terminates (init : D) (e : Environment L) (c : Stmt L) (s t : State D) : Prop :=
  ∃ out, Exec init e ⟨[], []⟩ c ⟨s.map (fun (x, d) => (.global x, d)), 0⟩ out ∧
    out.values.filterMap (fun (x, d) => match x with
      | .global n => some (n, d)
      | .local _ => none) = t

/-- Every procedure global to the statement or to any in-force declaration has a declaration
in the outermost environment. A declaration's own name and procedure formals are not free
procedure references. -/
def Environment.Covers (e : Environment L) (c : Stmt L) : Prop :=
  (∀ q ∈ c.freeProcedures, (e.declarations.lookup q).isSome) ∧
  ∀ (entry : ℕ × Procedure L), entry ∈ e.declarations →
    ∀ q ∈ entry.2.body.freeProcedures, q ≠ entry.1 → q ∉ entry.2.procs →
      (e.declarations.lookup q).isSome

variable {A : Language} [A.Structure D]

/-- Truth of an assertion in an ordered state. A free identifier takes the value of its first
binding, or `init` if the identifier still has its initial value. Quantifiers range over the
whole interpretation domain. -/
def Holds (init : D) (P : A.Formula ℕ) (s : State D) : Prop :=
  P.Realize (fun x => (s.lookup x).getD init)

/-- A Hoare assertion with an expression language `L`, an assertion language `A`, and an
explicit environment for its program. -/
structure Triple (L A : Language) where
  pre : A.Formula ℕ
  program : Stmt L
  post : A.Formula ℕ
  environment : Environment L

/-- Partial correctness means every termination from a state satisfying the precondition ends
in a state satisfying the postcondition, and the environment declares all global procedures.
Clarke (1979), Definition 2.1. -/
def Triple.Valid (init : D) (tr : Triple L A) : Prop :=
  tr.environment.Covers tr.program ∧
    ∀ s t, Holds init tr.pre s → Terminates init tr.environment tr.program s t →
      Holds init tr.post t

/-- Weakest precondition for partial correctness: either there is no final state or every
final state satisfies the postcondition. Expressed as one universal implication. -/
def WeakestPrecondition (init : D) (e : Environment L) (c : Stmt L) (Q : A.Formula ℕ) :
    Set (State D) := {s | ∀ t, Terminates init e c s t → Holds init Q t}

/-- Expressibility requires an assertion-language formula defining the weakest precondition of
any program, environment and postcondition. Clarke (1979), Definition 2.2. -/
def Expressive (L A : Language) {D : Type*} [L.Structure D] [A.Structure D] (init : D) : Prop :=
  ∀ (c : Stmt L) (e : Environment L) (Q : A.Formula ℕ),
    ∃ P : A.Formula ℕ, ∀ s, Holds init P s ↔ s ∈ WeakestPrecondition init e c Q

/-- A line of a proof is either a Hoare assertion or a formula of the assertion language. -/
abbrev ProofLine (L A : Language) := Triple L A ⊕ A.Formula ℕ

/-- The syntactic inference rules of a Hoare system, including axioms as rules with no premises.
The rules inspect only proof lines, never a domain or interpretation. -/
structure HoareSystem (L A : Language) where
  rule : List (ProofLine L A) → ProofLine L A → Prop

/-- Finite proofs from a Hoare system and an assertion theory. Any theorem of `T` can occur as
an assertion-language line; an inference requires a proof of every one of its premises. -/
inductive HoareSystem.Derives {L A : Language} (H : HoareSystem L A) (T : A.Formula ℕ → Prop) :
    ProofLine L A → Prop
  | theory {P : A.Formula ℕ} (h : T P) : Derives H T (.inr P)
  | inference {premises conclusion} (h : H.rule premises conclusion)
      (proofs : ∀ p ∈ premises, Derives H T p) : Derives H T conclusion

end Cslib.Algol

end

public section

namespace Cslib.Algol

open FirstOrder FirstOrder.Language

universe u v w

/-- An effective first-order signature codes its function and relation symbols and permits
computing each symbol's arity from its code. This does not independently recode a compound formula
or proof line. -/
class SymbolCoding (L : Language) where
  functions : Primcodable (Σ n, L.Functions n)
  relations : Primcodable (Σ n, L.Relations n)
  functionArity : @Computable _ ℕ functions inferInstance Sigma.fst
  relationArity : @Computable _ ℕ relations inferInstance Sigma.fst

/-- A first-order language together with the chosen effective presentation of its symbols. -/
structure CodedLanguage where
  signature : Language.{u, v}
  symbols : SymbolCoding signature

/-- A language map is computable when both arity-preserving symbol translations are computable
with respect to the fixed source and target presentations. -/
@[expose] def CodedLanguage.ComputableMap (E F : CodedLanguage)
    (φ : E.signature →ᴸ F.signature) : Prop :=
  (@Computable _ _ E.symbols.functions F.symbols.functions
    (fun s => ⟨s.1, φ.onFunction s.2⟩)) ∧
  (@Computable _ _ E.symbols.relations F.symbols.relations
    (fun s => ⟨s.1, φ.onRelation s.2⟩))

/-- A signature includes itself computably in its own presentation. -/
theorem CodedLanguage.computableMap_id (E : CodedLanguage) :
    E.ComputableMap E (LHom.id E.signature) :=
  ⟨@Computable.id _ E.symbols.functions, @Computable.id _ E.symbols.relations⟩

section Coding

open Encodable (encode)

variable {E F : Language}

local instance [h : SymbolCoding E] : Primcodable (Σ n, E.Functions n) := h.functions
local instance [h : SymbolCoding E] : Primcodable (Σ n, E.Relations n) := h.relations

private def formulaCode [SymbolCoding E] (P : E.Formula ℕ) : ℕ :=
  encode P.listEncode

private theorem formulaCode_injective [SymbolCoding E] :
    Function.Injective (formulaCode (E := E)) := by
  intro P Q h
  have hl : P.listEncode = Q.listEncode := Encodable.encode_injective h
  have hs : (⟨0, P⟩ : Σ n, E.BoundedFormula ℕ n) = ⟨0, Q⟩ :=
    BoundedFormula.listEncode_sigma_injective hl
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

private def Stmt.code [SymbolCoding E] : Stmt E → ℕ
  | .skip => encode ([0] : List ℕ)
  | .seq a b => encode [1, a.code, b.code]
  | .assign x t => encode [2, x, encode t]
  | .ite g a b => encode [3, formulaCode g.1, a.code, b.code]
  | .while g a => encode [4, formulaCode g.1, a.code]
  | .localVar x a => encode [5, x, a.code]
  | .localProc q xs ps body scope => encode [6, q, encode xs, encode ps, body.code, scope.code]
  | .call q xs ps => encode [7, q, encode xs, encode ps]

private theorem Stmt.code_injective [SymbolCoding E] :
    Function.Injective (Stmt.code (E := E)) := by
  intro a
  induction a <;> intro b h <;> cases b <;>
    simp_all [Stmt.code, Encodable.encode_inj, formulaCode_injective.eq_iff, Subtype.coe_inj]
  all_goals aesop

private def Procedure.code [SymbolCoding E] (p : Procedure E) : ℕ :=
  encode (p.vars, p.procs, p.body.code)

private theorem Procedure.code_injective [SymbolCoding E] :
    Function.Injective (Procedure.code (E := E)) := by
  rintro ⟨x, p, b⟩ ⟨x', p', b'⟩ h
  simpa [Procedure.code, Encodable.encode_inj, Stmt.code_injective.eq_iff] using h

private def Environment.code [SymbolCoding E] (e : Environment E) : ℕ :=
  encode (e.declarations.map fun (q, p) => (q, p.code))

private theorem Environment.code_injective [SymbolCoding E] :
    Function.Injective (Environment.code (E := E)) := by
  have hinj : Function.Injective (fun (p : ℕ × Procedure E) => (p.1, p.2.code)) := by
    rintro ⟨q, p⟩ ⟨q', p'⟩ h
    simpa [Procedure.code_injective.eq_iff] using h
  rintro ⟨e, he⟩ ⟨e', he'⟩ h
  have heq : e = e' := hinj.list_map (Encodable.encode_injective h)
  cases heq
  rfl

private def Triple.code [SymbolCoding E] [SymbolCoding F] (tr : Triple E F) : ℕ :=
  encode (formulaCode tr.pre, tr.program.code, formulaCode tr.post, tr.environment.code)

private theorem Triple.code_injective [SymbolCoding E] [SymbolCoding F] :
    Function.Injective (Triple.code (E := E) (F := F)) := by
  rintro ⟨p, c, q, e⟩ ⟨p', c', q', e'⟩ h
  simpa [Triple.code, Encodable.encode_inj, formulaCode_injective.eq_iff,
    Stmt.code_injective.eq_iff, Environment.code_injective.eq_iff] using h

private def ProofLine.code [SymbolCoding E] [SymbolCoding F] (l : ProofLine E F) : ℕ :=
  encode (l.map Triple.code formulaCode)

private theorem ProofLine.code_injective [SymbolCoding E] [SymbolCoding F] :
    Function.Injective (ProofLine.code (E := E) (F := F)) := by
  intro a b h
  have hm : a.map Triple.code formulaCode = b.map Triple.code formulaCode :=
    Encodable.encode_injective h
  cases a <;> cases b <;>
    simp_all [Triple.code_injective.eq_iff, formulaCode_injective.eq_iff]

/-- Code a finite list of premises and its conclusion, in order. The code is constructed from the
syntax: symbol codes feed Mathlib's term and formula encodings, statement constructors are tagged,
and lists, pairs and sums use their standard natural-number encodings. -/
def ProofLine.ruleCode [SymbolCoding E] [SymbolCoding F]
    (packet : List (ProofLine E F) × ProofLine E F) : ℕ :=
  encode (packet.1.map ProofLine.code, ProofLine.code packet.2)

/-- Equal rule codes have identical premise lists and conclusions. -/
theorem ProofLine.ruleCode_injective [SymbolCoding E] [SymbolCoding F] :
    Function.Injective (ProofLine.ruleCode (E := E) (F := F)) := by
  rintro ⟨ps, c⟩ ⟨ps', c'⟩ h
  have hh := Encodable.encode_injective h
  exact Prod.ext (ProofLine.code_injective.list_map (congrArg Prod.fst hh))
    (ProofLine.code_injective (congrArg Prod.snd hh))

/-- The codes of the allowed rule instances form a recursively enumerable set of natural numbers.
Only the effective presentation of the symbols is a parameter; the compound syntax coding is
fixed by `ProofLine.ruleCode`. -/
@[expose] def HoareSystem.Effective [SymbolCoding E] [SymbolCoding F]
    (H : HoareSystem E F) : Prop :=
  REPred fun n : ℕ => ∃ packet : List (ProofLine E F) × ProofLine E F,
    H.rule packet.1 packet.2 ∧ ProofLine.ruleCode packet = n

end Coding

/-- Truth in an interpretation means truth under every valuation of the free variables. -/
@[expose] def TrueIn {A : Language} (D : Type*) [A.Structure D] (P : A.Formula ℕ) : Prop :=
  ∀ valuation : ℕ → D, P.Realize valuation

/-- Cook soundness and relative completeness for syntactic calculi over effectively presented
signatures. Clarke's assertion language contains the expression symbols; between coded signatures
this requires a computable symbol translation. For such an inclusion the calculus must have
recursively enumerable rule codes under the structural coding. Whenever the assertion signature
extends the expression signature and its interpretation is expressive, derivability from an exact
theory is equivalent to validity. The initial value is the interpretation of a designated
expression-language constant, so the assertion theory can talk about it. Clarke (1979),
Definition 2.3. -/
@[expose] def CookSoundComplete
    (H : ∀ {E F : CodedLanguage.{u, v}}, (E.signature →ᴸ F.signature) →
      E.signature.Constants → HoareSystem E.signature F.signature) : Prop :=
  ∀ {E F : CodedLanguage.{u, v}} (inclusion : E.signature →ᴸ F.signature)
    (initial : E.signature.Constants),
    E.ComputableMap F inclusion →
    (@HoareSystem.Effective E.signature F.signature E.symbols F.symbols
      (H (E := E) (F := F) inclusion initial)) ∧
      ∀ {D : Type w} [E.signature.Structure D] [F.signature.Structure D]
        (T : F.signature.Formula ℕ → Prop),
        let init : D := ↑initial
        (∀ n, Function.Injective (inclusion.onFunction (n := n))) →
        (∀ n, Function.Injective (inclusion.onRelation (n := n))) → inclusion.IsExpansionOn D →
        Expressive E.signature F.signature init → (∀ P, T P ↔ TrueIn D P) →
        ∀ tr, (H (E := E) (F := F) inclusion initial).Derives T (.inl tr) ↔ tr.Valid init

end Cslib.Algol
