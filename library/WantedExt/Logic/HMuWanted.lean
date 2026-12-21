/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.KripkeStructure
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.FixedPoints

@[expose] public section

namespace Cslib.HMuWanted

universe u v

abbrev Trace (Atom : Type u) := ℕ → Set Atom
abbrev Position (n : ℕ) := Fin n → ℕ
abbrev Assignment (Atom : Type u) (n : ℕ) := Fin n → Trace Atom
abbrev Environment (n : ℕ) := ℕ → Set (Position n)

inductive Body (Atom : Type u) (n : ℕ) where
  | atom : Atom → Fin n → Body Atom n
  | pred : ℕ → Body Atom n
  | next : Fin n → Body Atom n → Body Atom n
  | disj : Body Atom n → Body Atom n → Body Atom n
  | neg : Body Atom n → Body Atom n
  | least : Body Atom n → Body Atom n

/-- Predicate indices are de Bruijn indices. The predicate holds when every occurrence of the
predicate variable with index $x$ (shifted under each least fixpoint) lies under an even number of
negations if the polarity flag is true and under an odd number if it is false, and has a next
operator as its immediate parent (for an occurrence at the root, the guard flag says whether the
enclosing parent is a next). An intervening Boolean connective or fixpoint therefore does not count
as a direct next guard. -/
def Body.positiveGuarded {Atom : Type u} {n : ℕ} :
    Body Atom n → ℕ → Bool → Bool → Prop
  | .atom _ _, _, _, _ => True
  | .pred y, x, positive, guarded => y = x → positive = true ∧ guarded = true
  | .next _ b, x, positive, _ => b.positiveGuarded x positive true
  | .disj b c, x, positive, _ =>
      b.positiveGuarded x positive false ∧ c.positiveGuarded x positive false
  | .neg b, x, positive, _ => b.positiveGuarded x (!positive) false
  | .least b, x, positive, _ => b.positiveGuarded (x + 1) positive false

def Body.wellFormed {Atom : Type u} {n : ℕ} : Body Atom n → Prop
  | .atom _ _ | .pred _ => True
  | .next _ b | .neg b => b.wellFormed
  | .disj b c => b.wellFormed ∧ c.wellFormed
  | .least b => b.wellFormed ∧ b.positiveGuarded 0 true false

def Body.bound {Atom : Type u} {n : ℕ} : Body Atom n → ℕ → Prop
  | .atom _ _, _ => True
  | .pred x, depth => x < depth
  | .next _ b, depth | .neg b, depth => b.bound depth
  | .disj b c, depth => b.bound depth ∧ c.bound depth
  | .least b, depth => b.bound (depth + 1)

def Body.conj {Atom : Type u} {n : ℕ} (b c : Body Atom n) : Body Atom n :=
  .neg (.disj (.neg b) (.neg c))

def Body.lift {Atom : Type u} {n : ℕ} : Body Atom n → ℕ → Body Atom n
  | .atom a p, _ => .atom a p
  | .pred x, cutoff => .pred (if cutoff ≤ x then x + 1 else x)
  | .next p b, cutoff => .next p (b.lift cutoff)
  | .disj b c, cutoff => .disj (b.lift cutoff) (c.lift cutoff)
  | .neg b, cutoff => .neg (b.lift cutoff)
  | .least b, cutoff => .least (b.lift (cutoff + 1))

/-- Complement a free predicate, moving its negation outside its immediate next guard. -/
def Body.complementPred {Atom : Type u} {n : ℕ} : Body Atom n → ℕ → Body Atom n
  | .atom a p, _ => .atom a p
  | .pred y, x => if y = x then .neg (.pred y) else .pred y
  | .next p (.pred y), x =>
      if y = x then .neg (.next p (.pred y)) else .next p (.pred y)
  | .next p b, x => .next p (b.complementPred x)
  | .disj b c, x => .disj (b.complementPred x) (c.complementPred x)
  | .neg b, x => .neg (b.complementPred x)
  | .least b, x => .least (b.complementPred (x + 1))

def Body.greatest {Atom : Type u} {n : ℕ} (b : Body Atom n) : Body Atom n :=
  .neg (.least (.neg (b.complementPred 0)))

def Body.globally {Atom : Type u} {n : ℕ} (p : Fin n) (b : Body Atom n) : Body Atom n :=
  (Body.conj (b.lift 0) (.next p (.pred 0))).greatest

def Body.eventually {Atom : Type u} {n : ℕ} (p : Fin n) (b : Body Atom n) : Body Atom n :=
  .least (.disj (b.lift 0) (.next p (.pred 0)))

def advance {n : ℕ} (p : Fin n) (k : ℕ) (j : Position n) : Position n :=
  Function.update j p (j p + k)

def push {n : ℕ} (s : Set (Position n)) (ρ : Environment n) : Environment n
  | 0 => s
  | x + 1 => ρ x

inductive Prefix (Matrix : ℕ → Type u) : ℕ → Type u where
  | matrix {n : ℕ} : Matrix n → Prefix Matrix n
  | existsPath {n : ℕ} : Prefix Matrix (n + 1) → Prefix Matrix n
  | forallPath {n : ℕ} : Prefix Matrix (n + 1) → Prefix Matrix n

def Prefix.valid {Matrix : ℕ → Type u} (validMatrix : {n : ℕ} → Matrix n → Prop) :
    {n : ℕ} → Prefix Matrix n → Prop
  | _, .matrix b => validMatrix b
  | _, .existsPath φ | _, .forallPath φ => φ.valid validMatrix

abbrev Formula (Atom : Type u) (n : ℕ) := Prefix (Body Atom) n

def closed {Atom : Type u} (φ : Formula Atom 0) : Prop :=
  φ.valid (fun b => b.bound 0)

abbrev ClosedFormula (Atom : Type u) :=
  {φ : Formula Atom 0 // φ.valid (fun b => b.wellFormed) ∧ closed φ}

def satisfies {Atom : Type u}
    (denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n))
    (traces : Set (Trace Atom)) : {n : ℕ} → Formula Atom n → Assignment Atom n → Prop
  | _, .matrix b, paths => (fun _ => 0) ∈ denote b paths (fun _ => ∅)
  | _, .existsPath φ, paths => ∃ t ∈ traces, satisfies denote traces φ (Fin.cons t paths)
  | _, .forallPath φ, paths => ∀ t ∈ traces, satisfies denote traces φ (Fin.cons t paths)

/-- A Kripke structure with finitely many states, a single initial state and a total transition
relation, in which every state has a successor; this is the form of Kripke structure the source
uses. -/
structure FiniteModel (State : Type v) (Atom : Type u) where
  kripke : Cslib.KripkeStructure State Atom
  initialState : State
  finite : Finite State
  initial_eq : kripke.initial = {initialState}
  serial : ∀ s, ∃ t, kripke.lts.Tr s () t

def modelTraces {State : Type v} {Atom : Type u} (K : FiniteModel State Atom) :
    Set (Trace Atom) :=
  {t | ∃ run : ℕ → State, run 0 = K.initialState ∧ K.kripke.lts.OmegaRun run ∧
    t = fun k => {a | K.kripke.label (run k) a}}

def modelChecking {State : Type v} {Atom : Type u}
    (denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n))
    (K : FiniteModel State Atom) (φ : ClosedFormula Atom) : Prop :=
  satisfies denote (modelTraces K) φ.val Fin.elim0

def satisfiable {Atom : Type u}
    (denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n))
    (φ : ClosedFormula Atom) : Prop :=
  ∃ traces : Set (Trace Atom), traces.Nonempty ∧ satisfies denote traces φ.val Fin.elim0

inductive SynchronousBody (Atom : Type u) (n : ℕ) where
  | atom : Atom → Fin n → SynchronousBody Atom n
  | next : SynchronousBody Atom n → SynchronousBody Atom n
  | until : SynchronousBody Atom n → SynchronousBody Atom n → SynchronousBody Atom n
  | disj : SynchronousBody Atom n → SynchronousBody Atom n → SynchronousBody Atom n
  | neg : SynchronousBody Atom n → SynchronousBody Atom n

def synchronousDenote {Atom : Type u} {n : ℕ} :
    SynchronousBody Atom n → Assignment Atom n → Set (Position n)
  | .atom a p, paths => {j | a ∈ paths p (j p)}
  | .next b, paths => {j | (fun p => j p + 1) ∈ synchronousDenote b paths}
  | .until b c, paths => {j | ∃ k : ℕ,
      (fun p => j p + k) ∈ synchronousDenote c paths ∧
      ∀ l < k, (fun p => j p + l) ∈ synchronousDenote b paths}
  | .disj b c, paths => synchronousDenote b paths ∪ synchronousDenote c paths
  | .neg b, paths => (synchronousDenote b paths)ᶜ

def hyperLTLSatisfies {Atom : Type u} (traces : Set (Trace Atom)) :
    {n : ℕ} → Prefix (SynchronousBody Atom) n → Assignment Atom n → Prop
  | _, .matrix b, paths => (fun _ => 0) ∈ synchronousDenote b paths
  | _, .existsPath φ, paths => ∃ t ∈ traces, hyperLTLSatisfies traces φ (Fin.cons t paths)
  | _, .forallPath φ, paths => ∀ t ∈ traces, hyperLTLSatisfies traces φ (Fin.cons t paths)

def translatePrefix {Atom : Type u}
    (translate : {n : ℕ} → SynchronousBody Atom n → Body Atom n) :
    {n : ℕ} → Prefix (SynchronousBody Atom) n → Formula Atom n
  | _, .matrix b => .matrix (translate b)
  | _, .existsPath φ => .existsPath (translatePrefix translate φ)
  | _, .forallPath φ => .forallPath (translatePrefix translate φ)

structure Calculus (Atom : Type u) where
  denote : {n : ℕ} → Body Atom n → Assignment Atom n → Environment n → Set (Position n)
  atom_eq : ∀ (n : ℕ) (a : Atom) (p : Fin n) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.atom a p) paths ρ = {j | a ∈ paths p (j p)}
  pred_eq : ∀ (n x : ℕ) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.pred x) paths ρ = ρ x
  next_eq : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n),
    denote (.next p b) paths ρ = {j | advance p 1 j ∈ denote b paths ρ}
  disj_eq : ∀ (n : ℕ) (b c : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.disj b c) paths ρ = denote b paths ρ ∪ denote c paths ρ
  neg_eq : ∀ (n : ℕ) (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n),
    denote (.neg b) paths ρ = (denote b paths ρ)ᶜ
  monotone_body : ∀ (n : ℕ) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n),
    b.wellFormed → b.positiveGuarded 0 true false →
      Monotone (fun s => denote b paths (push s ρ))
  least_eq : ∀ (n : ℕ) (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n)
      (hw : b.wellFormed) (hg : b.positiveGuarded 0 true false),
    denote (.least b) paths ρ =
      (⟨fun s => denote b paths (push s ρ), monotone_body n b paths ρ hw hg⟩ :
        Set (Position n) →o Set (Position n)).lfp
  greatest_valid : ∀ (n : ℕ) (b : Body Atom n),
    b.wellFormed → b.positiveGuarded 0 true false → b.greatest.wellFormed
  greatest_eq : ∀ (n : ℕ) (b : Body Atom n) (paths : Assignment Atom n) (ρ : Environment n)
      (hw : b.wellFormed) (hg : b.positiveGuarded 0 true false),
    denote b.greatest paths ρ =
      (⟨fun s => denote b paths (push s ρ), monotone_body n b paths ρ hw hg⟩ :
        Set (Position n) →o Set (Position n)).gfp
  globally_valid : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n),
    b.wellFormed → (Body.globally p b).wellFormed
  eventually_valid : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n),
    b.wellFormed → (Body.eventually p b).wellFormed
  globally_eq : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n), b.wellFormed →
    denote (Body.globally p b) paths ρ = {j | ∀ k : ℕ, advance p k j ∈ denote b paths ρ}
  eventually_eq : ∀ (n : ℕ) (p : Fin n) (b : Body Atom n)
      (paths : Assignment Atom n) (ρ : Environment n), b.wellFormed →
    denote (Body.eventually p b) paths ρ = {j | ∃ k : ℕ, advance p k j ∈ denote b paths ρ}
  translate : {n : ℕ} → SynchronousBody Atom n → Body Atom n
  translate_valid : ∀ (n : ℕ) (b : SynchronousBody Atom n),
    (translate b).wellFormed ∧ (translate b).bound 0
  translate_eq : ∀ (n : ℕ) (b : SynchronousBody Atom n)
      (paths : Assignment Atom n) (ρ : Environment n),
    denote (translate b) paths ρ = synchronousDenote b paths
  hyperltl_eq : ∀ (n : ℕ) (traces : Set (Trace Atom))
      (φ : Prefix (SynchronousBody Atom) n) (paths : Assignment Atom n),
    satisfies denote traces (translatePrefix translate φ) paths ↔ hyperLTLSatisfies traces φ paths

/-- The fixpoint calculus H_μ for asynchronous hyperproperties, over a finite alphabet.
`Body` gives the atom, predicate, path-indexed next, disjunction, negation, and least-fixpoint
grammar; `Formula` adds the outer existential and universal path quantifiers. `closed` checks
predicate binding; path binding is enforced by the finite indices and the quantifier contexts.
`ClosedFormula` also requires positive, directly next-guarded fixpoints. Each denotation is a
set of vectors in ℕⁿ,
with Boolean set operations and least fixpoints of monotone operators. A next advances only
its own coordinate, allowing arbitrarily many steps on another path. Greatest fixpoints and
path-specific globally and eventually are derived without variable capture.

`satisfies` evaluates matrices at the zero vector and quantifies over the given trace set.
`modelChecking` uses labelled infinite runs from the unique initial state of `FiniteModel`;
the explicit finite-state, singleton-initial, and total-transition conditions match the
source's Kripke structures. `satisfiable` ranges over nonempty trace sets. `translate` preserves
the synchronous next/until semantics and path-quantifier prefix of HyperLTL.

Source: J. O. Gutsfeld, M. Müller-Olm, and C. Ohrem, “Automata and fixpoints for asynchronous
hyperproperties”, PACMPL 5 (POPL), 2021, pp. 1–29, doi:10.1145/3434319;
arXiv:2010.11605v1, preliminaries and “A μ-calculus for Hyperproperties”. -/
public def_wanted fixpointCalculus (Atom : Type u) [Finite Atom] : Calculus Atom

end Cslib.HMuWanted
