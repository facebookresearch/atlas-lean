/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic
public import MathlibExt.Logic.TypedBackgroundTheory

/-!
# Syntax-guided synthesis problems

For a many-sorted first-order signature, a nonempty class of interpretations and a fresh
function symbol, a context-free grammar generates candidate terms of the result sort in the
formal parameters, written in prefix notation. A generated term solves the problem exactly when
expanding the symbol by this term makes the specification true in every interpretation in the
class under every assignment of the free inputs. Formal parameters, inputs and bound variables
are kept separate.
-/

@[expose] public section

open TypedFirstOrder

namespace Cslib.Synthesis.SyGuS

universe u v w x

variable {σ : Type u} {L : Signature.{u, v} σ} {dom : List σ} {r : σ} {Γ : σ → Type x}

/-- For a list of argument sorts, the formal parameters of sort $s$ are the positions in the
list carrying $s$. Positions distinguish parameters even when their sorts coincide. -/
abbrev Parameter (dom : List σ) (s : σ) := {i : Fin dom.length // dom.get i = s}

/-- The terminal alphabet for a signature $L$ and a list of parameter sorts consists of
parameter positions and function symbols of $L$, including their argument and result sorts. -/
inductive Token (L : Signature.{u, v} σ) (dom : List σ) : Type (max u v)
  | param (i : Fin dom.length)
  | func {ds : List σ} {s : σ} (g : L.Functions ds s)

/-- Write a term over a typed signature and its formal parameters as a word: a parameter gives
its position, and an application gives the function symbol followed by the words of its
arguments in order. A constant therefore gives just its symbol. -/
def prefixWord : {s : σ} → Term L (Parameter dom) [] s → List (Token L dom)
  | _, .free i => [.param i.val]
  | _, .app g ts => .func g :: (List.ofFn fun i ↦ prefixWord (ts i)).flatten

/-- Extend the function symbols of a signature $L$ by one fresh symbol $f$ with the given
list of argument sorts and result sort $r$, allowing the list to be empty. -/
inductive ExtendedFunction (L : Signature.{u, v} σ) (dom : List σ) (r : σ) :
    List σ → σ → Type (max u v)
  | original {ds : List σ} {s : σ} : L.Functions ds s → ExtendedFunction L dom r ds s
  | target : ExtendedFunction L dom r dom r

/-- The specification signature adds one function of the prescribed argument and result sorts
to the background signature $L$, leaving its sorts and relation symbols unchanged. -/
def extend (L : Signature.{u, v} σ) (dom : List σ) (r : σ) : Signature.{u, max u v} σ where
  Functions := ExtendedFunction L dom r
  Relations ds := ULift.{u} (L.Relations ds)

/-- In a term over a typed signature with only formal parameters as variables, simultaneously
replace each parameter by the corresponding argument of the same sort. The arguments share a
free variable family and a bound variable context, which become those of the resulting term. -/
def plug {Δ : List σ} (args : (i : Fin dom.length) → Term L Γ Δ (dom.get i)) :
    {s : σ} → Term L (Parameter dom) [] s → Term L Γ Δ s
  | _, .free ⟨i, h⟩ => h ▸ args i
  | _, .app g ts => .app g (fun i ↦ plug args (ts i))

/-- In a term over a signature extended by $f$, replace each call of $f$ by the given background
term of its result sort in its formal parameters, substituting the recursively expanded arguments
for those parameters. The result has the same sort in the same free and bound contexts. -/
def expandTerm {Δ : List σ} (e : Term L (Parameter dom) [] r) :
    {s : σ} → Term (extend L dom r) Γ Δ s → Term L Γ Δ s
  | _, .free a => .free a
  | _, .bound i => .bound i
  | _, .app (.original g) ts => .app g (fun i ↦ expandTerm e (ts i))
  | _, .app .target ts => plug (fun i ↦ expandTerm e (ts i)) e

/-- In a formula over a signature extended by $f$, replace every call of $f$ by the given
background term of its result sort in its formal parameters. First expand nested calls in the
arguments, then substitute the arguments simultaneously for the parameters without capture.
The free inputs and the enclosing bound variables retain their sorts and scopes. -/
def expand (e : Term L (Parameter dom) [] r) :
    {Δ : List σ} → Formula (extend L dom r) Γ Δ → Formula L Γ Δ
  | _, .falsum => .falsum
  | _, .equal t u => .equal (expandTerm e t) (expandTerm e u)
  | _, .atom p ts => .atom p.down (fun i ↦ expandTerm e (ts i))
  | _, .implies p q => .implies (expand e p) (expand e q)
  | _, .all s p => .all s (expand e p)

/-- **Syntax-guided synthesis problem.** Fix a typed first-order signature $L$, a fresh function
$f$ with argument sorts $s_1,\ldots,s_k$ and result sort $r$, and a family of free inputs by
sort. The formal parameters $y_1,\ldots,y_k$ are the argument positions with their respective
sorts. An instance gives a nonempty class of $L$-interpretations with nonempty carriers, a
context-free grammar generating only prefix words of $L$-terms of sort $r$ in those parameters,
and a formula over $L$ extended by $f$ with the given free inputs.

Source: [R. Alur et al., *Syntax-Guided Synthesis*
(FMCAD 2013)][alur2013sygus] (not read; unverified). -/
structure Problem (L : Signature.{u, v} σ) (dom : List σ) (r : σ) (Γ : σ → Type x) where
  /-- The background theory over the original signature. -/
  theory : BackgroundTheory.{u, v, w} L
  /-- The grammar uses only parameter positions and background function symbols. -/
  grammar : ContextFreeGrammar (Token L dom)
  /-- Every word generated from the start symbol represents a term of the required result sort. -/
  wellSorted : ∀ word ∈ Language.languageFrom grammar grammar.initial,
    ∃ e : Term L (Parameter dom) [] r, prefixWord e = word
  /-- The specification may call the fresh function and has no dangling bound variables. -/
  spec : Formula (extend L dom r) Γ []

/-- **Solution of a syntax-guided synthesis problem.** A background term $e$ of the unknown
function's result sort in its formal parameters solves the problem precisely when its prefix
word is generated from the grammar's start symbol and the specification holds in every
interpretation of the background theory for every assignment of the free inputs after replacing
each call by $e$ with the recursively expanded arguments substituted for its parameters without
capture.

Source: [R. Alur et al., *Syntax-Guided Synthesis*
(FMCAD 2013)][alur2013sygus] (not read; unverified). -/
def Problem.IsSolution (P : Problem L dom r Γ) (e : Term L (Parameter dom) [] r) : Prop :=
  prefixWord e ∈ Language.languageFrom P.grammar P.grammar.initial ∧
    P.theory.Valid (expand e P.spec)

end Cslib.Synthesis.SyGuS
