/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Logic.TermRewritingSystems
public import Mathlib.ModelTheory.Syntax

@[expose] public section

namespace WantedExt.Logic.CriticalPairsWanted

open FirstOrder
open FirstOrder.Language

universe u v w

/-- **Subterm at a position.** For a first-order term $t$, a position $p$ (a list of argument
indices, each $0 \le i < n$ at an $n$-ary function symbol) and a term $s$, the relation $t|_p = s$
holds when $s$ is the subterm of $t$ at position $p$: every term is its own subterm at the empty
position, and the subterm of an application $f(t_0, \dots, t_{n-1})$ at position $i \cdot p$ is the
subterm of $t_i$ at $p$. -/
private inductive SubtermAt (L : Language.{u, v}) (V : Type w) :
    L.Term V → List ℕ → L.Term V → Prop where
  | root (t : L.Term V) : SubtermAt L V t [] t
  | func {n : ℕ} (f : L.Functions n) (args : Fin n → L.Term V) (i : Fin n)
      (p : List ℕ) (s : L.Term V) :
      SubtermAt L V (args i) p s → SubtermAt L V (.func f args) (i.val :: p) s

/-- **Replacement at a position.** For a first-order term $t$, a position $p$ (a list of argument
indices, each $0 \le i < n$ at an $n$-ary function symbol), a term $s$ and a term $u$, the relation
$t[s]_p = u$ holds when $u$ is $t$ with the subterm at position $p$ replaced by $s$: replacement at
the empty position gives $s$ itself, and replacement in an application $f(t_0, \dots, t_{n-1})$ at
position $i \cdot p$ rebuilds the application with $t_i$ replaced. -/
private inductive ReplaceAt (L : Language.{u, v}) (V : Type w) :
    L.Term V → List ℕ → L.Term V → L.Term V → Prop where
  | root (t s : L.Term V) : ReplaceAt L V t [] s s
  | func {n : ℕ} (f : L.Functions n) (args : Fin n → L.Term V) (i : Fin n)
      (p : List ℕ) (s a : L.Term V) :
      ReplaceAt L V (args i) p s a →
        ReplaceAt L V (.func f args) (i.val :: p) s (.func f (Function.update args i a))

/-- **Critical pairs of a term rewriting system.** Let $R$ be a set of rewrite rules $l \to r$
over a signature, over an infinite set of variables $V$ with decidable equality (the source's
convention that fresh variables are always available), satisfying the legality conditions of a term
rewriting system (every left side is a nonvariable term and every variable of a right side occurs on
the left). The set of critical pairs of $R$ consists of exactly the pairs obtained as follows: for a
rule $l_1 \to r_1$ of $R$ and a variant $l_2 \to r_2$ of a rule $l_2' \to r_2'$ of $R$, obtained by
a bijective renaming of variables, that shares no variables with $l_1 \to r_1$, a position $p$ of
$l_1$ whose subterm $l_1|_p$ is not a variable, where $p$ is nonempty when both rules come from the
same rule of $R$, and a most general unifier $\sigma$ of $l_1|_p$ and $l_2$ (a unifier through which
every other unifier factors), the pair $(\sigma(r_1), \sigma(l_1)[\sigma(r_2)]_p)$ is critical. When
$R$ is finite, there are only finitely many such pairs up to simultaneous bijective renaming of
variables. The legality conditions on $R$ are the source's setting; the definition does not use
them.

Sources: U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for
Informatics, 2019/20, §4.4 (definition of critical pairs and the note on overlaps of a rule with
itself; finiteness: Corollary 4.16 and its proof),
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. -/
public def_wanted criticalPairs (L : Language.{u, v}) (V : Type w) [DecidableEq V] [Infinite V]
    (R : Set (L.Term V × L.Term V))
    (_hR : (TermRewritingWanted.termRewritingSemantics L V).isSystem R) :
    { S : Set (L.Term V × L.Term V) //
      (∀ cp : L.Term V × L.Term V, cp ∈ S ↔
        ∃ (l₁ r₁ l₂' r₂' l₂ r₂ : L.Term V) (π : Equiv.Perm V) (p : List ℕ) (s : L.Term V)
          (σ : V → L.Term V),
          (l₁, r₁) ∈ R ∧
          (l₂', r₂') ∈ R ∧
          l₂ = l₂'.relabel π ∧
          r₂ = r₂'.relabel π ∧
          Disjoint (l₁.varFinset ∪ r₁.varFinset) (l₂.varFinset ∪ r₂.varFinset) ∧
          SubtermAt L V l₁ p s ∧
          (∀ x : V, s ≠ .var x) ∧
          ((l₁, r₁) = (l₂', r₂') → p ≠ []) ∧
          s.subst σ = l₂.subst σ ∧
          (∀ τ : V → L.Term V, s.subst τ = l₂.subst τ →
            ∃ ρ : V → L.Term V, ∀ x : V, τ x = (σ x).subst ρ) ∧
          cp.1 = r₁.subst σ ∧
          ReplaceAt L V (l₁.subst σ) p (r₂.subst σ) cp.2) ∧
      (R.Finite →
        ∃ F : Finset (L.Term V × L.Term V), ∀ cp ∈ S, ∃ cp' ∈ F, ∃ π₀ : Equiv.Perm V,
          cp'.1.relabel π₀ = cp.1 ∧ cp'.2.relabel π₀ = cp.2) }

end WantedExt.Logic.CriticalPairsWanted
