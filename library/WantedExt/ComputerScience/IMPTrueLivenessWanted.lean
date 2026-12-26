/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.Liveness
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.FixedPoints

@[expose] public section

namespace Cslib.IMP

open Classical in
/-- **True liveness of an IMP command.** A live-out set $X$ is any set of natural-number
variable identifiers. Write $L_t(c,X)$ for the variables truly live before the command $c$.
Each map $X \mapsto L_t(c,X)$ is monotone for inclusion. With $\mathrm{vars}(a)$ and
$\mathrm{vars}(b)$ the syntactic occurrences in arithmetic and Boolean expressions, respectively:

* Skip returns $X$.
* Assignment $x := a$ returns $\mathrm{vars}(a)\cup(X\setminus\{x\})$ if $x\in X$ and $X$
  otherwise. In particular, the right-hand side of an assignment to a dead variable contributes
  no variables.
* A sequence $c_1;c_2$ returns $L_t(c_1,L_t(c_2,X))$.
* A conditional with guard $b$ returns $\mathrm{vars}(b)\cup L_t(c_1,X)\cup L_t(c_2,X)$.
* A loop `while b do c` returns the least fixed point of the monotone set map
  $F(Y)=\mathrm{vars}(b)\cup X\cup L_t(c,Y)$, in the complete lattice ordered by inclusion.

Guards are not evaluated. For a finite $X$, the iterates of $F$ from the empty set stay inside
$X$ together with the variables read syntactically in the loop, and some iterate stabilizes.
Any stable iterate from the empty set equals the loop's least fixed point; this last implication
also applies when $X$ is infinite. The syntactic read set is empty for skip, comes from the
right-hand side for assignment, unions the read sets for a sequence, and includes the guard's
variables and the read sets of the subcommands for a conditional or loop.

Source: T. Nipkow and G. Klein, *Concrete Semantics with Isabelle/HOL*, Springer, 2014,
[January 21, 2026 revision](https://concrete-semantics.org/concrete-semantics.pdf), §10.4,
pp. 174–177: the five equations, Lemma 10.30, Lemma 10.32, the finite bound on p. 176, and
Lemma 10.34. The read sets use `rvars` from Appendix A. -/
public def_wanted Cmd.trueLiveBefore :
    let aVars (a : AExp) : Set Nat := {v | AExp.Occurs v a}
    let bVars (b : BExp) : Set Nat := {v | BExp.Occurs v b}
    let readVars : Cmd → Set Nat := Cmd.rec (motive := fun _ => Set Nat)
      ∅ (fun _ a => aVars a) (fun _ _ s t => s ∪ t) (fun b _ _ s t => bVars b ∪ s ∪ t)
      (fun b _ s => bVars b ∪ s)
    let loop (L : Cmd → Set Nat →o Set Nat) (b : BExp) (c : Cmd) (X : Set Nat) :
        Set Nat →o Set Nat :=
      ⟨fun Y => bVars b ∪ X ∪ L c Y, fun _ _ h => sup_le_sup le_rfl ((L c).monotone h)⟩
    { L : Cmd → Set Nat →o Set Nat //
      (∀ X, L .skip X = X) ∧
      (∀ x a X, L (.assign x a) X = if x ∈ X then aVars a ∪ (X \ {x}) else X) ∧
      (∀ c₁ c₂ X, L (.seq c₁ c₂) X = L c₁ (L c₂ X)) ∧
      (∀ b c₁ c₂ X, L (.ite b c₁ c₂) X = bVars b ∪ L c₁ X ∪ L c₂ X) ∧
      (∀ b c X, L (.while b c) X = (loop L b c X).lfp) ∧
      (∀ b c (X : Set Nat), X.Finite →
        let F : Set Nat → Set Nat := loop L b c X
        let U := X ∪ readVars (.while b c)
        U.Finite ∧ (∀ n : Nat, F^[n] ∅ ⊆ U) ∧
          ∃ k : Nat, F^[k] ∅ = F (F^[k] ∅)) ∧
      (∀ b c X (k : Nat),
        let F : Set Nat → Set Nat := loop L b c X
        F^[k] ∅ = F (F^[k] ∅) → F^[k] ∅ = L (.while b c) X) }

end Cslib.IMP
