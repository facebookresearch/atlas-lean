/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.Reduce
public import Mathlib.ModelTheory.Semantics

@[expose] public section

namespace WantedExt.ComputerScience.PiOneOneCompleteWanted

/-- **$\Pi^1_1$-completeness under computable many-one reductions.**
A predicate $P$ is $\Pi^1_1$ if there is a single first-order formula $\varphi$ with
equality in the language of $0,1,+,\times$ and one unary function symbol such that, for
every $n\in\mathbb N$, $P(n)\iff(\forall f:\mathbb N\to\mathbb N,\ \varphi(n,f))$.
Here the formula is evaluated in the standard natural numbers, its only possible free
number variable has value $n$, and the unary symbol is interpreted by $f$.

A set $B\subseteq\mathbb N$ is $\Pi^1_1$-complete if its membership predicate is
$\Pi^1_1$ and, for every $A\subseteq\mathbb N$ whose membership predicate is $\Pi^1_1$,
there is a total computable $g:\mathbb N\to\mathbb N$ such that
$(n\in A)\iff(g(n)\in B)$ for every $n\in\mathbb N$.

Source: Benedetto Intrigila and Richard Statman, *Solution of a Problem of Barendregt
on Sensible λ-Theories*, Logical Methods in Computer Science 2(4), paper 5 (2006),
DOI: 10.2168/LMCS-2(4:5)2006. -/
def_wanted isPiOneOneComplete :
    let L : FirstOrder.Language.{0, 0} :=
      { Functions := fun
          | 0 => Bool
          | 1 => Unit
          | 2 => Bool
          | _ => Empty
        Relations := fun _ => Empty }
    let interp (f : ℕ → ℕ) : L.Structure ℕ :=
      { funMap := fun {k} =>
          match k with
          | 0 => fun b _ => if b then 1 else 0
          | 1 => fun _ v => f (v 0)
          | 2 => fun b v => if b then v 0 * v 1 else v 0 + v 1
          | _ + 3 => fun e _ => Empty.elim e
        RelMap := fun {_} e _ => Empty.elim e }
    let pi11 (P : ℕ → Prop) : Prop :=
      ∃ φ : L.Formula Unit, ∀ n : ℕ, P n ↔ ∀ f : ℕ → ℕ,
        letI : L.Structure ℕ := interp f
        φ.Realize (fun _ : Unit => n)
    { C : Set ℕ → Prop // ∀ B : Set ℕ, C B ↔
        pi11 (fun n => n ∈ B) ∧
          ∀ A : Set ℕ, pi11 (fun n => n ∈ A) →
            ManyOneReducible (fun n : ℕ => n ∈ A) (fun n : ℕ => n ∈ B) }

end WantedExt.ComputerScience.PiOneOneCompleteWanted
