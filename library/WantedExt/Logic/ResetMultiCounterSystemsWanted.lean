/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace WantedExt.Logic.ResetMultiCounterSystemsWanted

/-- **Counter operations.** The operation alphabet is
$\mathit{OP}=\{\mathit{inc},\mathit{dec},\mathit{res}\}$. -/
inductive Operation where
  /-- **Increment.** Add $1$ to the selected counter. -/
  | inc
  /-- **Decrement.** Subtract $1$ from the selected counter when it is positive. -/
  | dec
  /-- **Reset.** Set the selected counter to $0$. -/
  | res

/-- **Reset multi-counter systems.** A system $\mathcal M=(Q,C,\delta,Q_0)$ has finite
state and counter sets $Q$ and $C$, initial states $Q_0\subseteq Q$, and transitions
$\delta\subseteq Q\times\mathit{OP}\times C\times Q$. States, operations, and counters
are distinct kinds of symbols. The finiteness of $Q$ and $C$ restricts the systems considered
to the finite ones; the construction itself does not use it.

A run begins in $Q_0$ and is infinite or has length $3m+1$ for some $m\in\mathbb N$.
Each complete block of four symbols starting at position $3k$ is a transition in
$\delta$. The decrement positions must admit an injection into the positions of the
run: a decrement of $c$ must map to an earlier increment of $c$, with no reset of $c$
strictly between them. If $Q_0=\varnothing$, there are no runs. If $C=\varnothing$,
there are no transitions and the runs are exactly the one-symbol words from $Q_0$.

The system is a multi-counter system without resets precisely when $\delta$ contains
no reset transition. A state $q$ is reachable if some finite run contains $q$, and
repeatedly reachable if some infinite run has $\rho_{3k}=q$ for infinitely many $k$.

Source: N. Decker, P. Habermehl, M. Leucker and D. Thoma, “Ordered Navigation on
Multi-attributed Data Words,” CONCUR 2014, arXiv:1404.6064v1. -/
def_wanted resetMultiCounterSystemSemantics
    (Q : Type*) (C : Type*) [_finQ : Finite Q] [_finC : Finite C]
    (δ : Set (Q × Operation × C × Q)) (Q₀ : Set Q) :
    let A := Q ⊕ (Operation ⊕ C)
    let Word := List A ⊕ (ℕ → A)
    let state : Q → A := Sum.inl
    let op : Operation → A := fun o => Sum.inr (Sum.inl o)
    let counter : C → A := fun c => Sum.inr (Sum.inr c)
    let symbolAt : Word → ℕ → Option A := fun w i =>
      match w with
      | .inl xs => xs[i]?
      | .inr x => some (x i)
    { S : Set Word × Prop × Set Q × Set Q //
      let (runs, resetFree, reachable, repeatedlyReachable) := S
      (∀ w : Word,
        let atW := symbolAt w
        let pairAt (i : ℕ) (o : Operation) (c : C) : Prop :=
          atW i = some (op o) ∧ atW (i + 1) = some (counter c)
        let D := { i : ℕ // ∃ c : C, pairAt i .dec c }
        let P := { j : ℕ // atW j ≠ none }
        w ∈ runs ↔
          (∃ q ∈ Q₀, atW 0 = some (state q)) ∧
          (∀ xs : List A, w = Sum.inl xs →
            ∃ m : ℕ, xs.length = 3 * m + 1) ∧
          (∀ k : ℕ, atW (3 * k + 3) ≠ none →
            ∃ (p : Q) (o : Operation) (c : C) (q : Q),
              (p, o, c, q) ∈ δ ∧
              atW (3 * k) = some (state p) ∧
              pairAt (3 * k + 1) o c ∧
              atW (3 * k + 3) = some (state q)) ∧
          (∃ f : D → P, Function.Injective f ∧
            ∀ i : D, (f i).val < i.val ∧
              ∀ c : C, pairAt i.val .dec c →
                pairAt (f i).val .inc c ∧
                ∀ k : ℕ, (f i).val < k → k < i.val → ¬ pairAt k .res c)) ∧
      (Q₀ = ∅ → runs = ∅) ∧
      (IsEmpty C → δ = ∅ ∧
        ∀ w : Word, w ∈ runs ↔ ∃ q ∈ Q₀, w = Sum.inl [state q]) ∧
      (resetFree ↔ ∀ (p : Q) (c : C) (q : Q), (p, Operation.res, c, q) ∉ δ) ∧
      (∀ q : Q, q ∈ reachable ↔
        ∃ xs : List A, Sum.inl xs ∈ runs ∧ state q ∈ xs) ∧
      (∀ q : Q, q ∈ repeatedlyReachable ↔
        ∃ x : ℕ → A, Sum.inr x ∈ runs ∧
          ({ k : ℕ | x (3 * k) = state q } : Set ℕ).Infinite) }

end WantedExt.Logic.ResetMultiCounterSystemsWanted
