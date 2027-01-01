/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.AdjacencyMatrix
public import CSLibExt.Computability.WLIdentification
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.ContinuityAndCompatibilityEquationsWanted

open Cslib.Algorithms.Lean (AdjacencyMatrix)
open CSLibExt.Computability
open scoped BigOperators NNReal

/-- **Continuity and compatibility equations.** For finite simple graphs on $U,V$ with
adjacency matrices $A,B$, an assignment has one variable $X_p$ for every
$p\subseteq U\times V$ with $|p|\le t$. Write $p+ab=p\cup\{(a,b)\}$.

The equation $\mathrm{Cont}(0)$ is $X_\varnothing=1$. For $1\le\ell\le t$, the equations
$\mathrm{Cont}(\ell)$ require $X_p=\sum_{b'\in V}X_{p+ab'}=\sum_{a'\in U}X_{p+a'b}$
for every $p$ of size $\ell-1$, $a\in U$, and $b\in V$. On the same indices,
$\mathrm{Comp}(\ell)$ requires
$\sum_{a'\in U}A_{aa'}X_{p+a'b}=\sum_{b'\in V}X_{p+ab'}B_{b'b}$.
The equations $\mathrm{Comp}^{c}(\ell)$ use the two loop-free complement matrices instead.

Each family specifies which assignments satisfy its equations, both in ordinary arithmetic
on $\mathbb{R}_{\ge 0}$ and on bits with disjunction for sum and conjunction for product.
Nonemptiness of the vertex sets and positivity of $t$ restrict the inputs, not the construction.

Source: M. Grohe and M. Otto, *Pebble Games and Linear Equations*, Journal of Symbolic
Logic 80(3) (2015), 797–844. -/
def_wanted continuityAndCompatibilityEquations
    (G H : WLIdentification.Graph) (_hG : 0 < G.order) (_hH : 0 < H.order)
    (t : ℕ) (_ht : 0 < t) :
    let U := Fin G.order
    let V := Fin H.order
    let Idx := {p : Finset (U × V) // p.card ≤ t}
    let emptyIndex : Idx := ⟨∅, Nat.zero_le t⟩
    let matrix (J : WLIdentification.Graph) (complement : Bool) : AdjacencyMatrix J.order :=
      ⟨fun i j => if complement then decide (i ≠ j ∧ ¬ J.graph.Adj i j)
                  else decide (J.graph.Adj i j)⟩
    let families (K : Type) (zero one : K)
        (sumU : (U → K) → K) (sumV : (V → K) → K) : Type :=
      let Assignment := Idx → K
      let entryAfterInsert (X : Assignment) (p : Idx) (a : U) (b : V) : K :=
        let q := insert (a, b) p.val
        -- Every use below has p.val.card < t, so the union is in bounds.
        if hq : q.card ≤ t then X ⟨q, hq⟩ else zero
      {E : (Fin (t + 1) → Assignment → Prop) × (Bool → Fin t → Assignment → Prop) //
        (∀ X : Assignment, E.1 0 X ↔ X emptyIndex = one) ∧
        (∀ (j : Fin t) (X : Assignment), E.1 j.succ X ↔
          ∀ (p : Idx), p.val.card = j.val → ∀ (a : U) (b : V),
            X p = sumV (fun b' => entryAfterInsert X p a b') ∧
            X p = sumU (fun a' => entryAfterInsert X p a' b)) ∧
        (∀ (c : Bool) (j : Fin t) (X : Assignment), E.2 c j X ↔
          ∀ (p : Idx), p.val.card = j.val → ∀ (a : U) (b : V),
            sumU (fun a' =>
              if (matrix G c).hasEdge a a' then entryAfterInsert X p a' b else zero) =
            sumV (fun b' =>
              if (matrix H c).hasEdge b' b then entryAfterInsert X p a b' else zero)) }
    families ℝ≥0 0 1 (fun f => ∑ a : U, f a) (fun f => ∑ b : V, f b) ×
      families Bool false true (fun f => (List.finRange G.order).any f)
        (fun f => (List.finRange H.order).any f)

end WantedExt.TheoryOfComputation.ContinuityAndCompatibilityEquationsWanted
