/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Basic

/-! # The method of conditional expectations on finite product spaces -/

@[expose] public section

open scoped BigOperators

namespace WantedExt.ComputerScience.ConditionalExpectations

variable {n : ℕ} {A : Fin n → Type*}

/-- Sum over full assignments `z`, weighting the payoff obtained by overwriting the first `k`
coordinates of `z` with those of `x` by the product of the original weights of `z`. When each
coordinate law is nonnegative and has total mass one, the fixed coordinates' weights sum out.
This gives the conditional expectation at positive-mass prefixes and uses the same continuation
at zero-mass prefixes, with no division by the prefix probability.

Source: S. Vadhan, [*Basic Derandomization Techniques*, CS 225, Spring 2009](https://people.seas.harvard.edu/~salil/cs225/spring09/lecnotes/Chap3.pdf), §3.4.1 (prefix probabilities for independent fair bits). The source does not define this weighted sum for general coordinate laws or zero-mass prefixes. -/
private noncomputable def prefixExpectation [∀ i, Fintype (A i)]
    (weight : ∀ i, A i → ℝ) (f : (∀ i, A i) → ℝ) (k : ℕ) (x : ∀ i, A i) : ℝ :=
  ∑ z : (∀ i, A i), (∏ i, weight i (z i)) * f (fun i => if i.val < k then x i else z i)

/-- Scan the coordinates in index order. At coordinate `i`, evaluate `score (i + 1)` on the
assignments obtained by setting that coordinate to each entry of `values i`. Keep the
assignment with the greatest score, breaking ties by the first occurrence in the list.
An empty list leaves the assignment unchanged.

Source: S. Vadhan, [*Basic Derandomization Techniques*, CS 225, Spring 2009](https://people.seas.harvard.edu/~salil/cs225/spring09/lecnotes/Chap3.pdf), §3.4.1 (successively fixing bits). The source does not specify the scan of arbitrary coordinate lists, the tie rule, or the empty-list convention. -/
private def greedyAssignment {β : Type*} [LinearOrder β] (values : ∀ i, List (A i))
    (score : ℕ → (∀ i, A i) → β) (initial : ∀ i, A i) : ∀ i, A i :=
  (List.finRange n).foldl (fun x i =>
    let best := (values i).foldl (fun (best : Option (A i × β)) a =>
      let q := score (i.val + 1) (Function.update x i a)
      match best with
      | none => some (a, q)
      | some (_, b) => if b < q then some (a, q) else best) none
    match best with
    | some (a, _) => Function.update x i a
    | none => x) initial

/-- **The method of conditional expectations on finite product spaces.** For each coordinate
$i<n$ let $w_i$ be nonnegative weights of total mass one on a finite set $A_i$, and let
$f:\prod_i A_i\to\mathbb R$ be a payoff. For $k\in\mathbb N$ and $x\in\prod_i A_i$, the prefix
expectation is $E_k(x)=\sum_z\bigl(\prod_i w_i(z_i)\bigr)\,f(x_{<k},z_{\ge k})$, where
$(x_{<k},z_{\ge k})$ agrees with $x$ on the coordinates $i<k$ and with $z$ elsewhere. It uses the
product law on the remaining coordinates even at a zero-mass prefix. Let $L_i$ be lists that
contain every value of $A_i$. Starting from an initial assignment, the greedy scan sets the
coordinates $i=0,\dots,n-1$ in turn, each to the first value in $L_i$ that maximizes $E_{i+1}$ of
the current assignment with that coordinate replaced. The resulting assignment $x$ satisfies
$E_{i+1}(x[i\mapsto a])\le E_{i+1}(x)$ for all $i<n$ and $a\in A_i$, and $E_k(x)\le E_{k+1}(x)$
for $k<n$, so the prefix expectations are nondecreasing, and $E_0\le f(x)$, where $E_0$ is the
expectation of $f$ under the product law.

Source: S. Vadhan, [*Basic Derandomization Techniques*, CS 225, Spring 2009](https://people.seas.harvard.edu/~salil/cs225/spring09/lecnotes/Chap3.pdf), §3.4.1 (successive fixing for a success indicator and independent fair bits). The source does not prove the statement for arbitrary finite coordinate laws, real-valued payoffs and the specified zero-mass continuation. -/
public theorem_wanted methodOfConditionalExpectations [∀ i, Fintype (A i)]
    (weight : ∀ i, A i → ℝ) (h_nonneg : ∀ i a, 0 ≤ weight i a)
    (h_sum : ∀ i, ∑ a, weight i a = 1) (f : (∀ i, A i) → ℝ)
    (values : ∀ i, List (A i)) (h_values : ∀ i a, a ∈ values i)
    (initial : ∀ i, A i) :
    let x := greedyAssignment values (prefixExpectation weight f) initial
    (∀ i a, prefixExpectation weight f (i.val + 1) (Function.update x i a) ≤
      prefixExpectation weight f (i.val + 1) x) ∧
    (∀ k < n, prefixExpectation weight f k x ≤ prefixExpectation weight f (k + 1) x) ∧
    prefixExpectation weight f 0 initial ≤ f x

end WantedExt.ComputerScience.ConditionalExpectations
