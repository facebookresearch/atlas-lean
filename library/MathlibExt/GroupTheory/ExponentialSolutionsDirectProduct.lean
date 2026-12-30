/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.SetNotation

/-!
# Integer exponent equations in a direct product

A list of pairs `(g, x)` records the factors of an ordered product, with a group element `g`
as base and a variable `x` as exponent. The same variable can occur in several factors.
-/

@[expose] public section

namespace GroupKnapsack

variable {X : Type*} {n : ℕ}

/-- For a group $G$, a list $E$ of pairs $(g,x)$ in $G × X$ and a target $t$ in $G$, the set
of assignments $v : X → ℤ$ for which the ordered product of the factors $g^{v(x)}$ is $t$.
The empty product is the identity. Variables absent from the list are unrestricted. -/
def intSolutions {G : Type*} [instG : Group G] (E : List (G × X)) (t : G) : Set (X → ℤ) :=
  {v | (E.map fun p => p.1 ^ v p.2).prod = t}

/-- Given $n$ types $G_i$ with distinguished elements $1$ and lists $E_i$ of pairs in
$G_i × X$, concatenate the lists in increasing index order, replacing each base in $E_i$
by the tuple with that base in coordinate $i$ and $1$ elsewhere. Keep each variable name
unchanged. For $n = 0$ the result is the empty list. -/
def directProductExpression {G : Fin n → Type*} [instG : ∀ i, One (G i)]
    (E : ∀ i, List (G i × X)) : List ((∀ i, G i) × X) :=
  ((List.finRange n).map fun i => (E i).map fun p => (Pi.mulSingle i p.1, p.2)).flatten

/-- For a nonempty finite sequence of groups $G_i$, take targets $t_i$ and ordered lists $E_i$
of pairs of bases in $G_i$ and exponent variables in a common set $X$. Embed each base in its
own coordinate, filling the others with identities, and concatenate in increasing index order.
The integer assignments on $X$ making this product equal to the target tuple are exactly the
intersection of the solution sets for the individual targets. Names may repeat within or across
lists, unused names are unrestricted, and an empty list evaluates to the identity.

Source: [D. König, M. Lohrey and G. Zetzsche, *Knapsack and subset sum problems in nilpotent,
polycyclic, and co-context-free groups* (arXiv:1507.05145v1, §6.1, Lemma 6.1,
p. 10)][koenigLohreyZetzsche2016knapsackNilpotent] (not read; unverified). -/
lemma intSolutions_directProductExpression {G : Fin (n + 1) → Type*} [instG : ∀ i, Group (G i)]
    (E : ∀ i, List (G i × X)) (t : ∀ i, G i) :
    intSolutions (directProductExpression E) t = ⋂ i, intSolutions (E i) (t i) := by
  ext v
  simp only [intSolutions, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
  apply forall_congr'
  intro i
  rw [Pi.list_prod_apply]
  simp only [directProductExpression, List.map_flatten, List.prod_flatten, List.map_map,
    Function.comp_def, Pi.pow_apply]
  rw [List.prod_map_eq_pow_single i, List.count_finRange, pow_one]
  · simp only [Pi.mulSingle_eq_same]
  · intro j hji _
    simp only [Pi.mulSingle_eq_of_ne hji.symm, one_zpow, List.prod_map_one]

end GroupKnapsack
