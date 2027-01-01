/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.ModelTheory.Syntax

/-!
# Heights and contexts of ground terms

For a first-order language `L`, whose function symbols form a ranked alphabet, `groundHeight t`
is the height of a ground term `t : L.Term Empty`: `1` at a constant and one more than the largest
height of the arguments otherwise. A context is a term `C : L.Term Unit` in which the variable
`()` occurs exactly once, that is `holeCount C = 1`; Mathlib's substitution
`C.subst fun _ => u` replaces that occurrence by `u`.

## References

* [F. Gécseg and M. Steinby, *Tree Automata* (Section 2.1, Definition 2.1.2, and Section 2.10,
  before Lemma 2.10.1)][gecseg2015treeArxiv].
-/

public section

namespace Cslib.Automata

open FirstOrder

/-- **Height of a ground term.** The height of a ground term over the ranked alphabet of
function symbols of `L`: a constant has height $1$, and $f(t_1, \ldots, t_n)$ with $n \ge 1$ has
height $1 + \max_i \mathrm{height}(t_i)$. This counts the nodes along a longest root-to-leaf
path, one more than the height of Gécseg and Steinby, which is $0$ at the leaves.

Source: [F. Gécseg and M. Steinby, *Tree Automata*, arXiv:1509.06233v1 (Section 2.1,
Definition 2.1.2, with heights counted from $0$ at the leaves)][gecseg2015treeArxiv]. -/
def groundHeight {L : Language} : L.Term Empty → ℕ
  | .var x => x.elim
  | .func _ ts => 1 + Finset.univ.sup fun i => groundHeight (ts i)

/-- The height of $f(t_1, \ldots, t_n)$ is one more than the largest height of its arguments,
and $1$ for a constant. -/
theorem groundHeight_func {L : Language} {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term Empty) :
    groundHeight (.func f ts) = 1 + Finset.univ.sup fun i => groundHeight (ts i) := by
  rw [groundHeight]

/-- **Occurrences of the variable in a term with one variable.** For a term `C : L.Term Unit`,
whose only variable is `()`, how many times that variable occurs in `C`. A *context* is a
term with exactly one occurrence, `holeCount C = 1`.

Source: [F. Gécseg and M. Steinby, *Tree Automata*, arXiv:1509.06233v1 (Section 2.10, the set
$T_\xi$ of trees in which the new letter $\xi$ appears exactly once, before
Lemma 2.10.1)][gecseg2015treeArxiv]. -/
def holeCount {L : Language} : L.Term Unit → ℕ
  | .var _ => 1
  | .func _ ts => ∑ i, holeCount (ts i)

/-- The variable occurs once in the term consisting of the variable alone. -/
theorem holeCount_var {L : Language} : holeCount (.var () : L.Term Unit) = 1 := by
  rw [holeCount]

/-- The occurrences of the variable in $f(C_1, \ldots, C_n)$ are those in its arguments. -/
theorem holeCount_func {L : Language} {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term Unit) :
    holeCount (.func f ts) = ∑ i, holeCount (ts i) := by
  rw [holeCount]

end Cslib.Automata
