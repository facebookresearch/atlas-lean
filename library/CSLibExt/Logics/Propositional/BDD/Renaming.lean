/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.BDD.Basic

/-!
# Variable renaming of a binary decision diagram

Renaming the variables $v_1, \dots, v_k$ of a binary decision diagram $t$ simultaneously to
$w_1, \dots, w_k$ gives the switching function that evaluates $t$ after reading each $v_i$ from
$w_i$. A simultaneous variable renaming of $t$ is a reduced ordered binary decision diagram with
that evaluation.

## Main definitions

* `Cslib.Logic.LegacyPL.BDD.renameAssignment`: the assignment $\sigma_{\bar v \leftarrow \bar w}$.
* `Cslib.Logic.LegacyPL.BDD.renamedEval`: the renamed switching function
  $t_{\bar v \to \bar w}$.
* `Cslib.Logic.LegacyPL.BDD.IsRenaming`: $r$ is a simultaneous variable renaming
  $\mathrm{rename}(\bar v, \bar w, t)$.
-/

public section

namespace Cslib.Logic.LegacyPL.BDD

/-- **Renamed assignment.** For two lists of variables $\bar v = (v_1, \dots, v_k)$ and
$\bar w = (w_1, \dots, w_k)$ and an assignment $\sigma : \mathbb N \to \mathrm{Bool}$, the
assignment $\sigma_{\bar v \leftarrow \bar w}$ sends $v_i$ to $\sigma(w_i)$ for each
$1 \le i \le k$ and every $u \notin \{v_1, \dots, v_k\}$ to $\sigma(u)$. The repository page
cited below takes the two lists disjoint, of equal length $k \ge 0$ and with $2k$ pairwise
distinct entries; these are hypotheses of the definition, and the formula does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/propositional-logic/`
`binary-decision-diagrams/variable-renaming-of-a-bdd.md`, which credits [J.-P. Katoen, *Model
Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams (slide 34/47 (universality and
canonicity of ROBDDs: every switching function on a finite variable set has a unique ROBDD up to
isomorphism))][katoen2019lec18] (not read; unverified) and [J.-P. Katoen, *Model Checking*,
Lecture 19: Symbolic Model Checking with BDDs (slide 22/40 (renaming distinct state variables
$x_i$ into disjoint distinct primed copies $x'_i$))][katoen2019lec19] (not read; unverified). -/
@[expose] def renameAssignment (v w : List ℕ) (_hlen : v.length = w.length)
    (_hnodup : (v ++ w).Nodup) (σ : ℕ → Bool) (u : ℕ) : Bool :=
  match (v.zip w).lookup u with
  | some x => σ x
  | none => σ u

/-- **Simultaneously renamed switching function.** For two lists of variables
$\bar v = (v_1, \dots, v_k)$ and $\bar w = (w_1, \dots, w_k)$ and a binary decision diagram $t$,
the simultaneously renamed switching function $t_{\bar v \to \bar w} :
(\mathbb N \to \mathrm{Bool}) \to \mathrm{Bool}$ is
$t_{\bar v \to \bar w}(\sigma) = t.\mathrm{eval}(\sigma_{\bar v \leftarrow \bar w})$. The
repository page cited below takes the two lists as for the renamed assignment and the evaluation
of $t$ to depend only on $\{v_1, \dots, v_k\}$; these are hypotheses of the definition, and the
formula does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/propositional-logic/`
`binary-decision-diagrams/variable-renaming-of-a-bdd.md`, which credits [J.-P. Katoen, *Model
Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams (slide 34/47 (universality and
canonicity of ROBDDs: every switching function on a finite variable set has a unique ROBDD up to
isomorphism))][katoen2019lec18] (not read; unverified) and [J.-P. Katoen, *Model Checking*,
Lecture 19: Symbolic Model Checking with BDDs (slide 22/40 (renaming distinct state variables
$x_i$ into disjoint distinct primed copies $x'_i$))][katoen2019lec19] (not read; unverified). -/
@[expose] def renamedEval (v w : List ℕ) (hlen : v.length = w.length)
    (hnodup : (v ++ w).Nodup) (t : BDD)
    (_ht : ∀ σ τ : ℕ → Bool, (∀ x ∈ v, σ x = τ x) → t.eval σ = t.eval τ) (σ : ℕ → Bool) :
    Bool :=
  t.eval (renameAssignment v w hlen hnodup σ)

/-- **Simultaneous variable renaming.** For two lists of variables $\bar v = (v_1, \dots, v_k)$
and $\bar w = (w_1, \dots, w_k)$ and a binary decision diagram $t$, the simultaneous variable
renaming $\mathrm{rename}(\bar v, \bar w, t)$ denotes a reduced ordered binary decision diagram
(ROBDD) $r$ whose evaluation equals the renamed switching function $t_{\bar v \to \bar w}$.
Here `IsRenaming v w hlen hnodup t ht r` says that $r$ is such a diagram. The repository page
cited below takes the two lists disjoint, of equal length and with $2k$ pairwise distinct
entries, and the evaluation of $t$ to depend only on $\{v_1, \dots, v_k\}$; these are
hypotheses of the definition, and the formula does not use them.

Source: as defined on the repository page `graph/roadmap/Logic/propositional-logic/`
`binary-decision-diagrams/variable-renaming-of-a-bdd.md`, which credits [J.-P. Katoen, *Model
Checking*, Lecture 18: Reduced Ordered Binary Decision Diagrams (slide 34/47 (universality and
canonicity of ROBDDs: every switching function on a finite variable set has a unique ROBDD up to
isomorphism))][katoen2019lec18] (not read; unverified) and [J.-P. Katoen, *Model Checking*,
Lecture 19: Symbolic Model Checking with BDDs (slide 22/40 (renaming distinct state variables
$x_i$ into disjoint distinct primed copies $x'_i$))][katoen2019lec19] (not read; unverified). -/
@[expose] def IsRenaming (v w : List ℕ) (hlen : v.length = w.length)
    (hnodup : (v ++ w).Nodup) (t : BDD)
    (ht : ∀ σ τ : ℕ → Bool, (∀ x ∈ v, σ x = τ x) → t.eval σ = t.eval τ) (r : BDD) : Prop :=
  r.IsROBDD ∧ ∀ σ : ℕ → Bool, r.eval σ = renamedEval v w hlen hnodup t ht σ

end Cslib.Logic.LegacyPL.BDD
