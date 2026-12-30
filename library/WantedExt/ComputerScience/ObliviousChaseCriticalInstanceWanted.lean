/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.ObliviousChase

/-!
# The critical-instance lemma for the oblivious chase

The statement that the oblivious chase of a program over a signature $\Sigma$ terminates on every
database instance over $\Sigma$ if and only if it terminates on the one-element instance
$D_\Sigma$ whose element is a well of positivity
(`obliviousAllInstances_iff_obliviousTerminates_criticalInstance`).
-/

public section

set_option autoImplicit false

namespace Cslib.Databases.ObliviousChase

open Cslib.Databases.ConjunctiveQueries.WithConstants (Schema)
open Cslib.Databases.TgdEgdChase (TGD)

/-- **The critical-instance lemma for the oblivious chase.** The repository page states, as
Marnette's critical-instance lemma, that for a program $\mathcal T$ over a signature $\Sigma$
the oblivious $\mathcal T$-chase terminates on every database instance over $\Sigma$ if and only
if it terminates on $D_\Sigma$, the one-element instance over $\Sigma$ whose element is a well of
positivity. Here $\Sigma$ is a relational schema, a finite set of relation names each with an
arity $k_r$; a program over $\Sigma$ is a finite set of tuple-generating dependencies whose atoms
$r(t_1, \dots, t_k)$ all have a relation name $r$ of $\Sigma$, $k = k_r$ and only variables
$t_1, \dots, t_k$; a database instance over $\Sigma$ has only rows $(t_1, \dots, t_k)$ in relations
$r$ of $\Sigma$ with $k = k_r$; the oblivious chase is the least Herbrand model of the facts of the
instance and of the ground instances of the program, Skolemized with Skolem terms that depend on
all universally quantified variables of their dependency; it terminates if it is finite; and
$D_\Sigma$ has, for each relation name $r$ of $\Sigma$, the row $(0, \dots, 0)$ of length $k_r$ of
the constant $0$ in the relation $r$, and no other rows. Taking the constant $0$ as the element of
$D_\Sigma$ is introduced here.

Source: as stated on the repository page [Oblivious and semi-oblivious chase
termination](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/ComputerScience/databases/dependency-reasoning/chase-termination/oblivious-and-semi-oblivious-chase.md),
which attributes the lemma to Marnette without a reference and credits [Tomasz Gogacz and
Jerzy Marcinkowski, *All-Instances Termination of Chase is Undecidable* (Section 3.1,
Lemma 3)][gogacz2014allinstances] (not read; unverified). -/
public theorem_wanted obliviousAllInstances_iff_obliviousTerminates_criticalInstance
    (S : Schema) (𝒯 : Set TGD) (h𝒯 : chaseTermination.1.isProgram S 𝒯) :
    chaseTermination.1.obliviousAllInstances S 𝒯 ↔
      chaseTermination.1.obliviousTerminates 𝒯 (chaseTermination.1.criticalInstance S)

end Cslib.Databases.ObliviousChase
