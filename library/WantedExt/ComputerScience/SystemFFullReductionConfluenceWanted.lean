/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.SystemF.FullReduction
public import Mathlib.Logic.Relation

/-!
# Confluence of full reduction in System F

The wanted statement that full reduction of well-typed scoped terms of pure System F, which
contracts term and type beta redexes anywhere, is confluent: two reduction sequences from one
well-typed term can be continued to a common term.
-/

public section

namespace Cslib.Languages.LambdaCalculus.SystemF

/-- **Confluence of full reduction in System F.** Let $M$ be a well-typed scoped term of
Church-style System F in a fixed type-variable context and a fixed term context $\Gamma$, and
write $M \to_F^* N$ when $M$ reduces to $N$ by zero or more full reduction steps, which contract
term and type beta redexes at any position, including under term and type binders. If
$M \to_F^* N_1$ and $M \to_F^* N_2$, then there is a scoped term $P$ of System F in the same
contexts with $N_1 \to_F^* P$ and $N_2 \to_F^* P$.

Sources:
- [J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types* (§11.5.1, p. 89, with §4.1,
  p. 22)][girard1989proofs]
- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes,
  University of Copenhagen, May 1998 (§12.3, Definition 12.3.8, p. 199) (not read; unverified) -/
theorem_wanted fullStep_confluent {n m : Nat} {Γ : Ctx n m} {A : Ty n} {M N₁ N₂ : Tm n m}
    (hM : Typing Γ M A) (h₁ : Relation.ReflTransGen FullStep M N₁)
    (h₂ : Relation.ReflTransGen FullStep M N₂) :
    ∃ P : Tm n m, Relation.ReflTransGen FullStep N₁ P ∧ Relation.ReflTransGen FullStep N₂ P

end Cslib.Languages.LambdaCalculus.SystemF
