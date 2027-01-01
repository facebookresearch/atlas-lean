/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.TheoryOfComputation.CombinatorialSubstitutionLoops
public import Mathlib.Data.List.TFAE

/-!
# Consistency on a pattern and loops: wanted statement

`Semantics.consistentOn_tfae_loops`: a combinatorial substitution is consistent on a covered
pattern exactly when every loop of the pattern has image vector `0`, and exactly when every simple
loop of the pattern has image vector `0`. The loops are those of
`CSLibExt.TheoryOfComputation.CombinatorialSubstitutionLoops`.
-/

public section

universe u

namespace Cslib.CombinatorialSubstitutionWanted

/-- **Consistency on a pattern is characterized by loops.** Let `S` be a semantics of a
substitution $\sigma$ and let `P` be a $\mathcal C_\sigma$-covered pattern (`S.covered P`). The
following three conditions coincide:

1. consistency of $\sigma$ on `P` (`S.consistentOn P`);
2. every loop $\gamma$ of `P` (`S.IsLoopOf P γ`) has image vector $\mathbf w_\sigma(\gamma) = 0$;
3. every simple loop $\gamma$ of `P` (`S.IsSimpleLoopOf P γ`) has image vector
   $\mathbf w_\sigma(\gamma) = 0$.

Source: [T. Jolivet and J. Kari, *Consistency of multidimensional combinatorial substitutions*
(Proposition 2.2, p. 4)][jolivet2014consistency]; the ATLAS roadmap page *Consistency of a
substitution on a pattern is characterized by loops*. -/
theorem_wanted Semantics.consistentOn_tfae_loops {d : ℕ} {A : Type u} {σ : Substitution d A}
    (S : Semantics σ) {P : Pattern d A} (hP : S.covered P) :
    List.TFAE [S.consistentOn P,
      ∀ γ, S.IsLoopOf P γ → S.imageVector γ = some 0,
      ∀ γ, S.IsSimpleLoopOf P γ → S.imageVector γ = some 0]

end Cslib.CombinatorialSubstitutionWanted
