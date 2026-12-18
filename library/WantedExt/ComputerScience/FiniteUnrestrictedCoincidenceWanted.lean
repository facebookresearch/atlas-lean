/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.InclusionDependencies

@[expose] public section

namespace Cslib.Databases

universe u v

/-- **Finite and unrestricted implication coincide for functional and inclusion dependencies.**
Fix a countably infinite value domain `V` and a finite schema `S`. Both finite implication
(`Dependency.FinitelyImplies`) and unrestricted implication (`Dependency.Implies`) use the same
satisfaction relation (`Dependency.HoldsIn`) for schema dependencies. For every set `F` of
functional dependencies on `S` and every functional dependency `σ` on `S`, `F` finitely implies
`σ` if and only if `F` implies `σ` without restriction; the same equivalence holds when all
the hypotheses and the conclusion are inclusion dependencies.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
Theorem 9.2.3. The book also covers join dependencies, which this statement leaves out; for
functional dependencies alone the two-tuple argument follows the completeness proof of
Theorem 8.2.11. -/
public theorem_wanted finitelyImplies_iff_implies_fd_ind
    (S : RelationalSchema.{u, v}) (V : Type) (hV : Nonempty (ℕ ≃ V)) :
    (∀ (F : Set (Dependency S)) (R : S.Name) (f : FD (S.Attr R)),
      (∀ d ∈ F, ∃ (R' : S.Name) (f' : FD (S.Attr R')), d = Dependency.functional R' f') →
      (Dependency.FinitelyImplies V F (Dependency.functional R f) ↔
        Dependency.Implies V F (Dependency.functional R f))) ∧
    ∀ (F : Set (Dependency S)) (d : IND S),
      (∀ g ∈ F, ∃ (d' : IND S), g = Dependency.inclusion d') →
      (Dependency.FinitelyImplies V F (Dependency.inclusion d) ↔
        Dependency.Implies V F (Dependency.inclusion d))

end Cslib.Databases
