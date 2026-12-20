/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Basic.Finite.Prod
import Mathlib.Computability.Reduce

/-!
# Membership in a fixed Mihailova subgroup

For a fixed finite presentation, the input to the membership problem is a pair of signed
words, whereas the input to the quotient word problem is a single signed word.

## References

* [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
  (§1, p. 1, observation after the definition of the subgroup)][bogopolski2010mihailova]
  (not read; unverified).
-/

namespace Cslib.Decidability

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word WordProblemSolvable)

/-- **Membership in a fixed Mihailova subgroup and the quotient word problem.** Fix `n ≥ 2`
free generators and `m ≥ 0` signed relator words `R`. Let `π` be the quotient of the free group
by the normal closure of these relators. The Mihailova subgroup `M` of the direct square consists
of pairs with equal images under `π`. A multi-stack machine decides membership in `M` on pairs
of signed words if and only if it is computable whether a single signed word maps to the identity
under `π`. Neither input includes the presentation. The rank bound records the stated setting;
the reductions do not need it.

Source: [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
(§1, p. 1, observation after the definition of the subgroup)][bogopolski2010mihailova]
(not read; unverified). -/
public theorem tm2Decidable_mihailovaMembership_iff_wordProblemSolvable {n m : ℕ}
    (_hn : 2 ≤ n) (R : Fin m → Word n) :
    let π := PresentedGroup.mk (Set.range fun i ↦ FreeGroup.mk (R i))
    let M := (π.comp (MonoidHom.fst _ _)).eqLocus (π.comp (MonoidHom.snd _ _))
    TM2Decidable (fun p : Word n × Word n ↦ (FreeGroup.mk p.1, FreeGroup.mk p.2) ∈ M) ↔
      WordProblemSolvable π := by
  intro π M
  change TM2Decidable (fun p : Word n × Word n ↦ π (FreeGroup.mk p.1) = π (FreeGroup.mk p.2)) ↔ _
  rw [tm2Decidable_iff_computablePred, WordProblemSolvable]
  constructor
  · intro h
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun w ↦ (w, []), Computable.id.pair (Computable.const []), ?_⟩ h
    intro w
    simp only [← FreeGroup.one_eq_mk, map_one]
  · intro h
    have hinv : Primrec (FreeGroup.invRev (α := Fin n)) :=
      Primrec.list_reverse.comp (Primrec.list_map Primrec.id
        ((Primrec.dom_finite fun a : Fin n × Bool ↦ (a.1, !a.2)).comp₂ Primrec₂.right))
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun p ↦ p.1 ++ FreeGroup.invRev p.2,
        (Primrec.list_append.comp Primrec.fst (hinv.comp Primrec.snd)).to_comp, ?_⟩ h
    intro p
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv, mul_inv_eq_one]

end Cslib.Decidability
