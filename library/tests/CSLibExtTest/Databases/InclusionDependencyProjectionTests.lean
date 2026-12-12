/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyProjection
import Mathlib.Data.Fin.Rev

/-!
# Tests for projection and permutation of inclusion dependencies

The source row is `(1,2,3)`. Each target row has an extra initial column, then `(1,2,3)` with
one entry replaced by zero. Dropping any one position leaves a matching pair, but no target
row matches the entire triple.
-/

namespace Cslib.Databases.InclusionDependencyProjectionTests

private def schema : RelationalSchema where
  Name := Bool
  Attr r := Fin (if r then 4 else 3)
  finite_attr _ := inferInstance

private def triple : IND schema := ⟨false, true, 3, .refl _, Fin.succEmb 3⟩

private def nearMiss (p : Fin 3) (a : Fin 4) : ℕ := if a = p.succ then 0 else a.val

private def rows : schema.Instance ℕ
  | false => {fun i : Fin 3 => i.val + 1}
  | true => Set.range nearMiss

-- Each deleted position has its own witness: the target row damaged at precisely that position.
private theorem dropOne (p : Fin 3) : (triple.reindex p.succAboveEmb).HoldsIn rows := by
  apply (IND.holdsIn_iff_exists_row _ _).2
  rintro _ (rfl : _ = _)
  refine ⟨nearMiss p, ⟨p, rfl⟩, fun i => ?_⟩
  change (p.succAbove i).val + 1 = nearMiss p (p.succAbove i).succ
  simp [nearMiss, p.succAbove_ne i]

-- To match the full tuple, the same target row would also have to match its damaged position.
private theorem noTriple : ¬ triple.HoldsIn rows := by
  intro h
  obtain ⟨_, ⟨p, rfl⟩, he⟩ := (triple.holdsIn_iff_exists_row rows).1 h _ rfl
  have hp : p.val + 1 = nearMiss p p.succ := he p
  simp [nearMiss] at hp

-- Even taking all three binary projections as premises does not recover the ternary IND.
example : ¬ Dependency.FinitelyImplies ℕ
    (Set.range fun p : Fin 3 => Dependency.inclusion (triple.reindex p.succAboveEmb))
    (.inclusion triple) := by
  intro h
  apply noTriple (h rows ?_ ?_)
  · intro R
    cases R
    · exact Set.finite_singleton _
    · exact Set.finite_range _
  · rintro _ ⟨p, rfl⟩
    exact dropOne p

private def outer : IND schema := triple.reindex (1 : Fin 3).succAboveEmb

-- Read the outer pair in reverse: source positions (2,0) correspond to target columns (3,1).
-- Reversing only the source instead asks target column 1 to contain 3; it contains 0 or 1.
example : (outer.reindex Fin.revPerm.toEmbedding).HoldsIn rows ∧
    ¬ (IND.mk outer.source outer.target outer.arity
      (Fin.revPerm.toEmbedding.trans outer.lhs) outer.rhs).HoldsIn rows := by
  constructor
  · exact IND.holdsIn_reindex (d := outer) _ (dropOne 1)
  · intro h
    obtain ⟨_, ⟨p, rfl⟩, he⟩ := (IND.holdsIn_iff_exists_row _ rows).1 h _ rfl
    have bad : (3 : ℕ) = nearMiss p 1 := he (0 : Fin 2)
    by_cases hcol : (1 : Fin 4) = p.succ <;> simp [nearMiss, hcol] at bad

-- A permutation cannot rescue the failing full dependency either.
example : ¬ (triple.reindex Fin.revPerm.toEmbedding).HoldsIn rows :=
  fun h => noTriple ((triple.holdsIn_reindex_perm_iff Fin.revPerm rows).1 h)

-- Pin the column order itself, not just satisfaction, which is invariant under permutation.
example : let rev := outer.reindex Fin.revPerm.toEmbedding
    (rev.lhs (0 : Fin 2), rev.lhs (1 : Fin 2)) = ((2, 0) : Fin 3 × Fin 3) ∧
    (rev.rhs (0 : Fin 2), rev.rhs (1 : Fin 2)) = ((3, 1) : Fin 4 × Fin 4) := ⟨rfl, rfl⟩

private def emptyCols : Fin 0 ↪ Fin triple.arity := Function.Embedding.ofIsEmpty

-- At zero arity any target row works, even though none matched the full triple.
example : (triple.reindex emptyCols).HoldsIn rows :=
  (triple.holdsIn_reindex_zero_iff _ _).2 fun _ => ⟨nearMiss 0, ⟨0, rfl⟩⟩

private def sourceOnly : schema.Instance ℕ
  | false => {fun _ => 0}
  | true => ∅

-- With no target rows even the empty projection fails; with no source rows it holds.
example : ¬ (triple.reindex emptyCols).HoldsIn sourceOnly := by
  intro h
  exact Set.not_nonempty_empty ((triple.holdsIn_reindex_zero_iff _ _).1 h ⟨_, rfl⟩)

example : (triple.reindex emptyCols).HoldsIn (V := Empty) (fun _ => ∅) :=
  (triple.holdsIn_reindex_zero_iff _ _).2 fun h => (Set.not_nonempty_empty h).elim

-- Over an arbitrary domain, the full triple alone entails the reordered outer pair.
example (V : Type*) : Dependency.Implies V {.inclusion triple}
    (.inclusion (outer.reindex Fin.revPerm.toEmbedding)) := by
  have h : Dependency.Implies V {.inclusion triple} (.inclusion triple) :=
    fun _ hF => hF _ rfl
  exact (h.reindex (1 : Fin 3).succAboveEmb).reindex Fin.revPerm.toEmbedding

open FiniteImplication in
-- Start from a consequence that is finite-only on ℕ; projecting it needs no unrestricted proof.
example : Dependency.FinitelyImplies ℕ deps (.inclusion (indBA.reindex
    (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin indBA.arity))) :=
  (finitelyImplies_indBA ℕ).reindex _

end Cslib.Databases.InclusionDependencyProjectionTests
