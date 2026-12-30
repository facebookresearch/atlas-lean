/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.SetTheory.Cardinal.Order
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Generating sets of free groups

Send a free basis of a free group to the standard basis of a free abelian group. The images of
the elements of a generating set span this abelian group, and a spanning set is at least as large
as a basis.
-/

open Cardinal

universe u v

/-- **A generating set of a free group is at least as large as a free basis.** Let $F$ be a free
group with a free basis indexed by a set $I$, and let $T$ be a subset that generates $F$. Then the
cardinality of $I$ is at most that of $T$, even when they are infinite. The cardinalities are
compared in a common universe. A free generating set $S$ of $F$ is the case where $I = S$ and the
basis is the inclusion of $S$ in $F$.

See also Clara Löh, Geometric Group Theory, lecture notes, Universität Regensburg, summer semester
2022 (version of July 29, 2022) (not read; unverified), and J. S. Milne, Group Theory, version 4.01
(November 6, 2025) (not read; unverified). This formalization makes no claim of independence or
priority. -/
public theorem FreeGroupBasis.lift_cardinalMk_le_of_closure_eq_top {ι : Type u} {F : Type v}
    [Group F] (b : FreeGroupBasis ι F) {T : Set F} (hT : Subgroup.closure T = ⊤) :
    Cardinal.lift.{v} #ι ≤ Cardinal.lift.{u} #T := by
  let c : Module.Basis ι ℤ (ι →₀ ℤ) := Finsupp.basisSingleOne
  let φ : F →* Multiplicative (ι →₀ ℤ) := b.lift fun i => .ofAdd (c i)
  let J : Set (ι →₀ ℤ) := (fun x => (φ x).toAdd) '' T
  have hJ : Submodule.span ℤ J = ⊤ := by
    have h : Subgroup.closure T ≤ (Submodule.span ℤ J).toAddSubgroup.toSubgroup.comap φ :=
      (Subgroup.closure_le _).mpr fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
    rw [eq_top_iff, ← c.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : φ (b i) = .ofAdd (c i) := congrFun (b.lift.symm_apply_apply _) i
    have hm : φ (b i) ∈ (Submodule.span ℤ J).toAddSubgroup.toSubgroup :=
      h (hT ▸ Subgroup.mem_top (b i))
    rwa [hi] at hm
  calc
    Cardinal.lift.{v} #ι = Cardinal.lift.{v} #(Set.range c) := by rw [mk_range_eq _ c.injective]
    _ ≤ Cardinal.lift.{v} #J := Cardinal.lift_le.mpr (c.le_span hJ)
    _ ≤ Cardinal.lift.{u} #T := mk_image_le_lift
