/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.AffineBetweenness

namespace AffineBetweennessTest

open FirstOrder AffineBetweenness

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def domain : Set Plane := {(0 : Plane)}
private def origin : domain := ⟨0, rfl⟩

-- Weak betweenness includes the degenerate case of three coincident points.
example : @Language.Structure.RelMap expansionLanguage domain (expansion domain ∅)
    3 ExpansionRelation.between (fun _ ↦ origin) := by
  apply (expansion_between_iff _ _).mpr
  simp

private def fullPlane : Set Plane := Set.univ
private def zeroPoint : fullPlane := ⟨0, Set.mem_univ _⟩
private noncomputable def unitPoint : fullPlane := ⟨EuclideanSpace.single 0 1, Set.mem_univ _⟩

private theorem zeroPoint_ne_unitPoint : (zeroPoint : Plane) ≠ (unitPoint : Plane) := by
  intro h
  have he := congrArg (fun p : Plane ↦ p 0) h
  simp [zeroPoint, unitPoint, EuclideanSpace.single] at he

-- The middle point, not either endpoint, is the one tested for betweenness.
example : @Language.Structure.RelMap expansionLanguage fullPlane (expansion fullPlane ∅)
    3 ExpansionRelation.between ![zeroPoint, zeroPoint, unitPoint] := by
  apply (expansion_between_iff _ _).mpr
  simp

example : ¬ @Language.Structure.RelMap expansionLanguage fullPlane (expansion fullPlane ∅)
    3 ExpansionRelation.between ![zeroPoint, unitPoint, zeroPoint] := by
  intro h
  have he : 0 = dist (zeroPoint : Plane) (unitPoint : Plane) +
      dist (unitPoint : Plane) (zeroPoint : Plane) := by
    simpa using (expansion_between_iff _ _).mp h
  exact (ne_of_gt (add_pos (dist_pos.mpr zeroPoint_ne_unitPoint)
    (dist_pos.mpr zeroPoint_ne_unitPoint.symm))) he.symm

example : @Language.Structure.RelMap expansionLanguage domain (expansion domain Set.univ)
    1 ExpansionRelation.mark (fun _ ↦ origin) :=
  Set.mem_univ _

example : ¬ @Language.Structure.RelMap expansionLanguage domain (expansion domain ∅)
    1 ExpansionRelation.mark (fun _ ↦ origin) := by
  intro h
  exact h

private def allMarked : expansionLanguage.Sentence :=
  .all (.rel ExpansionRelation.mark fun _ ↦ .var (.inr 0))

-- The same first-order sentence depends on the chosen predicate, with the domain fixed.
example : @Language.Sentence.Realize expansionLanguage domain (expansion domain Set.univ)
    allMarked := by
  intro p
  exact Set.mem_univ p

example : allMarked ∉ finiteUnaryExpansionTheory domain := by
  intro h
  have h0 := h ∅ Set.finite_empty
  exact h0 origin

example : allMarked ∉ unaryExpansionTheory domain := by
  intro h
  exact (show allMarked ∉ finiteUnaryExpansionTheory domain from fun hf ↦ hf ∅ Set.finite_empty
    origin) (unaryExpansionTheory_subset_finite domain h)

private noncomputable def horizontal (r : ℝ) : fullPlane :=
  ⟨EuclideanSpace.single 0 r, Set.mem_univ _⟩

private theorem fullPlane_infinite : Infinite (↥fullPlane) :=
  Infinite.of_injective horizontal fun a b h ↦ by
    have hp := congrArg (fun p : fullPlane ↦ (p : Plane) 0) h
    simpa [horizontal, EuclideanSpace.single] using hp

-- No finite predicate covers the plane, but the unrestricted class permits the full predicate.
example : allMarked.not ∈ finiteUnaryExpansionTheory fullPlane := by
  intro P hP hall
  have hinfinite : (Set.univ : Set fullPlane).Infinite :=
    Set.infinite_univ_iff.mpr fullPlane_infinite
  obtain ⟨p, _, hp⟩ := hinfinite.exists_notMem_finite hP
  exact hp (hall p)

example : allMarked.not ∉ unaryExpansionTheory fullPlane := by
  intro h
  exact h Set.univ (Set.mem_univ _) (fun p ↦ Set.mem_univ p)

private def noneMarked : expansionLanguage.Sentence :=
  let atom : expansionLanguage.BoundedFormula Empty 1 :=
    .rel ExpansionRelation.mark fun _ ↦ .var (.inr 0)
  .all atom.not

-- The finite expansion class also permits nonempty predicates.
example : noneMarked ∉ finiteUnaryExpansionTheory domain := by
  intro h
  exact h {origin} (Set.finite_singleton origin) origin (Set.mem_singleton origin)

end AffineBetweennessTest
