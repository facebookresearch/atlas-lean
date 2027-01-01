/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.Product
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Elementary subgroups over product rings

The coefficient projections identify the elementary subgroup over a product ring with the
product of the two elementary subgroups, without a commutativity or positive-rank hypothesis.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

universe u v w

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {R : Type v} {S : Type w} [Ring R] [Ring S]

private theorem prodSemiringEquiv_elementary (i j : n) (hij : i ≠ j) (a : R × S) :
    prodSemiringEquiv (R := R) (S := S) n (elementary i j hij a) =
      (elementary i j hij a.1, elementary i j hij a.2) := by
  apply Prod.ext
  · exact (prodSemiringEquiv_apply_fst (R := R) (S := S) n _).trans
      (mapRingHom_elementary (RingHom.fst R S) i j hij a)
  · exact (prodSemiringEquiv_apply_snd (R := R) (S := S) n _).trans
      (mapRingHom_elementary (RingHom.snd R S) i j hij a)

/-- The product equivalence on general linear groups sends the elementary subgroup over
`R × S` onto the product of the elementary subgroups over `R` and `S`. -/
theorem elementarySubgroup_map_prodSemiringEquiv (n : Type u) [Fintype n] [DecidableEq n] :
    (elementarySubgroup n (R × S)).map
        (prodSemiringEquiv (R := R) (S := S) n).toMonoidHom =
      (elementarySubgroup n R).prod (elementarySubgroup n S) := by
  let e := prodSemiringEquiv (R := R) (S := S) n
  let H := (elementarySubgroup n (R × S)).map e.toMonoidHom
  change H = (elementarySubgroup n R).prod (elementarySubgroup n S)
  apply le_antisymm
  · intro p hp
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hp
    change (e g).1 ∈ elementarySubgroup n R ∧ (e g).2 ∈ elementarySubgroup n S
    constructor
    · simpa only [e, prodSemiringEquiv_apply_fst] using
        ElementarySubgroup.mapRingHom_mem (RingHom.fst R S) hg
    · simpa only [e, prodSemiringEquiv_apply_snd] using
        ElementarySubgroup.mapRingHom_mem (RingHom.snd R S) hg
  · let left := MonoidHom.inl (GL n R) (GL n S)
    let right := MonoidHom.inr (GL n R) (GL n S)
    have hleft : elementarySubgroup n R ≤ H.comap left := by
      rw [elementarySubgroup, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, a, rfl⟩
      change (elementary i j hij a, (1 : GL n S)) ∈ H
      refine ⟨elementary i j hij (a, (0 : S)), elementary_mem_elementarySubgroup _ _ _ _, ?_⟩
      change e (elementary i j hij (a, (0 : S))) = _
      rw [show e = prodSemiringEquiv (R := R) (S := S) n from rfl,
        prodSemiringEquiv_elementary]
      change (elementary i j hij a, elementary i j hij (0 : S)) = _
      rw [elementary_zero]
    have hright : elementarySubgroup n S ≤ H.comap right := by
      rw [elementarySubgroup, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, b, rfl⟩
      change ((1 : GL n R), elementary i j hij b) ∈ H
      refine ⟨elementary i j hij ((0 : R), b), elementary_mem_elementarySubgroup _ _ _ _, ?_⟩
      change e (elementary i j hij ((0 : R), b)) = _
      rw [show e = prodSemiringEquiv (R := R) (S := S) n from rfl,
        prodSemiringEquiv_elementary]
      change (elementary i j hij (0 : R), elementary i j hij b) = _
      rw [elementary_zero]
    rintro ⟨x, y⟩ hp
    change x ∈ elementarySubgroup n R ∧ y ∈ elementarySubgroup n S at hp
    have hx : (x, (1 : GL n S)) ∈ H := hleft hp.1
    have hy : ((1 : GL n R), y) ∈ H := hright hp.2
    have hmul : (x, (1 : GL n S)) * ((1 : GL n R), y) = (x, y) :=
      Prod.ext (mul_one x) (one_mul y)
    rw [← hmul]
    exact H.mul_mem hx hy

end Matrix.GeneralLinearGroup
