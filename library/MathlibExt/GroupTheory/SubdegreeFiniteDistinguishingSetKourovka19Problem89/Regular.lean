/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Base
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Counting
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Multiple
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Orbital
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Support
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Threshold

/-!
# Regular orbits on subsets in large primitive groups

In the doubly transitive case the prime constraints bound the length of a
base obtained by reducing to a pointwise stabilizer. In the other case the
orbital estimates already give both the base and the minimum support.
-/

namespace DistinguishingSet

open Finset MulAction

/-- There is a threshold `K ≥ 6` above which every primitive permutation group on
a finite set in `Type` of size `n` either contains the alternating group or has
`n + 1` pairwise inequivalent subsets with trivial setwise stabilizers. -/
public theorem primitive_bound : PrimitiveBound := by
  obtain ⟨K, hK, h⟩ := degree_parameters
  refine ⟨K, hK, fun Y _ _ P hp hn => ?_⟩
  rw [Nat.card_eq_fintype_card] at hn ⊢
  by_cases ha : alternatingGroup Y ≤ P
  · exact Or.inl ha
  right
  obtain ⟨l, hl, hlo, hhi, hsize, hm, hd⟩ := h _ hn
  have hs : 1 < 512 * l ^ 3 := by
    have := Nat.one_le_pow 3 l hl
    omega
  have hlarge : 18 * l ≤ Fintype.card Y := by
    have := Nat.pow_le_pow_right hl (by decide : 1 ≤ 2)
    rw [pow_one] at this
    omega
  by_cases h₂ : IsMultiplyPretransitive P Y 2
  · obtain ⟨A, t, b, m, hf, hA, ht, hb, hm0, hmb, hpr⟩ :=
      multiple_base h₂ ha hs hsize hm
    have hc := combined_length hl hlo.le hhi ht hb hm0 hmb hpr
    refine many_regular hl hlarge hhi hf ((Nat.mul_le_mul_left _ hA).trans hc) ?_
    intro g hg
    have hsup := support_bound h₂ ha g.property (fun e => hg (Subtype.ext e))
    by_contra! hlt
    have hsq := Nat.pow_lt_pow_left (show #g.val.support - 1 < 18 * l by omega)
      (by decide : 2 ≠ 0)
    rw [mul_pow] at hsq
    omega
  obtain ⟨⟨B, hb, hf⟩, hsup⟩ := orbital_estimate P h₂ hs hsize hd
  have hc := combined_length (t := 0) (m := 1) hl hlo.le hhi (Nat.zero_le _) hb
    (by decide) (Nat.one_le_pow _ _ (by omega)) (fun r hr hr0 => by have := hr.two_le; omega)
  rw [zero_add] at hc
  refine many_regular hl hlarge hhi hf hc ?_
  intro g hg
  have hs' : 6 ≤ (512 * l ^ 3) ^ 2 := by
    have := Nat.one_le_pow 3 l hl
    exact (by decide : 6 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left (by omega) _)
  exact le_trans (by rw [show 18 * l = 6 * (3 * l) by ring]
                     exact Nat.mul_le_mul_right _ hs') (hsup g hg)

end DistinguishingSet
