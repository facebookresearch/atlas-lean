/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! # Transitive subgroups on three letters -/

open Equiv MulAction

namespace ThreeLetters

/-- **Transitive subgroups of the symmetric group on three letters.** Let $H$ be a subgroup
of $S_3$ acting transitively on the three letters by permutation: for every pair $i,j$ some
member of $H$ sends $i$ to $j$. Then $H$ equals either the subgroup $A_3$ of even permutations
or the whole symmetric group.

Source: K. Conrad, [*Galois Groups of Cubics and Quartics (Not in
Characteristic 2)*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
PDF of 26 January 2025, §2, proof of Theorem 2.1, p. 2, where the classification is stated
without proof (not read; unverified). -/
public lemma classify (H : Subgroup (Perm (Fin 3))) [IsPretransitive H (Fin 3)] :
    H = alternatingGroup (Fin 3) ∨ H = ⊤ := by
  have hle : alternatingGroup (Fin 3) ≤ H := by
    apply IsMultiplyPretransitive.alternatingGroup_le
    rw [Nat.card_fin]
    exact is_one_pretransitive_iff.mpr inferInstance
  have hd : H.index ∣ 2 := by
    simpa only [alternatingGroup.index_eq_two] using Subgroup.index_dvd_of_le hle
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h | h
  · exact Or.inr (Subgroup.index_eq_one.mp h)
  · exact Or.inl (Perm.eq_alternatingGroup_of_index_eq_two h)

end ThreeLetters
