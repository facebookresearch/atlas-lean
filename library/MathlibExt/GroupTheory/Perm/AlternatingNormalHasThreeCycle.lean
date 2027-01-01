/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Nontrivial normal subgroups of an alternating group contain a 3-cycle

For `n ≥ 5`, every nontrivial normal subgroup of the alternating group of `Fin n` contains a
3-cycle.
-/

namespace MetaMathlibExt

open Equiv Equiv.Perm

/-- **A nontrivial normal subgroup of the alternating group of degree at least five contains a
3-cycle.** Let $n \ge 5$ and let $N$ be a normal subgroup of the alternating group $A_n$ of the
$n$-element set $\{0, \dots, n - 1\}$ (`Fin n`) with $N \ne \{1\}$. Then $N$ contains an element
whose permutation is a 3-cycle.

Source: [J. S. Milne, *Group Theory*, version 4.01
(Chapter 4, Lemma 4.36 and its proof, pp. 69–70)][milne2025gt]. -/
public theorem exists_isThreeCycle_mem_of_alternatingGroup_normal (n : ℕ) (hn : 5 ≤ n)
    (N : Subgroup (alternatingGroup (Fin n))) (hN : N.Normal) (hN1 : N ≠ ⊥) :
    ∃ g ∈ N, IsThreeCycle (g : Perm (Fin n)) := by
  have htop : N = ⊤ :=
    (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by simpa using hn)).resolve_left hN1
  have h3 : IsThreeCycle (swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ *
      swap ⟨0, by omega⟩ ⟨2, by omega⟩) :=
    isThreeCycle_swap_mul_swap_same (by simp) (by simp) (by simp)
  exact ⟨⟨_, h3.mem_alternatingGroup⟩, htop ▸ Subgroup.mem_top _, h3⟩

end MetaMathlibExt
