/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs

/-!
# Triviality of the center of symmetric groups of degree at least three

This module proves that for every natural number `n ≥ 3`, the center of the symmetric group
`Equiv.Perm (Fin n)` is the trivial subgroup `⊥`.

## Main statements

* `WantedExt.GroupTheory.SymmetricGroupCenterTrivialWanted.symmetricGroup_center_eq_bot`:
  for `3 ≤ n`, `Subgroup.center (Equiv.Perm (Fin n)) = ⊥`.
-/

namespace WantedExt.GroupTheory.SymmetricGroupCenterTrivialWanted

/-- **The center of the symmetric group of degree at least three is trivial.** For every
natural number $n \ge 3$, the center of the symmetric group $S_n$ of $\{0, \dots, n - 1\}$
is the trivial subgroup: the identity is the only permutation that commutes with every
permutation.

Source: stated in [K. Conrad, *Subgroup Series I* (§4, Remark 4.30,
pp. 12–13)][conrad2025subgpseries1] and given as an exercise in
[T. W. Judson, *Abstract Algebra: Theory and Applications* (August 4, 2026 edition),
§5.4, Exercise 33, p. 75][judson2026aata].
-/
public theorem symmetricGroup_center_eq_bot (n : ℕ) (hn : 3 ≤ n) :
    Subgroup.center (Equiv.Perm (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  have hmoved : ∃ a : Fin n, g a ≠ a := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  obtain ⟨a, ha⟩ := hmoved
  have hne_pair : ({a, g a} : Finset (Fin n)).card = 2 := Finset.card_pair ha.symm
  have hlt : ({a, g a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [hne_pair, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hcomm : Equiv.swap (g a) c * g = g * Equiv.swap (g a) c :=
    (Subgroup.mem_center_iff.mp hg) (Equiv.swap (g a) c)
  have heval : (Equiv.swap (g a) c * g) a = (g * Equiv.swap (g a) c) a :=
    congrArg (fun σ : Equiv.Perm (Fin n) => σ a) hcomm
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne ha.symm (Ne.symm hc.1)] at heval
  exact hc.2 heval

end WantedExt.GroupTheory.SymmetricGroupCenterTrivialWanted
