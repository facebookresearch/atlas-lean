/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The modular cocycle of an action with finite stabilizer suborbits -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MulAction

variable (Γ : Type*) [Group Γ] {V : Type*} [MulAction Γ V]

/-- **Stabilizer suborbit.** For a group acting on a set, the suborbit at $u$ through $v$
consists of the images of $v$ under group elements fixing $u$.

Source: Local definition for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
abbrev suborbit (u v : V) : Set V := orbit (stabilizer Γ u) v

/-- **Modular ratio.** For an action with finite suborbits, the weight from $u$ to $v$ is the
size of the stabilizer orbit at $v$ through $u$ divided by the size of the reverse orbit.
An infinite suborbit is counted as zero and division by zero is zero.

Source: Local definition for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
noncomputable def modularRatio (u v : V) : ℝ :=
  ((suborbit Γ v u).ncard : ℝ) / (suborbit Γ u v).ncard

private theorem suborbit_card (u v : V) :
    (suborbit Γ u v).ncard = (stabilizer Γ v).relIndex (stabilizer Γ u) := by
  rw [Subgroup.relIndex, stabilizer_subgroupOf, index_stabilizer]

/-- **Suborbit cardinality is invariant.** Moving both vertices by the same group element does
not change the cardinality of the stabilizer suborbit (counted as $0$ when infinite).

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem suborbit_card_smul (g : Γ) (u v : V) :
    (suborbit Γ (g • u) (g • v)).ncard = (suborbit Γ u v).ncard := by
  rw [suborbit_card, suborbit_card, stabilizer_smul_eq_stabilizer_map_conj,
    stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective

/-- **Invariance of the modular ratio.** The reverse-to-forward suborbit ratio is unchanged by
moving both vertices by the same group element $g$.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem modularRatio_smul (g : Γ) (u v : V) :
    modularRatio Γ (g • u) (g • v) = modularRatio Γ u v := by
  simp only [modularRatio, suborbit_card_smul]

private theorem ratio_via {J K L : Subgroup Γ} (hJK : J ≤ K) (hJL : J ≤ L)
    (hJ : J.relIndex K ≠ 0) :
    (K.relIndex L : ℝ) / L.relIndex K = (J.relIndex L : ℝ) / J.relIndex K := by
  have hK := Subgroup.relIndex_mul_relIndex J (K ⊓ L) K (le_inf hJK hJL) inf_le_left
  have hL := Subgroup.relIndex_mul_relIndex J (K ⊓ L) L (le_inf hJK hJL) inf_le_right
  rw [Subgroup.inf_relIndex_left] at hK
  rw [Subgroup.inf_relIndex_right] at hL
  have hne : (J.relIndex (K ⊓ L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (hK ▸ hJ))
  rw [← hL, ← hK, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hne]

/-- **Modular cocycle identity.** In any group action with finite stabilizer suborbits,
the modular weight from $u$ to $w$ equals the product of the weights from $u$ to $v$
and from $v$ to $w$.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem modularRatio_mul (hfin : ∀ x y : V, (suborbit Γ x y).Finite) (u v w : V) :
    modularRatio Γ u v * modularRatio Γ v w = modularRatio Γ u w := by
  let S := stabilizer Γ (α := V)
  have nonzero (x y : V) : (S x).relIndex (S y) ≠ 0 := by
    rw [← suborbit_card]
    exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (hfin y x)
  let J := S u ⊓ S v ⊓ S w
  have hu : J ≤ S u := inf_le_left.trans inf_le_left
  have hv : J ≤ S v := inf_le_left.trans inf_le_right
  have hw : J ≤ S w := inf_le_right
  have hJ (x : V) : J.relIndex (S x) ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (nonzero _ _) (nonzero _ _))
      (nonzero _ _)
  simp only [modularRatio, suborbit_card]
  change (↑((S u).relIndex (S v)) / ↑((S v).relIndex (S u))) *
    (↑((S v).relIndex (S w)) / ↑((S w).relIndex (S v))) =
      (↑((S u).relIndex (S w)) : ℝ) / ↑((S w).relIndex (S u))
  rw [ratio_via Γ hu hv (hJ u), ratio_via Γ hv hw (hJ v), ratio_via Γ hu hw (hJ u)]
  field_simp [hJ]

attribute [inherit_doc modularRatio] modularRatio.eq_1

end MathlibExt.Probability.PercolationLocality
