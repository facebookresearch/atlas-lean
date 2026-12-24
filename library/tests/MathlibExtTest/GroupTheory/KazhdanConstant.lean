/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.KazhdanConstant

open MathlibExt.GroupTheory

-- Every vector of a representation of a trivial group is invariant.
example {G : Type*} [Group G] [Subsingleton G] (S : Finset G) (hS : S.Nonempty) :
    kazhdanDisplacements G S hS = ∅ := by
  let _ : TopologicalSpace G := ⊥
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro d hd
  rcases hd with ⟨H, _, _, _, π, v, hv, hfix, _⟩
  have hv0 := hfix v fun g => by
    rw [Subsingleton.elim g 1]
    exact π.apply_one v
  simp [hv0] at hv

-- Testing only the identity gives zero displacement, without a generation assumption on `S`.
example {G : Type*} [Group G] {d : ℝ}
    (hd : d ∈ kazhdanDisplacements G {1} (Finset.singleton_nonempty _)) : d = 0 := by
  let _ : TopologicalSpace G := ⊥
  rcases hd with ⟨H, _, _, _, π, v, _, _, h⟩
  have hone : (π.toMonoidHom 1 : H →L[ℂ] H) v = v := π.apply_one v
  rw [h, Finset.sup'_singleton, hone, sub_self, norm_zero]

namespace MathlibExtTest.GroupTheory.KazhdanConstant

/-- The two-element group. -/
private abbrev G₂ := Multiplicative (ZMod 2)

private theorem eq_one_or_eq_ofAdd_one (x : G₂) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  revert x
  decide

/-- The sign character of the two-element group, acting on `ℂ` by the unitary scalars `±1`. -/
private noncomputable def sign : G₂ →* unitary (ℂ →L[ℂ] ℂ) where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases eq_one_or_eq_ofAdd_one a with rfl | rfl <;>
      rcases eq_one_or_eq_ofAdd_one b with rfl | rfl
    · simp
    · simp
    · simp
    · ext
      simp [Unitary.coe_neg, (by decide :
        (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1)]

-- A nontrivial finite group has an admissible pair: the sign representation of the two-element
-- group has no nonzero invariant vector, and tested on the generator it displaces `1` by `2`.
example :
    (2 : ℝ) ∈ kazhdanDisplacements G₂ {Multiplicative.ofAdd 1} (Finset.singleton_nonempty _) := by
  let _ : TopologicalSpace G₂ := ⊥
  have _ : DiscreteTopology G₂ := ⟨rfl⟩
  let π : StronglyContinuousUnitaryRepresentation G₂ ℂ :=
    ⟨sign, fun _ => continuous_of_discreteTopology⟩
  have hπ : (π.toMonoidHom (Multiplicative.ofAdd 1) : ℂ →L[ℂ] ℂ) = -1 := by
    simp [π, sign, Unitary.coe_neg]
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, π, 1, by simp, fun x hx => ?_, ?_⟩
  · have h := hx (Multiplicative.ofAdd 1)
    rw [hπ, neg_apply, one_apply_eq_self] at h
    linear_combination (-h) / 2
  · rw [Finset.sup'_singleton, hπ]
    norm_num

end MathlibExtTest.GroupTheory.KazhdanConstant
