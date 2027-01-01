/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ExternalAction

/-!
# Mixed commutators from stabilization of thickened factors and actual full preimages
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- If the permutation action of the larger group on the thickened blocks is trivial on `Q`,
the `Q`-generated subgroup has trivial permutation action. -/
theorem kills_moved {L : Type*} [Group L] (p : G →* L) {B Q : Subgroup G}
    (hQ : Q ≤ p.ker) (hb : B = ⁅B, Q⁆) : B ≤ p.ker := by
  rw [hb]; exact (commutator_mono le_rfl hQ).trans (commutator_le_right _ _)

/-- The mixed commutator bound, without postulating a pairing is a homomorphism. A normalizer
bound for the thickened factor suffices, together with the individually stable full preimages. -/
theorem mixed_bound_of_normalization {A B U Q Z : Subgroup G} [Z.Normal] [(secondInside A).Normal]
    (hz : innerCenter A = Z) (blocks : StableFull Z Q A) (hQ : ⁅U, Q⁆ ≤ Z) (hb : B = ⁅B, Q⁆)
    (hN : B ≤ normalizer (U ⊔ secondInside A : Subgroup G)) : ⁅U, B⁆ ≤ Z := by
  let Z₂ := secondInside A
  have hZZ : Z ≤ Z₂ := by
    rw [← hz]
    rintro z ⟨hA, hc⟩
    let v : A := ⟨z, hA⟩
    have hv : v ∈ center A := mem_center_iff.mpr (fun a =>
      Subtype.ext (mem_centralizer_iff.mp hc a a.property))
    have hi : center A ≤ upperCentralSeries A 2 := by
      rw [← upperCentralSeries_one]; exact upperCentralSeries_mono A (by decide : 1 ≤ 2)
    exact ⟨v, hi hv, rfl⟩
  have hzq := external_second_action hz blocks
  have hDQ : ⁅U ⊔ Z₂, Q⁆ ≤ Z₂ := by
    rw [commutator_comm]
    exact join_mod_normal ((commutator_comm Q U).trans_le (hQ.trans hZZ))
      ((commutator_comm Q Z₂).trans_le (hzq.trans hZZ))
  have hnorm : ⁅U ⊔ Z₂, B⁆ ≤ U ⊔ Z₂ := le_normalizer_iff_commutator_le_left.mp hN
  have hBU : ⁅B, U⁆ ≤ Z₂ := by
    conv_lhs => rw [hb]
    exact rotate_mod ((commutator_mono ((commutator_comm Q U).trans_le (hQ.trans hZZ)) le_rfl).trans
      (commutator_le_left _ _)) ((commutator_mono
        ((commutator_mono le_sup_left le_rfl).trans hnorm) le_rfl).trans hDQ)
  rw [commutator_comm]
  conv_lhs => rw [hb]
  exact rotate_mod ((commutator_mono ((commutator_comm Q U).trans_le hQ) le_rfl).trans
    (commutator_le_left _ _))
    ((commutator_mono ((commutator_comm U B).trans_le hBU) le_rfl).trans hzq)

end HeinekenWitness.Key
