/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CoreResidual
public import MathlibExt.GroupTheory.BaerSuzukiBinaryFinite

/-!
# The key-section conditions inherited by an eleven-perfect subgroup
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open MathlibExt.GroupTheory.BaerSuzukiWanted.GroupTheory.Defs (pCore)
private instance instFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem coreP (L : Type*) [Group L] : IsPGroup 5 (pCore 5 L) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

private theorem coreN (L : Type*) [Group L] : (pCore 5 L).Normal := sSup_normal _ (fun _ h => h.1)

private theorem coreMax {L : Type*} [Group L] {K : Subgroup L} (hn : K.Normal) (hp : IsPGroup 5 K) :
    K ≤ pCore 5 L := le_sSup (show K ∈ {N : Subgroup L | N.Normal ∧ IsPGroup 5 N} from ⟨hn, hp⟩)

private instance coreCharacteristic (L : Type*) [Group L] : (pCore 5 L).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro e
  apply map_le_iff_le_comap.mp
  exact coreMax ((coreN L).map e.toMonoidHom e.surjective) ((coreP L).map _)

/-- Normal subgroups of a key group have trivial five-core. -/
theorem sub_noFive {T : Type*} [Group T] (h : Member T) (N : Subgroup T) [N.Normal]
    (K : Subgroup N) (hn : K.Normal) (hp : IsPGroup 5 K) : K = ⊥ := by
  have instFin := h.finite
  let C := pCore 5 N
  have hc := h.noFive (C.map N.subtype) inferInstance ((coreP N).map _)
  have hz : C = ⊥ := map_injective N.subtype_injective (hc.trans (Subgroup.map_bot _).symm)
  exact eq_bot_iff.mpr ((coreMax hn hp).trans hz.le)

/-- The derived subgroup of any subgroup of a key group is an eleven-group. -/
theorem sub_derived {T : Type*} [Group T] (h : Member T) (N : Subgroup T) : IsPGroup 11 (R N) := by
  apply (h.derived.comap_subtype (K := N)).to_le
  apply map_le_iff_le_comap.mp
  exact (map_subtype_commutator N).le.trans (commutator_mono le_top le_top)

/-- In an eleven-perfect subgroup of a key group, fifth powers lie in the subgroup's own derived
group. -/
theorem sub_fifth {T : Type*} [Group T] (h : Member T) (N : Subgroup T) (hp : PerfectAt 11 N)
    (x : N) : x ^ 5 ∈ R N := by
  let q : N →* Group.Abelianization N := Group.Abelianization.of
  let f := (powMonoidHom (α := Group.Abelianization N) 5).comp q
  have hv : IsPGroup 11 f.range := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨k, hk⟩ := h.derived ⟨(y.val ^ 5), h.fifth y.val⟩
    have hx : ((y.val ^ 5) ^ (11 ^ k) : T) = 1 := congrArg (fun v : R T => (v : T)) hk
    have hh : (y ^ 5) ^ (11 ^ k) = 1 := Subtype.ext hx
    refine ⟨k, Subtype.ext ?_⟩
    change ((q y) ^ 5) ^ (11 ^ k) = 1
    rw [← map_pow, ← map_pow, hh, map_one]
  have hker := DFunLike.congr_fun (trivial_image hp hv f.rangeRestrict) x
  apply (QuotientGroup.eq_one_iff _).mp
  change q (x ^ 5) = 1
  rw [map_pow]
  exact congrArg Subtype.val hker

/-- For an eleven-perfect normal subgroup of a key group, membership is equivalent to the
full-preimage and central-line decomposition. -/
theorem normal_subgroup_criterion {T : Type*} [Group T] (h : Member T) {N : Subgroup T} [N.Normal]
    (hp : PerfectAt 11 N) : Member N ↔ Factors N (R N) (J N) := by
  have instFiniteT := h.finite
  exact ⟨Member.factors, fun hf => ⟨inferInstance, hp, sub_noFive h N, sub_derived h N,
    sub_fifth h N hp, hf⟩⟩

end HeinekenWitness.Key
