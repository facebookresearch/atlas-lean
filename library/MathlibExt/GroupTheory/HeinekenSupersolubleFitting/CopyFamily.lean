/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.InactiveBound
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CopyDichotomy

/-!
# Simultaneous genuine copies, one over each quotient coordinate
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Remak Orbit
open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- Quotient coordinates on `S` with central kernel and a copy of `P` over each axis normalized by
`Q`. -/
structure Family (S Q : Subgroup G) where
  /-- The number of coordinate factors. -/
  n : ℕ
  /-- The map to the product of quotient factors. -/
  f : S →* V (Fin n)
  /-- The coordinate map is surjective. -/
  sur : Function.Surjective f
  /-- Its kernel is the center of `S`. -/
  ker : f.ker = center S
  /-- The chosen lifted copies in the ambient group. -/
  W : Fin n → Subgroup G
  /-- Every lifted copy is isomorphic to `P`. -/
  iso : ∀ i, Nonempty (W i ≃* P)
  /-- Each copy is normalized by the operator subgroup. -/
  norm : ∀ i, Q ≤ normalizer (W i)
  /-- Adjoining the center to a copy recovers its full axis preimage. -/
  axis_eq : ∀ i, W i ⊔ innerCenter S = pre S f (axis i)
  /-- The copies and the center generate `S`. -/
  span : innerCenter S ⊔ (⨆ i, W i) = S

/-- The full preimage of one coordinate axis of the family. -/
abbrev part {S Q : Subgroup G} (d : Family S Q) (i : Fin d.n) := pre S d.f (axis i)

/-- A normal product of key groups supplies a Sylow-stable family on the first derived subgroup. A
copy centralized by the opposite Sylow slice commutes with the opposite derived group modulo its
own side's derived center. -/
theorem actual_family [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (Q : Sylow 5 G) : ∃ d : Family (der A) Q.toSubgroup, ∀ i,
      ⁅d.W i, Q.toSubgroup ⊓ B⁆ = ⊥ →
    ⁅d.W i, der B⁆ ≤ innerCenter (der A) := by
  obtain ⟨n, F, bl, hn⟩ := individually_stable A B ha hb ht Q
  obtain ⟨f, hf, hk, hi⟩ := quotient_coords A F
  let D (i : Fin n) := (full F i).map A.subtype
  let Z := innerCenter (der A)
  have zn : Z.Normal := by unfold Z innerCenter; infer_instance
  have hZ : (J A).map A.subtype = Z := map_inside _ A.subtype_injective _
  have atom (i : Fin n) : ∃ W : Subgroup G, Nonempty (W ≃* P) ∧ Q.toSubgroup ≤ normalizer W ∧
    W ⊔ Z = D i := by
    obtain ⟨w, u, hw, hu, hs, _, ⟨e⟩⟩ := bl i
    have heu := elementary_le (derived_center_elementary ha) hu
    let u' := u.map A.subtype
    have hu' : Elementary u' := ⟨fun _ ⟨v, hv, hv'⟩ _ ⟨w, hw,
      hw'⟩ => hv' ▸ hw' ▸ (heu.1 _ hv _ hw).map A.subtype,
      fun _ ⟨v, hv, hv'⟩ => hv' ▸ ((map_pow A.subtype _ _).symm.trans ((congrArg A.subtype
        (heu.2 _ hv)).trans (map_one _)))⟩
    let E := ((full F i).equivMapOfInjective A.subtype A.subtype_injective).symm.trans
      (e.trans (hw.some.prodCongr (u.equivMapOfInjective A.subtype A.subtype_injective)))
    exact normalized_copy (D i) u' Z Q.toSubgroup Q.isPGroup (hn i) E hu'
      ((map_inside _ A.subtype_injective _).symm.trans
      ((congrArg (Subgroup.map A.subtype) (full_center F i hw hu hs)).trans hZ))
  choose W hw hnorm hW using atom
  have spanD : Z ⊔ (⨆ i, D i) = der A := by
    rw [← hZ, ← Subgroup.map_iSup, ← Subgroup.map_sup, full_span]
  have span : Z ⊔ (⨆ i, W i) = der A := by
    rw [← spanD]; apply le_antisymm (sup_le_sup_left (iSup_mono (fun i =>
      (show W i ≤ W i ⊔ Z from le_sup_left).trans (hW i).le)) _)
    exact sup_le le_sup_left (iSup_le (fun i => (hW i).ge.trans (sup_le
      ((le_iSup W i).trans le_sup_right) le_sup_left)))
  let d : Family (der A) Q.toSubgroup := ⟨n, f, hf, hk, W, hw, hnorm,
    fun i => (hW i).trans (hi i).symm, span⟩
  refine ⟨d, fun i h => ?_⟩
  have wD : W i ≤ D i := le_sup_left.trans (hW i).le
  apply (commutator_mono wD le_rfl).trans (inactive_bound A B ha hb ht Q F hn i ?_)
  change ⁅D i, Q.toSubgroup ⊓ B⁆ ≤ Z
  rw [← hW i, commutator_comm]; exact join_mod_normal ((commutator_comm _ _).trans_le
    (h.trans_le bot_le)) (commutator_le_right _ _)

end HeinekenWitness.Copies
