/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Elementary
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CenterTransfer

/-!
# The possible central complements in a key group have exponent eleven
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement
variable {T : Type*} [Group T]

private theorem comm_central {A B : Subgroup T} (a : A ≤ R T) (b : B ≤ J T) : Commuting A B :=
  fun x hx _y hy => mem_centralizer_iff.mp (b hy).2 x (a hx)

private theorem adjoin {D Y W U : Subgroup T} [D.Normal] [Y.Normal] (d : D ≤ R T) (y : Y ≤ R T)
    (wc : Nonempty (W ≃* P)) (u : U ≤ J T) (hd : D = W ⊔ U) (hm : ⁅D, Y⁆ ≤ J T)
    (hy : Elementary ⁅Y, Y⁆) : Elementary ⁅D ⊔ Y, D ⊔ Y⁆ := by
  have wD : W ≤ D := hd ▸ le_sup_left
  have wu := comm_central (wD.trans d) u
  obtain ⟨hw, hpow⟩ := copy_derived wc
  have decomp {v : T} (hv : v ∈ D) := decompose_join wu (hd ▸ hv)
  have hD' : ⁅D, D⁆ ≤ ⁅W, W⁆ := by
    apply commutator_le.mpr
    intro v hv z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := decomp hv
    have hbz := ((comm_central d u) _ hz _ hb).symm
    rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_commute.mpr hbz]
    obtain ⟨c, hc, t, ht, rfl⟩ := decomp hz
    simp only [mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_commute.mpr (wu a ha t ht), mul_inv_cancel_right]
    exact commutator_mem_commutator ha hc
  have rot : ⁅⁅D, Y⁆, D⁆ = ⊥ := commuting_iff.mp
    (fun x hx z hz => ((comm_central d hm) z hz x hx).symm)
  have h3 : ⁅⁅D, D⁆, Y⁆ = ⊥ := commutator_commutator_eq_bot_of_rotate rot
    (by rwa [commutator_comm Y D])
  have hW' : ⁅W, W⁆ ≤ ⁅D, D⁆ := commutator_mono wD wD
  have hWY : Commuting ⁅W, W⁆ Y := fun x hx z hz => (commuting_iff.mpr h3) x (hW' hx) z hz
  have cross : ⁅D, Y⁆ ≤ primeCenter 11 (R T) := by
    apply commutator_le.mpr
    intro v hv z hz
    have hcentral := hm (commutator_mem_commutator hv hz)
    refine ⟨hcentral, ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := decomp hv
    rw [commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_eq_one_iff_commute.mpr ((comm_central y u) z hz b hb).symm]
    simp only [mul_one, mul_inv_cancel, one_mul]
    have hc := (comm_central (wD.trans d) hm) a ha _ (commutator_mem_commutator (wD ha) hz)
    rw [hc.commutatorElement_pow_left, commutatorElement_eq_one_iff_commute]
    exact hWY _ (hpow a ha) z hz
  let M := ⁅W, W⁆ ⊔ ⁅Y, Y⁆
  have hmR : M ≤ R T := sup_le ((commutator_le_self W).trans (wD.trans d))
    ((commutator_le_self Y).trans y)
  have hpJ : primeCenter 11 (R T) ≤ J T := fun _ h => h.1
  have em := elementary_join hw hy (fun a ha b hb => hWY a ha b ((commutator_le_self Y) hb))
  have ec : Elementary (primeCenter 11 (R T)) :=
    ⟨comm_central (hpJ.trans inf_le_left) hpJ, fun _ h => h.2⟩
  apply elementary_le (elementary_join em ec (comm_central hmR hpJ))
  change ⁅D ⊔ Y, D ⊔ Y⁆ ≤ M ⊔ primeCenter 11 (R T)
  rw [commutator_sup_right, commutator_sup_left, commutator_sup_left, commutator_comm Y D]
  exact sup_le (sup_le (hD'.trans ((show ⁅W, W⁆ ≤ M from le_sup_left).trans le_sup_left))
    (cross.trans le_sup_right)) (sup_le (cross.trans le_sup_right)
    ((show ⁅Y, Y⁆ ≤ M from le_sup_right).trans le_sup_left))

private theorem elementary_acc {Y C : Subgroup T} (h : Factors T Y C) :
    Y.Normal ∧ Y ≤ R T ∧ Elementary ⁅Y, Y⁆ := by
  induction h with
  | start =>
    have hJ : (J T).Normal := by unfold J innerCenter; infer_instance
    have z : ⁅J T, J T⁆ = ⊥ := commuting_iff.mp (comm_central inf_le_left le_rfl)
    refine ⟨hJ, inf_le_left, z ▸ ?_⟩
    exact ⟨fun x hx y hy => by rw [mem_bot.mp hx]; exact Commute.one_left _,
      fun x hx => by rw [mem_bot.mp hx, one_pow]⟩
  | append _ hn _ hD hw hu hs _ _ hcom _ ih =>
    obtain ⟨hnY, hy, he⟩ := ih
    exact ⟨inferInstance, sup_le hD hy, adjoin hD hy hw hu hs hcom he⟩

/-- The second derived subgroup of a key group is elementary abelian of exponent dividing eleven.
-/
theorem derived2_elementary (h : Member T) : Elementary ⁅R T, R T⁆ := (elementary_acc h.factors).2.2

/-- The derived center of a key group is elementary abelian of exponent dividing eleven. -/
theorem derived_center_elementary (h : Member T) : Elementary (J T) :=
  elementary_le (derived2_elementary h) (derived_center_le_second h)

end HeinekenWitness.Key
