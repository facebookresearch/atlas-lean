/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductSolvableNormalSubgroups
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Tests for `ProductSolvableNormalSubgroups`
-/

open MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted

-- Exact signature check matching the retired `WantedExt` declaration.
example : ∀ {G : Type*} [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → Group.IsSolvable ↥H → Group.IsSolvable ↥K →
    Group.IsSolvable ↥(H ⊔ K) :=
  @product_solvable_normal_subgroups

-- Degenerate case: H = K = ⊥ in any group (including non-solvable S₅).
example : Group.IsSolvable ↥((⊥ : Subgroup (Equiv.Perm (Fin 5))) ⊔ ⊥) :=
  product_solvable_normal_subgroups ⊥ ⊥ inferInstance inferInstance inferInstance inferInstance

-- Equal / absorbing case: H = ⊥, K = ⊤ in a solvable group (S₃).
private lemma isSolvable_perm_fin_three : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  let A : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  let _ : Group.IsSolvable ↥A :=
    let hc := alternatingGroup.isCyclic_iff_card_le_three.mpr (by simp : Nat.card (Fin 3) ≤ 3)
    Group.isSolvable_of_comm (fun a b => hc.isMulCommutative.is_comm.comm a b)
  let _ : Group.IsSolvable (Equiv.Perm (Fin 3) ⧸ A) := by
    have hcard : Nat.card (Equiv.Perm (Fin 3) ⧸ A) = 2 := by
      rw [← Subgroup.index_eq_card]
      exact alternatingGroup.index_eq_two
    let hc := isCyclic_of_prime_card hcard
    exact Group.isSolvable_of_comm (fun a b => hc.isMulCommutative.is_comm.comm a b)
  exact Group.isSolvable_of_subgroup_quotient A

example :
    Group.IsSolvable ↥((⊥ : Subgroup (Equiv.Perm (Fin 3))) ⊔ ⊤) := by
  let _ : Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm_fin_three
  exact product_solvable_normal_subgroups ⊥ ⊤ inferInstance inferInstance
    inferInstance (Group.isSolvable_of_isSolvable_injective (Subgroup.subtype_injective ⊤))

-- Nontrivial overlapping normal subgroups in S₄: H = V₄ (Klein four) and K = A₄.
example :
    let V := alternatingGroup.kleinFour (Fin 4)
    let A := alternatingGroup (Fin 4)
    let H : Subgroup (Equiv.Perm (Fin 4)) := V.map A.subtype
    Group.IsSolvable ↥(H ⊔ A) := by
  let V := alternatingGroup.kleinFour (Fin 4)
  let A := alternatingGroup (Fin 4)
  let H : Subgroup (Equiv.Perm (Fin 4)) := V.map A.subtype
  have hH_norm : H.Normal := by
    have hchar : V.Characteristic :=
      alternatingGroup.characteristic_kleinFour (by simp : Nat.card (Fin 4) = 4)
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨v, hv, rfl⟩
    let φ : ↥A ≃* ↥A :=
      { toFun := fun a => ⟨g * a.1 * g⁻¹, (inferInstance : A.Normal).conj_mem a.1 a.2 g⟩
        invFun := fun a => ⟨g⁻¹ * a.1 * g, by
          simpa using (inferInstance : A.Normal).conj_mem a.1 a.2 g⁻¹⟩
        left_inv := fun a => Subtype.ext (by simp [mul_assoc])
        right_inv := fun a => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
    have hmem : φ v ∈ V := by
      have hcomap : v ∈ V.comap φ.toMonoidHom := by
        rw [hchar.fixed φ]
        exact hv
      exact hcomap
    exact ⟨φ v, hmem, rfl⟩
  have hV_solv : Group.IsSolvable ↥V := by
    let _ : IsKleinFour ↥V :=
      alternatingGroup.kleinFour_isKleinFour (by simp : Nat.card (Fin 4) = 4)
    exact Group.isSolvable_of_comm (fun a b => IsKleinFour.isMulCommutative.is_comm.comm a b)
  have hH_solv : Group.IsSolvable ↥H := by
    have e : ↥V ≃* ↥H := V.equivMapOfInjective A.subtype A.subtype_injective
    let _ : Group.IsSolvable ↥V := hV_solv
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  have hA_solv : Group.IsSolvable ↥A := by
    let _ : V.Normal :=
      alternatingGroup.normal_kleinFour (by simp : Nat.card (Fin 4) = 4)
    let _ : Group.IsSolvable ↥V := hV_solv
    let _ : Group.IsSolvable (↥A ⧸ V) := by
      have hcard : Nat.card (↥A ⧸ V) = 3 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup V
        have hA4 : Nat.card ↥A = 12 :=
          alternatingGroup.card_of_card_eq_four (by simp : Nat.card (Fin 4) = 4)
        have hV4 : Nat.card ↥V = 4 :=
          alternatingGroup.kleinFour_card_of_card_eq_four (by simp : Nat.card (Fin 4) = 4)
        have hprod : Nat.card (↥A ⧸ V) * 4 = 3 * 4 := by
          calc Nat.card (↥A ⧸ V) * 4 = Nat.card (↥A ⧸ V) * Nat.card ↥V := by rw [hV4]
            _ = Nat.card ↥A := hmul.symm
            _ = 12 := hA4
            _ = 3 * 4 := by norm_num
        exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) hprod
      let hc := isCyclic_of_prime_card hcard
      exact Group.isSolvable_of_comm (fun a b => hc.isMulCommutative.is_comm.comm a b)
    exact Group.isSolvable_of_subgroup_quotient V
  exact product_solvable_normal_subgroups H A hH_norm inferInstance hH_solv hA_solv

-- Non-overlapping nontrivial product: ZMod 2 × ZMod 2 generated by its two coordinate factors.
example :
    let H : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
      (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥
    let K : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
      (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤
    Group.IsSolvable ↥(H ⊔ K) :=
  product_solvable_normal_subgroups _ _ inferInstance inferInstance inferInstance inferInstance

-- Sharpness for dropping `hKs`: H = ⊥ (normal, solvable) and K = ⊤ (normal, not solvable)
-- in S₅ have non-solvable join ⊥ ⊔ ⊤ = ⊤.
example :
    let H : Subgroup (Equiv.Perm (Fin 5)) := ⊥
    let K : Subgroup (Equiv.Perm (Fin 5)) := ⊤
    H.Normal ∧ K.Normal ∧ Group.IsSolvable ↥H ∧ ¬ Group.IsSolvable ↥(H ⊔ K) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro hsolv
  have htop : (⊥ : Subgroup (Equiv.Perm (Fin 5))) ⊔ ⊤ = ⊤ := bot_sup_eq ⊤
  rw [htop] at hsolv
  let _ : Group.IsSolvable ↥(⊤ : Subgroup (Equiv.Perm (Fin 5))) := hsolv
  let e : ↥(⊤ : Subgroup (Equiv.Perm (Fin 5))) ≃* Equiv.Perm (Fin 5) := Subgroup.topEquiv
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

-- Sharpness for dropping `hHs`: H = ⊤ (normal, not solvable) and K = ⊥ (normal, solvable)
-- in S₅ have non-solvable join ⊤ ⊔ ⊥ = ⊤.
example :
    let H : Subgroup (Equiv.Perm (Fin 5)) := ⊤
    let K : Subgroup (Equiv.Perm (Fin 5)) := ⊥
    H.Normal ∧ K.Normal ∧ Group.IsSolvable ↥K ∧ ¬ Group.IsSolvable ↥(H ⊔ K) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro hsolv
  have htop : (⊤ : Subgroup (Equiv.Perm (Fin 5))) ⊔ ⊥ = ⊤ := sup_bot_eq ⊤
  rw [htop] at hsolv
  let _ : Group.IsSolvable ↥(⊤ : Subgroup (Equiv.Perm (Fin 5))) := hsolv
  let e : ↥(⊤ : Subgroup (Equiv.Perm (Fin 5))) ≃* Equiv.Perm (Fin 5) := Subgroup.topEquiv
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
