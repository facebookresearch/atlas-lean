/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.GroupTheory.PropertyTCompactAbelianization

open WantedExt.GroupTheory.PropertyTCompactAbelianizationWanted
open MathlibExt.GroupTheory.KazhdanPropertyTWanted

-- Every finite discrete group has Kazhdan's property (T) by averaging over the group.
private theorem hasPropertyT_of_finite (G : Type) [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] : HasPropertyT G := by
  refine ⟨Set.univ, 1 / 2, isCompact_univ, by norm_num, ?_⟩
  intro E _ _ _ π hu _ ⟨ξ, hξ0, hξ⟩
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ξ₀ : E := ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g ξ
  have hinv : ∀ h : G, π h ξ₀ = ξ₀ := by
    intro h
    dsimp [ξ₀]
    rw [map_smul, map_sum]
    congr 1
    calc ∑ g : G, π h (π g ξ)
        = ∑ g : G, π (h * g) ξ := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← mul_apply_eq_comp, ← map_mul]
      _ = ∑ g : G, π g ξ := Equiv.sum_comp (Equiv.mulLeft h) fun g => π g ξ
  have hne : ξ₀ ≠ 0 := by
    intro hzero
    have hdiff : ‖ξ₀ - ξ‖ < (1 / 2) * ‖ξ‖ := by
      have heq : ξ₀ - ξ = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (π g ξ - ξ) := by
        dsimp [ξ₀]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul,
          inv_mul_cancel₀ (by exact_mod_cast hcard.ne'), one_smul]
      rw [heq, norm_smul]
      have hinv_norm : ‖(Fintype.card G : ℂ)⁻¹‖ = (Fintype.card G : ℝ)⁻¹ := by
        simp
      rw [hinv_norm]
      have hsum_lt :
          ‖∑ g : G, (π g ξ - ξ)‖ < (Fintype.card G : ℝ) * ((1 / 2) * ‖ξ‖) := by
        calc ‖∑ g : G, (π g ξ - ξ)‖
            ≤ ∑ g : G, ‖π g ξ - ξ‖ := norm_sum_le _ _
          _ < ∑ _g : G, (1 / 2) * ‖ξ‖ :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => hξ g (Set.mem_univ g)
          _ = (Fintype.card G : ℝ) * ((1 / 2) * ‖ξ‖) := by simp
      calc (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, (π g ξ - ξ)‖
          < (Fintype.card G : ℝ)⁻¹ *
              ((Fintype.card G : ℝ) * ((1 / 2) * ‖ξ‖)) := by gcongr
        _ = (1 / 2) * ‖ξ‖ := by field_simp [hcard.ne']
    rw [hzero, zero_sub, norm_neg] at hdiff
    linarith [norm_pos_iff.mpr hξ0]
  exact ⟨ξ₀, hne, hinv⟩

-- Positive test: finite abelian group `Multiplicative (ZMod 2)` (discrete).
example :
    let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    CompactSpace (Multiplicative (ZMod 2) ⧸
      (commutator (Multiplicative (ZMod 2))).topologicalClosure) ∧
    Finite (Multiplicative (ZMod 2) ⧸ commutator (Multiplicative (ZMod 2))) := by
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have h := compactSpace_quotient_closure_commutator_of_hasPropertyT
    (Multiplicative (ZMod 2)) (hasPropertyT_of_finite _)
  exact ⟨h.1, h.2 inferInstance⟩

-- Positive test: finite non-abelian group `Equiv.Perm (Fin 3)` (discrete, nontrivial commutator).
example :
    let : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    Finite (Equiv.Perm (Fin 3) ⧸ commutator (Equiv.Perm (Fin 3))) := by
  let : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact (compactSpace_quotient_closure_commutator_of_hasPropertyT
    (Equiv.Perm (Fin 3)) (hasPropertyT_of_finite _)).2 inferInstance

private theorem commutator_eq_bot_of_comm (G : Type*) [CommGroup G] : commutator G = ⊥ :=
  le_antisymm
    (Subgroup.commutator_le.mpr fun a _ b _ => by
      simp [commutatorElement_def, mul_comm a b, mul_assoc])
    bot_le

-- Contrapositive test (discrete): `Multiplicative ℤ` does not have property (T).
example : ¬ HasPropertyT (Multiplicative ℤ) := by
  intro hT
  have hfin : Finite (Multiplicative ℤ ⧸ commutator (Multiplicative ℤ)) :=
    (compactSpace_quotient_closure_commutator_of_hasPropertyT
      (Multiplicative ℤ) hT).2 inferInstance
  have hbot : commutator (Multiplicative ℤ) = ⊥ := commutator_eq_bot_of_comm _
  have heq : (Multiplicative ℤ ⧸ commutator (Multiplicative ℤ)) ≃ Multiplicative ℤ :=
    ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).toEquiv
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ heq
  exact not_finite (Multiplicative ℤ)

-- Contrapositive test (non-discrete): `Multiplicative ℝ` does not have property (T).
example : ¬ HasPropertyT (Multiplicative ℝ) := by
  intro hT
  let N : Subgroup (Multiplicative ℝ) := (commutator (Multiplicative ℝ)).topologicalClosure
  have hcomp : CompactSpace (Multiplicative ℝ ⧸ N) :=
    (compactSpace_quotient_closure_commutator_of_hasPropertyT (Multiplicative ℝ) hT).1
  have hbot : commutator (Multiplicative ℝ) = ⊥ := commutator_eq_bot_of_comm _
  have hcl : N = ⊥ := by
    dsimp [N]
    rw [hbot]
    apply SetLike.ext'
    exact isClosed_singleton.closure_eq
  have hbij : Function.Bijective (QuotientGroup.mk' N) := by
    refine ⟨?_, QuotientGroup.mk'_surjective N⟩
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hcl]
  let e : Multiplicative ℝ ≃ Multiplicative ℝ ⧸ N := Equiv.ofBijective _ hbij
  have hsymm_cont : Continuous e.symm := by
    rw [continuous_def]
    intro s hs
    have hpre : e.symm ⁻¹' s = e '' s := by
      ext y; constructor
      · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hpre]
    exact QuotientGroup.isOpenMap_coe s hs
  have hcomp_M : CompactSpace (Multiplicative ℝ) := by
    have himg : IsCompact (e.symm '' Set.univ) := isCompact_univ.image hsymm_cont
    rw [Set.image_univ, e.symm.surjective.range_eq] at himg
    exact isCompact_univ_iff.mp himg
  have hcomp_R : CompactSpace ℝ := by
    have hcont : Continuous (fun x : Multiplicative ℝ => Multiplicative.toAdd x) :=
      continuous_id
    have himg : IsCompact (Multiplicative.toAdd '' (Set.univ : Set (Multiplicative ℝ))) :=
      isCompact_univ.image hcont
    rw [Set.image_univ, Multiplicative.toAdd.surjective.range_eq] at himg
    exact isCompact_univ_iff.mp himg
  exact (not_compactSpace_iff.mpr (by infer_instance : NoncompactSpace ℝ)) hcomp_R
