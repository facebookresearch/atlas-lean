/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.ExponentSum
import Mathlib.Tactic.Group

/-!
# Which strands the image of a twist involves

Let `φ` be an endomorphism of the braids of exponent sum zero, on at least five strands, that keeps
the permutations.

## Main statements

* `GEnd.isScalar_outside`, `GEnd.not_isScalar_inside`: the matrix of `φ (sharp m (sq m g))` at three
  positions is scalar if and only if one of the two strands of the twist does not end there.
* `GEnd.isTwistPow_outside`, `GEnd.not_isTwistPow_inside`: when strands are forgotten and at least
  three are left, `φ (sharp m (sq m g))` becomes a power of the full twist if and only if one of the
  two strands of the twist is forgotten.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open MatrixGroups
open scoped Pointwise

theorem mat_diff {m i k : ℕ} (hi : i < m) (hk : k < m) (S : Finset ℕ) :
    mat m (s m i * (s m k)⁻¹) S = triVal i S *
      (triVal k (Equiv.swap k (k + 1) • Equiv.swap i (i + 1) • S))⁻¹ := by
  rw [mat_mul, mat_inv, mat_s hi, mat_s hk, nu_s hi, nu_s hk, Equiv.swap_inv]

theorem nu_diff {m i k : ℕ} (hi : i < m) (hk : k < m) :
    nu m (s m i * (s m k)⁻¹) = Equiv.swap i (i + 1) * Equiv.swap k (k + 1) := by
  rw [map_mul, map_inv, nu_s hi, nu_s hk, Equiv.swap_inv]

namespace GEnd

variable {m : ℕ} {φ : Br m → Br m} (hφ : GEnd m φ)

include hφ

/- On at least five strands, the images of `s_2 s_0⁻¹` and `s_3 s_0⁻¹` have different matrices at
the positions `2, 3, 4`. These satisfy the braid relation, and the first one has even trace. -/
theorem base_pair (hm : 4 ≤ m) :
    mat m (φ (s m 2 * (s m 0)⁻¹)) {2, 3, 4} ≠ mat m (φ (s m 3 * (s m 0)⁻¹)) {2, 3, 4} ∧
    mat m (φ (s m 2 * (s m 0)⁻¹)) {2, 3, 4} * mat m (φ (s m 3 * (s m 0)⁻¹)) {2, 3, 4} *
      mat m (φ (s m 2 * (s m 0)⁻¹)) {2, 3, 4} = mat m (φ (s m 3 * (s m 0)⁻¹)) {2, 3, 4} *
      mat m (φ (s m 2 * (s m 0)⁻¹)) {2, 3, 4} * mat m (φ (s m 3 * (s m 0)⁻¹)) {2, 3, 4} ∧
    Even (mat m (φ (s m 2 * (s m 0)⁻¹)) {2, 3, 4}).1.trace := by
  refine hφ.mat_braided (by omega) (by omega) (by omega) (s_braid (by omega))
    (s_comm (by omega)).symm (s_comm (by omega)).symm ?_ ?_ ?_ ?_
  · rw [nu_diff (by omega) (by omega)]; decide
  · rw [nu_diff (by omega) (by omega)]; decide
  · rw [mat_diff (by omega) (by omega), triVal_T (by decide) (by decide) (by decide) (by decide),
      triVal_of_not (by decide), inv_one, mul_one]
  · rw [mat_diff (by omega) (by omega), triVal_V (by decide) (by decide) (by decide) (by decide),
      triVal_of_not (by decide), inv_one, mul_one]

theorem stab_two (hm : 4 ≤ m) :
    BraidGroup.nu m (φ (s m 2 * (s m 0)⁻¹)) • ({2, 3, 4} : Finset ℕ) = {2, 3, 4} := by
  rw [hφ.nu (s_mul_inv_mem (by omega) (by omega)), nu_diff (by omega) (by omega)]; decide

theorem stab_three (hm : 4 ≤ m) :
    BraidGroup.nu m (φ (s m 3 * (s m 0)⁻¹)) • ({2, 3, 4} : Finset ℕ) = {2, 3, 4} := by
  rw [hφ.nu (s_mul_inv_mem (by omega) (by omega)), nu_diff (by omega) (by omega)]; decide

/- On at least five strands, the image of a twist is scalar on a triple of strands that is disjoint
from it. -/
theorem isScalar_disjoint (hm : 4 ≤ m) :
    IsScalar (mat m (φ (sharp m (s m 0 * s m 0))) {2, 3, 4}) := by
  obtain ⟨h1, h2, _⟩ := hφ.base_pair hm
  by_contra hs
  have g0 : sharp m (s m 0 * s m 0) ∈ Ga m := sharp_mem_Ga (expo_s_sq (by omega))
  have p0 := hφ.mem_Pu g0 (sharp_mem_Pu (s_sq_mem m 0))
  have st0 : BraidGroup.nu m (φ (sharp m (s m 0 * s m 0))) • ({2, 3, 4} : Finset ℕ) =
      {2, 3, 4} := by
    rw [BraidGroup.mem_Pu.1 p0, one_smul]
  have hc : ∀ k, 2 ≤ k → k < 4 → Commute (mat m (φ (sharp m (s m 0 * s m 0))) {2, 3, 4})
      (mat m (φ (s m k * (s m 0)⁻¹)) {2, 3, 4}) := by
    intro k hk hk4
    have c1 : Commute (s m 0) (s m k) := s_comm (by omega)
    have c2 : Commute (s m 0 * s m 0) (s m k * (s m 0)⁻¹) :=
      (c1.mul_left c1).mul_right (((Commute.refl _).mul_left (Commute.refl _)).inv_right)
    have c3 := hφ.commute g0 (s_mul_inv_mem (show k < m by omega) (show 0 < m by omega))
      (sharp_commute c2)
    have st : BraidGroup.nu m (φ (s m k * (s m 0)⁻¹)) • ({2, 3, 4} : Finset ℕ) = {2, 3, 4} := by
      have : k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl
      · exact hφ.stab_two hm
      · exact hφ.stab_three hm
    rw [Commute, SemiconjBy, ← mat_mul_of_stab st0, ← mat_mul_of_stab st, c3.eq]
  exact h1 (braid_eq_of_commute h2 (commute_trans hs (hc 2 le_rfl (by omega))
    (hc 3 (by omega) (by omega))))

/- On at least five strands, the images of two twists around adjacent pairs in a triple of strands
do not commute there. -/
theorem not_commute_base (hm : 4 ≤ m) :
    ¬ Commute (mat m (φ (sharp m (s m 2 * s m 2))) {2, 3, 4})
      (mat m (φ (sharp m (s m 3 * s m 3))) {2, 3, 4}) := by
  obtain ⟨h1, h2, h3⟩ := hφ.base_pair hm
  have hK : 2 * KK m ≠ 0 := by have := KK_pos (show 0 < m by omega); omega
  have key : ∀ k, 2 ≤ k → k < 4 → BraidGroup.nu m (φ (s m k * (s m 0)⁻¹)) • ({2, 3, 4} : Finset ℕ) =
      {2, 3, 4} → mat m (φ (s m k * (s m 0)⁻¹)) {2, 3, 4} ^ (2 * KK m) =
      mat m (φ (sharp m (s m k * s m k))) {2, 3, 4} *
        (mat m (φ (sharp m (s m 0 * s m 0))) {2, 3, 4})⁻¹ := by
    intro k hk hk4 hst
    have c1 : Commute (s m k) (s m 0) := (s_comm (by omega)).symm
    have g0 : sharp m (s m 0 * s m 0) ∈ Ga m := sharp_mem_Ga (expo_s_sq (by omega))
    have gk : sharp m (s m k * s m k) ∈ Ga m := sharp_mem_Ga (expo_s_sq (by omega))
    have p0 := hφ.mem_Pu g0 (sharp_mem_Pu (s_sq_mem m 0))
    have pk := hφ.mem_Pu gk (sharp_mem_Pu (s_sq_mem m k))
    rw [← mat_pow_of_stab hst, ← hφ.pow (s_mul_inv_mem (by omega) (by omega)), diff_pow c1,
      hφ.mul gk (inv_mem g0), hφ.inv g0, mat_mul_pure pk, mat_inv, BraidGroup.mem_Pu.1 p0, one_smul]
  have e2 := key 2 le_rfl (by omega) (hφ.stab_two hm)
  have e3 := key 3 (by omega) (by omega) (hφ.stab_three hm)
  have hs : IsScalar (mat m (φ (sharp m (s m 0 * s m 0))) {2, 3, 4})⁻¹ :=
    inv_mem (hφ.isScalar_disjoint hm)
  intro hc
  refine braid_pow_not_commute h2 h1 h3 hK ?_
  rw [e2, e3]
  exact (hc.mul_right (hs.commute _).symm).mul_left (hs.commute _)

end GEnd

/- A braid can be corrected to exponent sum zero by a commuting braid of exponent sum one. -/
theorem exists_adjust {m : ℕ} (g : Br m) {τ : Br m} (hτ : expo m τ = Multiplicative.ofAdd 1)
    {S : Finset ℕ} (hS : nu m τ • S = S) : ∃ g' ∈ Ga m, nu m g' • S = nu m g • S ∧
      ∀ x, Commute τ x → g' * x * g'⁻¹ = g * x * g⁻¹ := by
  refine ⟨g * τ ^ (-(expo m g).toAdd), adjust_mem hτ g, ?_, fun x hx => ?_⟩
  · have h1 : nu m τ ∈ MulAction.stabilizer (Equiv.Perm ℕ) S := hS
    have h2 := zpow_mem h1 (-(expo m g).toAdd)
    rw [map_mul, map_zpow, mul_smul, MulAction.mem_stabilizer_iff.1 h2]
  · have c2 := (hx.zpow_left (-(expo m g).toAdd)).eq
    rw [mul_inv_rev, mul_assoc g, c2]
    group

theorem exists_flip {m : ℕ} (hm : 4 ≤ m) : ∃ f : Br m, f * (s m 0 * s m 0) * f⁻¹ = s m 3 * s m 3 ∧
    nu m f • ({1, 2, 3} : Finset ℕ) = {1, 2, 3} := by
  refine ⟨inclTo hm (tw 4), ?_, ?_⟩
  · have h1 := congrArg (inclTo hm) (tw_s (show 0 < 4 by omega))
    rw [map_mul, map_mul, inclTo_s hm (by omega), inclTo_s hm (by omega)] at h1
    calc inclTo hm (tw 4) * (s m 0 * s m 0) * (inclTo hm (tw 4))⁻¹
        = (inclTo hm (tw 4) * s m 0) * s m 0 * (inclTo hm (tw 4))⁻¹ := by simp only [mul_assoc]
      _ = s m 3 * (inclTo hm (tw 4) * s m 0) * (inclTo hm (tw 4))⁻¹ := by
          rw [← mul_assoc (s m 3), ← h1]
      _ = _ := by rw [h1]; group
  · rw [nu_inclTo]
    have h1 : nu 4 (tw 4) 1 = 3 := nu_tw (by omega)
    have h2 : nu 4 (tw 4) 2 = 2 := nu_tw (by omega)
    have h3 : nu 4 (tw 4) 3 = 1 := nu_tw (by omega)
    rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton]
    simp only [Equiv.Perm.smul_def, h1, h2, h3]
    decide

namespace GEnd

variable {m : ℕ} {φ : Br m → Br m} (hφ : GEnd m φ)

include hφ

/- Transport of the previous statement. -/
theorem not_commute_conj (hm : 4 ≤ m) (g : Br m) :
    ¬ Commute (mat m (φ (sharp m (g * (s m 2 * s m 2) * g⁻¹))) (BraidGroup.nu m g • {2, 3, 4}))
      (mat m (φ (sharp m (g * (s m 3 * s m 3) * g⁻¹))) (BraidGroup.nu m g • {2, 3, 4})) := by
  obtain ⟨g', hmem, hstab, hconj⟩ := exists_adjust g (expo_s (show 0 < m by omega))
    (S := {2, 3, 4}) (by rw [nu_s (by omega)]; decide)
  have c : ∀ k, 2 ≤ k → Commute (s m 0) (s m k * s m k) := fun k hk =>
    have c1 : Commute (s m 0) (s m k) := s_comm (by omega)
    c1.mul_right c1
  rw [← hstab, ← hconj _ (c 2 le_rfl), ← hconj _ (c 3 (by omega)), sharp_conj, sharp_conj,
    hφ.mat_conj hmem (sharp_mem_Ga (expo_s_sq (by omega))) (sharp_mem_Pu (s_sq_mem _ _)),
    hφ.mat_conj hmem (sharp_mem_Ga (expo_s_sq (by omega))) (sharp_mem_Pu (s_sq_mem _ _))]
  intro hc
  exact hφ.not_commute_base hm ((Commute.conj_iff _).1 hc)

theorem mat_commute {x y : Br m} (hx : x ∈ Ga m) (hx' : x ∈ Pu m) (hy : y ∈ Ga m) (hy' : y ∈ Pu m)
    (hc : Commute x y) (S : Finset ℕ) : Commute (mat m (φ x) S) (mat m (φ y) S) := by
  rw [Commute, SemiconjBy, ← mat_mul_pure (hφ.mem_Pu hx hx'), ← mat_mul_pure (hφ.mem_Pu hy hy'),
    (hφ.commute hx hy hc).eq]

/- On at least five strands, the image of a twist is scalar on a triple of strands meeting it in one
strand. -/
theorem isScalar_chain (hm : 4 ≤ m) :
    IsScalar (mat m (φ (sharp m (s m 0 * s m 0))) {1, 2, 3}) := by
  have g : ∀ k < m, sharp m (s m k * s m k) ∈ Ga m := fun k hk => sharp_mem_Ga (expo_s_sq hk)
  have p : ∀ k, sharp m (s m k * s m k) ∈ Pu m := fun k => sharp_mem_Pu (s_sq_mem m k)
  have hcomm : ∀ i j, i + 1 < j → j < m → Commute (mat m (φ (sharp m (s m i * s m i))) {1, 2, 3})
      (mat m (φ (sharp m (s m j * s m j))) {1, 2, 3}) := by
    intro i j hij hj
    have c1 : Commute (s m i) (s m j) := s_comm hij
    have c2 : Commute (s m i * s m i) (s m j * s m j) :=
      (c1.mul_right c1).mul_left (c1.mul_right c1)
    exact hφ.mat_commute (g i (by omega)) (p i) (g j hj) (p j)
      (sharp_commute (sharp_commute c2.symm).symm) _
  have hnc : ¬ Commute (mat m (φ (sharp m (s m 1 * s m 1))) {1, 2, 3})
      (mat m (φ (sharp m (s m 2 * s m 2))) {1, 2, 3}) := by
    have h := hφ.not_commute_conj hm (tt m 4)
    have e1 : tt m 4 * (s m 2 * s m 2) * (tt m 4)⁻¹ = s m 1 * s m 1 := by
      rw [← tt4_shift hm (show 1 < 3 by omega)]; group
    have e2 : tt m 4 * (s m 3 * s m 3) * (tt m 4)⁻¹ = s m 2 * s m 2 := by
      rw [← tt4_shift hm (show 2 < 3 by omega)]; group
    have e3 : BraidGroup.nu m (tt m 4) • ({2, 3, 4} : Finset ℕ) = {1, 2, 3} := by
      rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton]
      have a1 : BraidGroup.nu m (tt m 4) 2 = 1 := nu_tt4 hm (show 1 < 4 by omega)
      have a2 : BraidGroup.nu m (tt m 4) 3 = 2 := nu_tt4 hm (show 2 < 4 by omega)
      have a3 : BraidGroup.nu m (tt m 4) 4 = 3 := nu_tt4 hm (show 3 < 4 by omega)
      simp only [Equiv.Perm.smul_def, a1, a2, a3]
    rwa [e1, e2, e3] at h
  obtain ⟨f, hf1, hf2⟩ := exists_flip hm
  obtain ⟨f', hmem, hstab, hconj⟩ := exists_adjust f (expo_s (show 2 < m by omega))
    (S := {1, 2, 3}) (by rw [nu_s (by omega)]; decide)
  have c0 : Commute (s m 0) (s m 2) := s_comm (by omega)
  have e1 := hconj _ (c0.symm.mul_right c0.symm)
  rw [hf1] at e1
  have e2 : mat m (φ (sharp m (s m 3 * s m 3))) {1, 2, 3} =
      mat m (φ f') {1, 2, 3} * mat m (φ (sharp m (s m 0 * s m 0))) {1, 2, 3} *
        (mat m (φ f') {1, 2, 3})⁻¹ := by
    have h := hφ.mat_conj hmem (g 0 (by omega)) (p 0) {1, 2, 3}
    rwa [hstab, hf2, ← sharp_conj, e1] at h
  by_contra hs
  have hs' : ¬ IsScalar (mat m (φ (sharp m (s m 3 * s m 3))) {1, 2, 3}) := by
    rw [e2, isScalar_conj_iff]; exact hs
  have h1 := commute_trans hs (hcomm 0 2 (by omega) (by omega)) (hcomm 0 3 (by omega) (by omega))
  exact hnc (commute_trans hs' (hcomm 1 3 (by omega) (by omega)).symm h1.symm)

/- Transport of scalarity by conjugation. -/
theorem isScalar_transport {S0 : Finset ℕ} {τ : Br m} (hm : 0 < m)
    (hτ : expo m τ = Multiplicative.ofAdd 1) (hτ0 : Commute τ (s m 0))
    (hS0 : BraidGroup.nu m τ • S0 = S0)
    (hbase : IsScalar (mat m (φ (sharp m (s m 0 * s m 0))) S0)) (g u : Br m)
    (hu : Commute u (s m 0)) {S : Finset ℕ}
    (hS : BraidGroup.nu m u • S0 = (BraidGroup.nu m g)⁻¹ • S) :
    IsScalar (mat m (φ (sharp m (sq m g))) S) := by
  obtain ⟨g', hmem, hstab, hconj⟩ := exists_adjust (g * u) hτ hS0
  have e1 := hconj _ (hτ0.mul_right hτ0)
  have e2 : sq m g = g' * (s m 0 * s m 0) * g'⁻¹ := by
    rw [e1]; exact (sq_eq_of_commute hu).symm
  have e3 : S = BraidGroup.nu m g' • S0 := by rw [hstab, map_mul, mul_smul, hS, smul_inv_smul]
  rw [e2, e3, sharp_conj, hφ.mat_conj hmem (sharp_mem_Ga (expo_s_sq hm))
    (sharp_mem_Pu (s_sq_mem _ _)), isScalar_conj_iff]
  exact hbase

/- On at least five strands, the image of a twist is scalar on every triple of strands that does not
contain both strands of the twist. -/
theorem isScalar_outside (hm : 4 ≤ m) (g : Br m) {S : Finset ℕ} (hS : S.card = 3)
    (hle : ∀ x ∈ S, x ≤ m)
    (h : ¬ (BraidGroup.nu m g 0 ∈ S ∧ BraidGroup.nu m g 1 ∈ S)) :
    IsScalar (mat m (φ (sharp m (sq m g))) S) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (BraidGroup.nu (k + 1 + 1) g)⁻¹ • S := ⟨_, rfl⟩
  have hTc : T.card = 3 := by rw [hT, Finset.card_smul_finset, hS]
  have hmem : ∀ x, x ∈ T ↔ BraidGroup.nu (k + 1 + 1) g x ∈ S := fun x => by
    rw [hT, Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def]
  have hTle : ∀ x ∈ T, x ≤ k + 1 + 1 := fun x hx => (nu_le g).1 (hle _ ((hmem x).1 hx))
  rw [← hmem, ← hmem] at h
  have bd := hφ.isScalar_disjoint hm
  have bc := hφ.isScalar_chain hm
  have cs : Commute (s (k + 1 + 1) 2) (s (k + 1 + 1) 0) := (s_comm (by omega)).symm
  have st1 : BraidGroup.nu (k + 1 + 1) (s (k + 1 + 1) 2) • ({1, 2, 3} : Finset ℕ) = {1, 2, 3} := by
    rw [nu_s (by omega)]; decide
  have st2 : BraidGroup.nu (k + 1 + 1) (s (k + 1 + 1) 0) • ({2, 3, 4} : Finset ℕ) = {2, 3, 4} := by
    rw [nu_s (by omega)]; decide
  by_cases h0 : 0 ∈ T
  · have h1 : 1 ∉ T := fun h1 => h ⟨h0, h1⟩
    obtain ⟨y, z, hyz, hE⟩ := Finset.card_eq_two.1 (show (T.erase 0).card = 2 by
      rw [Finset.card_erase_of_mem h0, hTc])
    have hy : y ∈ T.erase 0 := by rw [hE]; simp
    have hz : z ∈ T.erase 0 := by rw [hE]; simp
    have hT' : T = {0, y, z} := by rw [← Finset.insert_erase h0, hE]
    have y2 : 2 ≤ y := by
      have a := Finset.ne_of_mem_erase hy
      have b : y ≠ 1 := fun e => h1 (e ▸ Finset.mem_of_mem_erase hy)
      omega
    have z2 : 2 ≤ z := by
      have a := Finset.ne_of_mem_erase hz
      have b : z ≠ 1 := fun e => h1 (e ▸ Finset.mem_of_mem_erase hz)
      omega
    have yk := hTle y (Finset.mem_of_mem_erase hy)
    have zk := hTle z (Finset.mem_of_mem_erase hz)
    obtain ⟨v, v0, v1⟩ := exists_nu_two (k := k) (a := y - 2) (b := z - 2) (by omega) (by omega)
      (by omega)
    refine hφ.isScalar_transport (by omega) (expo_s (by omega)) cs st1 bc g
      (s (k + 1 + 1) 0 * sh (k + 1) (sh k v)) ((Commute.refl _).mul_left (shsh_commute v)) ?_
    have a1 := nu_shsh_one v
    have a2 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 2 = y := by
      have := nu_shsh v 0; rw [v0] at this; exact this.trans (by omega)
    have a3 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 3 = z := by
      have := nu_shsh v 1; rw [v1] at this; exact this.trans (by omega)
    have f1 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) • ({1, 2, 3} : Finset ℕ) =
        {1, y, z} := by
      rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton]
      simp only [Equiv.Perm.smul_def, a1, a2, a3]
    rw [← hT, hT', map_mul, mul_smul, f1, Finset.smul_finset_insert, Finset.smul_finset_insert,
      Finset.smul_finset_singleton, nu_s (by omega)]
    simp only [Equiv.Perm.smul_def]
    rw [show Equiv.swap 0 (0 + 1) 1 = 0 from Equiv.swap_apply_right 0 1,
      swap_ne (by omega) (by omega), swap_ne (by omega) (by omega)]
  · by_cases h1 : 1 ∈ T
    · obtain ⟨y, z, hyz, hE⟩ := Finset.card_eq_two.1 (show (T.erase 1).card = 2 by
        rw [Finset.card_erase_of_mem h1, hTc])
      have hy : y ∈ T.erase 1 := by rw [hE]; simp
      have hz : z ∈ T.erase 1 := by rw [hE]; simp
      have hT' : T = {1, y, z} := by rw [← Finset.insert_erase h1, hE]
      have y2 : 2 ≤ y := by
        have a := Finset.ne_of_mem_erase hy
        have b : y ≠ 0 := fun e => h0 (e ▸ Finset.mem_of_mem_erase hy)
        omega
      have z2 : 2 ≤ z := by
        have a := Finset.ne_of_mem_erase hz
        have b : z ≠ 0 := fun e => h0 (e ▸ Finset.mem_of_mem_erase hz)
        omega
      have yk := hTle y (Finset.mem_of_mem_erase hy)
      have zk := hTle z (Finset.mem_of_mem_erase hz)
      obtain ⟨v, v0, v1⟩ := exists_nu_two (k := k) (a := y - 2) (b := z - 2) (by omega) (by omega)
        (by omega)
      refine hφ.isScalar_transport (by omega) (expo_s (by omega)) cs st1 bc g
        (sh (k + 1) (sh k v)) (shsh_commute v) ?_
      rw [← hT, hT', Finset.smul_finset_insert, Finset.smul_finset_insert,
        Finset.smul_finset_singleton]
      have a1 := nu_shsh_one v
      have a2 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 2 = y := by
        have := nu_shsh v 0; rw [v0] at this; exact this.trans (by omega)
      have a3 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 3 = z := by
        have := nu_shsh v 1; rw [v1] at this; exact this.trans (by omega)
      simp only [Equiv.Perm.smul_def, a1, a2, a3]
    · obtain ⟨x, y, z, hxy, hxz, hyz, hE⟩ := Finset.card_eq_three.1 hTc
      have hge : ∀ w ∈ T, 2 ≤ w ∧ w ≤ k + 1 + 1 := fun w hw => by
        have a : w ≠ 0 := fun e => h0 (e ▸ hw)
        have b : w ≠ 1 := fun e => h1 (e ▸ hw)
        exact ⟨by omega, hTle w hw⟩
      obtain ⟨x2, xk⟩ := hge x (by rw [hE]; simp)
      obtain ⟨y2, yk⟩ := hge y (by rw [hE]; simp)
      obtain ⟨z2, zk⟩ := hge z (by rw [hE]; simp)
      obtain ⟨v, v0, v1, v2⟩ := exists_nu_three (k := k) (a := x - 2) (b := y - 2) (c := z - 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine hφ.isScalar_transport (by omega) (expo_s (by omega)) (Commute.refl _) st2 bd g
        (sh (k + 1) (sh k v)) (shsh_commute v) ?_
      rw [← hT, hE, Finset.smul_finset_insert, Finset.smul_finset_insert,
        Finset.smul_finset_singleton]
      have a1 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 2 = x := by
        have := nu_shsh v 0; rw [v0] at this; exact this.trans (by omega)
      have a2 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 3 = y := by
        have := nu_shsh v 1; rw [v1] at this; exact this.trans (by omega)
      have a3 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 4 = z := by
        have := nu_shsh v 2; rw [v2] at this; exact this.trans (by omega)
      simp only [Equiv.Perm.smul_def, a1, a2, a3]

/- On at least five strands, the image of a twist is not scalar on a triple of strands that contains
both strands of the twist. -/
theorem not_isScalar_inside (hm : 4 ≤ m) (g : Br m) {S : Finset ℕ} (hS : S.card = 3)
    (hle : ∀ x ∈ S, x ≤ m) (h0 : BraidGroup.nu m g 0 ∈ S) (h1 : BraidGroup.nu m g 1 ∈ S) :
    ¬ IsScalar (mat m (φ (sharp m (sq m g))) S) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (BraidGroup.nu (k + 1 + 1) g)⁻¹ • S := ⟨_, rfl⟩
  have hTc : T.card = 3 := by rw [hT, Finset.card_smul_finset, hS]
  have hmem : ∀ x, x ∈ T ↔ BraidGroup.nu (k + 1 + 1) g x ∈ S := fun x => by
    rw [hT, Finset.mem_inv_smul_finset_iff, Equiv.Perm.smul_def]
  have hTle : ∀ x ∈ T, x ≤ k + 1 + 1 := fun x hx => (nu_le g).1 (hle _ ((hmem x).1 hx))
  rw [← hmem] at h0 h1
  have h1e : 1 ∈ T.erase 0 := Finset.mem_erase.2 ⟨one_ne_zero, h1⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show ((T.erase 0).erase 1).card = 1 by
    rw [Finset.card_erase_of_mem h1e, Finset.card_erase_of_mem h0, hTc])
  have hcm : c ∈ (T.erase 0).erase 1 := by rw [hc]; simp
  have hT' : T = {0, 1, c} := by
    rw [← Finset.insert_erase h0, ← Finset.insert_erase h1e, hc]
  have c2 : 2 ≤ c := by
    have a := Finset.ne_of_mem_erase hcm
    have b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hcm)
    omega
  have ck := hTle c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcm))
  obtain ⟨v, v0⟩ := exists_nu_one (k := k) (a := c - 2) (by omega)
  have key := hφ.not_commute_conj hm
    (g * sh (k + 1) (sh k v) * (tt (k + 1 + 1) 4 * tt (k + 1 + 1) 4))
  have e1 : g * sh (k + 1) (sh k v) * (tt (k + 1 + 1) 4 * tt (k + 1 + 1) 4) *
      (s (k + 1 + 1) 2 * s (k + 1 + 1) 2) *
      (g * sh (k + 1) (sh k v) * (tt (k + 1 + 1) 4 * tt (k + 1 + 1) 4))⁻¹ = sq (k + 1 + 1) g := by
    rw [← sq_shift hm, ← sq_mul]
    rw [show g * sh (k + 1) (sh k v) * (tt (k + 1 + 1) 4 * tt (k + 1 + 1) 4) *
      ((tt (k + 1 + 1) 4)⁻¹ * (tt (k + 1 + 1) 4)⁻¹) = g * sh (k + 1) (sh k v) by group]
    exact sq_eq_of_commute (shsh_commute v)
  have e2 : BraidGroup.nu (k + 1 + 1)
      (g * sh (k + 1) (sh k v) * (tt (k + 1 + 1) 4 * tt (k + 1 + 1) 4)) • ({2, 3, 4} : Finset ℕ) =
      S := by
    rw [map_mul, map_mul, map_mul, mul_smul, mul_smul, mul_smul]
    have a1 : BraidGroup.nu (k + 1 + 1) (tt (k + 1 + 1) 4) 2 = 1 := nu_tt4 hm (show 1 < 4 by omega)
    have a2 : BraidGroup.nu (k + 1 + 1) (tt (k + 1 + 1) 4) 3 = 2 := nu_tt4 hm (show 2 < 4 by omega)
    have a3 : BraidGroup.nu (k + 1 + 1) (tt (k + 1 + 1) 4) 4 = 3 := nu_tt4 hm (show 3 < 4 by omega)
    have a4 : BraidGroup.nu (k + 1 + 1) (tt (k + 1 + 1) 4) 1 = 0 := nu_tt4 hm (show 0 < 4 by omega)
    have b0 := nu_shsh_zero v
    have b1 := nu_shsh_one v
    have b2 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) 2 = c := by
      have := nu_shsh v 0; rw [v0] at this; exact this.trans (by omega)
    have f1 : BraidGroup.nu (k + 1 + 1) (tt (k + 1 + 1) 4) • ({2, 3, 4} : Finset ℕ) =
        {1, 2, 3} := by
      rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton]
      simp only [Equiv.Perm.smul_def, a1, a2, a3]
    have f2 : BraidGroup.nu (k + 1 + 1) (tt (k + 1 + 1) 4) • ({1, 2, 3} : Finset ℕ) =
        {0, 1, 2} := by
      rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton]
      simp only [Equiv.Perm.smul_def, a1, a2, a4]
    have f3 : BraidGroup.nu (k + 1 + 1) (sh (k + 1) (sh k v)) • ({0, 1, 2} : Finset ℕ) = T := by
      rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton, hT']
      simp only [Equiv.Perm.smul_def, b0, b1, b2]
    rw [f1, f2, f3, hT, smul_inv_smul]
  rw [e1, e2] at key
  exact fun hs => key (hs.commute _)

/- On at least five strands, if strands are forgotten, at least three are left and no strand of the
twist is forgotten, then the image of the twist does not become a power of the full twist. -/
theorem not_isTwistPow_inside (hm : 4 ≤ m) {j : ℕ} {F : Br m → Br j} {ι : ℕ → ℕ}
    (hF : Forgets m j F ι) (hj : 2 ≤ j) (g : Br m) (h0 : ∃ a ≤ j, ι a = BraidGroup.nu m g 0)
    (h1 : ∃ b ≤ j, ι b = BraidGroup.nu m g 1) : ¬ IsTwistPow j (F (φ (sharp m (sq m g)))) := by
  obtain ⟨a, haj, ha⟩ := h0
  obtain ⟨b, hbj, hb⟩ := h1
  have hab : a ≠ b := by
    rintro rfl
    have := (BraidGroup.nu m g).injective (ha.symm.trans hb)
    omega
  obtain ⟨c, hcj, hca, hcb⟩ : ∃ c ≤ j, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    omega
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_eq_three]; exact ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩
  have hle : ∀ x ∈ ({a, b, c} : Finset ℕ), x ≤ j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  intro he
  obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 he
  have h2 : IsScalar (mat j (F (φ (sharp m (sq m g)))) {a, b, c}) := by
    rw [← he]
    have hz : BraidGroup.nu j (BraidGroup.zz j) • ({a, b, c} : Finset ℕ) = {a, b, c} := by
      rw [nu_zz, one_smul]
    have hsc := isScalar_mat_zz hcard hle
    rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, mat_pow_of_stab hz]; exact pow_mem hsc n
    · rw [zpow_neg, zpow_natCast, mat_inv, map_pow, nu_zz, one_pow, one_smul, mat_pow_of_stab hz]
      exact inv_mem (pow_mem hsc n)
  rw [← hF.mat] at h2
  refine hφ.not_isScalar_inside hm g (by rw [Finset.card_map, hcard]) (fun x hx => ?_) ?_ ?_ h2
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact hF.le (hle y hy)
  · exact Finset.mem_map.2 ⟨a, by simp, ha⟩
  · exact Finset.mem_map.2 ⟨b, by simp, hb⟩

/- **Which strands the image of a twist involves.** On at least five strands, forget all strands but
three or more. If one of the strands of the twist is forgotten, the image of the twist becomes a
power of the full twist. -/
theorem isTwistPow_outside (hm : 4 ≤ m) (j : ℕ) (hj : 2 ≤ j) : ∀ {F : Br m → Br j} {ι : ℕ → ℕ},
    Forgets m j F ι → ∀ g : Br m,
    ¬ ((∃ a ≤ j, ι a = BraidGroup.nu m g 0) ∧ ∃ b ≤ j, ι b = BraidGroup.nu m g 1) →
      IsTwistPow j (F (φ (sharp m (sq m g)))) := by
  have hGa : ∀ g, sharp m (sq m g) ∈ Ga m := fun g => sharp_mem_Ga (expo_sq (by omega) g)
  have hPu : ∀ g, sharp m (sq m g) ∈ Pu m := fun g => sharp_mem_Pu (sq_mem m g)
  have hφP : ∀ g, φ (sharp m (sq m g)) ∈ Pu m := fun g => hφ.mem_Pu (hGa g) (hPu g)
  induction j, hj using Nat.le_induction with
  | base =>
    intro F ι hF g h
    refine ker_mat2 (hF.mem (hφP g)) ?_
    rw [← hF.mat]
    refine hφ.isScalar_outside hm g (by rw [Finset.card_map]; rfl) (fun x hx => ?_)
      fun ⟨h0, h1⟩ => h ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      refine hF.le ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      omega
    · obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1 h0
      obtain ⟨z, hz, hz'⟩ := Finset.mem_map.1 h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      exact ⟨⟨y, by omega, hy'⟩, z, by omega, hz'⟩
  | succ j hj ih =>
    intro F ι hF g h
    -- at most one surviving strand belongs to the twist
    have hbad : ∀ x ≤ j + 1, ∀ y ≤ j + 1, (ι x = BraidGroup.nu m g 0 ∨ ι x = BraidGroup.nu m g 1) →
        (ι y = BraidGroup.nu m g 0 ∨ ι y = BraidGroup.nu m g 1) → x = y := by
      rintro x hx y hy (h1 | h1) (h2 | h2)
      · exact hF.inj (h1.trans h2.symm)
      · exact absurd ⟨⟨x, hx, h1⟩, y, hy, h2⟩ h
      · exact absurd ⟨⟨y, hy, h2⟩, x, hx, h1⟩ h
      · exact hF.inj (h1.trans h2.symm)
    obtain ⟨a, b, t, ha, hb, ht, hab, hat, hbt, ga, gb⟩ : ∃ a b t, a ≤ j + 1 ∧ b ≤ j + 1 ∧
        t ≤ j + 1 ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t ∧
        ¬ (ι a = BraidGroup.nu m g 0 ∨ ι a = BraidGroup.nu m g 1) ∧
        ¬ (ι b = BraidGroup.nu m g 0 ∨ ι b = BraidGroup.nu m g 1) := by
      by_cases h0 : ι 0 = BraidGroup.nu m g 0 ∨ ι 0 = BraidGroup.nu m g 1
      · exact ⟨1, 2, 0, by omega, by omega, by omega, by omega, by omega, by omega,
          fun h1 => absurd (hbad 0 (by omega) 1 (by omega) h0 h1) (by omega),
          fun h1 => absurd (hbad 0 (by omega) 2 (by omega) h0 h1) (by omega)⟩
      · by_cases h1 : ι 1 = BraidGroup.nu m g 0 ∨ ι 1 = BraidGroup.nu m g 1
        · exact ⟨0, 2, 1, by omega, by omega, by omega, by omega, by omega, by omega, h0,
            fun h2 => absurd (hbad 1 (by omega) 2 (by omega) h1 h2) (by omega)⟩
        · exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, h0, h1⟩
    obtain ⟨u, hu0, hu1, huc⟩ := exists_disjoint hm g (hF.le ha) (hF.le hb) (hF.inj.ne hab)
      (fun e => ga (Or.inl e)) (fun e => ga (Or.inr e)) (fun e => gb (Or.inl e))
      (fun e => gb (Or.inr e))
    have hskip : ∀ {i x}, x ≤ j → skip i x ≤ j + 1 := fun hx => by
      simp only [skip]; split_ifs <;> omega
    have hsurj : ∀ x ≤ j + 1, x ≠ t → ∃ y ≤ j, ι (skip t y) = ι x := fun x hx hxt => by
      rcases lt_or_gt_of_ne hxt with h1 | h1
      · exact ⟨x, by omega, by rw [skip, ite_eq_left h1]⟩
      · exact ⟨x - 1, by omega,
          by rw [skip, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]⟩
    refine isTwistPow_of_del (hF.mem (hφP g)) (hF.mem (hφP u)) (fun i hi => ?_)
      (hF.commute (hφP g) (hφP u) (hφ.commute (hGa g) (hGa u)
        (sharp_commute (sharp_commute huc.symm).symm))) ha ht ?_ ?_
    · refine ih (hF.step i hi) g fun ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ => h ?_
      exact ⟨⟨_, hskip hx, hx'⟩, _, hskip hy, hy'⟩
    · refine ih (hF.step a ha) u fun ⟨⟨x, _, hx'⟩, _⟩ => ?_
      rw [hu0] at hx'
      have := hF.inj hx'
      simp only [skip] at this
      split_ifs at this <;> omega
    · refine hφ.not_isTwistPow_inside hm (hF.step t ht) hj u ?_ ?_
      · rw [hu0]; exact hsurj a ha hat
      · rw [hu1]; exact hsurj b hb hbt

end GEnd

end MathlibExt.GroupTheory.BraidGroup
