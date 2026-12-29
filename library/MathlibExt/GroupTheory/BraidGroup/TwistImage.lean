/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.TwoStrandKernel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# The image of a twist under an endomorphism that keeps the permutations

## Main statements

* `image_twist`: on at least five strands, an endomorphism of the braids of exponent sum zero that
  keeps the permutations sends `sharp m (s_0²)` to `sharp m (k s_0² k⁻¹)` or to its inverse, for
  some pure braid `k`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open MatrixGroups
open scoped Pointwise

theorem Forgets.prepend {M j : ℕ} {F : Br M → Br j} {ι : ℕ → ℕ} (h : Forgets M j F ι) {i : ℕ}
    (hi : i ≤ M + 1) : Forgets (M + 1) j (fun g => F (del M i g)) (fun x => skip i (ι x)) := by
  induction h with
  | refl => exact Forgets.step i Forgets.refl hi
  | step j' _ hj ih => exact Forgets.step j' ih hj

/- On at least five strands, conjugating `s_0²` by the third power of the shift of the generators
gives `s_3²`. -/
theorem sq_shift_three {m : ℕ} (hm : 4 ≤ m) :
    sq m ((tt m 4)⁻¹ * ((tt m 4)⁻¹ * (tt m 4)⁻¹)) = s m 3 * s m 3 := by
  rw [sq_mul, sq_shift hm, ← tt4_shift hm (show 2 < 3 by omega)]
  group

theorem sq_shift_one {m : ℕ} (hm : 4 ≤ m) : sq m (tt m 4)⁻¹ = s m 1 * s m 1 := by
  rw [sq, ← tt4_shift hm (show 0 < 3 by omega)]
  group

theorem nu_shift_inv {m k : ℕ} (hm : 4 ≤ m) (hk : k < 4) : nu m (tt m 4)⁻¹ k = k + 1 := by
  rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact (nu_tt4 hm hk).symm

theorem expo_conj {m : ℕ} (g x : Br m) : expo m (g * x * g⁻¹) = expo m x := by
  rw [map_mul, map_mul, map_inv, mul_comm (expo m g), mul_inv_cancel_right]

theorem exists_shift_two {m y z : ℕ} (hm : 2 ≤ m) (y2 : 2 ≤ y) (z2 : 2 ≤ z) (hy : y ≤ m)
    (hz : z ≤ m) (hyz : y ≠ z) : ∃ u : Br m, Commute u (s m 0) ∧ nu m u 0 = 0 ∧ nu m u 1 = 1 ∧
      nu m u 2 = y ∧ nu m u 3 = z := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  obtain ⟨v, v0, v1⟩ := exists_nu_two (k := k) (a := y - 2) (b := z - 2) (by omega) (by omega)
    (by omega)
  refine ⟨sh (k + 1) (sh k v), shsh_commute v, nu_shsh_zero v, nu_shsh_one v, ?_, ?_⟩
  · have := nu_shsh v 0; rw [v0] at this; exact this.trans (by omega)
  · have := nu_shsh v 1; rw [v1] at this; exact this.trans (by omega)

theorem exists_shift_three {m x y z : ℕ} (hm : 2 ≤ m) (x2 : 2 ≤ x) (y2 : 2 ≤ y) (z2 : 2 ≤ z)
    (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ u : Br m, Commute u (s m 0) ∧ nu m u 2 = x ∧ nu m u 3 = y ∧ nu m u 4 = z := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  obtain ⟨v, v0, v1, v2⟩ := exists_nu_three (k := k) (a := x - 2) (b := y - 2) (c := z - 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨sh (k + 1) (sh k v), shsh_commute v, ?_, ?_, ?_⟩
  · have := nu_shsh v 0; rw [v0] at this; exact this.trans (by omega)
  · have := nu_shsh v 1; rw [v1] at this; exact this.trans (by omega)
  · have := nu_shsh v 2; rw [v2] at this; exact this.trans (by omega)

namespace GEnd

variable {m : ℕ} {φ : Br m → Br m} (hφ : GEnd m φ)

include hφ

/- On at least five strands, at every three positions other than position `1`, some pure braids that
commute with the first generator have images whose matrices do not commute. -/
theorem exists_not_commute (hm : 4 ≤ m) {T : Finset ℕ} (hT : T.card = 3) (hle : ∀ x ∈ T, x ≤ m)
    (h1 : 1 ∉ T) : ∃ p q, (p ∈ Ga m ∧ p ∈ Pu m ∧ Commute p (s m 0)) ∧
      (q ∈ Ga m ∧ q ∈ Pu m ∧ Commute q (s m 0)) ∧
      ¬ Commute (mat m (φ p) T) (mat m (φ q) T) := by
  have hsh : ∀ (g x : Br m), Commute g (s m 0) → Commute x (s m 0) →
      Commute (g * x * g⁻¹) (s m 0) := fun g x hg hx =>
    (hg.mul_left hx).mul_left hg.inv_left
  have hs : ∀ i, 2 ≤ i → Commute (s m i * s m i) (s m 0) := fun i hi =>
    have c : Commute (s m i) (s m 0) := (s_comm (by omega)).symm
    c.mul_left c
  have hgood : ∀ (g : Br m) (i : ℕ), Commute g (s m 0) → 2 ≤ i → i < m →
      sharp m (g * (s m i * s m i) * g⁻¹) ∈ Ga m ∧
      sharp m (g * (s m i * s m i) * g⁻¹) ∈ Pu m ∧
      Commute (sharp m (g * (s m i * s m i) * g⁻¹))
        (s m 0) := fun g i hg hi hi' =>
    ⟨sharp_mem_Ga (by rw [expo_conj, expo_s_sq hi']),
      sharp_mem_Pu ((instNormalPu _).conj_mem _ (s_sq_mem _ _) _),
      sharp_commute (hsh g _ hg (hs i hi))⟩
  by_cases h0 : 0 ∈ T
  · obtain ⟨y, z, hyz, hE⟩ := Finset.card_eq_two.1 (show (T.erase 0).card = 2 by
      rw [Finset.card_erase_of_mem h0, hT])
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
    have yk := hle y (Finset.mem_of_mem_erase hy)
    have zk := hle z (Finset.mem_of_mem_erase hz)
    obtain ⟨u, uc, u0, u1, u2, u3⟩ := exists_shift_two (by omega) y2 z2 yk zk hyz
    have u4 : BraidGroup.nu m u 4 ∉ T := by
      rw [hT']
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · have := (BraidGroup.nu m u).injective (h.trans u0.symm); omega
      · have := (BraidGroup.nu m u).injective (h.trans u2.symm); omega
      · have := (BraidGroup.nu m u).injective (h.trans u3.symm); omega
    have b01 := s_braid (m := m) (k := 0) (by omega)
    have c03 : Commute (s m 0) (s m 3) := s_comm (by omega)
    have c13 : Commute (s m 1) (s m 3) := s_comm (by omega)
    -- the twists `A`, `B`, `C`
    set A := sq m (u * s m 1) with hA
    set B := sq m (u * (tt m 4)⁻¹) with hB
    set C := sq m (u * ((tt m 4)⁻¹ * ((tt m 4)⁻¹ * (tt m 4)⁻¹))) with hC
    have hB' : B = u * (s m 1 * s m 1) * u⁻¹ := by rw [hB, sq_mul, sq_shift_one hm]
    have hC' : C = u * (s m 3 * s m 3) * u⁻¹ := by rw [hC, sq_mul, sq_shift_three hm]
    have hA' : A = u * (s m 1 * (s m 0 * s m 0) * (s m 1)⁻¹) * u⁻¹ := by rw [hA, sq]; group
    have hAC : Commute A C := by
      rw [hA', hC']
      refine Commute.conj ?_ _
      exact ((c13.mul_left (c03.mul_left c03)).mul_left c13.inv_left).mul_right
        ((c13.mul_left (c03.mul_left c03)).mul_left c13.inv_left)
    have hBC : Commute B C := by
      rw [hB', hC']
      exact ((c13.mul_left c13).mul_right (c13.mul_left c13)).conj _
    have eA : expo m A = Multiplicative.ofAdd 2 := expo_sq (by omega) _
    have eB : expo m B = Multiplicative.ofAdd 2 := expo_sq (by omega) _
    have eC : expo m C = Multiplicative.ofAdd 2 := expo_sq (by omega) _
    have pA : A ∈ Pu m := sq_mem _ _
    have pB : B ∈ Pu m := sq_mem _ _
    have pC : C ∈ Pu m := sq_mem _ _
    have gAC : A * C⁻¹ ∈ Ga m := by rw [mem_Ga, map_mul, map_inv, eA, eC, mul_inv_cancel]
    have gBC : B * C⁻¹ ∈ Ga m := by rw [mem_Ga, map_mul, map_inv, eB, eC, mul_inv_cancel]
    have hpow : ∀ X, Commute X C → (X * C⁻¹) ^ KK m = sharp m X * (sharp m C)⁻¹ := fun X hX => by
      rw [(hX.inv_right).mul_pow, sharp, sharp, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,
        inv_pow]
    have hmatpow : ∀ X, X ∈ Pu m → expo m X = Multiplicative.ofAdd 2 → Commute X C →
        mat m (φ (X * C⁻¹)) T ^ KK m = mat m (φ (sharp m X)) T * (mat m (φ (sharp m C)) T)⁻¹ := by
      intro X hX eX hXC
      have gXC : X * C⁻¹ ∈ Ga m := by rw [mem_Ga, map_mul, map_inv, eX, eC, mul_inv_cancel]
      have pXC := hφ.mem_Pu gXC (mul_mem hX (inv_mem pC))
      have sX := sharp_mem_Ga eX
      have sC := sharp_mem_Ga eC
      have pX' := hφ.mem_Pu sX (sharp_mem_Pu hX)
      have pC' := hφ.mem_Pu sC (sharp_mem_Pu pC)
      rw [← mat_pow_of_stab (by rw [BraidGroup.mem_Pu.1 pXC, one_smul]), ← hφ.pow gXC, hpow X hXC,
        hφ.mul sX (inv_mem sC), hφ.inv sC, mat_mul_pure pX', mat_inv, BraidGroup.mem_Pu.1 pC',
        one_smul]
    have scC : IsScalar (mat m (φ (sharp m C)) T) := hφ.isScalar_outside hm _ hT hle fun h => u4 (by
      have := h.2
      rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, nu_shift_inv hm (show 1 < 4 by omega),
        nu_shift_inv hm (show 1 + 1 < 4 by omega),
        nu_shift_inv hm (show 1 + 1 + 1 < 4 by omega)] at this
      exact this)
    have scB : IsScalar (mat m (φ (sharp m B)) T) := hφ.isScalar_outside hm _ hT hle fun h => h1 (by
      have := h.1
      rwa [map_mul, Equiv.Perm.mul_apply, nu_shift_inv hm (by omega), u1] at this)
    have hK : KK m ≠ 0 := (KK_pos (by omega)).ne'
    have scBC : IsScalar (mat m (φ (B * C⁻¹)) T) := by
      refine isScalar_of_pow (two_le_abs_trace
        (mat_even (hφ.mem_Pu gBC (mul_mem pB (inv_mem pC))) T)) hK ?_
      rw [hmatpow B pB eB hBC]
      exact mul_mem scB (inv_mem scC)
    refine ⟨sharp m (u * (s m 2 * s m 2) * u⁻¹), A * C⁻¹ * (B * C⁻¹),
      hgood u 2 uc le_rfl (by omega),
      ⟨mul_mem gAC gBC, mul_mem (mul_mem pA (inv_mem pC)) (mul_mem pB (inv_mem pC)), ?_⟩, ?_⟩
    · have e1 : A * C⁻¹ * (B * C⁻¹) = u * (s m 1 * (s m 0 * s m 0) * s m 1 *
          (s m 3 * s m 3 * (s m 3 * s m 3))⁻¹) * u⁻¹ := by
        have h2 : C⁻¹ * B = B * C⁻¹ := (hBC.inv_right).eq.symm
        calc _ = A * (C⁻¹ * B) * C⁻¹ := by simp only [mul_assoc]
          _ = A * B * (C * C)⁻¹ := by rw [h2]; group
          _ = _ := by rw [hA', hB', hC']; group
      rw [e1]
      refine hsh u _ uc (Commute.mul_left ?_ ?_)
      · have b' : s m 0 * s m 1 * s m 0 = s m 1 * s m 0 * s m 1 := b01
        calc s m 1 * (s m 0 * s m 0) * s m 1 * s m 0 = s m 1 * s m 0 * (s m 0 * s m 1 * s m 0) := by
              simp only [mul_assoc]
          _ = (s m 1 * s m 0 * s m 1) * s m 0 * s m 1 := by rw [b']; simp only [mul_assoc]
          _ = s m 0 * (s m 1 * (s m 0 * s m 0) * s m 1) := by rw [← b']; simp only [mul_assoc]
      · exact ((c03.symm.mul_left c03.symm).mul_left (c03.symm.mul_left c03.symm)).inv_left
    · intro hc
      have pAC := hφ.mem_Pu gAC (mul_mem pA (inv_mem pC))
      rw [hφ.mul gAC gBC, mat_mul_pure pAC] at hc
      have hc1 : Commute (mat m (φ (sharp m (u * (s m 2 * s m 2) * u⁻¹))) T)
          (mat m (φ (A * C⁻¹)) T) := by
        have := hc.mul_right (IsScalar.commute (inv_mem scBC) _).symm
        rwa [mul_inv_cancel_right] at this
      have hc2 : Commute (mat m (φ (sharp m (u * (s m 2 * s m 2) * u⁻¹))) T)
          (mat m (φ (sharp m A)) T) := by
        have := (hc1.pow_right (KK m))
        rw [hmatpow A pA eA hAC] at this
        have := this.mul_right (scC.commute _).symm
        rwa [inv_mul_cancel_right] at this
      have key := hφ.not_commute_conj hm (u * (s m 0)⁻¹ * tt m 4)
      have e1 : u * (s m 0)⁻¹ * tt m 4 * (s m 2 * s m 2) * (u * (s m 0)⁻¹ * tt m 4)⁻¹ = A := by
        have h2 : tt m 4 * (s m 2 * s m 2) * (tt m 4)⁻¹ = s m 1 * s m 1 := by
          rw [← tt4_shift hm (show 1 < 3 by omega)]; group
        have h3 := braid_id1 b01
        calc _ = u * ((s m 0)⁻¹ * (tt m 4 * (s m 2 * s m 2) * (tt m 4)⁻¹) * s m 0) * u⁻¹ := by group
          _ = _ := by rw [h2, h3, hA']
      have e2 : u * (s m 0)⁻¹ * tt m 4 * (s m 3 * s m 3) * (u * (s m 0)⁻¹ * tt m 4)⁻¹ =
          u * (s m 2 * s m 2) * u⁻¹ := by
        have h2 : tt m 4 * (s m 3 * s m 3) * (tt m 4)⁻¹ = s m 2 * s m 2 := by
          rw [← tt4_shift hm (show 2 < 3 by omega)]; group
        have h3 : (s m 0)⁻¹ * (s m 2 * s m 2) = s m 2 * s m 2 * (s m 0)⁻¹ :=
          ((hs 2 le_rfl).inv_right).eq.symm
        calc _ = u * ((s m 0)⁻¹ * (tt m 4 * (s m 3 * s m 3) * (tt m 4)⁻¹) * s m 0) * u⁻¹ := by group
          _ = _ := by rw [h2, h3]; group
      have e3 : BraidGroup.nu m (u * (s m 0)⁻¹ * tt m 4) • ({2, 3, 4} : Finset ℕ) = T := by
        have a1 : BraidGroup.nu m (tt m 4) 2 = 1 := nu_tt4 hm (show 1 < 4 by omega)
        have a2 : BraidGroup.nu m (tt m 4) 3 = 2 := nu_tt4 hm (show 2 < 4 by omega)
        have a3 : BraidGroup.nu m (tt m 4) 4 = 3 := nu_tt4 hm (show 3 < 4 by omega)
        have f1 : BraidGroup.nu m (tt m 4) • ({2, 3, 4} : Finset ℕ) = {1, 2, 3} := by
          rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton]
          simp only [Equiv.Perm.smul_def, a1, a2, a3]
        have f2 : (BraidGroup.nu m (s m 0))⁻¹ • ({1, 2, 3} : Finset ℕ) = {0, 2, 3} := by
          rw [nu_s (by omega)]; decide
        have f3 : BraidGroup.nu m u • ({0, 2, 3} : Finset ℕ) = T := by
          rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton,
            hT']
          simp only [Equiv.Perm.smul_def, u0, u2, u3]
        rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, f1, f2, f3]
      rw [e1, e2, e3] at key
      exact key hc2.symm
  · obtain ⟨x, y, z, hxy, hxz, hyz, hE⟩ := Finset.card_eq_three.1 hT
    have hge : ∀ w ∈ T, 2 ≤ w ∧ w ≤ m := fun w hw => by
      have a : w ≠ 0 := fun e => h0 (e ▸ hw)
      have b : w ≠ 1 := fun e => h1 (e ▸ hw)
      exact ⟨by omega, hle w hw⟩
    obtain ⟨x2, xk⟩ := hge x (by rw [hE]; simp)
    obtain ⟨y2, yk⟩ := hge y (by rw [hE]; simp)
    obtain ⟨z2, zk⟩ := hge z (by rw [hE]; simp)
    obtain ⟨u, uc, u2, u3, u4⟩ := exists_shift_three (by omega) x2 y2 z2 xk yk zk hxy hxz hyz
    have key := hφ.not_commute_conj hm u
    have e3 : BraidGroup.nu m u • ({2, 3, 4} : Finset ℕ) = T := by
      rw [Finset.smul_finset_insert, Finset.smul_finset_insert, Finset.smul_finset_singleton, hE]
      simp only [Equiv.Perm.smul_def, u2, u3, u4]
    rw [e3] at key
    exact ⟨_, _, hgood _ 2 uc le_rfl (by omega), hgood _ 3 uc (by omega) (by omega), key⟩

end GEnd

/- On at least five strands, let `D` be a pure braid on the strands other than the second one. If
`D` commutes with the images, once the second strand is forgotten, of all pure braids of exponent
sum zero that commute with the first twist, then `D` becomes a power of the full twist when strands
are forgotten and at least three are left. -/
theorem isTwistPow_of_commute_image {M : ℕ} {φ : Br (M + 1) → Br (M + 1)} (hφ : GEnd (M + 1) φ)
    (hm : 4 ≤ M + 1) {D : Br M} (hD : D ∈ Pu M)
    (hc : ∀ p, p ∈ Ga (M + 1) → p ∈ Pu (M + 1) → Commute p (s (M + 1) 0 * s (M + 1) 0) →
      Commute D (del M 1 (φ p))) (j : ℕ) (hj : 2 ≤ j) :
    ∀ {F : Br M → Br j} {ι : ℕ → ℕ}, Forgets M j F ι → IsTwistPow j (F D) := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro F ι hF
    refine ker_mat2 (hF.mem hD) ?_
    have hG := hF.prepend (show 1 ≤ M + 1 by omega)
    set T := threeStrands.map ⟨_, hG.inj⟩ with hT
    have hle : ∀ x ∈ T, x ≤ M + 1 := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      refine hG.le ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      omega
    have h1 : 1 ∉ T := fun h => by
      obtain ⟨y, _, hy⟩ := Finset.mem_map.1 h
      simp only [Function.Embedding.coeFn_mk, skip] at hy
      split_ifs at hy <;> omega
    obtain ⟨p, q, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, hpq⟩ :=
      hφ.exists_not_commute hm (T := T) (by rw [hT, Finset.card_map]; rfl) hle h1
    have key : ∀ p, p ∈ Ga (M + 1) → p ∈ Pu (M + 1) → Commute p (s (M + 1) 0) →
        Commute (mat 2 (F D) threeStrands) (mat (M + 1) (φ p) T) := by
      intro p p1 p2 p3
      have h2 := hφ.mem_Pu p1 p2
      have h3 := hF.commute hD (del_mem (j := 1) (by omega) h2) (hc p p1 p2 (p3.mul_right p3))
      have h4 : mat (M + 1) (φ p) T = mat 2 (F (del M 1 (φ p))) threeStrands := hG.mat _ _
      rw [h4, Commute, SemiconjBy, ← mat2_mul, ← mat2_mul, h3.eq]
    by_contra hs
    exact hpq (commute_trans hs (key p p1 p2 p3) (key q q1 q2 q3))
  | succ j hj ih =>
    intro F ι hF
    have hG := hF.prepend (show 1 ≤ M + 1 by omega)
    have hne1 : ∀ x, skip 1 (ι x) ≠ 1 := fun x h => by
      simp only [skip] at h; split_ifs at h <;> omega
    -- two surviving strands other than the first two, and a third one
    obtain ⟨a, b, t, ha, hb, ht, hab, hat, hbt, ga, gb⟩ : ∃ a b t, a ≤ j + 1 ∧ b ≤ j + 1 ∧
        t ≤ j + 1 ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ skip 1 (ι a) ≠ 0 ∧ skip 1 (ι b) ≠ 0 := by
      have hinj := hG.inj
      by_cases h0 : skip 1 (ι 0) = 0
      · exact ⟨1, 2, 0, by omega, by omega, by omega, by omega, by omega, by omega,
          fun h => absurd (hinj (h.trans h0.symm)) (by omega),
          fun h => absurd (hinj (h.trans h0.symm)) (by omega)⟩
      · by_cases h1 : skip 1 (ι 1) = 0
        · exact ⟨0, 2, 1, by omega, by omega, by omega, by omega, by omega, by omega, h0,
            fun h => absurd (hinj (h.trans h1.symm)) (by omega)⟩
        · exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, h0, h1⟩
    have n0 : nu (M + 1) (1 : Br (M + 1)) 0 = 0 := by rw [map_one (nu _)]; rfl
    have n1 : nu (M + 1) (1 : Br (M + 1)) 1 = 1 := by rw [map_one (nu _)]; rfl
    obtain ⟨u, hu0, hu1, huc⟩ := exists_disjoint hm 1 (hG.le ha) (hG.le hb) (hG.inj.ne hab)
      (by rw [n0]; exact ga) (by rw [n1]; exact hne1 a) (by rw [n0]; exact gb)
      (by rw [n1]; exact hne1 b)
    have uG : sharp (M + 1) (sq (M + 1) u) ∈ Ga (M + 1) := sharp_mem_Ga (expo_sq (by omega) u)
    have uP : sharp (M + 1) (sq (M + 1) u) ∈ Pu (M + 1) := sharp_mem_Pu (sq_mem _ u)
    have hsurj : ∀ x ≤ j + 1, x ≠ t → ∃ y ≤ j, skip 1 (ι (skip t y)) = skip 1 (ι x) :=
      fun x hx hxt => by
        rcases lt_or_gt_of_ne hxt with h1 | h1
        · exact ⟨x, by omega, by rw [show skip t x = x from ite_eq_left h1]⟩
        · exact ⟨x - 1, by omega, by
            rw [show skip t (x - 1) = x by rw [skip, ite_eq_right (by omega)]; omega]⟩
    have hφu := hφ.mem_Pu uG uP
    have hsq : sq (M + 1) 1 = s (M + 1) 0 * s (M + 1) 0 := by rw [sq]; group
    refine isTwistPow_of_del (hF.mem hD) (hF.mem (del_mem (j := 1) (by omega) hφu))
      (fun i hi => ih (hF.step i hi))
      (hF.commute hD (del_mem (j := 1) (by omega) hφu)
        (hc _ uG uP (by rw [← hsq]; exact sharp_commute huc.symm))) ha ht ?_ ?_
    · refine hφ.isTwistPow_outside hm j hj (hG.step a ha) u fun ⟨⟨x, _, hx⟩, _⟩ => ?_
      rw [hu0] at hx
      have := hG.inj hx
      simp only [skip] at this
      split_ifs at this <;> omega
    · refine hφ.not_isTwistPow_inside hm (hG.step t ht) hj u ?_ ?_
      · rw [hu0]; exact hsurj a ha hat
      · rw [hu1]; exact hsurj b hb hbt

/- **The image of a twist.** On at least five strands, an endomorphism of the braids of exponent sum
zero that keeps the permutations sends the normalised twist of the first two strands, up to a power
of the full twist, to a conjugate of a power of the twist. -/
theorem exists_image_twist {m : ℕ} {φ : Br m → Br m} (hφ : GEnd m φ) (hm : 4 ≤ m) :
    ∃ k ∈ Pu m, ∃ a b : ℤ, φ (sharp m (s m 0 * s m 0)) =
      k * (s m 0 * s m 0) ^ a * k⁻¹ * zz m ^ b := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 + 1 := ⟨m - 2, by omega⟩
  have hsq : sq (M + 1 + 1) 1 = s (M + 1 + 1) 0 * s (M + 1 + 1) 0 := by rw [sq]; group
  have gA : sharp (M + 1 + 1) (s (M + 1 + 1) 0 * s (M + 1 + 1) 0) ∈ Ga (M + 1 + 1) :=
    sharp_mem_Ga (expo_s_sq (by omega))
  have pA : sharp (M + 1 + 1) (s (M + 1 + 1) 0 * s (M + 1 + 1) 0) ∈ Pu (M + 1 + 1) :=
    sharp_mem_Pu (s_sq_mem _ _)
  set y := φ (sharp (M + 1 + 1) (s (M + 1 + 1) 0 * s (M + 1 + 1) 0)) with hy
  have yP : y ∈ Pu (M + 1 + 1) := hφ.mem_Pu gA pA
  have n0 : nu (M + 1 + 1) (1 : Br (M + 1 + 1)) 0 = 0 := by rw [map_one (nu _)]; rfl
  have n1 : nu (M + 1 + 1) (1 : Br (M + 1 + 1)) 1 = 1 := by rw [map_one (nu _)]; rfl
  have c0 : IsTwistPow (M + 1) (del (M + 1) 0 y) := by
    have h := hφ.isTwistPow_outside hm (M + 1) (by omega) (Forgets.step 0 Forgets.refl (by omega)) 1
      (fun ⟨⟨x, _, hx⟩, _⟩ => by
        rw [n0] at hx; simp only [skip, id] at hx; split_ifs at hx; omega)
    rwa [hsq] at h
  have c1 : IsTwistPow (M + 1) (del (M + 1) 1 y) := by
    have h := hφ.isTwistPow_outside hm (M + 1) (by omega) (Forgets.step 1 Forgets.refl (by omega)) 1
      (fun ⟨_, ⟨x, _, hx⟩⟩ => by
        rw [n1] at hx; simp only [skip, id] at hx; split_ifs at hx <;> omega)
    rwa [hsq] at h
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 c0
  have yP' : y * zz (M + 1 + 1) ^ (-b) ∈ Pu (M + 1 + 1) := mul_mem yP (zpow_mem (zz_mem _) _)
  have d0 : del (M + 1) 0 (y * zz (M + 1 + 1) ^ (-b)) = 1 := by
    rw [del_mul_zz (by omega) yP, ← hb, ← zpow_add, add_neg_cancel, zpow_zero]
  have d1 : del (M + 1) 1 (y * zz (M + 1 + 1) ^ (-b)) = 1 := by
    have c2 : IsTwistPow (M + 1) (del (M + 1) 1 (y * zz (M + 1 + 1) ^ (-b))) := by
      rw [del_mul_zz (by omega) yP]; exact isTwistPow_mul_zz_iff.2 c1
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.1 c2
    have h2 : del M 0 (del (M + 1) 1 (y * zz (M + 1 + 1) ^ (-b))) = 1 := by
      rw [eq_wind yP' d0, del_one_wind, del_zero_wind]
    rw [← hc, del_zpow (zz_mem _), del_zz (by omega), ← zpow_zero (zz M)] at h2
    rw [← hc, zz_zpow_inj (by omega) h2, zpow_zero]
  obtain ⟨k, hk, a, hka⟩ := eq_conj_pow yP' d0 d1
    {q | ∃ p, p ∈ Ga (M + 1 + 1) ∧ p ∈ Pu (M + 1 + 1) ∧
      Commute p (s (M + 1 + 1) 0 * s (M + 1 + 1) 0) ∧ q = φ p}
    (by
      rintro q ⟨p, p1, p2, p3, rfl⟩
      exact ⟨hφ.mem_Pu p1 p2, (hφ.commute p1 gA (sharp_commute p3.symm).symm).mul_right
        ((zz_comm _).symm.zpow_right _)⟩)
    (by
      intro δ hδ hc
      have h2 := isTwistPow_of_commute_image hφ hm (wind_mem (m := M + 1) δ)
        (fun p p1 p2 p3 => hc _ ⟨p, p1, p2, p3, rfl⟩) (M + 1) (by omega) Forgets.refl
      obtain ⟨c, hc'⟩ := Subgroup.mem_zpowers_iff.1 h2
      have hw : wind (M + 1) δ = zz (M + 1) ^ c := hc'.symm
      have h3 := del_zero_wind M δ
      rw [hw, del_zpow (zz_mem _), del_zz (by omega), ← zpow_zero (zz M)] at h3
      refine wind_injOn hδ (one_mem _) ?_
      rw [hw, zz_zpow_inj (by omega) h3, zpow_zero, map_one])
  refine ⟨k, hk, a, b, ?_⟩
  rw [← hka, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

theorem mat_zpow_pure {m : ℕ} {p : Br m} (hp : p ∈ Pu m) (S : Finset ℕ) (a : ℤ) :
    mat m (p ^ a) S = mat m p S ^ a := by
  have hst : ∀ {q : Br m}, q ∈ Pu m → nu m q • S = S := fun hq => by rw [mem_Pu.1 hq, one_smul]
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, mat_pow_of_stab (hst hp)]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mat_inv, hst (pow_mem hp n),
      mat_pow_of_stab (hst hp)]

theorem mat_inv_pure {m : ℕ} {p : Br m} (hp : p ∈ Pu m) (S : Finset ℕ) :
    mat m p⁻¹ S = (mat m p S)⁻¹ := by rw [mat_inv, mem_Pu.1 hp, one_smul]

/- **The image of a twist is a twist.** On at least five strands, an endomorphism of the braids of
exponent sum zero that keeps the permutations sends the normalised twist of the first two strands to
a normalised twist, up to an inverse. -/
theorem image_twist {m : ℕ} {φ : Br m → Br m} (hφ : GEnd m φ) (hm : 4 ≤ m) :
    ∃ k ∈ Pu m, φ (sharp m (s m 0 * s m 0)) = sharp m (k * (s m 0 * s m 0) * k⁻¹) ∨
      φ (sharp m (s m 0 * s m 0)) = (sharp m (k * (s m 0 * s m 0) * k⁻¹))⁻¹ := by
  obtain ⟨k, hk, a, b, hab⟩ := exists_image_twist hφ hm
  refine ⟨k, hk, ?_⟩
  have hsq : sq m 1 = s m 0 * s m 0 := by rw [sq]; group
  have hsq3 : sq m ((tt m 4)⁻¹ * ((tt m 4)⁻¹ * (tt m 4)⁻¹)) = s m 3 * s m 3 := sq_shift_three hm
  have g0 : sharp m (s m 0 * s m 0) ∈ Ga m := sharp_mem_Ga (expo_s_sq (by omega))
  have g3 : sharp m (s m 3 * s m 3) ∈ Ga m := sharp_mem_Ga (expo_s_sq (by omega))
  have p0 := hφ.mem_Pu g0 (sharp_mem_Pu (s_sq_mem m 0))
  have p3 := hφ.mem_Pu g3 (sharp_mem_Pu (s_sq_mem m 3))
  have hKpos : 0 < KK m := KK_pos (by omega)
  -- the exponent is not zero
  have ha : a ≠ 0 := by
    rintro rfl
    have h := hφ.not_isTwistPow_inside hm Forgets.refl (by omega) 1
      ⟨0, by omega, by rw [map_one (nu _)]; rfl⟩
      ⟨1, by omega, by rw [map_one (nu _)]; rfl⟩
    rw [hsq] at h
    exact h ⟨b, by rw [id, hab, zpow_zero, mul_one, mul_inv_cancel, one_mul]⟩
  -- the matrices on the first three strands
  have c03 : Commute (s m 0) (s m 3) := s_comm (by omega)
  have c13 : Commute (s m 1) (s m 3) := s_comm (by omega)
  have st0 : nu m (s m 0 * (s m 3)⁻¹) • ({0, 1, 2} : Finset ℕ) = {0, 1, 2} := by
    rw [nu_diff (by omega) (by omega)]; decide
  obtain ⟨h1, h2, _⟩ := hφ.mat_braided (i := 0) (j := 1) (k := 3) (S := {0, 1, 2}) (by omega)
    (by omega) (by omega) (s_braid (by omega)) c03 c13 st0
    (by rw [nu_diff (by omega) (by omega)]; decide)
    (by rw [mat_diff (by omega) (by omega), triVal_T (by decide) (by decide) (by decide)
          (by decide), triVal_of_not (by decide), inv_one, mul_one])
    (by rw [mat_diff (by omega) (by omega), triVal_V (by decide) (by decide) (by decide)
          (by decide), triVal_of_not (by decide), inv_one, mul_one])
  have sc3 : IsScalar (mat m (φ (sharp m (s m 3 * s m 3))) {0, 1, 2}) := by
    rw [← hsq3]
    refine hφ.isScalar_outside hm _ (by decide) (fun x hx => ?_) fun h => ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
    · have h3 := h.1
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        nu_shift_inv hm (show 0 < 4 by omega), nu_shift_inv hm (show 0 + 1 < 4 by omega),
        nu_shift_inv hm (show 0 + 1 + 1 < 4 by omega)] at h3
      revert h3
      decide
  have hpow : mat m (φ (s m 0 * (s m 3)⁻¹)) {0, 1, 2} ^ (2 * KK m) =
      mat m (φ (sharp m (s m 0 * s m 0))) {0, 1, 2} *
        (mat m (φ (sharp m (s m 3 * s m 3))) {0, 1, 2})⁻¹ := by
    have gd := s_mul_inv_mem (m := m) (i := 0) (j := 3) (by omega) (by omega)
    rw [← mat_pow_of_stab (by rw [hφ.nu gd]; exact st0), ← hφ.pow gd, diff_pow c03,
      hφ.mul g0 (inv_mem g3), hφ.inv g3, mat_mul_pure p0, mat_inv_pure p3]
  have hU : mat m (s m 0 * s m 0) {0, 1, 2} = ModularGroup.T * ModularGroup.T := by
    have e1 : mat m (s m 0) {0, 1, 2} = ModularGroup.T := by
      rw [mat_s (by omega)]
      exact triVal_T (by decide) (by decide) (by decide) (by decide)
    rw [mat_mul_of_stab (by rw [nu_s (by omega)]; decide), e1]
  have hz : IsScalar (mat m (zz m) {0, 1, 2}) := isScalar_mat_zz (by decide) fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  have hval : mat m (φ (sharp m (s m 0 * s m 0))) {0, 1, 2} =
      mat m k {0, 1, 2} * ModularGroup.T ^ (2 * a) * (mat m k {0, 1, 2})⁻¹ *
        mat m (zz m) {0, 1, 2} ^ b := by
    have pa : (s m 0 * s m 0) ^ a ∈ Pu m := zpow_mem (s_sq_mem m 0) _
    rw [hab, mat_mul_pure (mul_mem (mul_mem hk pa) (inv_mem hk)), mat_mul_pure (mul_mem hk pa),
      mat_mul_pure hk, mat_zpow_pure (s_sq_mem m 0), mat_zpow_pure (zz_mem m), mat_inv_pure hk, hU,
      zpow_mul, zpow_ofNat, pow_two]
  have hKK := braid_unipotent (g := mat m k {0, 1, 2}) (K := 2 * KK m) (M := 2 * a) h2 h1
    (by omega) (by
      rw [hpow, hval]
      generalize mat m k {0, 1, 2} * ModularGroup.T ^ (2 * a) * (mat m k {0, 1, 2})⁻¹ = P
      rw [mul_assoc P]
      exact (isScalar_conj_iff P).2 (mul_mem (zpow_mem hz b) (inv_mem sc3)))
  -- compare the exponent sums
  have he : a * 2 + b * KK m = 0 := by
    have h := mem_Ga.1 (hφ.mem g0)
    rw [hab, map_mul, map_zpow, expo_zz, expo_conj, map_zpow, expo_s_sq (by omega), ← ofAdd_zsmul,
      ← ofAdd_zsmul, ← ofAdd_add] at h
    exact Multiplicative.ofAdd.injective h
  have hKZ : (0 : ℤ) < KK m := by exact_mod_cast hKpos
  have ha2 : a = KK m ∨ a = -(KK m : ℤ) := by
    push_cast at hKK
    rcases abs_eq (by positivity) |>.1 hKK with h | h
    · left; linarith
    · right; linarith
  rcases ha2 with rfl | rfl
  · left
    have hb : b = -2 := by
      have : (KK m : ℤ) * (2 + b) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hKZ.ne']
    rw [hab, hb, sharp, conj_pow, zpow_natCast]
  · right
    have hb : b = 2 := by
      have : (KK m : ℤ) * (b - 2) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hKZ.ne']
    have hc := ((zz_comm ((k * (s m 0 * s m 0) * k⁻¹) ^ KK m)⁻¹).zpow_left 2).eq
    rw [hab, hb, sharp, mul_inv_rev, ← zpow_neg, neg_neg, hc, conj_pow, zpow_neg, zpow_natCast]
    group

end MathlibExt.GroupTheory.BraidGroup
