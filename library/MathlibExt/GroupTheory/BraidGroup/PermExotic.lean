/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.PermSmall
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The exceptional action of six strands

## Main statements

* `nu_eq_of_mat`: if two braids preserve three positions and have the same matrix there, then they
  permute these positions in the same way.
* `GHom.not_exotic`: for an endomorphism of the braids of exponent sum zero on six strands that
  preserves the pure braids, the permutation of the image of `s_0 s_1⁻¹` fixes a strand.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open MatrixGroups
open scoped CongruenceSubgroup Pointwise

/-! ### The matrices of three strands determine their permutation -/

/- The nonzero vector modulo two attached to the rank of a position among three positions: the
smallest one, the largest one, and the one in between. -/
private def rankVec (S : Finset ℕ) (x : ℕ) : ZMod 2 × ZMod 2 :=
  if ∀ y ∈ S, x ≤ y then (0, 1) else if ∀ y ∈ S, y ≤ x then (1, 0) else (1, 1)

/- The action of an integral matrix on vectors modulo two. -/
private def act2 (M : SL(2, ℤ)) (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  ((M 0 0 : ZMod 2) * v.1 + (M 0 1 : ZMod 2) * v.2, (M 1 0 : ZMod 2) * v.1 + (M 1 1 : ZMod 2) * v.2)

private theorem act2_one (v : ZMod 2 × ZMod 2) : act2 1 v = v := by simp [act2]

private theorem act2_mul (M N : SL(2, ℤ)) (v : ZMod 2 × ZMod 2) :
    act2 (M * N) v = act2 M (act2 N v) := by
  simp only [act2, mul00, mul01, mul10, mul11, Int.cast_add, Int.cast_mul]
  refine Prod.ext ?_ ?_ <;> ring

private theorem act2_inv {M : SL(2, ℤ)} {v w : ZMod 2 × ZMod 2} (h : act2 M v = w) :
    act2 M⁻¹ w = v := by
  rw [← h, ← act2_mul, inv_mul_cancel, act2_one]

private theorem rankVec_swap {k : ℕ} {S : Finset ℕ} (hS : S.card = 3) {x : ℕ} (hx : x ∈ S) :
    act2 (triVal k S) (rankVec (Equiv.swap k (k + 1) • S) (Equiv.swap k (k + 1) x)) =
      rankVec S x := by
  by_cases h : k ∈ S ∧ k + 1 ∈ S
  · obtain ⟨hk, hk1⟩ := h
    -- the third position
    have h1 : k + 1 ∈ S.erase k := Finset.mem_erase.2 ⟨by omega, hk1⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show ((S.erase k).erase (k + 1)).card = 1 by
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hk, hS])
    have hzm : z ∈ (S.erase k).erase (k + 1) := by rw [hz]; simp
    have hz1 := Finset.ne_of_mem_erase hzm
    have hz0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzm)
    have hSe : S = {k, k + 1, z} := by
      rw [← Finset.insert_erase hk, ← Finset.insert_erase h1, hz]
    have hsw : Equiv.swap k (k + 1) • S = S := by
      ext y
      rw [mem_swap_smul, hSe]
      simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [hsw]
    have hx' : x = k ∨ x = k + 1 ∨ x = z := by
      rw [hSe] at hx; simpa using hx
    have hall : ∀ P : ℕ → Prop, (∀ y ∈ S, P y) ↔ P k ∧ P (k + 1) ∧ P z := fun P => by
      rw [hSe]; simp
    have hex : (∃ y ∈ S, y < k) ↔ z < k := by
      rw [hSe]; simp
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · rw [triVal_V hS hk hk1 (hex.2 hlt)]
      obtain ⟨b1, b2, b3, b4⟩ := matV_entries
      rcases hx' with rfl | rfl | rfl
      · rw [Equiv.swap_apply_left]
        simp only [rankVec, hall, act2, b1, b2, b3, b4]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        decide
      · rw [Equiv.swap_apply_right]
        simp only [rankVec, hall, act2, b1, b2, b3, b4]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        decide
      · rw [swap_ne (by omega) (by omega)]
        simp only [rankVec, hall, act2, b1, b2, b3, b4]
        rw [ite_eq_left (by omega)]
        decide
    · have hgt' : k + 1 < z := by omega
      rw [triVal_T hS hk hk1 (fun h => by have := hex.1 h; omega)]
      obtain ⟨b1, b2, b3, b4⟩ := T_entries
      rcases hx' with rfl | rfl | rfl
      · rw [Equiv.swap_apply_left]
        simp only [rankVec, hall, act2, b1, b2, b3, b4]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        decide
      · rw [Equiv.swap_apply_right]
        simp only [rankVec, hall, act2, b1, b2, b3, b4]
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        decide
      · rw [swap_ne (by omega) (by omega)]
        simp only [rankVec, hall, act2, b1, b2, b3, b4]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        decide
  · -- the swap keeps the order of the positions
    rw [triVal_of_not h, act2_one]
    have hle : ∀ a ∈ S, ∀ b ∈ S, Equiv.swap k (k + 1) a ≤ Equiv.swap k (k + 1) b ↔ a ≤ b := by
      intro a ha b hb
      have hab : ¬ (a = k ∧ b = k + 1) := fun h' => h ⟨h'.1 ▸ ha, h'.2 ▸ hb⟩
      have hba : ¬ (b = k ∧ a = k + 1) := fun h' => h ⟨h'.1 ▸ hb, h'.2 ▸ ha⟩
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    have hiff : ∀ P : ℕ → Prop, (∀ y ∈ Equiv.swap k (k + 1) • S, P y) ↔
        ∀ y ∈ S, P (Equiv.swap k (k + 1) y) := by
      intro P
      constructor
      · intro h1 y hy
        exact h1 _ (mem_swap_smul.2 (by rwa [Equiv.swap_apply_self]))
      · intro h1 y hy
        have := h1 _ (mem_swap_smul.1 hy)
        rwa [Equiv.swap_apply_self] at this
    have a1 : (∀ y ∈ S, Equiv.swap k (k + 1) x ≤ Equiv.swap k (k + 1) y) ↔ ∀ y ∈ S, x ≤ y :=
      forall₂_congr fun y hy => hle x hx y hy
    have a2 : (∀ y ∈ S, Equiv.swap k (k + 1) y ≤ Equiv.swap k (k + 1) x) ↔ ∀ y ∈ S, y ≤ x :=
      forall₂_congr fun y hy => hle y hy x hx
    simp only [rankVec, hiff, a1, a2]

/- The matrix of three strands permutes the three nonzero vectors modulo two as the braid permutes
the three strands. -/
private theorem rankVec_mat {m : ℕ} (g : Br m) : ∀ {S : Finset ℕ}, S.card = 3 → ∀ {x}, x ∈ S →
    act2 (mat m g S) (rankVec ((nu m g)⁻¹ • S) ((nu m g)⁻¹ x)) = rankVec S x := by
  induction g using induction_left with
  | one => intro S _ x _; rw [mat_one, map_one, inv_one, one_smul, act2_one]; rfl
  | mul k hk g ih =>
    intro S hS x hx
    rw [mat_mul, mat_s hk, map_mul, nu_s hk, mul_inv_rev, Equiv.swap_inv, mul_smul,
      Equiv.Perm.mul_apply, act2_mul, ih (by rw [Finset.card_smul_finset, hS])
        (mem_swap_smul.2 (by rwa [Equiv.swap_apply_self]))]
    exact rankVec_swap hS hx
  | inv k hk g ih =>
    intro S hS x hx
    have hS' : (Equiv.swap k (k + 1) • S).card = 3 := by rw [Finset.card_smul_finset, hS]
    have hx' : Equiv.swap k (k + 1) x ∈ Equiv.swap k (k + 1) • S :=
      mem_swap_smul.2 (by rwa [Equiv.swap_apply_self])
    rw [mat_mul, mat_inv, mat_s hk, map_mul, map_inv, nu_s hk, mul_inv_rev, inv_inv, mul_smul,
      Equiv.Perm.mul_apply, act2_mul, ih hS' hx']
    refine act2_inv ?_
    have h := rankVec_swap (k := k) hS' hx'
    rwa [smul_smul, Equiv.swap_mul_self, one_smul, Equiv.swap_apply_self] at h

private theorem rankVec_injOn {S : Finset ℕ} (hS : S.card = 3) {x y : ℕ} (hx : x ∈ S)
    (hy : y ∈ S) (h : rankVec S x = rankVec S y) : x = y := by
  by_contra hne
  have hcard : ((S.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, hy⟩),
      Finset.card_erase_of_mem hx, hS]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcard
  have hSe : S = {x, y, z} := by
    rw [← Finset.insert_erase hx, ← Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hne, hy⟩), hz]
  have hzm : z ∈ (S.erase x).erase y := by rw [hz]; simp
  have hzy := Finset.ne_of_mem_erase hzm
  have hzx := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzm)
  have hall : ∀ P : ℕ → Prop, (∀ y ∈ S, P y) ↔ P x ∧ P y ∧ P z := fun P => by rw [hSe]; simp
  simp only [rankVec, hall] at h
  split_ifs at h <;> first | omega | exact absurd h (by decide)

/- Two braids that preserve three positions and have the same matrix there permute these positions
in the same way. -/
theorem nu_eq_of_mat {m : ℕ} {g g' : Br m} {S : Finset ℕ} (hS : S.card = 3) (hg : nu m g • S = S)
    (hg' : nu m g' • S = S) (h : mat m g S = mat m g' S) {x : ℕ} (hx : x ∈ S) :
    (nu m g)⁻¹ x = (nu m g')⁻¹ x := by
  have h1 := rankVec_mat g hS hx
  have h2 := rankVec_mat g' hS hx
  rw [inv_smul_eq_iff.2 hg.symm] at h1
  rw [inv_smul_eq_iff.2 hg'.symm, ← h] at h2
  have h3 := (act2_inv h1).symm.trans (act2_inv h2)
  refine rankVec_injOn hS ?_ ?_ h3
  · rw [← Finset.smul_mem_smul_finset_iff (nu m g), hg, Equiv.Perm.smul_def]; simpa using hx
  · rw [← Finset.smul_mem_smul_finset_iff (nu m g'), hg', Equiv.Perm.smul_def]; simpa using hx

/-! ### Two braided differences with a common third generator -/

/- An integral matrix whose square is the identity modulo two has even trace. -/
theorem even_trace_of_sq {M : SL(2, ℤ)} (h : M * M ∈ Γ(2)) : Even M.1.trace := by
  obtain ⟨_, _, h3, h4⟩ := mem_Gamma_two_iff.1 h
  rw [mul00] at h3
  rw [mul11] at h4
  have h5 : Even (M.1.trace * M.1.trace) := by
    have h6 := h3.add_odd h4
    have h7 : M.1.trace * M.1.trace =
        (M 0 0 * M 0 0 + M 0 1 * M 1 0 + (M 1 0 * M 0 1 + M 1 1 * M 1 1)) +
          2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by rw [Matrix.trace_fin_two]; ring
    rw [h7]; exact h6.add (even_two_mul _)
  exact (Int.even_mul.1 h5).elim id id

namespace GHom

variable {m : ℕ} {φ : Br m → Br m}

/- Two braided differences that act differently on three positions have braided matrices there, and
the twist of the common third generator is scalar there. -/
theorem isScalar_of_pair (hφ : GHom m φ) (hP : ∀ g ∈ Ga m, g ∈ Pu m → φ g ∈ Pu m) {i j k : ℕ}
    (hi : i < m) (hj : j < m) (hk : k < m) {S : Finset ℕ} (hS : S.card = 3)
    (hbr : s m i * s m j * s m i = s m j * s m i * s m j) (hik : Commute (s m i) (s m k))
    (hjk : Commute (s m j) (s m k)) (hSi : nu m (φ (s m i * (s m k)⁻¹)) • S = S)
    (hSj : nu m (φ (s m j * (s m k)⁻¹)) • S = S)
    (hne : ∃ x ∈ S, (nu m (φ (s m i * (s m k)⁻¹)))⁻¹ x ≠ (nu m (φ (s m j * (s m k)⁻¹)))⁻¹ x) :
    mat m (φ (s m i * (s m k)⁻¹)) S ≠ mat m (φ (s m j * (s m k)⁻¹)) S ∧
    mat m (φ (s m i * (s m k)⁻¹)) S * mat m (φ (s m j * (s m k)⁻¹)) S *
      mat m (φ (s m i * (s m k)⁻¹)) S = mat m (φ (s m j * (s m k)⁻¹)) S *
      mat m (φ (s m i * (s m k)⁻¹)) S * mat m (φ (s m j * (s m k)⁻¹)) S ∧
    IsScalar (mat m (φ (sharp m (s m k * s m k))) S) := by
  have gi := s_mul_inv_mem hi hk
  have gj := s_mul_inv_mem hj hk
  have h1 : mat m (φ (s m i * (s m k)⁻¹)) S ≠ mat m (φ (s m j * (s m k)⁻¹)) S := fun h => by
    obtain ⟨x, hx, hne⟩ := hne
    exact hne (nu_eq_of_mat hS hSi hSj h hx)
  have h2 : mat m (φ (s m i * (s m k)⁻¹)) S * mat m (φ (s m j * (s m k)⁻¹)) S *
      mat m (φ (s m i * (s m k)⁻¹)) S = mat m (φ (s m j * (s m k)⁻¹)) S *
      mat m (φ (s m i * (s m k)⁻¹)) S * mat m (φ (s m j * (s m k)⁻¹)) S := by
    have sij : nu m (φ (s m i * (s m k)⁻¹) * φ (s m j * (s m k)⁻¹)) • S = S := by
      rw [map_mul, mul_smul, hSj, hSi]
    have sji : nu m (φ (s m j * (s m k)⁻¹) * φ (s m i * (s m k)⁻¹)) • S = S := by
      rw [map_mul, mul_smul, hSi, hSj]
    rw [← mat_mul_of_stab hSi, ← mat_mul_of_stab sij, ← mat_mul_of_stab hSj, ← mat_mul_of_stab sji,
      ← hφ.mul gi gj, ← hφ.mul (mul_mem gi gj) gi, ← hφ.mul gj gi, ← hφ.mul (mul_mem gj gi) gj,
      diff_braid hbr hik hjk]
  refine ⟨h1, h2, ?_⟩
  have gk : sharp m (s m k * s m k) ∈ Ga m := sharp_mem_Ga (expo_s_sq hk)
  have pk := hP _ gk (sharp_mem_Pu (s_sq_mem m k))
  have hc : ∀ l, l < m → Commute (s m l) (s m k) → nu m (φ (s m l * (s m k)⁻¹)) • S = S →
      Commute (mat m (φ (sharp m (s m k * s m k))) S) (mat m (φ (s m l * (s m k)⁻¹)) S) := by
    intro l hl hlk hSl
    have c1 : Commute (s m k * s m k) (s m l * (s m k)⁻¹) :=
      (hlk.symm.mul_left hlk.symm).mul_right
        (((Commute.refl _).mul_left (Commute.refl _)).inv_right)
    have c2 := hφ.commute gk (s_mul_inv_mem hl hk) (sharp_commute c1)
    rw [Commute, SemiconjBy, ← mat_mul_pure pk, ← mat_mul_of_stab hSl, c2.eq]
  by_contra hs
  exact h1 (braid_eq_of_commute h2 (commute_trans hs (hc i hi hik hSi) (hc j hj hjk hSj)))

/- **The exceptional action does not come from an endomorphism that preserves the pure braids.** On
six strands, such an endomorphism of the braids of exponent sum zero sends `s_0 s_1⁻¹` to a braid
whose permutation fixes a strand. -/
theorem not_exotic {φ : Br 5 → Br 5} (hφ : GHom 5 φ) (hG : ∀ g ∈ Ga 5, φ g ∈ Ga 5)
    (hP : ∀ g ∈ Ga 5, g ∈ Pu 5 → φ g ∈ Pu 5)
    (hA : ∀ x ≤ 5, nu 5 (φ (s 5 0 * (s 5 1)⁻¹)) x ≠ x) : False := by
  have hK : GHom 5 (fun g => nu 5 (φ g)) := ⟨fun hg hg' => by rw [hφ.mul hg hg', map_mul]⟩
  have hKp : ∀ g ∈ Ga 5, g ∈ Pu 5 → nu 5 (φ g) = 1 := fun g hg hg' => mem_Pu.1 (hP g hg hg')
  have e0 : nuF 5 (s 5 0) = Equiv.swap 0 1 := nuF_swap rfl rfl
  have e1 : nuF 5 (s 5 1) = Equiv.swap 1 2 := nuF_swap rfl rfl
  have e3 : nuF 5 (s 5 3) = Equiv.swap 3 4 := nuF_swap rfl rfl
  have e4 : nuF 5 (s 5 4) = Equiv.swap 4 5 := nuF_swap rfl rfl
  have ga : s 5 0 * (s 5 1)⁻¹ ∈ Ga 5 := s_mul_inv_mem (by omega) (by omega)
  have gb : s 5 3 * (s 5 4)⁻¹ ∈ Ga 5 := s_mul_inv_mem (by omega) (by omega)
  have gd : s 5 0 * (s 5 3)⁻¹ ∈ Ga 5 := s_mul_inv_mem (by omega) (by omega)
  -- the three permutations
  obtain ⟨A, hAe⟩ : ∃ A, A = nu 5 (φ (s 5 0 * (s 5 1)⁻¹)) := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B, B = nu 5 (φ (s 5 3 * (s 5 4)⁻¹)) := ⟨_, rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D, D = nu 5 (φ (s 5 0 * (s 5 3)⁻¹)) := ⟨_, rfl⟩
  have hA3 : A * A * A = 1 := by
    rw [hAe, ← hK.mul ga ga, ← hK.mul (mul_mem ga ga) ga]
    refine hKp _ (mul_mem (mul_mem ga ga) ga) (nuF_eq_one.1 ?_)
    simp only [map_mul, map_inv, e0, e1]; decide
  have hB3 : B * B * B = 1 := by
    rw [hBe, ← hK.mul gb gb, ← hK.mul (mul_mem gb gb) gb]
    refine hKp _ (mul_mem (mul_mem gb gb) gb) (nuF_eq_one.1 ?_)
    simp only [map_mul, map_inv, e3, e4]; decide
  have hAB : B * A = A * B := by
    rw [hAe, hBe, ← hK.mul gb ga, ← hK.mul ga gb]
    refine hK.congr_nuF hKp (mul_mem gb ga) (mul_mem ga gb) ?_
    simp only [map_mul, map_inv, e0, e1, e3, e4]; decide
  have hDA : D * A = A⁻¹ * D := by
    rw [hAe, hDe, ← hK.inv ga, ← hK.mul gd ga, ← hK.mul (inv_mem ga) gd]
    refine hK.congr_nuF hKp (mul_mem gd ga) (mul_mem (inv_mem ga) gd) ?_
    simp only [map_mul, map_inv, e0, e1, e3]; decide
  have hAle : ∀ x ≤ 5, A x ≤ 5 := fun x hx => by rw [hAe]; exact (nu_le _).2 hx
  have hAile : ∀ x ≤ 5, A⁻¹ x ≤ 5 := fun x hx => by rw [hAe]; exact (nu_inv_le _).2 hx
  have hBle : ∀ x ≤ 5, B x ≤ 5 := fun x hx => by rw [hBe]; exact (nu_le _).2 hx
  rw [← hAe] at hA
  -- the second three-cycle has no fixed points either
  have hB : ∀ x ≤ 5, B x ≠ x := by
    have c13 : Commute (s 5 1) (s 5 3) := s_comm (by omega)
    have c03 : Commute (s 5 0) (s 5 3) := s_comm (by omega)
    obtain ⟨g', hg', _, h2⟩ := hK.exists_conj ga (expo_s (show 3 < 5 by omega))
      (c03.symm.mul_right c13.symm.inv_right) (((tt 5 5)⁻¹) ^ 3)
    have e : ((tt 5 5)⁻¹) ^ 3 * (s 5 0 * (s 5 1)⁻¹) * (((tt 5 5)⁻¹) ^ 3)⁻¹ = s 5 3 * (s 5 4)⁻¹ := by
      have i0 := shift_conj (m := 5) (i := 3) (k := 0) (by omega)
      have i1 := shift_conj (m := 5) (i := 3) (k := 1) (by omega)
      rw [show s 5 3 = s 5 (0 + 3) from rfl, show s 5 4 = s 5 (1 + 3) from rfl, ← i0, ← i1]; group
    rw [e, ← hAe, ← hBe] at h2
    intro x hx hBx
    have h3 : A ((nu 5 (φ g'))⁻¹ x) = (nu 5 (φ g'))⁻¹ x := by
      rw [h2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hBx
      rw [Equiv.Perm.eq_inv_iff_eq]; exact hBx
    exact hA _ ((nu_inv_le _).2 hx) h3
  -- a fixed point of the involution
  obtain ⟨q, hq, hDq⟩ : ∃ q ≤ 5, D q = q := by
    have hdd : s 5 0 * (s 5 3)⁻¹ * (s 5 0 * (s 5 3)⁻¹) ∈ Pu 5 := nuF_eq_one.1 (by
      simp only [map_mul, map_inv, e0, e3]; decide)
    have h1 : nuF 5 (φ (s 5 0 * (s 5 3)⁻¹)) * nuF 5 (φ (s 5 0 * (s 5 3)⁻¹)) = 1 := by
      rw [← map_mul, ← hφ.mul gd gd]
      exact nuF_eq_one.2 (hP _ (mul_mem gd gd) hdd)
    have h2 := four_dvd_support h1
      (Equiv.Perm.mem_alternatingGroup.1 (nuF_mem_alternating (hG _ gd)))
    obtain ⟨q, hq⟩ : ∃ q, q ∉ (nuF 5 (φ (s 5 0 * (s 5 3)⁻¹))).support := by
      by_contra! h
      have h3 := Finset.eq_univ_iff_forall.2 h
      rw [h3, Finset.card_univ, Fintype.card_fin] at h2
      omega
    rw [Equiv.Perm.mem_support, not_not] at hq
    exact ⟨q, Nat.le_of_lt_succ q.2, by rw [hDe, ← nuF_val, hq]⟩
  -- the three positions
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = {q, A q, A⁻¹ q} := ⟨_, rfl⟩
  have hAA : A (A q) = A⁻¹ q := by
    rw [Equiv.Perm.eq_inv_iff_eq, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hA3]
    rfl
  have hmS : ∀ {x}, x ∈ S ↔ x = q ∨ x = A q ∨ x = A⁻¹ q := fun {x} => by rw [hSdef]; simp
  have hSc : S.card = 3 := by
    rw [hSdef, Finset.card_eq_three]
    refine ⟨q, A q, A⁻¹ q, (hA q hq).symm, fun h => ?_, fun h => ?_, rfl⟩
    · rw [Equiv.Perm.eq_inv_iff_eq] at h; exact hA q hq h
    · rw [← hAA] at h; exact hA q hq (A.injective h.symm)
  have hSle : ∀ x ∈ S, x ≤ 5 := fun x hx => by
    rcases hmS.1 hx with rfl | rfl | rfl
    · exact hq
    · exact hAle _ hq
    · exact hAile _ hq
  have hSA : ∀ x, A x ∈ S ↔ x ∈ S := by
    have h1 : A • S = S := MulAction.mem_stabilizer_finset'.2 fun x hx => by
      rcases hmS.1 hx with rfl | rfl | rfl
      · exact hmS.2 (Or.inr (Or.inl rfl))
      · exact hmS.2 (Or.inr (Or.inr hAA))
      · exact hmS.2 (Or.inl (by simp))
    intro x
    conv_lhs => rw [← h1]
    exact Finset.smul_mem_smul_finset_iff A
  have hSD : ∀ x ∈ S, D x ∈ S := by
    have h1 : ∀ y, D (A y) = A⁻¹ (D y) := fun y => by
      rw [← Equiv.Perm.mul_apply, hDA, Equiv.Perm.mul_apply]
    intro x hx
    rcases hmS.1 hx with rfl | rfl | rfl
    · rw [hDq]; exact hx
    · rw [h1, hDq]; exact hmS.2 (Or.inr (Or.inr rfl))
    · refine hmS.2 (Or.inr (Or.inl ?_))
      have h2 := h1 (A⁻¹ q)
      rw [show A (A⁻¹ q) = q by simp, hDq, Equiv.Perm.eq_inv_iff_eq] at h2
      exact h2.symm
  have hBA : ∀ y, B (A y) = A (B y) := fun y => by
    rw [← Equiv.Perm.mul_apply, hAB, Equiv.Perm.mul_apply]
  have hBAi : ∀ y, A (B (A⁻¹ y)) = B y := fun y => by rw [← hBA]; simp
  have hBall : ∀ x ∈ S, B x ∈ S ↔ B q ∈ S := by
    intro x hx
    rcases hmS.1 hx with rfl | rfl | rfl
    · rfl
    · rw [hBA, hSA]
    · rw [← hSA, hBAi]
  have hBq : B q ∈ S := by
    by_contra hn
    have hdisj : Disjoint S (B • S) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hx'
      exact hn ((hBall y hy).1 hx)
    have hun : S ∪ B • S = Finset.range 6 := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · rw [Finset.mem_range]
        rcases Finset.mem_union.1 hx with h | h
        · exact Nat.lt_succ_of_le (hSle x h)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 h
          exact Nat.lt_succ_of_le (hBle y (hSle y hy))
      · rw [Finset.card_union_of_disjoint hdisj, Finset.card_smul_finset, hSc, Finset.card_range]
    have h1 : B (B q) ∈ S ∪ B • S := by
      rw [hun, Finset.mem_range]; exact Nat.lt_succ_of_le (hBle _ (hBle _ hq))
    have h3 : B (B (B q)) = q := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hB3]; rfl
    rcases Finset.mem_union.1 h1 with h | h
    · have h2 := (hBall _ h).1 (by rw [h3]; exact hmS.2 (Or.inl rfl))
      exact hn h2
    · obtain ⟨y, hy, hy'⟩ := Finset.mem_smul_finset.1 h
      have h2 : y = B q := B.injective hy'
      exact hn (h2 ▸ hy)
  have stA : A • S = S := MulAction.mem_stabilizer_finset'.2 fun x hx => (hSA x).2 hx
  have stB : B • S = S := MulAction.mem_stabilizer_finset'.2 fun x hx => (hBall x hx).2 hBq
  have stD : D • S = S := MulAction.mem_stabilizer_finset'.2 hSD
  have stinv : ∀ {τ : Equiv.Perm ℕ}, τ • S = S → τ⁻¹ • S = S := fun h => inv_smul_eq_iff.2 h.symm
  -- the permutations of the four differences
  have k13 : nu 5 (φ (s 5 1 * (s 5 3)⁻¹)) = A⁻¹ * D := by
    rw [hAe, hDe, ← hK.inv ga, ← hK.mul (inv_mem ga) gd]
    congr 2; group
  have k30 : nu 5 (φ (s 5 3 * (s 5 0)⁻¹)) = D⁻¹ := by
    rw [hDe, ← hK.inv gd, mul_inv_rev, inv_inv]
  have k40 : nu 5 (φ (s 5 4 * (s 5 0)⁻¹)) = B⁻¹ * D⁻¹ := by
    rw [hBe, hDe, ← hK.inv gd, ← hK.inv gb, ← hK.mul (inv_mem gb) (inv_mem gd)]
    congr 2; group
  have hqS : q ∈ S := hmS.2 (Or.inl rfl)
  obtain ⟨h1, h2, h3⟩ := hφ.isScalar_of_pair hP (i := 0) (j := 1) (k := 3)
    (by omega) (by omega) (by omega) hSc (s_braid (by omega)) (s_comm (by omega))
    (s_comm (by omega)) (by rw [← hDe]; exact stD)
    (by rw [k13, mul_smul, stD, stinv stA]) ⟨q, hqS, fun h => by
      rw [k13, ← hDe, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply] at h
      exact hA q hq (D⁻¹.injective h).symm⟩
  obtain ⟨_, _, h4⟩ := hφ.isScalar_of_pair hP (i := 3) (j := 4) (k := 0)
    (by omega) (by omega) (by omega) hSc (s_braid (by omega)) (s_comm (by omega)).symm
    (s_comm (by omega)).symm
    (by rw [k30]; exact stinv stD) (by rw [k40, mul_smul, stinv stD, stinv stB])
    ⟨q, hqS, fun h => by
      rw [k30, k40, mul_inv_rev, inv_inv, inv_inv, Equiv.Perm.mul_apply] at h
      exact hB q hq (D.injective h).symm⟩
  -- a power of the first matrix is scalar
  have g0 : sharp 5 (s 5 0 * s 5 0) ∈ Ga 5 := sharp_mem_Ga (expo_s_sq (by omega))
  have g3 : sharp 5 (s 5 3 * s 5 3) ∈ Ga 5 := sharp_mem_Ga (expo_s_sq (by omega))
  have p0 := hP _ g0 (sharp_mem_Pu (s_sq_mem 5 0))
  have p3 := hP _ g3 (sharp_mem_Pu (s_sq_mem 5 3))
  have c03 : Commute (s 5 0) (s 5 3) := s_comm (by omega)
  have hpow : IsScalar (mat 5 (φ (s 5 0 * (s 5 3)⁻¹)) S ^ (2 * KK 5)) := by
    rw [← mat_pow_of_stab (by rw [← hDe]; exact stD), ← hφ.pow gd, diff_pow c03,
      hφ.mul g0 (inv_mem g3), hφ.inv g3, mat_mul_pure p0, mat_inv, mem_Pu.1 p3, one_smul]
    exact mul_mem h4 (inv_mem h3)
  have heven : Even (mat 5 (φ (s 5 0 * (s 5 3)⁻¹)) S).1.trace := by
    refine even_trace_of_sq ?_
    rw [← mat_mul_of_stab (by rw [← hDe]; exact stD), ← hφ.mul gd gd]
    refine mat_even (hP _ (mul_mem gd gd) (nuF_eq_one.1 ?_)) S
    simp only [map_mul, map_inv, e0, e3]; decide
  exact braid_pow_not_commute h2 h1 heven (by decide) (hpow.commute _)

end GHom

end MathlibExt.GroupTheory.BraidGroup
