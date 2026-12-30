/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Extension
import Mathlib.Tactic.Group

/-!
# Endomorphisms of pure braid groups that conjugate every twist

## Main definitions

* `PEnd m χ`: the map `χ` is an endomorphism of the pure braid group that sends each full twist of
  two strands to a conjugate of itself by a pure braid.

## Main statements

* `PEnd.del`: on at least three strands, forgetting a strand in such an endomorphism gives such an
  endomorphism again.
* `PEnd.del_image`: for pure `x`, the braid `del m j (χ x)` only depends on `del m j x`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open SemidirectProduct (inl inr)

/-! ### Forgetting a strand other than the first one -/

theorem del_tt {m i : ℕ} (hi : i ≤ m + 1) : ∀ {k : ℕ}, k ≤ m + 1 →
    del m i (tt (m + 1) k) = if i < k then tt m (k - 1) else if i = k then 1 else tt m k
  | 0, _ => by
    rw [tt, del, coc_one, ite_eq_right (by omega)]
    split_ifs <;> rfl
  | k + 1, hk => by
    rw [tt, del_mul, nu_s (by omega), Equiv.swap_inv]
    rcases lt_trichotomy i k with h | rfl | h
    · rw [swap_ne (by omega) (by omega), del_tt hi (by omega), ite_eq_left h,
        ite_eq_left (by omega),
        del, coc_s (by omega), strandVal_lt hi h, SemidirectProduct.right_inr, Nat.add_sub_cancel]
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rfl
    · rw [Equiv.swap_apply_left, del_tt (by omega) (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), del, coc_s (by omega), strandVal_self hi,
        SemidirectProduct.right_inl, one_mul, Nat.add_sub_cancel]
    · rcases eq_or_ne i (k + 1) with rfl | h1
      · rw [Equiv.swap_apply_right, del_tt (by omega) (by omega), ite_eq_right (by omega),
          ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, del, coc_s (by omega),
          strandVal_succ]
        exact one_mul 1
      · rw [swap_ne (by omega) (by omega), del_tt hi (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, del, coc_s (by omega),
          strandVal_gt hi (by omega), SemidirectProduct.right_inr]
        rfl

theorem del_inv {m : ℕ} (g : Br (m + 1)) (j : ℕ) :
    del m j g⁻¹ = (del m (nu (m + 1) g j) g)⁻¹ := by
  rw [del, coc_inv, SemidirectProduct.inv_right]; rfl

theorem del_succ_wind {m j : ℕ} (hj : j ≤ m) (w : FreeGroup ℕ) :
    del m (j + 1) (wind (m + 1) w) = wind m (piJ j w) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, map_one, map_one, del, coc_one]; rfl
  | of k =>
    rcases lt_or_ge m k with h | h
    · rw [wind_of, s_of_le (by omega), one_mul, mul_one, inv_mul_cancel, piJ_gt (by omega), wind_of,
        s_of_le (by omega), one_mul, mul_one, inv_mul_cancel, del, coc_one]; rfl
    have hn := nu_tt_succ (x := j) (show k ≤ m + 1 by omega)
    rw [wind_of, mul_assoc, mul_assoc, del_mul, map_inv, inv_inv, del_inv, hn]
    rcases lt_trichotomy j k with h1 | rfl | h1
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      have h2 : ∀ g, del m j (s (m + 1) (l + 1) * g) = s m l * del m j g := fun g => by
        rw [del_mul, nu_s (by omega), Equiv.swap_inv, swap_ne (by omega) (by omega), del,
          coc_s (by omega), strandVal_lt (by omega) h1, SemidirectProduct.right_inr,
          Nat.add_sub_cancel]
      rw [ite_eq_left h1, h2, h2, del_tt (by omega) (by omega), ite_eq_left h1, piJ_gt h1,
        Nat.add_sub_cancel, wind_of]
      simp only [mul_assoc]
    · have h2 : ∀ g, del m (j + 1) (s (m + 1) j * (s (m + 1) j * g)) = del m (j + 1) g :=
        fun g => by
          rw [del_mul, nu_s (by omega), Equiv.swap_inv, Equiv.swap_apply_right, del_mul,
            nu_s (by omega), Equiv.swap_inv, Equiv.swap_apply_left, del, del, coc_s (by omega),
            strandVal_succ, coc_s (by omega), strandVal_self (by omega),
            SemidirectProduct.right_inl, one_mul]
          exact one_mul _
      rw [ite_eq_right (by omega), h2, inv_mul_cancel, piJ_self, map_one]
    · have h2 : ∀ g, del m (j + 1) (s (m + 1) k * g) = s m k * del m (j + 1) g := fun g => by
        rw [del_mul, nu_s (by omega), Equiv.swap_inv, swap_ne (by omega) (by omega), del,
          coc_s (by omega), strandVal_gt (by omega) (by omega), SemidirectProduct.right_inr]
      rw [ite_eq_right (by omega), h2, h2, del_tt (by omega) (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), piJ_lt h1, wind_of]
      simp only [mul_assoc]
  | inv_of i ih =>
    have h := del_mul_pure (inv_mem (wind_mem (m := m + 1) (of i)))
      (h := wind (m + 1) (of i)) (j + 1)
    rw [inv_mul_cancel, ih, del, coc_one] at h
    rw [map_inv, map_inv, map_inv]
    exact eq_inv_of_mul_eq_one_left h.symm
  | mul x y hx hy => rw [map_mul, del_mul_pure (wind_mem _), hx, hy, map_mul, map_mul]

theorem del_succ_sh {m : ℕ} (y : Br (m + 1)) : ∀ j ≤ m + 1,
    del (m + 1) (j + 1) (sh (m + 1) y) = sh m (del m j y) := by
  have hy : y ∈ Subgroup.closure {x | ∃ k < m + 1, x = s (m + 1) k} := by rw [closure_s]; trivial
  induction hy using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    intro j hj
    rw [sh_s hk, del, del, coc_s (by omega), coc_s hk]
    rcases lt_or_ge j k with h1 | h1
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [strandVal_lt (by omega) (by omega), strandVal_lt hj h1, SemidirectProduct.right_inr,
        SemidirectProduct.right_inr, Nat.add_sub_cancel, Nat.add_sub_cancel, sh_s (by omega)]
    rcases eq_or_ne j k with rfl | h2
    · rw [strandVal_self (by omega), strandVal_self hj, SemidirectProduct.right_inl,
        SemidirectProduct.right_inl, map_one]
    rcases eq_or_ne j (k + 1) with rfl | h3
    · rw [strandVal_succ, strandVal_succ]
      exact (map_one (sh m)).symm
    · rw [strandVal_gt (by omega) (by omega), strandVal_gt hj (by omega),
        SemidirectProduct.right_inr, SemidirectProduct.right_inr, sh_s (by omega)]
  | one =>
    intro j _
    rw [map_one, del, del, coc_one, coc_one]
    exact (map_one (sh m)).symm
  | mul x y _ _ hx hy =>
    intro j hj
    have h1 : (nu (m + 1 + 1) (sh (m + 1) x))⁻¹ (j + 1) = (nu (m + 1) x)⁻¹ j + 1 := by
      rw [Equiv.Perm.inv_eq_iff_eq, nu_sh_succ]; simp
    rw [map_mul, del_mul, del_mul, h1, hx j hj, hy _ ((nu_inv_le x).2 hj), map_mul]
  | inv x _ hx =>
    intro j hj
    rw [map_inv, del_inv, del_inv, nu_sh_succ, hx _ ((nu_le x).2 hj), map_inv]

/-! ### Endomorphisms that conjugate every twist -/

/- A map of braids that is an endomorphism of the pure braid group and sends every twist to a
conjugate of itself by a pure braid. (Its values elsewhere are irrelevant.) -/
structure PEnd (m : ℕ) (χ : Br m → Br m) : Prop where
  mul : ∀ {g h}, g ∈ Pu m → h ∈ Pu m → χ (g * h) = χ g * χ h
  mem : ∀ {g}, g ∈ Pu m → χ g ∈ Pu m
  conj : ∀ g, ∃ p ∈ Pu m, χ (sq m g) = p * sq m g * p⁻¹

namespace PEnd

variable {m : ℕ} {χ : Br m → Br m} (hχ : PEnd m χ)

include hχ

theorem one : χ 1 = 1 := by
  have h := hχ.mul (one_mem _) (one_mem _)
  rw [one_mul] at h
  exact left_eq_mul.1 h

theorem inv {g : Br m} (hg : g ∈ Pu m) : χ g⁻¹ = (χ g)⁻¹ := by
  have h := hχ.mul (inv_mem hg) hg
  rw [inv_mul_cancel, hχ.one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem zpow {g : Br m} (hg : g ∈ Pu m) (a : ℤ) : χ (g ^ a) = χ g ^ a := by
  have hn : ∀ n : ℕ, χ (g ^ n) = χ g ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, hχ.one]
    | succ n ih => rw [pow_succ, hχ.mul (pow_mem hg n) hg, ih, pow_succ]
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, hn]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hχ.inv (pow_mem hg n), hn]

/- Composition with an inner automorphism. -/
theorem conjBy {k : Br m} (hk : k ∈ Pu m) : PEnd m (fun x => k⁻¹ * χ x * k) where
  mul hg hh := by
    rw [hχ.mul hg hh]; group
  mem hg := mul_mem (mul_mem (inv_mem hk) (hχ.mem hg)) hk
  conj g := by
    obtain ⟨p, hp, h⟩ := hχ.conj g
    exact ⟨k⁻¹ * p, mul_mem (inv_mem hk) hp, by rw [h]; group⟩

theorem expo_sq_image (hm : 0 < m) (g : Br m) : expo m (χ (sq m g)) = Multiplicative.ofAdd 2 := by
  obtain ⟨p, _, h⟩ := hχ.conj g
  rw [h, expo_conj, expo_sq hm]

end PEnd

theorem exists_sq_s {m k : ℕ} (hk : k < m) : ∃ g, s m k * s m k = sq m g := by
  obtain ⟨g, hg⟩ := exists_conj_s hk
  exact ⟨g, by rw [← hg, sq]; group⟩

theorem exists_sq_wind {m k : ℕ} (hk : k < m) (h : Br m) :
    ∃ g, h * wind m (of k) * h⁻¹ = sq m g := by
  obtain ⟨g, hg⟩ := exists_sq_s hk
  exact ⟨h * (tt m k)⁻¹ * g, by rw [sq_mul, wind_of, hg]; group⟩

theorem exists_sq_ins {m : ℕ} (hm : 0 < m) (j : ℕ) (g : Br m) :
    ∃ h, ins m j (sq m g) = sq (m + 1) h := by
  obtain ⟨h, hh⟩ := exists_sq_s (show 1 < m + 1 by omega)
  refine ⟨tt (m + 1) j * sh m g * h, ?_⟩
  rw [sq_mul, ← hh, ins, sq, map_mul, map_mul, map_mul, map_inv, sh_s hm]
  group

theorem del_one' (m j : ℕ) : del m j 1 = 1 := by rw [del, coc_one]; rfl

theorem del_inv_pure {m : ℕ} {g : Br (m + 1)} (hg : g ∈ Pu (m + 1)) (j : ℕ) :
    del m j g⁻¹ = (del m j g)⁻¹ := by rw [del_inv, mem_Pu.1 hg, Equiv.Perm.one_apply]

namespace PEnd

variable {m : ℕ} {χ : Br (m + 1) → Br (m + 1)} (hχ : PEnd (m + 1) χ)

include hχ

theorem del_image_kernel {j : ℕ} (hj : j ≤ m + 1) {x : Br (m + 1)} (hx : x ∈ Pu (m + 1))
    (h : del m j x = 1) : del m j (χ x) = 1 := by
  have h1 := reconstruct x j hj
  rw [mem_Pu.1 hx, inv_one, Equiv.Perm.one_apply, emb_mk] at h1
  rw [del] at h
  rw [h, map_one, mul_one] at h1
  have hx' : x = tt (m + 1) j * wind (m + 1) (coc m x j).left * (tt (m + 1) j)⁻¹ :=
    eq_mul_inv_of_mul_eq h1
  have hmem : ∀ w, tt (m + 1) j * wind (m + 1) w * (tt (m + 1) j)⁻¹ ∈ Pu (m + 1) := fun w =>
    (instNormalPu _).conj_mem _ (wind_mem w) _
  have hdel : ∀ w, del m j (tt (m + 1) j * wind (m + 1) w * (tt (m + 1) j)⁻¹) = 1 := fun w => by
    rw [del_mul, del_mul, map_mul, mul_inv_rev, Equiv.Perm.mul_apply, nu_tt_inv hj,
      mem_Pu.1 (wind_mem w), inv_one, Equiv.Perm.one_apply, del_zero_wind, del, coc_tt hj, del,
      coc_tt_inv hj]
    simp
  rw [hx']
  generalize (coc m x j).left = w
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, mul_one, mul_inv_cancel, hχ.one, del_one']
  | of k =>
    rcases lt_or_ge k (m + 1) with hk | hk
    · obtain ⟨g, hg⟩ := exists_sq_wind hk (tt (m + 1) j)
      obtain ⟨p, hp, h2⟩ := hχ.conj g
      have h3 := hdel (of k)
      rw [hg] at h3 ⊢
      rw [h2, del_mul_pure (mul_mem hp (sq_mem _ _)), del_mul_pure hp, h3, mul_one,
        ← del_mul_pure hp, mul_inv_cancel, del_one']
    · rw [wind_of, s_of_le hk, one_mul, mul_one, inv_mul_cancel, mul_one, mul_inv_cancel, hχ.one,
        del_one']
  | inv_of i ih =>
    have h2 : tt (m + 1) j * wind (m + 1) (of i)⁻¹ * (tt (m + 1) j)⁻¹ =
        (tt (m + 1) j * wind (m + 1) (of i) * (tt (m + 1) j)⁻¹)⁻¹ := by rw [map_inv]; group
    rw [h2, hχ.inv (hmem _), del_inv_pure (hχ.mem (hmem _)), ih, inv_one]
  | mul a b ha hb =>
    have h2 : tt (m + 1) j * wind (m + 1) (a * b) * (tt (m + 1) j)⁻¹ =
        tt (m + 1) j * wind (m + 1) a * (tt (m + 1) j)⁻¹ *
          (tt (m + 1) j * wind (m + 1) b * (tt (m + 1) j)⁻¹) := by rw [map_mul]; group
    rw [h2, hχ.mul (hmem _) (hmem _), del_mul_pure (hχ.mem (hmem _)), ha, hb, one_mul]

/- The endomorphism induced by forgetting one strand. -/
theorem del (hm : 0 < m) {j : ℕ} (hj : j ≤ m + 1) :
    PEnd m (fun y => BraidGroup.del m j (χ (ins m j y))) where
  mul hg hh := by
    rw [ins_mul, hχ.mul (ins_mem hg) (ins_mem hh), del_mul_pure (hχ.mem (ins_mem hg))]
  mem hg := del_mem hj (hχ.mem (ins_mem hg))
  conj g := by
    obtain ⟨h, hh⟩ := exists_sq_ins hm j g
    obtain ⟨p, hp, h2⟩ := hχ.conj h
    refine ⟨BraidGroup.del m j p, del_mem hj hp, ?_⟩
    rw [hh, h2, ← hh, del_mul_pure (mul_mem hp (ins_mem (sq_mem _ _))), del_mul_pure hp, del_ins hj,
      del_inv_pure hp]

theorem del_image {j : ℕ} (hj : j ≤ m + 1) {x : Br (m + 1)} (hx : x ∈ Pu (m + 1)) :
    BraidGroup.del m j (χ x) = BraidGroup.del m j (χ (ins m j (BraidGroup.del m j x))) := by
  have hi : ins m j (BraidGroup.del m j x) ∈ Pu (m + 1) := ins_mem (del_mem hj hx)
  have h1 : BraidGroup.del m j ((ins m j (BraidGroup.del m j x))⁻¹ * x) = 1 := by
    rw [del_mul_pure (inv_mem hi), del_inv_pure hi, del_ins hj, inv_mul_cancel]
  have h2 := hχ.del_image_kernel hj (mul_mem (inv_mem hi) hx) h1
  rw [hχ.mul (inv_mem hi) hx, hχ.inv hi, del_mul_pure (inv_mem (hχ.mem hi)),
    del_inv_pure (hχ.mem hi), inv_mul_eq_one] at h2
  exact h2.symm

end PEnd

end MathlibExt.GroupTheory.BraidGroup
