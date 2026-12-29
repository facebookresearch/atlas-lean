/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Strand
public import MathlibExt.GroupTheory.PureBraidUniqueRootsKourovka11Problem55
public import Mathlib.GroupTheory.FreeGroup.Center
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import MathlibExt.GroupTheory.BraidEndomorphism.Squares
import Mathlib.Tactic.Group

/-!
# Pure braids, the full twist and forgetting strands

## Main definitions

* `tw m`, `zz m`: the half twist and the full twist.
* `Pu m`: the pure braid group `PureBraidUniqueRootsKourovka11Problem55Wanted.pureBraidGroup m`.
* `del m j g`: the braid that is left when the strand of `g` that ends at position `j` is forgotten.
* `skip j`: the increasing map that skips the value `j`.

## Main statements

* `zz_comm`: the full twist is central.
* `coc_zz`: the strand-forgetting cocycle of the full twist.
* `ker_nu`: the pure braid group is the kernel of `nu m`.
* `del_mul`, `del_mul_pure`: `del` of a product; on pure braids `del m j` is a homomorphism.
* `nu_skip_del`: the permutation of `del m j g`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open SemidirectProduct (inl inr)

/-! ### Values of the cocycle on special braids -/

theorem nu_out {m : ℕ} (g : Br m) {j : ℕ} (h : m < j) : nu m g j = j := by
  induction g using induction_left with
  | one => simp
  | mul k hk g ih => rw [map_mul, nu_s hk, Equiv.Perm.mul_apply, ih, swap_ne (by omega) (by omega)]
  | inv k hk g ih =>
    rw [map_mul, map_inv, nu_s hk, Equiv.Perm.mul_apply, ih, Equiv.swap_inv,
      swap_ne (by omega) (by omega)]

theorem nu_tt {m : ℕ} : ∀ {k : ℕ}, k ≤ m → nu m (tt m k) 0 = k
  | 0, _ => by simp [tt]
  | k + 1, h => by
    rw [tt, map_mul, Equiv.Perm.mul_apply, nu_tt (by omega), nu_s (by omega),
      Equiv.swap_apply_left]

theorem nu_tt_inv {m k : ℕ} (h : k ≤ m) : (nu m (tt m k))⁻¹ k = 0 := by
  rw [Equiv.Perm.inv_eq_iff_eq, nu_tt h]

theorem nu_tt_succ {m : ℕ} : ∀ {k x : ℕ}, k ≤ m → nu m (tt m k) (x + 1) = if x < k then x else x + 1
  | 0, _, _ => by simp [tt]
  | k + 1, x, h => by
    rw [tt, map_mul, Equiv.Perm.mul_apply, nu_tt_succ (by omega), nu_s (by omega),
      Equiv.swap_apply_def]
    split_ifs <;> omega

theorem coc_tt {m : ℕ} : ∀ {k : ℕ}, k ≤ m + 1 → coc m (tt (m + 1) k) k = 1
  | 0, _ => coc_one m 0
  | k + 1, h => by
    rw [tt, coc_mul, coc_s (by omega), strandVal_succ, nu_s (by omega), Equiv.swap_inv,
      Equiv.swap_apply_right, coc_tt (by omega), one_mul]

theorem coc_tt_inv {m k : ℕ} (h : k ≤ m + 1) : coc m (tt (m + 1) k)⁻¹ 0 = 1 := by
  rw [coc_inv, nu_tt h, coc_tt h, inv_one]

theorem nu_sh_zero {m : ℕ} (b : Br m) : nu (m + 1) (sh m b) 0 = 0 := by
  induction b using induction_left with
  | one => simp
  | mul k hk g ih =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih, sh_s hk, nu_s (by omega),
      swap_ne (by omega) (by omega)]
  | inv k hk g ih =>
    rw [map_mul, map_mul, map_inv, map_inv, Equiv.Perm.mul_apply, ih, sh_s hk, nu_s (by omega),
      Equiv.swap_inv, swap_ne (by omega) (by omega)]

theorem nu_sh_succ {m : ℕ} (b : Br m) (x : ℕ) : nu (m + 1) (sh m b) (x + 1) = nu m b x + 1 := by
  induction b using induction_left with
  | one => simp
  | mul k hk g ih =>
    rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, sh_s hk,
      nu_s (by omega), nu_s hk, Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> omega
  | inv k hk g ih =>
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ih, sh_s hk, nu_s (by omega), nu_s hk, Equiv.swap_inv, Equiv.swap_inv,
      Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> omega

theorem nu_sh_inv_zero {m : ℕ} (b : Br m) : (nu (m + 1) (sh m b))⁻¹ 0 = 0 := by
  rw [← map_inv, ← map_inv]; exact nu_sh_zero _

theorem coc_sh {m : ℕ} (b : Br m) : coc m (sh m b) 0 = inr b := by
  induction b using induction_left with
  | one => rw [map_one, coc_one, map_one]
  | mul k hk g ih =>
    rw [map_mul, coc_mul, sh_s hk, coc_s (by omega), strandVal_lt (by omega) (by omega),
      nu_s (by omega), Equiv.swap_inv, swap_ne (by omega) (by omega), ih, map_mul,
      Nat.add_sub_cancel]
  | inv k hk g ih =>
    rw [map_mul, coc_mul, map_inv, sh_s hk, coc_inv, nu_s (by omega),
      swap_ne (by omega) (by omega), coc_s (by omega), strandVal_lt (by omega) (by omega),
      map_inv, nu_s (by omega), inv_inv, swap_ne (by omega) (by omega), ih, map_mul,
      Nat.add_sub_cancel, map_inv]

/- The winding part of `wind (m + 1)`, on the first `m + 1` free generators. -/
theorem coc_wind_of {m k : ℕ} (h : k ≤ m) : coc m (wind (m + 1) (of k)) 0 = inl (of k) := by
  rw [wind_of, coc_mul, coc_mul, coc_tt_inv (by omega), coc_mul, coc_s (by omega)]
  simp only [map_mul, map_inv, inv_inv, mul_inv_rev, Equiv.Perm.mul_apply]
  rw [nu_tt (by omega), nu_s (by omega), Equiv.swap_inv, Equiv.swap_apply_left,
    strandVal_self (by omega), coc_s (by omega), strandVal_succ, Equiv.swap_apply_right,
    coc_tt (by omega)]
  simp

/-! ### The half twist and the full twist -/

/- The half twist. -/
def tw : (m : ℕ) → Br m
  | 0 => 1
  | m + 1 => tt (m + 1) (m + 1) * sh m (tw m)

theorem sh_tt {m : ℕ} : ∀ {k : ℕ}, k ≤ m → sh m (tt m k) * s (m + 1) 0 = tt (m + 1) (k + 1)
  | 0, _ => by simp [tt]
  | k + 1, h => by
    rw [tt, map_mul, sh_s (by omega), mul_assoc, sh_tt (by omega)]
    rfl

theorem s_zero_comm_sh_sh {m : ℕ} (b : Br m) :
    Commute (s (m + 1 + 1) 0) (sh (m + 1) (sh m b)) := by
  induction b using induction_left with
  | one => simp
  | mul k hk g ih =>
    rw [map_mul, map_mul, sh_s hk, sh_s (by omega)]
    exact Commute.mul_right (s_comm (by omega)) ih
  | inv k hk g ih =>
    rw [map_mul, map_mul, map_inv, map_inv, sh_s hk, sh_s (by omega)]
    exact Commute.mul_right (Commute.inv_right (s_comm (by omega))) ih

theorem tt_mul_tt {m : ℕ} : ∀ {k : ℕ}, k ≤ m →
    tt (m + 1) (m + 1) * sh m (tt m k) = tt (m + 1) k * tt (m + 1) (m + 1)
  | 0, _ => by simp [tt]
  | k + 1, h => by
    rw [show tt m (k + 1) = s m k * tt m k from rfl, map_mul, sh_s (by omega), ← mul_assoc,
      ← tt_shift (by omega) le_rfl, mul_assoc, tt_mul_tt (by omega), ← mul_assoc]
    rfl

theorem tw_s : ∀ {m k : ℕ}, k < m → tw m * s m k = s m (m - 1 - k) * tw m
  | 0, _, h => by omega
  | m + 1, k + 1, h => by
    rw [tw, mul_assoc, ← sh_s (by omega), ← map_mul, tw_s (by omega), map_mul, sh_s (by omega),
      ← mul_assoc, ← tt_shift (by omega) le_rfl, mul_assoc,
      show m + 1 - 1 - (k + 1) = m - 1 - k by omega]
  | 1, 0, _ => by
    simp only [tw, map_one, mul_one, tt]
  | m + 1 + 1, 0, _ => by
    have h1 : tw (m + 1 + 1) = tt (m + 1 + 1) (m + 1 + 1) *
        (sh (m + 1) (tt (m + 1) (m + 1)) * sh (m + 1) (sh m (tw m))) := by
      rw [← map_mul]; rfl
    rw [h1, mul_assoc, mul_assoc, ← (s_zero_comm_sh_sh (tw m)).eq,
      ← mul_assoc (sh (m + 1) (tt (m + 1) (m + 1))), sh_tt le_rfl, ← mul_assoc (tt _ _) (sh _ _),
      tt_mul_tt le_rfl, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rfl

/- The full twist. -/
def zz (m : ℕ) : Br m := tw m * tw m

theorem commute_of_gens {m : ℕ} {x : Br m} (h : ∀ k < m, Commute x (s m k)) (g : Br m) :
    Commute x g := by
  induction g using induction_left with
  | one => exact Commute.one_right x
  | mul k hk g ih => exact (h k hk).mul_right ih
  | inv k hk g ih => exact ((h k hk).inv_right).mul_right ih

theorem zz_comm {m : ℕ} (g : Br m) : Commute (zz m) g := by
  refine commute_of_gens (fun k hk => ?_) g
  rw [Commute, SemiconjBy, zz, mul_assoc, tw_s hk, ← mul_assoc, tw_s (by omega), mul_assoc]
  congr 2
  omega

/- The braid that moves the last strand to position `0`. -/
def rr (m : ℕ) : ℕ → Br m
  | 0 => 1
  | k + 1 => rr m k * s m k

theorem tw_rr {m : ℕ} : ∀ {k : ℕ}, k ≤ m → tw m * rr m k * (tw m)⁻¹ * tt m (m - k) = tt m m
  | 0, _ => by simp [rr]
  | k + 1, h => by
    have h1 : tw m * rr m (k + 1) * (tw m)⁻¹ =
        tw m * rr m k * (tw m)⁻¹ * s m (m - 1 - k) := by
      rw [rr, eq_comm, ← mul_inv_eq_iff_eq_mul.2 (tw_s (show k < m by omega))]
      group
    rw [h1, mul_assoc, ← tw_rr (show k ≤ m by omega)]
    congr 1
    rw [show m - k = (m - 1 - k) + 1 by omega, show m - (k + 1) = m - 1 - k by omega]
    rfl

theorem tw_succ' (m : ℕ) : tw (m + 1) = sh m (tw m) * rr (m + 1) (m + 1) := by
  have h := tw_rr (le_refl (m + 1))
  rw [Nat.sub_self, tt, mul_one, tw] at h
  have h1 : sh m (tw m) * rr (m + 1) (m + 1) * (sh m (tw m))⁻¹ = tt (m + 1) (m + 1) := by
    generalize tt (m + 1) (m + 1) = t at h ⊢
    generalize sh m (tw m) = u at h ⊢
    generalize rr (m + 1) (m + 1) = r at h ⊢
    refine mul_left_cancel (a := t) (mul_right_cancel (b := t⁻¹) ?_)
    calc t * (u * r * u⁻¹) * t⁻¹ = t * u * r * (t * u)⁻¹ := by group
      _ = t * t * t⁻¹ := by rw [h]; group
  rw [tw, ← h1]
  group

/- The product `X₀ X₁ ⋯ X_{k-1}` of free generators. -/
def prodX : ℕ → FreeGroup ℕ
  | 0 => 1
  | k + 1 => prodX k * of k

theorem nu_rr {m : ℕ} : ∀ {k : ℕ}, k ≤ m → (nu m (rr m k))⁻¹ 0 = k
  | 0, _ => by simp [rr]
  | k + 1, h => by
    rw [rr, map_mul, mul_inv_rev, Equiv.Perm.mul_apply, nu_rr (by omega), nu_s (by omega),
      Equiv.swap_inv, Equiv.swap_apply_left]

theorem coc_rr {m : ℕ} : ∀ {k : ℕ}, k ≤ m + 1 → coc m (rr (m + 1) k) 0 = inl (prodX k)
  | 0, _ => by rw [rr, coc_one, prodX, map_one]
  | k + 1, h => by
    rw [rr, coc_mul, coc_rr (by omega), nu_rr (by omega), coc_s (by omega),
      strandVal_self (by omega), prodX, map_mul]

theorem artin_prodX {k : ℕ} : ∀ {j : ℕ}, j ≠ k + 1 → artinAut k (prodX j) = prodX j
  | 0, _ => map_one _
  | j + 1, h => by
    rcases eq_or_ne j (k + 1) with rfl | h1
    · have h2 : artinAut k (prodX k) = prodX k := artin_prodX (by omega)
      rw [prodX, prodX, map_mul, map_mul, h2, artinAut_self, artinAut_succ]
      group
    · rw [prodX, map_mul, artin_prodX h1, artinAut_ne (by omega) h1]

theorem rho_prodX {m : ℕ} (b : Br m) : rho m b (prodX (m + 1)) = prodX (m + 1) := by
  induction b using induction_left with
  | one => simp
  | mul k hk g ih => rw [map_mul, MulAut.mul_apply, ih, rho_s hk, artin_prodX (by omega)]
  | inv k hk g ih =>
    rw [map_mul, MulAut.mul_apply, ih, map_inv, rho_s hk]
    conv_lhs => rw [← artin_prodX (show m + 1 ≠ k + 1 by omega)]
    rw [MulAut.inv_apply_self]

theorem coc_tw_last (m : ℕ) : coc m (tw (m + 1)) (m + 1) = inr (tw m) := by
  rw [tw, coc_mul, coc_tt le_rfl, nu_tt_inv le_rfl, coc_sh, one_mul]

theorem nu_tw_inv_last (m : ℕ) : (nu m (tw m))⁻¹ m = 0 := by
  cases m with
  | zero => simp [tw]
  | succ m =>
    rw [tw, map_mul, mul_inv_rev, Equiv.Perm.mul_apply, nu_tt_inv le_rfl, nu_sh_inv_zero]

theorem coc_tw_zero (m : ℕ) : coc m (tw (m + 1)) 0 = inr (tw m) * inl (prodX (m + 1)) := by
  rw [tw_succ', coc_mul, coc_sh, nu_sh_inv_zero, coc_rr le_rfl]

theorem coc_zz_last (m : ℕ) : coc m (zz (m + 1)) (m + 1) =
    inl (prodX (m + 1)) * inr (zz m) := by
  rw [zz, coc_mul, coc_tw_last, nu_tw_inv_last, coc_tw_zero, ← mul_assoc, ← map_mul,
    inr_mul_inl, rho_prodX]
  rfl

theorem nu_tw : ∀ {m k : ℕ}, k ≤ m → nu m (tw m) k = m - k
  | 0, k, hk => by simp [tw]; omega
  | m + 1, k, hk => by
    rw [tw, map_mul, Equiv.Perm.mul_apply]
    rcases k with _ | k
    · rw [nu_sh_zero, nu_tt le_rfl, Nat.sub_zero]
    · rw [nu_sh_succ, nu_tw (by omega), nu_tt_succ le_rfl, ite_eq_left (by omega)]
      omega

theorem nu_zz (m : ℕ) : nu m (zz m) = 1 := by
  ext k
  rw [zz, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  rcases le_or_gt k m with h | h
  · rw [nu_tw h, nu_tw (by omega)]
    omega
  · rw [nu_out _ h, nu_out _ h]

theorem coc_zz_zero (m : ℕ) : coc m (zz (m + 1)) 0 = inl (prodX (m + 1)) * inr (zz m) := by
  have h := (zz_comm (tt (m + 1) (m + 1))).eq
  have h1 : coc m (zz (m + 1) * tt (m + 1) (m + 1)) (m + 1) =
      coc m (tt (m + 1) (m + 1) * zz (m + 1)) (m + 1) := by rw [h]
  rw [coc_mul, coc_mul, coc_tt le_rfl, nu_tt_inv le_rfl, nu_zz, inv_one, Equiv.Perm.one_apply,
    coc_tt le_rfl, one_mul, mul_one, coc_zz_last] at h1
  exact h1.symm

theorem coc_zz {m j : ℕ} (hj : j ≤ m + 1) : coc m (zz (m + 1)) j =
    inl (prodX (m + 1)) * inr (zz m) := by
  have h := (zz_comm (tt (m + 1) j)).eq
  have h1 : coc m (zz (m + 1) * tt (m + 1) j) j = coc m (tt (m + 1) j * zz (m + 1)) j := by rw [h]
  rw [coc_mul, coc_mul, coc_tt hj, nu_tt_inv hj, nu_zz, inv_one, Equiv.Perm.one_apply,
    coc_tt hj, one_mul, mul_one, coc_zz_zero] at h1
  exact h1

/-! ### Pure braids -/

/- The pure braid group, the normal closure of the squares of the generators. -/
abbrev Pu (m : ℕ) : Subgroup (Br m) :=
  PureBraidUniqueRootsKourovka11Problem55Wanted.pureBraidGroup m

instance instNormalPu (m : ℕ) : (Pu m).Normal := Subgroup.normalClosure_normal

/-- A normal subgroup that contains the squares of the generators contains the pure braid group, by
`Subgroup.normalClosure_le_normal`. -/
theorem Pu_subset_of_normal {m : ℕ} (N : Subgroup (Br m)) (hN : N.Normal)
    (h : ∀ k < m, s m k * s m k ∈ N) : Pu m ≤ N := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, rfl⟩
  have h1 : CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) i = s m i := (s_of_lt i.2).symm
  dsimp only
  rw [h1, pow_two]
  exact h i i.2

/-- The pure braid group is the kernel of the homomorphism `nu m` to the permutations, by
`CoxeterMatrix.ArtinGroup.Braid.pure_normal`. -/
theorem ker_nu (m : ℕ) : (nu m).ker = Pu m := by
  refine le_antisymm ?_ <| Pu_subset_of_normal _ inferInstance fun k hk => by
    rw [MonoidHom.mem_ker, map_mul, nu_s hk, Equiv.swap_mul_self]
  rcases m.eq_zero_or_pos with rfl | hm
  · exact fun g _ => eq_one_of_zero g ▸ one_mem _
  · rw [nu_eq_strand, MonoidHom.ker_comp_of_injective _ _ (Equiv.Perm.viaEmbeddingHom_injective _),
      CoxeterMatrix.ArtinGroup.Braid.pure_normal hm]
    exact Subgroup.normalClosure_mono (Set.singleton_subset_iff.2 ⟨⟨0, hm⟩, rfl⟩)

theorem mem_Pu {m : ℕ} {g : Br m} : g ∈ Pu m ↔ nu m g = 1 := by rw [← ker_nu, MonoidHom.mem_ker]

theorem zz_mem (m : ℕ) : zz m ∈ Pu m := mem_Pu.2 (nu_zz m)

theorem coc_mul_pure {m : ℕ} {g h : Br (m + 1)} (hg : g ∈ Pu (m + 1)) (j : ℕ) :
    coc m (g * h) j = coc m g j * coc m h j := by
  rw [coc_mul, mem_Pu.1 hg, inv_one, Equiv.Perm.one_apply]

/- The strand-forgetting homomorphism on the pure braids, with its winding part. -/
def pcoc (m j : ℕ) : Pu (m + 1) →* Em m where
  toFun g := coc m g j
  map_one' := coc_one m j
  map_mul' g _ := coc_mul_pure g.2 j

/- Position `j` skipped. -/
def skip (j x : ℕ) : ℕ := if x < j then x else x + 1

/- Forgetting the strand that ends at `j`. -/
def del (m j : ℕ) (g : Br (m + 1)) : Br m := (coc m g j).right

theorem del_mul {m : ℕ} (g h : Br (m + 1)) (j : ℕ) :
    del m j (g * h) = del m j g * del m ((nu (m + 1) g)⁻¹ j) h := by
  rw [del, coc_mul, SemidirectProduct.mul_right]; rfl

theorem del_mul_pure {m : ℕ} {g h : Br (m + 1)} (hg : g ∈ Pu (m + 1)) (j : ℕ) :
    del m j (g * h) = del m j g * del m j h := by
  rw [del, coc_mul_pure hg, SemidirectProduct.mul_right]; rfl

theorem nu_skip_del {m : ℕ} (g : Br (m + 1)) : ∀ j ≤ m + 1, ∀ x,
    nu (m + 1) g (skip ((nu (m + 1) g)⁻¹ j) x) = skip j (nu m (del m j g) x) := by
  have hg : g ∈ Subgroup.closure {x | ∃ k < m + 1, x = s (m + 1) k} := by rw [closure_s]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    intro j hj x
    rw [nu_s hk, Equiv.swap_inv, del, coc_s hk]
    rcases lt_or_ge j k with h1 | h1
    · rw [swap_ne (j := j) (by omega) (by omega), strandVal_lt hj h1, SemidirectProduct.right_inr,
        nu_s (by omega)]
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      simp only [skip, Equiv.swap_apply_def, Nat.add_sub_cancel]
      split_ifs <;> omega
    rcases eq_or_ne j k with rfl | h2
    · rw [Equiv.swap_apply_left, strandVal_self hj, SemidirectProduct.right_inl, map_one,
        Equiv.Perm.one_apply]
      simp only [skip, Equiv.swap_apply_def]
      split_ifs <;> omega
    rcases eq_or_ne j (k + 1) with rfl | h3
    · rw [Equiv.swap_apply_right, strandVal_succ, SemidirectProduct.one_right, map_one,
        Equiv.Perm.one_apply]
      simp only [skip, Equiv.swap_apply_def]
      split_ifs <;> omega
    · rw [swap_ne h2 h3, strandVal_gt hj (by omega), SemidirectProduct.right_inr, nu_s (by omega)]
      simp only [skip, Equiv.swap_apply_def]
      split_ifs <;> omega
  | one => intro j _ x; simp [del, coc_one]
  | mul x y _ _ hx hy =>
    intro j hj a
    rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, del_mul, map_mul,
      Equiv.Perm.mul_apply, hy _ ((nu_inv_le x).2 hj), hx j hj]
  | inv x _ hx =>
    intro j hj a
    have h1 := hx (nu (m + 1) x j) ((nu_le x).2 hj)
      ((nu m (del m (nu (m + 1) x j) x))⁻¹ a)
    have h2 : del m j x⁻¹ = (del m (nu (m + 1) x j) x)⁻¹ := by
      rw [del, coc_inv, SemidirectProduct.inv_right]; rfl
    rw [h2, map_inv, map_inv, inv_inv, Equiv.Perm.inv_eq_iff_eq]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1 ⊢
    exact h1.symm

theorem skip_injective (j : ℕ) : Function.Injective (skip j) := by
  intro a b h
  simp only [skip] at h
  split_ifs at h <;> omega

theorem del_mem {m j : ℕ} (hj : j ≤ m + 1) {g : Br (m + 1)} (hg : g ∈ Pu (m + 1)) :
    del m j g ∈ Pu m := by
  rw [mem_Pu]
  ext x
  have h := nu_skip_del g j hj x
  rw [mem_Pu.1 hg, inv_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h
  exact (skip_injective j h).symm

end MathlibExt.GroupTheory.BraidGroup
