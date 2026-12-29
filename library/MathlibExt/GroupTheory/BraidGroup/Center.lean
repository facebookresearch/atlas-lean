/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Pure
import Mathlib.Tactic.Group

/-!
# Roots and the centre in pure braid groups

## Main definitions

* `ins m j`: insert a strand at position `j`.
* `Uk m j`: the pure braids that become trivial when the strand at position `j` is forgotten.

## Main statements

* `Uk_isFree`: `Uk m j` is a free group.
* `Uk_commute`: two commuting elements of `Uk m j` are powers of one element of `Uk m j`.
* `Pu_zroot`: pure braids with equal `k`-th powers, `k ≠ 0`, are equal.
* `center_Pu`: a pure braid that commutes with all pure braids is a power of the full twist.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open SemidirectProduct (inl inr)

/-! ### Sections and kernels of the strand-forgetting maps -/

/- Insert a strand at position `j`. -/
def ins (m j : ℕ) (b : Br m) : Br (m + 1) := tt (m + 1) j * sh m b * (tt (m + 1) j)⁻¹

theorem ins_mul (m j : ℕ) (b c : Br m) : ins m j (b * c) = ins m j b * ins m j c := by
  simp only [ins, map_mul]; group

theorem coc_ins {m j : ℕ} (hj : j ≤ m + 1) (b : Br m) : coc m (ins m j b) j = inr b := by
  rw [ins, coc_mul, coc_mul, coc_tt hj, nu_tt_inv hj, map_mul, mul_inv_rev, Equiv.Perm.mul_apply,
    nu_tt_inv hj, nu_sh_inv_zero, coc_tt_inv hj, coc_sh, one_mul, mul_one]

theorem del_ins {m j : ℕ} (hj : j ≤ m + 1) (b : Br m) : del m j (ins m j b) = b := by
  rw [del, coc_ins hj, SemidirectProduct.right_inr]

theorem sh_mem {m : ℕ} {b : Br m} (hb : b ∈ Pu m) : sh m b ∈ Pu (m + 1) := by
  rw [mem_Pu]
  ext x
  rcases x with _ | x
  · rw [nu_sh_zero, Equiv.Perm.one_apply]
  · rw [nu_sh_succ, mem_Pu.1 hb, Equiv.Perm.one_apply, Equiv.Perm.one_apply]

theorem ins_mem {m j : ℕ} {b : Br m} (hb : b ∈ Pu m) : ins m j b ∈ Pu (m + 1) :=
  (instNormalPu (m + 1)).conj_mem _ (sh_mem hb) _

theorem eq_of_coc {m j : ℕ} (hj : j ≤ m + 1) {g h : Br (m + 1)} (hg : g ∈ Pu (m + 1))
    (hh : h ∈ Pu (m + 1)) (e : coc m g j = coc m h j) : g = h := by
  have h1 := reconstruct g j hj
  have h2 := reconstruct h j hj
  rw [mem_Pu.1 hg, inv_one, Equiv.Perm.one_apply] at h1
  rw [mem_Pu.1 hh, inv_one, Equiv.Perm.one_apply] at h2
  exact mul_right_cancel (h1.trans ((congrArg _ (congrArg _ e)).trans h2.symm))

theorem wind_mem {m : ℕ} (w : FreeGroup ℕ) : wind m w ∈ Pu m := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact one_mem _
  | of i =>
    rw [wind_of, mem_Pu]
    rcases lt_or_ge i m with h | h
    · simp [nu_s h]
    · simp [s_of_le h]
  | inv_of i ih => rw [map_inv]; exact inv_mem ih
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

theorem eq_wind {m : ℕ} {g : Br (m + 1)} (hg : g ∈ Pu (m + 1)) (h : del m 0 g = 1) :
    g = wind (m + 1) (coc m g 0).left := by
  have h1 := reconstruct g 0 (by omega)
  rw [mem_Pu.1 hg, inv_one, Equiv.Perm.one_apply, tt, mul_one, one_mul, emb_mk] at h1
  rw [del] at h
  rwa [h, map_one, mul_one] at h1

/- The pure braids that become trivial when the strand `j` is forgotten. -/
def Uk (m j : ℕ) : Subgroup (Br (m + 1)) where
  carrier := {g | g ∈ Pu (m + 1) ∧ del m j g = 1}
  one_mem' := ⟨one_mem _, by rw [del, coc_one]; rfl⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨mul_mem ha.1 hb.1, by rw [del_mul_pure ha.1, ha.2, hb.2, one_mul]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    have h := del_mul_pure (inv_mem ha.1) (h := a) j
    rw [inv_mul_cancel, ha.2, mul_one] at h
    rw [← h, del, coc_one]; rfl⟩

/- The winding part, on the kernel of a strand-forgetting map. -/
def UkHom (m j : ℕ) : Uk m j →* FreeGroup ℕ where
  toFun g := (coc m g j).left
  map_one' := by rw [show ((1 : Uk m j) : Br (m + 1)) = 1 from rfl, coc_one]; rfl
  map_mul' g h := by
    rw [show ((g * h : Uk m j) : Br (m + 1)) = g * h from rfl, coc_mul_pure g.2.1,
      SemidirectProduct.mul_left, show (coc m g j).right = 1 from g.2.2, map_one,
      MulAut.one_apply]

theorem UkHom_injective {m j : ℕ} (hj : j ≤ m + 1) : Function.Injective (UkHom m j) := by
  intro g h e
  refine Subtype.ext (eq_of_coc hj g.2.1 h.2.1 (SemidirectProduct.ext e ?_))
  exact g.2.2.trans h.2.2.symm

theorem Uk_isFree {m j : ℕ} (hj : j ≤ m + 1) : IsFreeGroup (Uk m j) :=
  IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective (UkHom_injective hj)).symm

/- Commuting elements of the kernel of a strand-forgetting map have a common root there. -/
theorem Uk_commute {m j : ℕ} (hj : j ≤ m + 1) {p q : Br (m + 1)} (hp : p ∈ Uk m j)
    (hq : q ∈ Uk m j) (h : Commute p q) : ∃ v ∈ Uk m j, ∃ a b : ℤ, p = v ^ a ∧ q = v ^ b := by
  have := Uk_isFree hj
  have h1 : Commute (⟨p, hp⟩ : Uk m j) ⟨q, hq⟩ := Subtype.ext h
  obtain ⟨c, a, b, ha, hb⟩ := IsFreeGroup.commute_iff_exists_zpow.1 h1
  exact ⟨c, c.2, a, b, by simpa using congrArg Subtype.val ha,
    by simpa using congrArg Subtype.val hb⟩

/-! ### Unique roots -/

/-- Pure braids with equal `k`-th powers for an integer `k ≠ 0` are equal. This is a corollary of
`pureBraidUniqueRoots_holds`. -/
theorem Pu_zroot {m : ℕ} {k : ℤ} (hk : k ≠ 0) {p q : Br m} (hp : p ∈ Pu m) (hq : q ∈ Pu m)
    (h : p ^ k = q ^ k) : p = q := by
  refine PureBraidUniqueRootsKourovka11Problem55Wanted.pureBraidUniqueRoots_holds m k.natAbs
    (by omega) p hp q hq ?_
  rcases Int.natAbs_eq k with e | e
  · rw [e, zpow_natCast, zpow_natCast] at h; exact h
  · rw [e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inj] at h; exact h

theorem Pu_torsionFree {m : ℕ} {k : ℤ} (hk : k ≠ 0) {p : Br m} (hp : p ∈ Pu m)
    (h : p ^ k = 1) : p = 1 := Pu_zroot hk hp (one_mem _) (by rw [h, one_zpow])

/- An element commutes with a pure braid as soon as it commutes with a nonzero power of it. -/
theorem commute_of_zpow {m : ℕ} {k : ℤ} (hk : k ≠ 0) {p g : Br m} (hp : p ∈ Pu m)
    (h : Commute g (p ^ k)) : Commute g p := by
  have h1 : (g * p * g⁻¹) ^ k = p ^ k := by rw [conj_zpow, h.eq, mul_inv_cancel_right]
  have h2 := Pu_zroot hk ((instNormalPu m).conj_mem _ hp g) hp h1
  exact mul_inv_eq_iff_eq_mul.1 h2

/-! ### The centre -/

theorem coc_wind {m : ℕ} {w : FreeGroup ℕ} (hw : w ∈ Subgroup.closure (of '' {i | i ≤ m})) :
    coc m (wind (m + 1) w) 0 = inl w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact coc_wind_of hi
  | one => rw [map_one, coc_one, map_one]
  | mul x y _ _ hx hy => rw [map_mul, coc_mul_pure (wind_mem x), hx, hy, map_mul]
  | inv x _ hx =>
    have h := coc_mul_pure (inv_mem (wind_mem (m := m + 1) x)) (h := wind (m + 1) x) 0
    rw [inv_mul_cancel, coc_one, hx] at h
    rw [map_inv, map_inv]
    exact eq_inv_of_mul_eq_one_left h.symm

theorem del_zpow {m j : ℕ} {g : Br (m + 1)} (hg : g ∈ Pu (m + 1)) (a : ℤ) :
    del m j (g ^ a) = del m j g ^ a := by
  have h : ∀ x : Pu (m + 1), del m j x = SemidirectProduct.rightHom (pcoc m j x) := fun _ => rfl
  have := h (⟨g, hg⟩ ^ a)
  rw [map_zpow, map_zpow, ← h] at this
  exact this

theorem del_zz {m j : ℕ} (hj : j ≤ m + 1) : del m j (zz (m + 1)) = zz m := by
  rw [del, coc_zz hj, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
    SemidirectProduct.right_inr, one_mul]

theorem coc_mul_wind_of {m k : ℕ} (hk : k ≤ m) {g : Br (m + 1)} (hg : g ∈ Pu (m + 1))
    (h : del m 0 g = 1) (hc : Commute g (wind (m + 1) (of k))) :
    Commute (of k) (coc m g 0).left := by
  have h1 : coc m (g * wind (m + 1) (of k)) 0 = coc m (wind (m + 1) (of k) * g) 0 := by
    rw [hc.eq]
  rw [coc_mul_pure hg, coc_mul_pure (wind_mem _), coc_wind_of hk] at h1
  have h2 := congrArg SemidirectProduct.left h1
  rw [del] at h
  have h3 : (coc m g 0).left * of k = of k * (coc m g 0).left := by
    simpa [SemidirectProduct.mul_left, h] using h2
  exact h3.symm

theorem center_Pu : ∀ {m : ℕ} {p : Br m}, p ∈ Pu m → (∀ q ∈ Pu m, Commute p q) →
    ∃ a : ℤ, p = zz m ^ a
  | 0, p, _, _ => by
    refine ⟨0, ?_⟩
    have : ∀ g : Br 0, g = 1 := fun g => by
      induction g using induction_left with
      | one => rfl
      | mul k hk _ _ => omega
      | inv k hk _ _ => omega
    rw [this p, zpow_zero]
  | m + 1, p, hp, hc => by
    have h1 : ∀ q ∈ Pu m, Commute (del m 0 p) q := fun q hq => by
      have h := hc _ (ins_mem (j := 0) hq)
      have h2 : del m 0 (p * ins m 0 q) = del m 0 (ins m 0 q * p) := by rw [h.eq]
      rwa [del_mul_pure hp, del_mul_pure (ins_mem hq), del_ins (by omega)] at h2
    obtain ⟨a, ha⟩ := center_Pu (del_mem (by omega) hp) h1
    set p' := p * zz (m + 1) ^ (-a) with hp'
    have hzp : zz (m + 1) ^ (-a) ∈ Pu (m + 1) := zpow_mem (zz_mem _) _
    have hpp : p' ∈ Pu (m + 1) := mul_mem hp hzp
    have hd : del m 0 p' = 1 := by
      rw [hp', del_mul_pure hp, del_zpow (zz_mem _), del_zz (by omega), ha, ← zpow_add,
        add_neg_cancel, zpow_zero]
    have hcc : ∀ k ≤ m, Commute (of k) (coc m p' 0).left := fun k hk =>
      coc_mul_wind_of hk hpp hd
        ((hc _ (wind_mem _)).mul_left ((zz_comm _).zpow_left _))
    have hw := eq_wind hpp hd
    have key : ∃ b : ℤ, p' = zz (m + 1) ^ b := by
      obtain ⟨b, hb⟩ := FreeGroup.commute_of_iff.1 (hcc 0 (by omega))
      rcases m with _ | m
      · refine ⟨b, ?_⟩
        rw [hw, ← hb, map_zpow]
        simp [wind_of, tt, zz, tw]
      · obtain ⟨c, hc'⟩ := FreeGroup.commute_of_iff.1 (hcc 1 (by omega))
        refine ⟨0, ?_⟩
        have h3 : (of 0 : FreeGroup ℕ) ^ b = of 1 ^ c := hb.trans hc'.symm
        have h4 := congrArg (FreeGroup.lift fun i : ℕ =>
          if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) h3
        simp only [map_zpow, FreeGroup.lift_apply_of, ite_true, one_ne_zero, ite_false,
          one_zpow] at h4
        have h5 : b = 0 := by simpa [← ofAdd_zsmul] using h4
        rw [hw, ← hb, h5]
        simp
    obtain ⟨b, hb⟩ := key
    refine ⟨b + a, ?_⟩
    rw [zpow_add, ← hb, hp', mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

end MathlibExt.GroupTheory.BraidGroup
