/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Triple

/-!
# Forgetting several strands

## Main definitions

* `IsTwistPow m p`: the braid `p` is a power of the full twist.
* `Forgets n m F ι`: the map `F` forgets strands one after the other, and `ι` lists the positions
  that survive.

## Main statements

* `isTwistPow_of_del`: a pure braid that becomes a power of the full twist when any one strand is
  forgotten is itself such a power, if it commutes with a pure braid that has this property for one
  strand but not for another.
* `isScalar_mat_zz`: the matrices of the full twist are scalar.
* `exists_nu_one`, `exists_nu_two`, `exists_nu_three`: braids that move the first strands to given
  positions.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open MatrixGroups
open scoped Pointwise

/-! ### Central pure braids -/

/- Being a power of the full twist. -/
abbrev IsTwistPow (m : ℕ) (p : Br m) : Prop := p ∈ Subgroup.zpowers (zz m)

theorem IsTwistPow.commute {m : ℕ} {p : Br m} (h : IsTwistPow m p) (g : Br m) : Commute p g := by
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  exact (zz_comm g).zpow_left a

theorem IsTwistPow.del {m j : ℕ} (hj : j ≤ m + 1) {p : Br (m + 1)} (h : IsTwistPow (m + 1) p) :
    IsTwistPow m (del m j p) := by
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [del_zpow (zz_mem _), del_zz hj]
  exact Subgroup.zpow_mem_zpowers _ _

theorem isTwistPow_iff {m : ℕ} {p : Br m} (hp : p ∈ Pu m) :
    IsTwistPow m p ↔ ∀ q ∈ Pu m, Commute p q :=
  ⟨fun h q _ => h.commute q, fun h => by
    obtain ⟨a, rfl⟩ := center_Pu hp h
    exact Subgroup.zpow_mem_zpowers _ _⟩

theorem IsTwistPow.of_zpow {m : ℕ} {p : Br m} (hp : p ∈ Pu m) {k : ℤ} (hk : k ≠ 0)
    (h : IsTwistPow m (p ^ k)) : IsTwistPow m p :=
  (isTwistPow_iff hp).2 fun q _ => (commute_of_zpow hk hp (h.commute q).symm).symm

theorem isTwistPow_mul_zz_iff {m : ℕ} {p : Br m} {a : ℤ} :
    IsTwistPow m (p * zz m ^ a) ↔ IsTwistPow m p :=
  Subgroup.mul_mem_cancel_right _ (Subgroup.zpow_mem_zpowers _ _)

theorem del_mul_zz {m j : ℕ} (hj : j ≤ m + 1) {p : Br (m + 1)} (hp : p ∈ Pu (m + 1)) (a : ℤ) :
    del m j (p * zz (m + 1) ^ a) = del m j p * zz m ^ a := by
  rw [del_mul_pure hp, del_zpow (zz_mem _), del_zz hj]

/- A pure braid that becomes central whenever one strand is forgotten, and that commutes with a
suitable pure braid, is central. -/
theorem isTwistPow_of_del {m : ℕ} {p q : Br (m + 1)} (hp : p ∈ Pu (m + 1)) (hq : q ∈ Pu (m + 1))
    (hpc : ∀ i ≤ m + 1, IsTwistPow m (del m i p)) (hcomm : Commute p q) {r t : ℕ} (hr : r ≤ m + 1)
    (ht : t ≤ m + 1) (h1 : IsTwistPow m (del m r q)) (h2 : ¬ IsTwistPow m (del m t q)) :
    IsTwistPow (m + 1) p := by
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hpc r hr)
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 h1
  have hzp : ∀ a : ℤ, zz (m + 1) ^ a ∈ Pu (m + 1) := fun a => zpow_mem (zz_mem _) _
  have hp' : p * zz (m + 1) ^ (-a) ∈ Uk m r :=
    ⟨mul_mem hp (hzp _), by rw [del_mul_zz hr hp, ← ha, ← zpow_add, add_neg_cancel, zpow_zero]⟩
  have hq' : q * zz (m + 1) ^ (-b) ∈ Uk m r :=
    ⟨mul_mem hq (hzp _), by rw [del_mul_zz hr hq, ← hb, ← zpow_add, add_neg_cancel, zpow_zero]⟩
  have hc : Commute (p * zz (m + 1) ^ (-a)) (q * zz (m + 1) ^ (-b)) :=
    (hcomm.mul_right ((zz_comm p).symm.zpow_right _)).mul_left ((zz_comm _).zpow_left _)
  obtain ⟨v, hv, c, d, hpv, hqv⟩ := Uk_commute hr hp' hq' hc
  by_cases hc0 : c = 0
  · rw [hc0, zpow_zero] at hpv
    rw [zpow_neg] at hpv
    exact Subgroup.mem_zpowers_iff.2 ⟨a, (mul_inv_eq_one.1 hpv).symm⟩
  · exfalso
    apply h2
    have h3 : IsTwistPow m (del m t v ^ c) := by
      rw [← del_zpow hv.1, ← hpv, del_mul_zz ht hp]
      exact isTwistPow_mul_zz_iff.2 (hpc t ht)
    have h4 : IsTwistPow m (del m t v) := h3.of_zpow (del_mem ht hv.1) hc0
    have h5 : IsTwistPow m (del m t (q * zz (m + 1) ^ (-b))) := by
      rw [hqv, del_zpow hv.1]
      exact zpow_mem h4 d
    rw [del_mul_zz ht hq] at h5
    exact isTwistPow_mul_zz_iff.1 h5

/-! ### Composites of strand-forgetting maps -/

/- `Forgets n m F ι` says that `F` forgets strands one after the other, from `n + 1` to `m + 1`
strands, and that `ι` lists the positions that survive. -/
inductive Forgets (n : ℕ) : (m : ℕ) → (Br n → Br m) → (ℕ → ℕ) → Prop
  | refl : Forgets n n id id
  | step {m : ℕ} {F : Br n → Br (m + 1)} {ι : ℕ → ℕ} (j : ℕ) : Forgets n (m + 1) F ι → j ≤ m + 1 →
      Forgets n m (fun g => del m j (F g)) (fun x => ι (skip j x))

variable {n m : ℕ} {F : Br n → Br m} {ι : ℕ → ℕ}

theorem Forgets.mem (h : Forgets n m F ι) {g : Br n} (hg : g ∈ Pu n) : F g ∈ Pu m := by
  induction h with
  | refl => exact hg
  | step j _ hj ih => exact del_mem hj ih

theorem Forgets.mul (h : Forgets n m F ι) {g : Br n} (hg : g ∈ Pu n) (g' : Br n) :
    F (g * g') = F g * F g' := by
  induction h with
  | refl => rfl
  | step j h _ ih => simp only [ih, del_mul_pure (h.mem hg)]

theorem Forgets.one (h : Forgets n m F ι) : F 1 = 1 := by
  have := h.mul (one_mem _) 1
  rw [one_mul] at this
  exact (left_eq_mul.1 this)

theorem Forgets.zz (h : Forgets n m F ι) : F (zz n) = BraidGroup.zz m := by
  induction h with
  | refl => rfl
  | step j _ hj ih => simp only [ih, del_zz hj]

theorem Forgets.commute (h : Forgets n m F ι) {p q : Br n} (hp : p ∈ Pu n) (hq : q ∈ Pu n)
    (hc : Commute p q) : Commute (F p) (F q) := by
  rw [Commute, SemiconjBy, ← h.mul hp, ← h.mul hq, hc.eq]

theorem Forgets.inj (h : Forgets n m F ι) : Function.Injective ι := by
  induction h with
  | refl => exact Function.injective_id
  | step j _ _ ih => exact ih.comp (skip_injective j)

theorem Forgets.le (h : Forgets n m F ι) {x : ℕ} (hx : x ≤ m) : ι x ≤ n := by
  induction h generalizing x with
  | refl => exact hx
  | step j _ hj ih => refine ih ?_; simp only [skip]; split_ifs <;> omega

theorem Forgets.mat (h : Forgets n m F ι) (g : Br n) (S : Finset ℕ) :
    mat n g (S.map ⟨ι, h.inj⟩) = BraidGroup.mat m (F g) S := by
  induction h generalizing S with
  | refl =>
    congr 1
    exact Finset.map_refl
  | step j h hj ih =>
    rw [← mat_skip _ j hj, ← ih]
    congr 1
    rw [skipS, Finset.map_map]
    rfl

/- The full twist acts on every triple of strands by a scalar matrix. -/
theorem isScalar_mat_zz : ∀ {m : ℕ} {S : Finset ℕ}, S.card = 3 → (∀ x ∈ S, x ≤ m) →
    IsScalar (mat m (zz m) S)
  | 0, S, hS, hm => by
    have : S ⊆ Finset.range 1 := fun x hx => by
      rw [Finset.mem_range]; have := hm x hx; omega
    have := Finset.card_le_card this
    rw [hS, Finset.card_range] at this
    omega
  | 1, S, hS, hm => by
    have : S ⊆ Finset.range 2 := fun x hx => by
      rw [Finset.mem_range]; have := hm x hx; omega
    have := Finset.card_le_card this
    rw [hS, Finset.card_range] at this
    omega
  | 2, S, hS, hm => by
    have h : S = threeStrands := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hS]; rfl)
      have := hm x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [h, mat2_zz]
    exact isScalar_iff.2 (Or.inr rfl)
  | m + 3, S, hS, hm => by
    obtain ⟨j, hj, hjS⟩ : ∃ j ∈ Finset.range (m + 4), j ∉ S := by
      by_contra! h
      have := Finset.card_le_card (fun x hx => h x hx : Finset.range (m + 4) ⊆ S)
      rw [hS, Finset.card_range] at this
      omega
    rw [Finset.mem_range] at hj
    have hsurj : ∀ x ∈ S, ∃ y, skip j y = x := fun x hx => by
      have hne : x ≠ j := fun h => hjS (h ▸ hx)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨x, by rw [skip, ite_eq_left h]⟩
      · exact ⟨x - 1, by rw [skip, ite_eq_right (by omega)]; omega⟩
    have hT : skipS j (S.preimage (skip j) (skip_injective j).injOn) = S := by
      ext x
      rw [mem_skipS]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact Finset.mem_preimage.1 hy
      · intro hx
        obtain ⟨y, rfl⟩ := hsurj x hx
        exact ⟨y, Finset.mem_preimage.2 hx, rfl⟩
    rw [← hT, mat_skip _ j (by omega), del_zz (by omega)]
    refine isScalar_mat_zz (by rw [← card_skipS j, hT, hS]) fun x hx => ?_
    have h1 := hm _ (Finset.mem_preimage.1 hx)
    simp only [skip] at h1
    split_ifs at h1 <;> omega

/-! ### Braids with prescribed permutations -/

theorem nu_sh_one {k : ℕ} (v : Br k) : nu (k + 1) (sh k v) 1 = nu k v 0 + 1 := nu_sh_succ v 0

theorem nu_sh_two {k : ℕ} (v : Br k) : nu (k + 1) (sh k v) 2 = nu k v 1 + 1 := nu_sh_succ v 1

theorem exists_nu_one {k a : ℕ} (ha : a ≤ k) : ∃ v : Br k, nu k v 0 = a := ⟨tt k a, nu_tt ha⟩

theorem exists_nu_two {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hab : a ≠ b) :
    ∃ v : Br k, nu k v 0 = a ∧ nu k v 1 = b := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', nu (k + 1) (tt (k + 1) a) b' = b :=
    ⟨(nu (k + 1) (tt (k + 1) a))⁻¹ b, by simp⟩
  have h1 : b' ≠ 0 := by rintro rfl; rw [nu_tt ha] at hb'; exact hab hb'
  have h2 : b' ≤ k + 1 := (nu_le (tt (k + 1) a)).1 (by rw [hb']; exact hb)
  obtain ⟨v, hv⟩ := exists_nu_one (k := k) (a := b' - 1) (by omega)
  refine ⟨tt (k + 1) a * sh k v, ?_, ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, nu_sh_zero, nu_tt ha]
  · rw [map_mul, Equiv.Perm.mul_apply, nu_sh_one, hv,
      show b' - 1 + 1 = b' by omega, hb']

theorem exists_nu_three {k a b c : ℕ} (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ∃ v : Br k, nu k v 0 = a ∧ nu k v 1 = b ∧ nu k v 2 = c := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b', hb'⟩ : ∃ b', nu (k + 1) (tt (k + 1) a) b' = b :=
    ⟨(nu (k + 1) (tt (k + 1) a))⁻¹ b, by simp⟩
  obtain ⟨c', hc'⟩ : ∃ c', nu (k + 1) (tt (k + 1) a) c' = c :=
    ⟨(nu (k + 1) (tt (k + 1) a))⁻¹ c, by simp⟩
  have h1 : b' ≠ 0 := by rintro rfl; rw [nu_tt ha] at hb'; exact hab hb'
  have h2 : b' ≤ k + 1 := (nu_le (tt (k + 1) a)).1 (by rw [hb']; exact hb)
  have h3 : c' ≠ 0 := by rintro rfl; rw [nu_tt ha] at hc'; exact hac hc'
  have h4 : c' ≤ k + 1 := (nu_le (tt (k + 1) a)).1 (by rw [hc']; exact hc)
  have h5 : b' ≠ c' := by rintro rfl; exact hbc (hb'.symm.trans hc')
  obtain ⟨v, hv, hv'⟩ := exists_nu_two (k := k) (a := b' - 1) (b := c' - 1) (by omega) (by omega)
    (by omega)
  refine ⟨tt (k + 1) a * sh k v, ?_, ?_, ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, nu_sh_zero, nu_tt ha]
  · rw [map_mul, Equiv.Perm.mul_apply, nu_sh_one, hv,
      show b' - 1 + 1 = b' by omega, hb']
  · rw [map_mul, Equiv.Perm.mul_apply, nu_sh_two, hv',
      show c' - 1 + 1 = c' by omega, hc']

end MathlibExt.GroupTheory.BraidGroup
