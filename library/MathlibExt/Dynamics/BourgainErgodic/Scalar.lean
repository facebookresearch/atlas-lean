/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Weights
import MathlibExt.Dynamics.BourgainErgodic.Grid

/-! # Signed differences of scalar averages -/

@[expose] public noncomputable section

open Filter Finset

namespace PolynomialAverages

variable {L : ℕ} [NeZero L]

def signed (a : Poly) (m : ℕ) (I : Finset (ℕ × ℕ)) (σ : ℕ × ℕ → ℝ) :=
  increments I σ (fun j => weight a (scale m j) 1)

private def distZero (x : ZMod L) := min x.val (-x).val

private def kernelOn (w : Kernel) (x : ZMod L) : ℝ :=
  w.sum fun i c => if (i : ZMod L) = x then c else 0

private def Smooth (C : ℝ) (w : ZMod L → ℝ) : Prop :=
  ∀ h, ∑ x ∈ univ.filter (fun x => 2 * distZero h < distZero x), |w (x - h) - w x| ≤ C

private def cell (L : ℕ) [NeZero L] (a n : ℕ) :=
  univ.filter fun z : ZMod L => a ≤ z.val ∧ z.val < a + n

private theorem cell_card {a n : ℕ} (h : a + n ≤ L) : (cell L a n).card = n := by
  have he : (cell L a n).card = (Ico a (a + n)).card := by
    refine card_bij (fun z _ => z.val) (fun z hz => mem_Ico.mpr (mem_filter.mp hz).2)
      (fun _ _ _ _ hxy => ZMod.val_injective L hxy) ?_
    intro i hi
    have hi' := (mem_Ico.mp hi).2.trans_le h
    refine ⟨i, ?_, ZMod.val_natCast_of_lt hi'⟩
    exact mem_filter.mpr ⟨mem_univ _, by rw [ZMod.val_natCast_of_lt hi']; exact mem_Ico.mp hi⟩
  rw [he, Nat.card_Ico]; omega

private def near (b : ZMod L) (n : ℕ) := univ.filter fun x => distZero (b - x) ≤ 2 * n

private theorem near_card (b : ZMod L) {n : ℕ} (hn : 0 < n) : (near b n).card ≤ 6 * n := by
  let R := range (2 * n + 1)
  have hs : near b n ⊆ R.image (fun i : ℕ => b - (i : ZMod L)) ∪
      R.image (fun i : ℕ => b + (i : ZMod L)) := by
    intro x hx
    obtain h | h := min_le_iff.mp (mem_filter.mp hx).2
    · exact mem_union_left _ (mem_image.mpr ⟨(b - x).val, mem_range.mpr (by omega), by simp⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(-(b - x)).val, mem_range.mpr (by omega),
        by rw [ZMod.natCast_zmod_val]; abel⟩)
  apply (card_le_card hs).trans
  apply ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)).trans
  rw [show R.card = 2 * n + 1 from card_range _]
  omega

private def piece (w : Kernel) (s : Finset (ZMod L)) (f : Signal L) (x : ZMod L) : ℂ :=
  ∑ y ∈ s, (kernelOn w (y - x) : ℂ) * f y

private theorem piece_univ (w : Kernel) (f : Signal L) (x : ZMod L) :
    piece w univ f x = applyKernel w f x := by
  simp only [piece, kernelOn, Finsupp.sum, Complex.ofReal_sum, sum_mul, applyKernel]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (x + i) (mem_univ _) ?_]
  · simp
  · intro y _ hy
    have h : (i : ZMod L) ≠ y - x := by intro he; exact hy (by rw [he]; abel)
    rw [ite_eq_right h, Complex.ofReal_zero, zero_mul]

private theorem cancel_cell {C : ℝ} {w : Kernel} (hw : Smooth C (kernelOn (L := L) w))
    (f : Signal L) {a n : ℕ} (hn : 0 < n) (hl : a + n ≤ L)
    (hf : ∑ y ∈ cell L a n, f y = 0) :
    ∑ x ∈ (near (a : ZMod L) n)ᶜ, ‖piece w (cell L a n) f x‖ ≤
      C * ∑ y ∈ cell L a n, ‖f y‖ := by
  let I := cell L a n
  let B := near (a : ZMod L) n
  let K := kernelOn (L := L) w
  have he (x : ZMod L) : piece w I f x =
      ∑ y ∈ I, ((K (y - x) - K (a - x) : ℝ) : ℂ) * f y := by
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, I, hf, mul_zero, sub_zero]
    rfl
  apply le_trans (b := ∑ x ∈ Bᶜ, ∑ y ∈ I, |K (y - x) - K (a - x)| * ‖f y‖)
  · refine sum_le_sum fun x _ => ?_
    rw [he]
    exact (norm_sum_le _ _).trans (by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      le_refl])
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let h := (a : ZMod L) - y
  have hh : distZero h ≤ n := by
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hy).2
    apply (min_le_right _ _).trans
    have ha : (a : ZMod L).val = a := ZMod.val_natCast_of_lt (by omega)
    rw [show -h = y - (a : ZMod L) by unfold h; abel, ZMod.val_sub (by rwa [ha]), ha]
    omega
  refine le_trans ?_ (hw h)
  apply sum_le_sum_of_injOn (Equiv.subLeft (a : ZMod L)) (Equiv.subLeft _).injective.injOn
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have hnx : ¬distZero ((a : ZMod L) - x) ≤ 2 * n := fun he =>
      (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact mem_filter.mpr ⟨mem_univ _, by rw [Equiv.subLeft_apply]; omega⟩
  · intro x _
    rw [Equiv.subLeft_apply, show (a : ZMod L) - x - h = y - x by unfold h; abel]
  · exact fun _ _ _ => abs_nonneg _

private def Split (C t : ℝ) (w : Kernel) (f : Signal L) (I : Finset (ZMod L)) :=
  ∃ (g : Signal L) (B : Finset (ZMod L)), (∀ y ∈ I, ‖g y‖ ≤ 3 * t) ∧
    (∑ y ∈ I, ‖g y‖) ≤ ∑ y ∈ I, ‖f y‖ ∧
    t * B.card ≤ 6 * ∑ y ∈ I, ‖f y‖ ∧
    ∑ x ∈ Bᶜ, ‖piece w I (f - g) x‖ ≤ 2 * C * ∑ y ∈ I, ‖f y‖

private theorem join_split {C t : ℝ} {w : Kernel} {f : Signal L} {I J : Finset (ZMod L)}
    (ht : 0 < t) (hIJ : Disjoint I J) (hI : Split C t w f I) (hJ : Split C t w f J) :
    Split C t w f (I ∪ J) := by
  obtain ⟨g, B, hg, hg₁, hB, hb⟩ := hI
  obtain ⟨k, D, hk, hk₁, hD, hd⟩ := hJ
  let h := fun y => if y ∈ I then g y else k y
  have hi (y) (hy : y ∈ I) : h y = g y := ite_eq_left hy
  have hj (y) (hy : y ∈ J) : h y = k y := ite_eq_right (disjoint_left.mp hIJ.symm hy)
  refine ⟨h, B ∪ D, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases mem_union.mp hy with hy | hy
    · rw [hi y hy]; exact hg y hy
    · rw [hj y hy]; exact hk y hy
  · rw [sum_union hIJ, sum_union hIJ]
    apply add_le_add
    · exact (sum_congr rfl fun y hy => congrArg norm (hi y hy)).trans_le hg₁
    · exact (sum_congr rfl fun y hy => congrArg norm (hj y hy)).trans_le hk₁
  · have hcard : ((B ∪ D).card : ℝ) ≤ (B.card : ℝ) + D.card := by exact_mod_cast card_union_le B D
    rw [sum_union hIJ]
    linarith [mul_le_mul_of_nonneg_left hcard ht.le]
  · rw [sum_union hIJ, mul_add (2 * C)]
    have he (x : ZMod L) : piece w (I ∪ J) (f - h) x =
        piece w I (f - g) x + piece w J (f - k) x := by
      unfold piece
      rw [sum_union hIJ]
      congr 1
      · exact sum_congr rfl fun y hy => by simp only [Pi.sub_apply, hi y hy]
      · exact sum_congr rfl fun y hy => by simp only [Pi.sub_apply, hj y hy]
    simp_rw [he]
    refine (sum_le_sum (fun x _ => norm_add_le _ _)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add ((sum_le_sum_of_subset_of_nonneg (compl_le_compl (subset_union_left))
      (fun _ _ _ => norm_nonneg _)).trans hb)
      ((sum_le_sum_of_subset_of_nonneg (compl_le_compl (subset_union_right))
        (fun _ _ _ => norm_nonneg _)).trans hd)

private theorem split_cell {C t : ℝ} (hC : 0 < C) (ht : 0 < t) {w : Kernel}
    (hw : Smooth C (kernelOn (L := L) w)) (f : Signal L) (a n : ℕ) (hn : 0 < n)
    (hl : a + n ≤ L) (hf : ∑ y ∈ cell L a n, ‖f y‖ ≤ 3 * t * n) :
    Split C t w f (cell L a n) := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    let I := cell L a n
    have hI : I.card = n := cell_card hl
    have hn' : (0 : ℝ) < n := by positivity
    have hnorm : 0 ≤ ∑ y ∈ I, ‖f y‖ := sum_nonneg fun _ _ => norm_nonneg _
    by_cases hbad : t * n ≤ ∑ y ∈ I, ‖f y‖
    · let c := (∑ y ∈ I, f y) / (n : ℂ)
      let g : Signal L := fun _ => c
      have hc : (n : ℝ) * ‖c‖ ≤ ∑ y ∈ I, ‖f y‖ := by
        unfold c
        rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hn'.ne']
        exact norm_sum_le _ _
      have hg : ∑ y ∈ I, ‖g y‖ ≤ ∑ y ∈ I, ‖f y‖ := by
        simpa only [g, sum_const, hI, nsmul_eq_mul] using hc
      refine ⟨g, near a n, fun _ _ => ?_, hg, ?_, ?_⟩
      · apply le_of_mul_le_mul_left _ hn'
        exact hc.trans (by rw [mul_comm]; exact hf)
      · have hh : ((near (a : ZMod L) n).card : ℝ) ≤ 6 * (n : ℝ) := by
          exact_mod_cast near_card (a : ZMod L) hn
        linarith [mul_le_mul_of_nonneg_left hh ht.le]
      · have hz : ∑ y ∈ I, (f - g) y = 0 := by
          simp only [Pi.sub_apply, sum_sub_distrib, g, sum_const, hI, nsmul_eq_mul, c,
            mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), sub_self]
        apply (cancel_cell hw (f - g) hn hl hz).trans
        rw [mul_assoc, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ hC.le
        refine (sum_le_sum (fun y _ => norm_sub_le (f y) (g y))).trans ?_
        rw [sum_add_distrib, two_mul]
        exact add_le_add le_rfl hg
    by_cases he : n = 1
    · refine ⟨f, ∅, ?_, le_rfl, ?_, ?_⟩
      · intro y hy
        exact (single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) hy).trans
          (by simpa only [he, Nat.cast_one, mul_one] using hf)
      · simp only [card_empty, Nat.cast_zero, mul_zero]; exact mul_nonneg (by norm_num) hnorm
      · simp only [sub_self, piece, Pi.zero_apply, mul_zero, sum_const_zero, norm_zero]
        exact mul_nonneg (by positivity) hnorm
    let m := n / 2
    have ha : m < n := by unfold m; omega
    have hb : n - m < n := by unfold m; omega
    have hd : Disjoint (cell L a m) (cell L (a + m) (n - m)) := by
      apply disjoint_left.mpr
      intro y h₁ h₂
      exact (mem_filter.mp h₁).2.2.not_ge (mem_filter.mp h₂).2.1
    have hu : cell L a n = cell L a m ∪ cell L (a + m) (n - m) := by
      ext y
      simp only [cell, mem_union, mem_filter, mem_univ, true_and]; omega
    have aux (J : Finset (ZMod L)) (hJ : J ⊆ I) (b : ℕ) (hnb : n ≤ 3 * b) :
        ∑ y ∈ J, ‖f y‖ ≤ 3 * t * b := by
      apply (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => norm_nonneg _)).trans
      have h : (n : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast hnb
      linarith [mul_le_mul_of_nonneg_left h ht.le]
    rw [hu]
    apply join_split ht hd
    · exact ih m ha a (by omega) (by omega)
        (aux _ (by unfold I; rw [hu]; exact subset_union_left) _ (by unfold m; omega))
    · exact ih (n - m) hb (a + m) (by omega) (by omega)
        (aux _ (by unfold I; rw [hu]; exact subset_union_right) _ (by unfold m; omega))

private theorem weak_one {C : ℝ} (hC : 0 < C) {w : Kernel}
    (h₂ : Strong 2 C (applyKernel (L := L) w)) (hw : Smooth C (kernelOn (L := L) w))
    (f : Signal L) {level : ℝ} (hlevel : 0 < level) :
    level * ((univ.filter fun x => level < ‖applyKernel w f x‖).card : ℝ) ≤
      100 * (1 + C) * ∑ x, ‖f x‖ := by
  let F := ∑ x, ‖f x‖
  have hF : 0 ≤ F := sum_nonneg fun _ _ => norm_nonneg _
  let S := univ.filter fun x => level < ‖applyKernel w f x‖
  by_cases hsmall : F ≤ 3 * level * L
  · have hwhole : cell L 0 L = univ := by
      ext y
      simp [cell, ZMod.val_lt]
    have hs := split_cell hC hlevel hw f 0 L (NeZero.pos _) (by omega)
      (by rw [hwhole]; exact hsmall)
    rw [hwhole] at hs
    obtain ⟨g, B, hg, hg₁, hB, hb⟩ := hs
    let G := applyKernel w g
    let D := piece w univ (f - g)
    have hsum : ∑ x, ‖G x‖ ^ 2 ≤ C * ∑ x, ‖g x‖ ^ 2 := by
      have h := h₂ g
      simp only [moment, Real.rpow_two, expect_eq_sum_div_card, card_univ, ZMod.card,
        ← mul_div_assoc, div_le_div_iff_of_pos_right (by exact_mod_cast NeZero.pos L :
          0 < (L : ℝ))] at h
      exact h
    have hg' : (4 / level) * ∑ x, ‖G x‖ ^ 2 ≤ 12 * C * F := by
      have hh : (∑ x, ‖g x‖ ^ 2) ≤ 3 * level * F := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hg₁ (by positivity : 0 ≤ 3 * level))
        rw [mul_sum]
        exact sum_le_sum fun x hx => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hg x hx) (norm_nonneg _)
      rw [div_mul_eq_mul_div, div_le_iff₀ hlevel]
      linarith only [hsum, mul_le_mul_of_nonneg_left hh hC.le]
    have he (x : ZMod L) : applyKernel w f x = G x + D x := by
      have he' : D x = piece w univ f x - piece w univ g x := by
        simp only [D, piece, Pi.sub_apply, mul_sub, sum_sub_distrib]
      rw [he', piece_univ, piece_univ, add_sub_cancel]
    have hx (x : ZMod L) : (if x ∈ S then level else 0) ≤
        (if x ∈ B then level else 0) + 4 / level * ‖G x‖ ^ 2 +
          2 * (if x ∈ Bᶜ then ‖D x‖ else 0) := by
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        by_cases hxb : x ∈ B
        · rw [ite_eq_left hxb]
          exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
            (by split <;> positivity)
        rw [ite_eq_right hxb, ite_eq_left (mem_compl.mpr hxb), zero_add]
        have ht := (mem_filter.mp hx).2
        rw [he] at ht
        have h₁ := ht.trans_le (norm_add_le _ _)
        rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hlevel]
        nlinarith [sq_nonneg (2 * ‖G x‖ - level)]
      · rw [ite_eq_right hx]
        split_ifs <;> positivity
    have hu := sum_le_sum (s := univ) fun x _ => hx x
    simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul] at hu
    change level * S.card ≤ 100 * (1 + C) * F
    change (∑ x ∈ Bᶜ, ‖D x‖) ≤ 2 * C * F at hb
    linarith only [hu, hg', hB, hb, hF, mul_nonneg hC.le hF]
  · have hcard : (S.card : ℝ) ≤ L := by exact_mod_cast
      (show S.card ≤ L by simpa [ZMod.card] using (card_le_univ S))
    change level * S.card ≤ 100 * (1 + C) * F
    linarith only [hsmall, hF, mul_nonneg hC.le hF, mul_le_mul_of_nonneg_left hcard hlevel.le]

private theorem height_mono (a : Poly) : Monotone a.height := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem height_growth (a : Poly) (m : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (a.height (scale m i) : ℝ) ≤
      (2 * (ratio m)⁻¹ ^ (j - i)) ^ a.P.natDegree * a.height (scale m j) := by
  unfold Poly.height
  push_cast
  rw [mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (scale_growth m hij) _) (by positivity)

private theorem geometric_bound (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (s : Finset ℕ)
    (f : ℕ → ℝ) (k : ℕ → ℕ) (hk : Set.InjOn k ↑s)
    (hf : ∀ i ∈ s, f i ≤ C * (ratio m)⁻¹ ^ k i) :
    ∑ i ∈ s, f i ≤ C * (1 - (ratio m)⁻¹)⁻¹ := by
  have hr := zero_lt_one.trans (ratio_gt m)
  have hh := hasSum_geometric_of_lt_one (inv_nonneg.mpr hr.le) (inv_lt_one_of_one_lt₀ (ratio_gt m))
  apply (sum_le_sum hf).trans
  rw [← mul_sum, ← sum_image hk]
  apply mul_le_mul_of_nonneg_left _ hC
  exact (hh.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hh.tsum_eq

private theorem initial_error (a : Poly) (m i : ℕ) (x : ℝ) :
    ‖symbol (weight a (scale m i) 1) x - 1‖ ≤ 2 * Real.pi * a.height (scale m i) * gap x := by
  let w := weight a (scale m i) 1
  let H := a.height (scale m i)
  have h₁ : ∑ j ∈ range H, w j = 1 := weight_total a (scale_pos m i) one_pos
  have h₀ := (weight_anti a (scale m i) 1).2
  have hg : 0 ≤ gap x := abs_nonneg _
  rw [symbol_weight a (le_refl H)]
  have he : (1 : ℂ) = ∑ j ∈ range H, (w j : ℂ) := by rw [← Complex.ofReal_sum, h₁]; simp
  rw [he, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range H, w j * (2 * Real.pi * H * gap x) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      change ‖(w j : ℂ) * _ - w j‖ ≤ _
      rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h₀ _)]
      apply mul_le_mul_of_nonneg_left _ (h₀ _)
      have hb : ‖phase (j * x) - 1‖ ≤ 2 * Real.pi * j * gap x := by
        simpa [show phase 0 = 1 by simp [phase]] using phase_diff j 0 x
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (mem_range.mp hj).le) (by positivity)) hg)
    _ = _ := by rw [← sum_mul, h₁, one_mul]

private theorem symbol_sum (a : Poly) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ∀ s : Finset ℕ,
      ∑ i ∈ s, ‖symbol (weight a (scale m i) 1) x -
        (if a.height (scale m i) * gap x ≤ 1 then 1 else 0)‖ ≤ C := by
  classical
  obtain ⟨K, hK, hdec⟩ := fourier_decay a
  let r := (ratio m)⁻¹
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans (ratio_gt m))
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (ratio_gt m)
  have h₀ : 0 < 1 - r := sub_pos.mpr hr'
  refine ⟨2 * Real.pi * 2 ^ a.P.natDegree * (1 - r)⁻¹ + (2 * K) * (1 - r)⁻¹,
    by positivity, fun x s => ?_⟩
  let H (i : ℕ) := (a.height (scale m i) : ℝ)
  have hH (i : ℕ) : 0 ≤ H i := Nat.cast_nonneg _
  have hg : 0 ≤ gap x := abs_nonneg _
  let p (i : ℕ) := H i * gap x ≤ 1
  let S := s.filter p
  let T := s.filter fun i => ¬p i
  rw [← sum_filter_add_sum_filter_not s p]
  apply add_le_add
  · rcases S.eq_empty_or_nonempty with he | hs
    · unfold S at he
      rw [he, sum_empty]; positivity
    let j := S.max' hs
    have hj : H j * gap x ≤ 1 := (mem_filter.mp (S.max'_mem hs)).2
    have hle (i : ℕ) (hi : i ∈ S) : i ≤ j := le_max' _ _ hi
    apply geometric_bound m (by positivity) _ _ (fun i => j - i)
    · intro i hi k hk he
      have := hle i hi
      have := hle k hk
      dsimp at he
      omega
    intro i hi
    rw [ite_eq_left (show H i * gap x ≤ 1 from (mem_filter.mp hi).2)]
    refine (initial_error a m i x).trans ?_
    have h := mul_le_mul_of_nonneg_right (height_growth a m (hle i hi)) hg
    rw [mul_pow, mul_assoc _ (H j) (gap x)] at h
    have hv : (r ^ (j - i)) ^ a.P.natDegree ≤ r ^ (j - i) :=
      pow_le_of_le_one (by positivity) (pow_le_one₀ hr.le hr'.le) a.deg.ne'
    have hh := h.trans (mul_le_of_le_one_right (by positivity) hj)
    rw [mul_assoc (2 * Real.pi), mul_assoc (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
      (by positivity)
  · rcases T.eq_empty_or_nonempty with he | ht
    · unfold T at he
      rw [he, sum_empty]; positivity
    let j := T.min' ht
    have hj : 1 ≤ H j * gap x := le_of_not_ge (mem_filter.mp (T.min'_mem ht)).2
    have hle (i : ℕ) (hi : i ∈ T) : j ≤ i := min'_le _ _ hi
    apply geometric_bound m (by positivity) _ _ (fun i => i - j)
    · intro i hi k hk he
      have := hle i hi
      have := hle k hk
      dsimp at he
      omega
    intro i hi
    rw [ite_eq_right (show ¬H i * gap x ≤ 1 from (mem_filter.mp hi).2), sub_zero]
    let z := (H i * gap x) ^ (a.P.natDegree : ℝ)⁻¹
    have hd : 0 ≤ H i * gap x := mul_nonneg (hH _) hg
    have hz : 0 ≤ z := Real.rpow_nonneg hd _
    have hh : 1 ≤ 2 * r ^ (i - j) * z := by
      rw [← pow_le_pow_iff_left₀ zero_le_one (by positivity) a.deg.ne', one_pow, mul_pow]
      unfold z
      rw [Real.rpow_inv_natCast_pow hd a.deg.ne', ← mul_assoc]
      exact hj.trans (mul_le_mul_of_nonneg_right (height_growth a m (hle i hi)) hg)
    have hv := hdec (scale m i) 1 (scale_pos m i) one_pos x
    rw [Nat.cast_one, div_one] at hv
    apply (le_mul_of_one_le_right (norm_nonneg _) hh).trans
    rw [mul_left_comm, mul_right_comm 2 K]
    exact mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * r ^ (i - j) by positivity)

private theorem Admissible.endpoints {s I σ} (h : Admissible s I σ) :
    Set.InjOn Prod.fst (I : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (I : Set (ℕ × ℕ)) := by
  constructor <;> intro j hj k hk he <;> by_contra hne
  all_goals
    have h₁ := (h.1 j hj).2.2.1
    have h₂ := (h.1 k hk).2.2.1
    rcases h.2 hj hk hne with h | h <;> omega

theorem symbol_signed (a : Poly) (m : ℕ) (I : Finset (ℕ × ℕ)) (σ : ℕ × ℕ → ℝ) (x : ℝ) :
    symbol (signed a m I σ) x = increments I σ (fun j => symbol (weight a (scale m j) 1) x) := by
  have he (w : Kernel) : symbol w x =
      Finsupp.linearCombination ℝ (fun j : ℕ => phase (j * x)) w := by
    simp only [symbol, Finsupp.linearCombination_apply, Complex.real_smul]
  simp only [signed, increments, he, map_sum, map_smul, map_sub]

theorem symbol_variation (a : Poly) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) I σ, Admissible s I σ →
      ∀ θ : ℝ, ‖symbol (signed a m I σ) θ‖ ≤ C := by
  obtain ⟨C, hC, hc⟩ := symbol_sum a m
  refine ⟨C + C + 1, by positivity, fun s I σ h x => ?_⟩
  let P (i : ℕ) := (a.height (scale m i) : ℝ) * gap x ≤ 1
  let V (i : ℕ) := symbol (weight a (scale m i) 1) x
  classical
  let W (i : ℕ) : ℂ := if P i then 1 else 0
  let E (i : ℕ) := ‖V i - W i‖
  have hm {i j : ℕ} (hij : i ≤ j) (hj : P j) : P i :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (height_mono a (scale_mono m hij)))
      (show 0 ≤ gap x from abs_nonneg _)) hj
  let crossing (j : ℕ × ℕ) := P j.1 ∧ ¬P j.2
  have hcard : (I.filter crossing).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj, hja, hjb⟩ := mem_filter.mp hj
    obtain ⟨hk, hka, hkb⟩ := mem_filter.mp hk
    by_contra hne
    exact (h.2 hj hk hne).elim (fun h₁ => hjb (hm h₁ hka)) (fun h₁ => hkb (hm h₁ hja))
  rw [symbol_signed, increments]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ I, (E j.2 + E j.1 + if crossing j then (1 : ℝ) else 0) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_smul, Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (norm_nonneg _) (h.1 j hj).2.2.2).trans
      have hw : ‖W j.2 - W j.1‖ ≤ if crossing j then (1 : ℝ) else 0 := by
        by_cases h₂ : P j.2
        · have h₁ := hm (h.1 j hj).2.2.1.le h₂
          simp [W, crossing, h₁, h₂]
        by_cases h₁ : P j.1 <;> simp [W, crossing, h₁, h₂]
      change ‖V j.2 - V j.1‖ ≤ _
      rw [show V j.2 - V j.1 = (V j.2 - W j.2) - (V j.1 - W j.1) + (W j.2 - W j.1) by abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hw)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        ← sum_image (Admissible.endpoints h).1, ← sum_image (Admissible.endpoints h).2]
      exact add_le_add (add_le_add (hc x _) (hc x _)) (by exact_mod_cast hcard)

private theorem dist_eq (x : ZMod L) : gap (freq x) = (distZero x : ℝ) / L := by
  by_cases h : x = 0
  · simp [h, gap, freq, distZero]
  have : NeZero x := ⟨h⟩
  rw [gap, freq, abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt (ZMod.val_lt _),
    distZero, ZMod.val_neg_of_ne_zero x]

private theorem dist_add (x y : ZMod L) : distZero (x + y) ≤ distZero x + distZero y := by
  have h := (freq_add x y).trans_le (gap_add _ _)
  rw [dist_eq, dist_eq, dist_eq, ← add_div,
    div_le_div_iff_of_pos_right (by exact_mod_cast NeZero.pos L : (0 : ℝ) < L)] at h
  exact_mod_cast h

private theorem kernel_weight (a : Poly) {n : ℕ} (hL : a.height n ≤ L) (x : ZMod L) :
    kernelOn (weight a n 1) x = weight a n 1 x.val := by
  have hs : (weight a n 1).support ⊆ range L := by
    intro i hi
    exact mem_range.mpr (lt_of_not_ge fun h => Finsupp.mem_support_iff.mp hi
      (weight_zero a (hL.trans h)))
  unfold kernelOn
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)]
  refine (sum_eq_single_of_mem x.val (mem_range.mpr (ZMod.val_lt x)) ?_).trans (by simp)
  intro j hj hne
  rw [ite_eq_right]
  intro he
  exact hne ((ZMod.val_natCast_of_lt (mem_range.mp hj)).symm.trans (congrArg ZMod.val he))

private theorem monotone_shift (w : ℕ → ℝ) (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i)
    (h : ZMod L) :
    ∑ x, |w (x - h).val - w x.val| ≤ 2 * ∑ j ∈ range h.val, w j := by
  have hsum : ∑ x, w (x - h).val = ∑ x : ZMod L, w x.val :=
    (Equiv.subRight h).sum_comp (fun y => w y.val)
  have he : (∑ x : ZMod L, if x.val < h.val then w x.val else 0) =
      ∑ j ∈ range h.val, w j := by
    rw [← sum_filter]
    refine sum_bij (fun x _ => x.val) (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
      (fun _ _ _ _ hxy => ZMod.val_injective L hxy) ?_ (fun _ _ => rfl)
    intro i hi
    have hi' := mem_range.mp hi
    refine ⟨i, ?_, ZMod.val_natCast_of_lt (hi'.trans (ZMod.val_lt h))⟩
    simpa [ZMod.val_natCast_of_lt (hi'.trans (ZMod.val_lt h))] using hi'
  calc
    _ ≤ ∑ x : ZMod L, (w (x - h).val - w x.val + 2 * if x.val < h.val then w x.val else 0) := by
      refine sum_le_sum fun x _ => ?_
      split
      · rw [abs_le]
        constructor <;> linarith [hw₀ x.val, hw₀ (x - h).val]
      · rename_i hx
        have hle : (x - h).val ≤ x.val := by rw [ZMod.val_sub (le_of_not_gt hx)]; omega
        rw [abs_of_nonneg (sub_nonneg.mpr (hw hle)), mul_zero, add_zero]
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, hsum, sub_self, zero_add, ← mul_sum, he]

private theorem one_shift (a : Poly) (n : ℕ) (hL : a.height n ≤ L) (h : ZMod L) :
    ∑ x ∈ univ.filter (fun x => 2 * distZero h < distZero x),
      |kernelOn (weight a n 1) (x - h) - kernelOn (weight a n 1) x| ≤
      if distZero h < a.height n then 2 * mass a n (distZero h) else 0 := by
  simp only [kernel_weight a hL]
  split
  · refine (sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)).trans ?_
    obtain ⟨hw, hw₀⟩ := weight_anti a n 1
    have hh (z : ZMod L) := monotone_shift _ hw hw₀ z
    simp only [weight_mass, mul_one] at hh
    rcases le_total h.val (-h).val with h₁ | h₁
    · rw [distZero, min_eq_left h₁]; exact hh h
    · rw [distZero, min_eq_right h₁]
      apply le_trans _ (hh (-h))
      apply le_of_eq
      refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun x => ?_
      rw [Equiv.subRight_apply, sub_neg_eq_add, sub_add_cancel, abs_sub_comm]
  · rename_i hh
    apply le_of_eq
    refine sum_eq_zero fun x hx => ?_
    have h₁ := (mem_filter.mp hx).2
    have h₂ := dist_add (x - h) h
    rw [sub_add_cancel] at h₂
    have h₃ : distZero (x - h) ≤ (x - h).val := min_le_left _ _
    have h₄ : distZero x ≤ x.val := min_le_left _ _
    rw [weight_zero a (show a.height n ≤ (x - h).val by omega),
      weight_zero a (show a.height n ≤ x.val by omega), sub_self, abs_zero]

private theorem total_shift (a : Poly) (m : ℕ) (h : ZMod L) (s : Finset ℕ)
    (hL : ∀ i ∈ s, 4 * a.height (scale m i) < L) :
    ∑ i ∈ s, ∑ x ∈ univ.filter (fun x => 2 * distZero h < distZero x),
      |kernelOn (weight a (scale m i) 1) (x - h) - kernelOn (weight a (scale m i) 1) x| ≤
      4 * (1 - (ratio m)⁻¹)⁻¹ := by
  have hr : 0 < (ratio m)⁻¹ := inv_pos.mpr (zero_lt_one.trans (ratio_gt m))
  apply (sum_le_sum (fun i hi => one_shift a (scale m i) (by have := hL i hi; omega) h)).trans
  rw [← sum_filter]
  let S := s.filter fun i => distZero h < a.height (scale m i)
  rcases S.eq_empty_or_nonempty with he | hs
  · unfold S at he
    rw [he, sum_empty]
    have := sub_pos.mpr (inv_lt_one_of_one_lt₀ (ratio_gt m))
    positivity
  let j := S.min' hs
  have hj := (mem_filter.mp (S.min'_mem hs)).2
  have hle (i : ℕ) (hi : i ∈ S) : j ≤ i := min'_le _ _ hi
  apply geometric_bound m (by positivity) _ _ (fun i => i - j)
  · intro i hi k hk he
    have := hle i hi
    have := hle k hk
    dsimp at he
    omega
  intro i hi
  have hH := height_pos a (scale_pos m i)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (min_le_right _ _).trans
  have hd := a.deg
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
    Real.rpow_natCast, div_le_iff₀ (by positivity)]
  exact le_trans (by exact_mod_cast hj.le) (height_growth a m (hle i hi))

omit [NeZero L] in
private theorem kernel_signed (a : Poly) (m : ℕ) (I : Finset (ℕ × ℕ)) (σ : ℕ × ℕ → ℝ)
    (x : ZMod L) : kernelOn (signed a m I σ) x =
      ∑ j ∈ I, σ j * (kernelOn (weight a (scale m j.2) 1) x -
        kernelOn (weight a (scale m j.1) 1) x) := by
  have he (w : Kernel) : kernelOn w x =
      Finsupp.linearCombination ℝ (fun j : ℕ => if (j : ZMod L) = x then (1 : ℝ) else 0) w := by
    simp only [kernelOn, Finsupp.linearCombination_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [he, signed, increments, map_sum, map_smul, map_sub, smul_eq_mul]

private theorem smooth_signed (a : Poly) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) I σ, Admissible s I σ →
      ∀ (l : ℕ) [NeZero l], (∀ i ∈ s, 4 * a.height (scale m i) < l) →
        Smooth C (kernelOn (L := l) (signed a m I σ)) := by
  let C := 4 * (1 - (ratio m)⁻¹)⁻¹
  have hC := sub_pos.mpr (inv_lt_one_of_one_lt₀ (ratio_gt m))
  refine ⟨C + C, by unfold C; positivity, ?_⟩
  intro s I σ h l hl hL d
  let T := univ.filter (fun x : ZMod l => 2 * distZero d < distZero x)
  let W i := kernelOn (L := l) (weight a (scale m i) 1)
  let D i (x : ZMod l) := W i (x - d) - W i x
  have hh (p : ℕ × ℕ → ℕ) (hp : Set.InjOn p ↑I) (hs : ∀ i ∈ I, p i ∈ s) :
      ∑ i ∈ I, ∑ x ∈ T, |D (p i) x| ≤ C := by
    rw [← sum_image (f := fun j => ∑ x ∈ T, |D j x|) hp]
    apply total_shift
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact hL _ (hs i hi)
  calc
    _ ≤ ∑ x ∈ T, ∑ i ∈ I, (|D i.2 x| + |D i.1 x|) := by
      refine sum_le_sum fun x _ => ?_
      rw [kernel_signed, kernel_signed, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [← mul_sub, sub_sub_sub_comm, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h.1 i hi).2.2.2).trans (abs_sub _ _)
    _ ≤ _ := by
      rw [sum_comm]
      simp only [sum_add_distrib]
      exact add_le_add (hh _ h.endpoints.2 (fun i hi => (h.1 i hi).2.1))
        (hh _ h.endpoints.1 (fun i hi => (h.1 i hi).1))

open MeasureTheory

private def below (p y : ℝ) := (Set.Ioc (0 : ℝ) y).indicator (fun t => t ^ (p - 1))

private def above (p y : ℝ) := (Set.Ioi y).indicator (fun t => y ^ 2 * t ^ (p - 3))

private theorem below_integral {p y : ℝ} (hp : 0 < p) (hy : 0 ≤ y) :
    Integrable (below p y) ∧ (∫ t, below p y t) = y ^ p / p := by
  constructor
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · rw [below, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hy,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

private theorem above_integral {p y : ℝ} (hp : 0 < p) (hp' : p < 2) (hy : 0 ≤ y) :
    Integrable (above p y) ∧ (∫ t, above p y t) = y ^ p / (2 - p) := by
  rcases hy.eq_or_lt with h | h
  · subst y
    simp [above, Real.zero_rpow hp.ne']
  have h' : p - 3 < -1 := by linarith
  constructor
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    exact (integrableOn_Ioi_rpow_of_lt h' h).const_mul _
  rw [above, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_rpow_of_lt h' h, show p - 3 + 1 = p - 2 by ring,
    Real.rpow_sub h, Real.rpow_two, show p - 2 = -(2 - p) by ring, neg_div_neg_eq]
  field_simp

private theorem distribution {C p : ℝ} (hC : 0 < C) {w : Kernel}
    (h₂ : Strong 2 C (applyKernel (L := L) w)) (hw : Smooth C (kernelOn (L := L) w))
    (f : Signal L) (t : ℝ) :
    (∑ x, below p ‖applyKernel w f x‖ t) ≤
      (300 * (1 + C)) * (∑ x, ‖f x‖ * below (p - 1) ‖f x‖ t) +
      9 * C * ∑ x, above p ‖f x‖ t := by
  by_cases ht : 0 < t
  swap
  · have hh (x : ZMod L) : ¬‖f x‖ < t := not_lt.mpr ((le_of_not_gt ht).trans (norm_nonneg _))
    simp [above, below, Set.indicator, ht, hh]
  let g (x : ZMod L) := if t ≤ ‖f x‖ then f x else 0
  let h (x : ZMod L) := if ‖f x‖ < t then f x else 0
  have he (x : ZMod L) : applyKernel w f x = applyKernel w g x + applyKernel w h x := by
    have he' (y : ZMod L) : f y = g y + h y := by
      unfold g h
      split_ifs <;> simp <;> linarith
    simp only [applyKernel, Finsupp.sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [he', mul_add]
  let S := univ.filter fun x => t ≤ ‖applyKernel w f x‖
  let G := univ.filter fun x => t / 3 < ‖applyKernel w g x‖
  let H := univ.filter fun x => t / 3 < ‖applyKernel w h x‖
  have hs : S ⊆ G ∪ H := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    rw [he] at hh
    have hle := hh.trans (norm_add_le _ _)
    simp only [G, H, mem_union, mem_filter, mem_univ, true_and]
    by_contra! hl
    linarith
  have hc : (S.card : ℝ) ≤ (G.card : ℝ) + H.card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le G H)
  have hg : t * G.card ≤ 300 * (1 + C) * ∑ x, ‖g x‖ := by
    have hh := weak_one hC h₂ hw g (show 0 < t / 3 by positivity)
    unfold G
    linarith
  have hh : t ^ 2 * H.card ≤ 9 * C * ∑ x, ‖h x‖ ^ 2 := by
    have hh' := h₂ h
    simp only [moment, Real.rpow_two, expect_eq_sum_div_card, card_univ, ZMod.card,
      ← mul_div_assoc, div_le_div_iff_of_pos_right
        (by exact_mod_cast NeZero.pos L : (0 : ℝ) < L)] at hh'
    have hcard : ∑ _x ∈ H, (t / 3) ^ 2 ≤ C * ∑ x, ‖h x‖ ^ 2 := by
      apply le_trans _ hh'
      apply le_trans _ (sum_le_univ_sum_of_nonneg (s := H)
        (fun x => sq_nonneg (‖applyKernel w h x‖)))
      exact sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (mem_filter.mp hx).2.le _
    rw [sum_const, nsmul_eq_mul] at hcard
    linarith
  have hleft : ∑ x, below p ‖applyKernel w f x‖ t = S.card * t ^ (p - 1) := by
    simp only [below, Set.indicator, Set.mem_Ioc, ht, true_and, ← sum_filter, sum_const,
      nsmul_eq_mul, S]
  have hbig : ∑ x, ‖f x‖ * below (p - 1) ‖f x‖ t = (∑ x, ‖g x‖) * t ^ (p - 2) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [below, Set.indicator, Set.mem_Ioc, ht, true_and, g, show p - 1 - 1 = p - 2 by ring]
    split <;> simp
  have hsmall : ∑ x, above p ‖f x‖ t = (∑ x, ‖h x‖ ^ 2) * t ^ (p - 3) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [above, Set.indicator, Set.mem_Ioi, h]
    split <;> simp
  rw [hleft, hbig, hsmall]
  apply (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht.le (p - 1))).trans
  rw [add_mul]
  apply add_le_add
  · rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one ht.ne']
    linarith only [mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg ht.le (p - 2))]
  · rw [show p - 1 = p - 3 + 2 by ring, Real.rpow_add ht, Real.rpow_two]
    linarith only [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht.le (p - 3))]

private theorem interpolate {C p : ℝ} (hC : 0 < C) (hp : 1 < p) (hp' : p < 2) {w : Kernel}
    (h₂ : Strong 2 C (applyKernel (L := L) w)) (hw : Smooth C (kernelOn (L := L) w)) :
    Strong p (p * (300 * (1 + C) / (p - 1) + 9 * C / (2 - p))) (applyKernel (L := L) w) := by
  intro f
  have hp₀ := zero_lt_one.trans hp
  have hp₁ := sub_pos.mpr hp
  have ha (x : ZMod L) := below_integral hp₀ (norm_nonneg (applyKernel w f x))
  have hb (x : ZMod L) := below_integral hp₁ (norm_nonneg (f x))
  have hd (x : ZMod L) := above_integral hp₀ hp' (norm_nonneg (f x))
  have hbig (x : ZMod L) (hx : x ∈ univ) := (hb x).1.const_mul ‖f x‖
  have hsmall (x : ZMod L) (hx : x ∈ univ) := (hd x).1
  have hint : (∫ t, ∑ x, below p ‖applyKernel w f x‖ t) ≤
      ∫ t, 300 * (1 + C) * (∑ x, ‖f x‖ * below (p - 1) ‖f x‖ t) +
        9 * C * ∑ x, above p ‖f x‖ t :=
    integral_mono (integrable_finsetSum _ (fun x _ => (ha x).1))
      (((integrable_finsetSum univ hbig).const_mul _).add
        ((integrable_finsetSum univ hsmall).const_mul _)) (distribution hC h₂ hw f)
  rw [integral_finsetSum _ (fun x _ => (ha x).1),
    integral_add ((integrable_finsetSum univ hbig).const_mul _)
      ((integrable_finsetSum univ hsmall).const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ hbig, integral_finsetSum _ hsmall] at hint
  have he (y : ℝ) (hy : 0 ≤ y) : y * (y ^ (p - 1) / (p - 1)) = y ^ p / (p - 1) := by
    rcases hy.eq_or_lt with h | h
    · simp [← h, Real.zero_rpow hp₀.ne']
    rw [← mul_div_assoc, mul_comm y, ← Real.rpow_add_one h.ne', sub_add_cancel]
  simp only [integral_const_mul, (ha _).2, (hb _).2, (hd _).2, he _ (norm_nonneg _),
    ← sum_div] at hint
  simp only [moment, expect_eq_sum_div_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ hp₀).mp at hint
  exact hint.trans_eq (by ring)

private theorem dual_pair (w : Kernel) (f g : Signal L) :
    ∑ x, applyKernel w f x * g x = ∑ y, f y * applyKernel w (fun z => g (-z)) (-y) := by
  simp only [applyKernel, Finsupp.sum, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ)]
  refine sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (j : ZMod L)) _ _ fun x => ?_
  change _ = f (x + j) * ((w j : ℂ) * g (-(-(x + (j : ZMod L)) + j)))
  rw [show -(-(x + (j : ZMod L)) + j) = x by abel]
  ring

private theorem dualize {C : ℝ} (hC : 0 < C) {q : ℕ} (hq : 2 < q)
    {w : Kernel} (h : Strong ((q : ℝ) / (q - 1 : ℝ)) C (applyKernel (L := L) w)) :
    Strong (q : ℝ) (C ^ (q - 1)) (applyKernel (L := L) w) := by
  let p := (q : ℝ) / (q - 1 : ℝ)
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) < q := by linarith
  have hqp : (q : ℝ).HolderConjugate p := (Real.holderConjugate_iff_eq_conjExponent hq₁).mpr rfl
  have hpm : ((q - 1 : ℕ) : ℝ) * p = q := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    unfold p
    exact mul_div_cancel₀ _ (by linarith)
  intro f
  let F := applyKernel w f
  let g (x : ZMod L) := star (F x) * ((‖F x‖ ^ (q - 2) : ℝ) : ℂ)
  let G := applyKernel w (fun x => g (-x))
  let X := ∑ x, ‖F x‖ ^ q
  let Y := ∑ x, ‖f x‖ ^ q
  have hX : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have hY : 0 ≤ Y := sum_nonneg fun _ _ => by positivity
  have hg (x : ZMod L) : ‖g x‖ ^ p = ‖F x‖ ^ q := by
    simp only [g, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg
      (norm_nonneg _) _), ← pow_succ', show q - 2 + 1 = q - 1 by omega]
    rw [← Real.rpow_natCast_mul (norm_nonneg _), hpm, Real.rpow_natCast]
  have hG : ∑ x, ‖G (-x)‖ ^ p ≤ C * X := by
    have hh := h (fun x => g (-x))
    change moment p G ≤ C * moment p (fun x => g (-x)) at hh
    simp only [moment, expect_eq_sum_div_card, card_univ, ZMod.card, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by exact_mod_cast NeZero.pos L : 0 < (L : ℝ)), hg] at hh
    rw [show ∑ x, ‖G (-x)‖ ^ p = ∑ x, ‖G x‖ ^ p from
      Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun _ => rfl]
    rwa [show ∑ x, ‖F (-x)‖ ^ q = X from
      Fintype.sum_equiv (Equiv.neg (ZMod L)) _ (fun x => ‖F x‖ ^ q) fun _ => rfl] at hh
  have hp : 0 < p := by unfold p; exact div_pos (by positivity) (by linarith)
  have hv : X ≤ Y ^ (1 / (q : ℝ)) * (C * X) ^ (1 / p) := by
    have hh : (X : ℂ) = ∑ x, f x * G (-x) := by
      rw [show G = applyKernel w (fun x => g (-x)) from rfl, ← dual_pair]
      unfold X
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      change ((‖F x‖ ^ q : ℝ) : ℂ) = F x * (star (F x) * _)
      rw [← mul_assoc, show F x * star (F x) = ((‖F x‖ ^ 2 : ℝ) : ℂ) from
        (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _)),
        ← Complex.ofReal_mul, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ q)]
    conv_lhs => rw [← Real.norm_of_nonneg hX, ← Complex.norm_real, hh]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul]
    have hhl := Real.inner_le_Lp_mul_Lq_of_nonneg univ hqp
      (f := fun x => ‖f x‖) (g := fun x => ‖G (-x)‖) (fun _ _ => norm_nonneg _)
      (fun _ _ => norm_nonneg _)
    simp only [Real.rpow_natCast] at hhl
    exact hhl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hG
      (by positivity)) (by positivity))
  simp only [moment, Real.rpow_natCast, expect_eq_sum_div_card, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change X ≤ C ^ (q - 1) * Y
  rcases hX.eq_or_lt with hz | hpos
  · rw [← hz]; positivity
  have hp' : (1 / p) * (q : ℝ) = ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    unfold p
    field_simp
  have hpow := pow_le_pow_left₀ hX hv q
  rw [mul_pow, ← Real.rpow_mul_natCast hY, one_div, inv_mul_cancel₀ (by positivity),
    Real.rpow_one, ← Real.rpow_mul_natCast (mul_nonneg hC.le hX), hp', Real.rpow_natCast,
    mul_pow] at hpow
  apply le_of_mul_le_mul_right _ (pow_pos hpos (q - 1))
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
  exact hpow.trans_eq (by ring)

theorem signed_bound (a : Poly) (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) I σ, Admissible s I σ →
      ∀ (l : ℕ) [NeZero l], (∀ i ∈ s, 4 * a.height (scale m i) < l) →
        Strong (2 * k) C (applyKernel (L := l) (signed a m I σ)) := by
  obtain ⟨U, hU, hu⟩ := smooth_signed a m
  obtain ⟨V, hV, hv⟩ := symbol_variation a m
  let C := U + V ^ 2
  have hC : 0 < C := by unfold C; positivity
  let q := 2 * k
  have hq : 2 < q := by unfold q; omega
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  let p := (q : ℝ) / (q - 1 : ℝ)
  have hden : 0 < (q - 1 : ℝ) := by linarith
  have hp : 1 < p := (one_lt_div hden).mpr (by linarith)
  have hp' : p < 2 := (div_lt_iff₀ hden).mpr (by linarith)
  let D := p * (300 * (1 + C) / (p - 1) + 9 * C / (2 - p))
  have hD : 0 < D := by
    have := sub_pos.mpr hp
    have := sub_pos.mpr hp'
    have := zero_lt_one.trans hp
    unfold D
    positivity
  refine ⟨D ^ (q - 1), by positivity, ?_⟩
  intro s I σ h l hl hL
  rw [show (2 * (k : ℝ)) = (q : ℝ) by simp [q]]
  apply dualize hD hq
  apply interpolate hC hp hp'
  · have hh := plancherel_bound (b := symbol (signed a m I σ) ∘ (freq (L := l)))
      (fun j => hv s I σ h (freq j))
    rw [multiplier_symbol] at hh
    exact fun f => (hh f).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU.le)
      (expect_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
  · exact fun d => (hu s I σ h l hL d).trans (le_add_of_nonneg_right (sq_nonneg _))

end PolynomialAverages
