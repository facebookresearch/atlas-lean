/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.DiscreteQuadratic.ShortTruncations

/-!
# Comparing selected rational truncations with averages of the full transform

After averaging the input over a block of translates the rational phase has the exact
finite expansion on the common grid. The comparison below works uniformly for all radii
above the lower cutoff, without splitting at the length of a common period.
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset

private def ball (A : ℕ) := Icc (-(A : ℤ)) A

private lemma mem_ball {A : ℕ} {k : ℤ} : k ∈ ball A ↔ k.natAbs ≤ A := by
  rw [ball, mem_Icc]; omega

private lemma card_ball (A : ℕ) : (ball A).card = 2 * A + 1 := by
  rw [ball, Int.card_Icc]; omega

private lemma cast_abs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private def hat (A : ℕ) (k : ℤ) : ℝ := max (A - |(k : ℝ)|) 0

private lemma hat_zero {A : ℕ} {k : ℤ} (hk : A ≤ k.natAbs) : hat A k = 0 := by
  rw [hat, cast_abs, max_eq_right (sub_nonpos.mpr (by exact_mod_cast hk))]

private lemma hat_sum (A : ℕ) : ∑ k ∈ ball A, hat A k = (A : ℝ) ^ 2 := by
  induction A with
  | zero => simp [ball, hat]
  | succ A ih =>
    have hs : ball A ⊆ ball (A + 1) := fun k hk => mem_ball.mpr ((mem_ball.mp hk).trans (by omega))
    rw [← sum_subset hs (by intro k _ hk; rw [mem_ball] at hk; exact hat_zero (by omega))]
    have he (k : ℤ) (hk : k ∈ ball A) : hat (A + 1) k = hat A k + 1 := by
      have h : |(k : ℝ)| ≤ A := by rw [cast_abs]; exact_mod_cast mem_ball.mp hk
      unfold hat
      push_cast
      rw [max_eq_left (by linarith : 0 ≤ (A : ℝ) + 1 - |(k : ℝ)|), max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [sum_congr rfl he, sum_add_distrib, ih, sum_const, card_ball, nsmul_eq_mul]
    push_cast; ring

private def tent (A : ℕ) (k : ℤ) : ℝ := hat A k / (A : ℝ) ^ 2

private lemma tent_pos (A : ℕ) (k : ℤ) : 0 ≤ tent A k :=
  div_nonneg (le_max_right _ _) (sq_nonneg _)

private lemma tent_sum {A : ℕ} (hA : 0 < A) : ∑ k ∈ ball A, tent A k = 1 := by
  unfold tent
  rw [← sum_div, hat_sum, div_self (by positivity)]

private lemma tent_bound {A : ℕ} (hA : 0 < A) (k : ℤ) : tent A k ≤ profile A k := by
  unfold tent profile
  split
  · have hh : hat A k ≤ A := max_le (sub_le_self _ (abs_nonneg _)) (by positivity)
    exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq (by field_simp)
  · rename_i hk
    rw [hat_zero (by omega), zero_div]
    positivity

private lemma tent_diff (A : ℕ) (k t : ℤ) :
    |tent A (k - t) - tent A (k + t)| ≤ 2 * |(t : ℝ)| / (A : ℝ) ^ 2 := by
  unfold tent hat
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (A : ℝ)), Int.cast_sub, Int.cast_add]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [show (k : ℝ) + t - (k - t) = 2 * t by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private def hilb (k : ℤ) : ℂ := 1 / (k : ℂ)

private def cutoffTail (A : ℕ) (k : ℤ) : ℂ := if A ≤ k.natAbs then hilb k else 0

private def smooth (A : ℕ) (k : ℤ) : ℂ := ∑ j ∈ ball A, (tent A j : ℂ) * hilb (k - j)

private lemma smooth_shift {A : ℕ} {k : ℤ} (hk : k.natAbs ≤ 2 * A) :
    smooth A k = ∑ t ∈ ball (3 * A), (tent A (k - t) : ℂ) * hilb t := by
  let S := (ball (3 * A)).filter (fun t => (k - t).natAbs ≤ A)
  rw [← sum_subset (show S ⊆ ball (3 * A) from filter_subset _ _) (by
    intro t ht hne
    have hh : A < (k - t).natAbs := lt_of_not_ge fun h => hne (mem_filter.mpr ⟨ht, h⟩)
    rw [tent, hat_zero hh.le, zero_div, Complex.ofReal_zero, zero_mul])]
  unfold smooth
  refine sum_bij' (fun j _ => k - j) (fun t _ => k - t) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_ball.mp hj
    exact mem_filter.mpr ⟨mem_ball.mpr (by omega), by omega⟩
  · intro t ht
    exact mem_ball.mpr (mem_filter.mp ht).2
  · intros; omega
  · intros; omega
  · intro j _
    rw [show k - (k - j) = j by omega]

private lemma smooth_near {A : ℕ} (ha : 0 < A) {k : ℤ} (hk : k.natAbs ≤ 2 * A) :
    ‖smooth A k‖ ≤ 7 / (A : ℝ) := by
  let S := ball (3 * A)
  let F (t : ℤ) := (tent A (k - t) : ℂ) * hilb t
  have he : smooth A k + smooth A k = ∑ t ∈ S,
      ((tent A (k - t) - tent A (k + t) : ℝ) : ℂ) * hilb t := by
    have hn : smooth A k = ∑ t ∈ S, F (-t) := by
      rw [smooth_shift hk]
      refine sum_bij' (fun t _ => -t) (fun t _ => -t) ?_ ?_ ?_ ?_ ?_
      all_goals simp [F, S, mem_ball]
    conv_lhs => rhs; rw [hn]
    rw [smooth_shift hk, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    simp only [F, hilb, Int.cast_neg, sub_neg_eq_add, Complex.ofReal_sub]
    ring
  have ht (t : ℤ) : ‖((tent A (k - t) - tent A (k + t) : ℝ) : ℂ) * hilb t‖ ≤
      2 / (A : ℝ) ^ 2 := by
    by_cases hz : t = 0
    · rw [hz, hilb, Int.cast_zero, div_zero, mul_zero, norm_zero]; positivity
    have hp : 0 < |(t : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hilb, norm_div, norm_one,
      Complex.norm_intCast]
    refine (mul_le_mul_of_nonneg_right (tent_diff A k t) (by positivity)).trans_eq ?_
    field_simp
  have hcard : (S.card : ℝ) ≤ 7 * A := by
    exact_mod_cast (show S.card ≤ 7 * A by unfold S; rw [card_ball]; omega)
  have ht' : ‖smooth A k + smooth A k‖ ≤ 14 / (A : ℝ) := by
    rw [he]
    refine (norm_sum_le_of_le S (fun t _ => ht t)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp; ring)
  rw [← two_smul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht'
  rw [show (14 : ℝ) / A = 2 * (7 / A) by ring] at ht'
  exact le_of_mul_le_mul_left ht' (by norm_num)

private lemma hilb_far {k j : ℤ} (hk : 2 * j.natAbs < k.natAbs) :
    ‖hilb k - hilb (k - j)‖ ≤ 2 * |(j : ℝ)| / (k : ℝ) ^ 2 := by
  have h : |(k : ℝ)| ≤ 2 * |((k - j : ℤ) : ℝ)| := by
    rw [cast_abs, cast_abs]; exact_mod_cast (show k.natAbs ≤ 2 * (k - j).natAbs by omega)
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hj' : ((k - j : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hp : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (by omega))
  have hp' : 0 < |((k - j : ℤ) : ℝ)| := by linarith
  unfold hilb
  rw [div_sub_div 1 1 hk' hj', one_mul, mul_one,
    show ((k - j : ℤ) : ℂ) - k = -(j : ℂ) by push_cast; ring, norm_div, norm_neg,
    norm_mul, Complex.norm_intCast, Complex.norm_intCast, Complex.norm_intCast, ← sq_abs,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg (j : ℝ)) hp.le)]

private lemma tail_comparison {A : ℕ} (ha : 0 < A) (k : ℤ) :
    ‖cutoffTail A k - smooth A k‖ ≤ 8 * profile A k := by
  unfold profile
  split
  · rename_i hk
    have hx : ‖cutoffTail A k‖ ≤ 1 / (A : ℝ) := by
      unfold cutoffTail
      split
      · rename_i h
        rw [hilb, norm_div, norm_one, Complex.norm_intCast, cast_abs]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
      · rw [norm_zero]; positivity
    refine (norm_sub_le _ _).trans ((add_le_add hx (smooth_near ha hk)).trans_eq ?_)
    ring
  · rename_i hk
    have he : cutoffTail A k - smooth A k =
        ∑ j ∈ ball A, (tent A j : ℂ) * (hilb k - hilb (k - j)) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, tent_sum ha, Complex.ofReal_one,
        one_mul, cutoffTail, ite_eq_left (by omega)]
      rfl
    rw [he]
    calc
      _ ≤ ∑ j ∈ ball A, tent A j * (2 * A / (k : ℝ) ^ 2) := by
        apply norm_sum_le_of_le
        intro j hj
        have ht := mem_ball.mp hj
        rw [norm_mul, Complex.norm_of_nonneg (tent_pos _ _)]
        apply mul_le_mul_of_nonneg_left _ (tent_pos _ _)
        refine (hilb_far (by omega : 2 * j.natAbs < k.natAbs)).trans ?_
        rw [cast_abs]; gcongr
      _ ≤ _ := by
        rw [← sum_mul, tent_sum ha, one_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private def full (Y : Finset ℤ) (F : ℚ → ℤ → ℂ) (v : ℚ) (z : ℤ) :=
  ∑ y ∈ Y, F v y / ((z - y : ℤ) : ℂ)

private lemma full_eval (Q : ℕ) (Y : Finset ℤ) (r : ℤ → ℚ) (F : ℚ → ℤ → ℂ) (x z : ℤ) :
    evaluate Q r (full Y F) x z = ∑ y ∈ Y, hilb (z - y) * evaluate Q r F x y := by
  unfold evaluate full
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by unfold hilb; ring

private lemma smooth_eval (Q : ℕ) (Y Z : Finset ℤ) (r : ℤ → ℚ) (F : ℚ → ℤ → ℂ)
    (x : ℤ) (A : ℕ) (hz : ∀ j ∈ ball A, x - j ∈ Z) :
    ∑ y ∈ Y, smooth A (x - y) * evaluate Q r F x y =
      ∑ z ∈ Z, (tent A (x - z) : ℂ) * evaluate Q r (full Y F) x z := by
  let S := (ball A).image fun j => x - j
  have hs : S ⊆ Z := by
    intro z h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact hz _ hj
  have he (z : ℤ) (_ : z ∈ Z) (h : z ∉ S) :
      (tent A (x - z) : ℂ) * evaluate Q r (full Y F) x z = 0 := by
    have hn : A ≤ (x - z).natAbs := by
      by_contra! ht
      exact h (mem_image.mpr ⟨x - z, mem_ball.mpr ht.le, by omega⟩)
    rw [tent, hat_zero hn, zero_div, Complex.ofReal_zero, zero_mul]
  rw [← sum_subset hs he, sum_image (by intro i _ j _ h; dsimp at h; omega)]
  unfold smooth
  simp_rw [sum_mul, full_eval, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [show x - (x - j) = j by omega]
  refine sum_congr rfl fun y _ => ?_
  rw [show x - y - j = x - j - y by omega, mul_assoc]

private def lifted (Q : ℕ) (Y : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ) (f : ℤ →₀ ℂ) (x : ℤ) :=
  ∑ y ∈ Y, cutoffTail (R x) (x - y) * evaluate Q r (localCoeff Q f) x y

private lemma lifted_bound {Q : ℕ} (hQ : 0 < Q) {W : ℝ} (hw : 1 ≤ W) (hw' : W ^ 8 ≤ Q)
    (X Y : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ) (f : ℤ →₀ ℂ)
    (hr : ∀ x ∈ X, InBand Q (r x)) (hR : ∀ x ∈ X, Q ≤ R x) :
    windowNorm X (lifted Q Y r R f) ≤ 5040 / W ^ (1 / 4 : ℝ) * windowNorm f.support f := by
  let F := localCoeff Q f
  let Z := X.biUnion fun x => (ball (R x)).image fun j => x - j
  let G := full Y F
  let g (x : ℤ) := ∑ y ∈ Y, smooth (R x) (x - y) * evaluate Q r F x y
  let H := lifted Q Y r R f
  have hg : windowNorm X g ≤ 6 * 1 * (24 / W ^ (1 / 4 : ℝ) *
      Real.sqrt (∑ v ∈ frequencies Q, ∑ z ∈ Z, ‖G v z‖ ^ 2)) := by
    apply selected_profile hQ hw hw' X Z r R G g hr hR (by norm_num)
    intro x hx
    unfold g
    rw [smooth_eval Q Y Z r F x (R x) (fun j hj =>
      mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨j, hj, rfl⟩⟩), one_mul]
    apply norm_sum_le_of_le
    intro z _
    rw [norm_mul, Complex.norm_of_nonneg (tent_pos _ _)]
    exact mul_le_mul_of_nonneg_right (tent_bound (hQ.trans_le (hR x hx)) _) (norm_nonneg _)
  have he : windowNorm X (fun x => H x - g x) ≤ 6 * 8 * (24 / W ^ (1 / 4 : ℝ) *
      Real.sqrt (∑ v ∈ frequencies Q, ∑ y ∈ Y, ‖F v y‖ ^ 2)) := by
    apply selected_profile hQ hw hw' X Y r R F _ hr hR (by norm_num)
    intro x hx
    unfold H lifted g
    rw [← sum_sub_distrib, mul_sum]
    apply norm_sum_le_of_le
    intro y _
    change ‖cutoffTail (R x) (x - y) * evaluate Q r F x y -
      smooth (R x) (x - y) * evaluate Q r F x y‖ ≤ _
    rw [← sub_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tail_comparison (hQ.trans_le (hR x hx)) _) (norm_nonneg _)
  have hF : (∑ v ∈ frequencies Q, ∑ y ∈ Y, ‖F v y‖ ^ 2) ≤
      7 * ∑ y ∈ f.support, ‖f y‖ ^ 2 := coefficients_energy hQ f Y
  have hG : (∑ v ∈ frequencies Q, ∑ z ∈ Z, ‖G v z‖ ^ 2) ≤
      112 * ∑ y ∈ f.support, ‖f y‖ ^ 2 := by
    refine (sum_le_sum (s := frequencies Q) fun v _ => hilbert_bound Z Y (F v)).trans ?_
    rw [← mul_sum]
    linarith
  have hs (A B : ℝ) (hA : 0 ≤ A) (hh : B ≤ A ^ 2 * ∑ z ∈ f.support, ‖f z‖ ^ 2) :
      Real.sqrt B ≤ A * windowNorm f.support f := by
    unfold windowNorm
    rwa [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have hf := hs 3 _ (by norm_num) (hF.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)))
  have hh := hs 11 _ (by norm_num) (hG.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)))
  have ht := windowNorm_sub X g (fun x => g x - H x)
  have hn : windowNorm X (fun x => g x - H x) = windowNorm X (fun x => H x - g x) := by
    unfold windowNorm; simp_rw [norm_sub_rev (g _) (H _)]
  simp only [sub_sub_cancel, hn] at ht
  have hW : 0 < W := by linarith
  refine (ht.trans (add_le_add hg he)).trans ?_
  calc
    _ ≤ 6 * 1 * (24 / W ^ (1 / 4 : ℝ) * (11 * windowNorm f.support f)) +
        6 * 8 * (24 / W ^ (1 / 4 : ℝ) * (3 * windowNorm f.support f)) := by gcongr
    _ = _ := by ring

/-! ### Recovering the original input from local projections -/

private def spread (Q : ℕ) (f : ℤ →₀ ℂ) :=
  (range (Q ^ 2)).biUnion fun t => f.support.image (fun y => y - (t : ℤ))

private def moved (A U : ℕ) (k : ℤ) : ℂ :=
  (∑ t ∈ range U, cutoffTail A (k + t)) / (U : ℂ)

private def original (r : ℤ → ℚ) (R : ℤ → ℕ) (f : ℤ →₀ ℂ) (x : ℤ) : ℂ :=
  ∑ y ∈ f.support, chirp (r x) x y * cutoffTail (R x) (x - y) * f y

private lemma eval_local {Q : ℕ} (r : ℤ → ℚ) (f : ℤ →₀ ℂ) (x : ℤ) (hr : InBand Q (r x))
    (z : ℤ) : evaluate Q r (localCoeff Q f) x z =
      (∑ t ∈ range (Q ^ 2), chirp (r x) x (z + t) * f (z + t)) / ((Q ^ 2 : ℕ) : ℂ) := by
  unfold evaluate localCoeff
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← row_sum hr, sum_mul]
  exact sum_congr rfl fun v _ => by ring

private lemma lifted_eq {Q : ℕ} (r : ℤ → ℚ) (R : ℤ → ℕ) (f : ℤ →₀ ℂ) (x : ℤ)
    (hr : InBand Q (r x)) : lifted Q (spread Q f) r R f x =
      ∑ y ∈ f.support, chirp (r x) x y * moved (R x) (Q ^ 2) (x - y) * f y := by
  unfold lifted moved
  simp_rw [eval_local r f x hr, ← mul_div_assoc, div_mul_eq_mul_div, mul_sum, sum_mul]
  rw [← sum_div, ← sum_div, sum_comm, sum_comm (s := f.support)]
  congr 1
  apply sum_congr rfl
  intro t ht
  let S := f.support.image fun y => y - (t : ℤ)
  have hS : S ⊆ spread Q f := fun z hz => mem_biUnion.mpr ⟨t, ht, hz⟩
  rw [← sum_subset hS (by
    intro z _ hz
    have hn : z + t ∉ f.support := fun h => hz (mem_image.mpr ⟨z + t, h, by omega⟩)
    rw [Finsupp.notMem_support_iff.mp hn, mul_zero, mul_zero]),
    sum_image (by intro i _ j _ h; dsimp at h; omega)]
  exact sum_congr rfl fun y _ => by rw [sub_add_cancel, show x - (y - t) = x - y + t by omega]; ring

private def edge (A U : ℕ) (k : ℤ) : Prop :=
  A ≤ k.natAbs + U ∧ k.natAbs ≤ A + U

private instance instDecidableEdge (A U : ℕ) (k : ℤ) : Decidable (edge A U k) := by
  unfold edge; infer_instance

private lemma edge_card (Y : Finset ℤ) (x : ℤ) (A U : ℕ) (hu : 0 < U) :
    (Y.filter (fun y => edge A U (x - y))).card ≤ 6 * U := by
  let S := Icc (x - A - U) (x - A + U)
  let T := Icc (x + A - U) (x + A + U)
  have he : Y.filter (fun y => edge A U (x - y)) ⊆ S ∪ T := by
    intro y hy
    obtain ⟨hl, hr⟩ := (mem_filter.mp hy).2
    rw [mem_union]
    simp only [S, T, mem_Icc]
    omega
  refine (card_le_card he).trans ((card_union_le S T).trans ?_)
  unfold S T
  rw [Int.card_Icc, Int.card_Icc]; omega

private lemma tail_norm {A : ℕ} (ha : 0 < A) (k : ℤ) : ‖cutoffTail A k‖ ≤ 1 / (A : ℝ) := by
  unfold cutoffTail
  split
  · rename_i h
    rw [hilb, norm_div, norm_one, Complex.norm_intCast, cast_abs]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  · rw [norm_zero]; positivity

private lemma shift_error {A U : ℕ} (hu : 0 < U) (k : ℤ) (B : ℝ)
    (h : ∀ t ∈ range U, ‖cutoffTail A k - cutoffTail A (k + t)‖ ≤ B) :
    ‖cutoffTail A k - moved A U k‖ ≤ B := by
  have hp : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have he : cutoffTail A k - moved A U k =
      (∑ t ∈ range U, (cutoffTail A k - cutoffTail A (k + t))) / (U : ℂ) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hp]
    rfl
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_comm B]
  exact (norm_sum_le_of_le _ h).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])

private lemma near_error {A U : ℕ} (hu : 0 < U) (ha : U ≤ A) (k : ℤ) :
    ‖cutoffTail A k - moved A U k‖ ≤ 2 / (A : ℝ) := by
  apply shift_error hu k
  intro t _
  exact (norm_sub_le _ _).trans ((add_le_add (tail_norm (hu.trans_le ha) _)
    (tail_norm (hu.trans_le ha) _)).trans_eq (by ring))

private lemma far_error {A U : ℕ} (hu : 0 < U) (ha : U ≤ A) (k : ℤ) (hk : ¬edge A U k) :
    ‖cutoffTail A k - moved A U k‖ ≤ 2 * U / (A : ℝ) * profile A k := by
  have ha' := hu.trans_le ha
  apply shift_error hu k
  intro t ht
  rw [mem_range] at ht
  unfold edge at hk
  by_cases hl : k.natAbs + U < A
  · rw [cutoffTail, cutoffTail, ite_eq_right (by omega : ¬A ≤ k.natAbs),
      ite_eq_right (by omega : ¬A ≤ (k + t).natAbs), sub_self, norm_zero]
    unfold profile; split <;> positivity
  have hv : A + U < k.natAbs := by omega
  rw [cutoffTail, cutoffTail, ite_eq_left (by omega : A ≤ k.natAbs),
    ite_eq_left (by omega : A ≤ (k + t).natAbs), ← sub_neg_eq_add]
  refine (hilb_far (by omega : 2 * (-(t : ℤ)).natAbs < k.natAbs)).trans ?_
  rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t)]
  have hkv : (A : ℝ) ≤ |(k : ℝ)| := by
    rw [cast_abs]; exact_mod_cast (show A ≤ k.natAbs by omega)
  have hk₂ : (A : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := (pow_le_pow_left₀ (by positivity) hkv 2).trans_eq
    (sq_abs _)
  unfold profile
  split
  · calc
      _ ≤ 2 * U / (A : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2 * U / (k : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp

private def loss (Q : ℕ) (r : ℤ → ℚ) (R : ℤ → ℕ) (x y : ℤ) : ℂ :=
  chirp (r x) x y * (cutoffTail (R x) (x - y) - moved (R x) (Q ^ 2) (x - y))

private def boundary (Q : ℕ) (r : ℤ → ℚ) (R : ℤ → ℕ) (x y : ℤ) : ℂ :=
  if edge (R x) (Q ^ 2) (x - y) then loss Q r R x y else 0

private lemma loss_norm (Q : ℕ) (r : ℤ → ℚ) (R : ℤ → ℕ) (x y : ℤ) :
    ‖loss Q r R x y‖ = ‖cutoffTail (R x) (x - y) - moved (R x) (Q ^ 2) (x - y)‖ := by
  rw [loss, norm_mul, chirp, norm_phase, one_mul]

open scoped Matrix.Norms.L2Operator

private lemma boundary_norm {Q : ℕ} (hq : 0 < Q) (X Y : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ)
    (hR : ∀ x ∈ X, Q ^ 3 ≤ R x) (f : ℤ → ℂ) :
    windowNorm X (fun x => ∑ y ∈ Y, boundary Q r R x y * f y) ≤
      54 / Real.sqrt Q * windowNorm Y f := by
  let A : Matrix X Y ℂ := Matrix.of fun x y => boundary Q r R x y
  have hu : 0 < Q ^ 2 := by positivity
  have hq' : 0 < (Q : ℝ) := by positivity
  have h₂ (x : X) : Q ^ 2 ≤ R x := (pow_le_pow_right₀ hq (by decide : 2 ≤ 3)).trans
    (hR x x.property)
  have hb (x : X) (y : ℤ) : ‖loss Q r R x y‖ ≤ 2 / (R x : ℝ) := by
    rw [loss_norm]
    exact near_error hu (h₂ x) _
  have hA : ‖A‖ ^ 2 ≤ 40 * 6 * (12 / Q) := by
    apply small_mass_complex X Y (fun x => 2 * R x) A (by norm_num) (by positivity)
    · intro x
      have ht : 0 < (R x : ℝ) := by exact_mod_cast hu.trans_le (h₂ x)
      have hs : (Q : ℝ) ^ 3 ≤ R x := by exact_mod_cast hR x x.property
      simp only [A, Matrix.of_apply]
      rw [sum_coe_sort Y (fun y => ‖boundary Q r R x y‖)]
      let T := Y.filter fun y => edge (R x) (Q ^ 2) (x - y)
      have he : ∑ y ∈ T, ‖boundary Q r R x y‖ = ∑ y ∈ Y, ‖boundary Q r R x y‖ := by
        apply sum_subset (filter_subset _ _)
        intro y hy hn
        rw [boundary, ite_eq_right (fun h => hn (mem_filter.mpr ⟨hy, h⟩)), norm_zero]
      rw [← he]
      have hc : (T.card : ℝ) ≤ 6 * (Q : ℝ) ^ 2 := by exact_mod_cast edge_card Y x (R x) (Q ^ 2) hu
      refine (sum_le_card_nsmul _ _ (2 / (R x : ℝ)) (fun y hy => by
        rw [boundary, ite_eq_left (mem_filter.mp hy).2]; exact hb x y)).trans ?_
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by field_simp; linarith)
    · intro x y
      have hn : (1 : ℝ) ≤ R x := by exact_mod_cast hu.trans_le (h₂ x)
      have hp : 0 < (R x : ℝ) := by linarith
      rw [show A x y = boundary Q r R x y by rfl, boundary]
      split
      · rename_i hs
        have ht : ((x : ℤ) - y).natAbs ≤ 2 * R x := by have := hs.2; have := h₂ x; omega
        rw [average, Matrix.of_apply, ite_eq_left ht]
        refine (hb x y).trans ?_
        push_cast; field_simp; linarith
      · rw [norm_zero]
        exact mul_nonneg (by norm_num) (average_nonneg _ _ _ _ _)
  refine (windowNorm_mul X Y _ f).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  change ‖A‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  exact hA.trans (by field_simp; norm_num)

private lemma residual_norm {Q : ℕ} (hq : 0 < Q) (X Y : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ)
    (hR : ∀ x ∈ X, Q ^ 3 ≤ R x) (f : ℤ → ℂ) :
    windowNorm X (fun x => ∑ y ∈ Y, (loss Q r R x y - boundary Q r R x y) * f y) ≤
      60 * (2 / Q) * windowNorm Y f := by
  have hq' : 0 < (Q : ℝ) := by positivity
  apply scalar_profile X Y R f _ (fun x hx => (by positivity : 0 < Q ^ 3).trans_le (hR x hx))
    (by positivity)
  intro x hx
  have h₂ := (pow_le_pow_right₀ hq (by decide : 2 ≤ 3)).trans (hR x hx)
  have h₃ : (Q : ℝ) ^ 3 ≤ R x := by exact_mod_cast hR x hx
  have hp : 0 < (R x : ℝ) := (by positivity : 0 < (Q : ℝ) ^ 3).trans_le h₃
  rw [mul_sum]
  apply norm_sum_le_of_le
  intro y _
  rw [norm_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hnn : 0 ≤ profile (R x) (x - y) := by unfold profile; split <;> positivity
  unfold boundary
  split
  · rw [sub_self, norm_zero]; positivity
  · rename_i he
    rw [sub_zero, loss_norm]
    refine (far_error (by positivity : 0 < Q ^ 2) h₂ _ he).trans ?_
    apply mul_le_mul_of_nonneg_right _ hnn
    push_cast; field_simp; linarith

private lemma original_bound {Q : ℕ} (hq : 0 < Q) {D : ℝ} (hd : 1 ≤ D) (hd' : D ^ 32 = Q)
    (X : Finset ℤ) (r : ℤ → ℚ) (R : ℤ → ℕ) (f : ℤ →₀ ℂ)
    (hr : ∀ x ∈ X, InBand Q (r x)) (hR : ∀ x ∈ X, Q ^ 3 ≤ R x) :
    windowNorm X (original r R f) ≤ 5214 / D * windowNorm f.support f := by
  let H := lifted Q (spread Q f) r R f
  let B x := ∑ y ∈ f.support, boundary Q r R x y * f y
  let E x := ∑ y ∈ f.support, (loss Q r R x y - boundary Q r R x y) * f y
  have he : windowNorm X (original r R f) = windowNorm X (fun x => H x + (B x + E x)) := by
    apply windowNorm_congr
    intro x hx
    unfold original H B E
    rw [lifted_eq r R f x (hr x hx), ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    unfold loss
    ring
  have hf : 0 ≤ windowNorm f.support f := Real.sqrt_nonneg _
  have hp : 0 < D := by linarith
  have hw : (D ^ 4) ^ 8 ≤ (Q : ℝ) := by rw [← pow_mul, ← hd']
  have hH : windowNorm X H ≤ 5040 / D * windowNorm f.support f := by
    have h := lifted_bound hq (one_le_pow₀ hd) hw X (spread Q f) r R f hr (by
      intro x hx
      have ht := pow_le_pow_right₀ (show 1 ≤ Q from hq) (by decide : 1 ≤ 3)
      rw [pow_one] at ht
      exact ht.trans (hR x hx))
    rw [← Real.rpow_natCast_mul hp.le] at h
    norm_num at h
    exact h
  have hb : windowNorm X B ≤ 54 / D * windowNorm f.support f := by
    refine (boundary_norm hq X f.support r R hR f).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hp ?_) hf)
    rw [← sq_le_sq₀ hp.le (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    exact (pow_le_pow_right₀ hd (by decide : 2 ≤ 32)).trans_eq hd'
  have herr : windowNorm X E ≤ 60 * (2 / D) * windowNorm f.support f := by
    refine (residual_norm hq X f.support r R hR f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hp ?_) (by norm_num)) hf)
    simpa using (pow_le_pow_right₀ hd (by decide : 1 ≤ 32)).trans_eq hd'
  rw [he]
  exact (windowNorm_add X H (fun x => B x + E x)).trans ((add_le_add hH
    ((windowNorm_add X B E).trans (add_le_add hb herr))).trans_eq (by ring))

private lemma original_diff (r : ℤ → ℚ) (f : ℤ →₀ ℂ) (x : ℤ) (j : ℕ) :
    annulus f x (2 ^ j) (r x) = original r (fun _ => 2 ^ j) f x -
      original r (fun _ => 2 ^ (j + 1)) f x := by
  unfold annulus original
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [pow_succ', kernel, chirp, Int.cast_sub, cutoffTail, cutoffTail]
  dsimp only [hilb]
  split_ifs <;> first | omega | ring

private lemma original_interval (r : ℤ → ℚ) (f : ℤ →₀ ℂ) (x : ℤ) (l u : ℕ) (h : l ≤ u) :
    ∑ j ∈ Ico l u, annulus f x (2 ^ j) (r x) =
      original r (fun _ => 2 ^ l) f x - original r (fun _ => 2 ^ u) f x := by
  have ht := sum_Ico_sub (fun j => original r (fun _ => 2 ^ j) f x) h
  simp_rw [original_diff r f x]
  rw [sum_sub_distrib]
  rw [sum_sub_distrib] at ht
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg ht).trans (neg_sub _ _))

/-- `RationalBound` holds: at `Q = 2^i` the ℓ² bounds are summable in `i` for finitely
supported inputs on every finite output window. Each output may choose its own rational
with reduced denominator in `[Q, 2Q)` and its own interval `l ≤ j < u` with `l ≤ u` and
`2^l ≥ Q^100`. -/
lemma rational_bound : RationalBound := by
  let t := (2 : ℝ) ^ ((32 : ℕ) : ℝ)⁻¹
  have ht : 1 < t := Real.one_lt_rpow (by norm_num) (by positivity)
  have hpos : 0 < t := by linarith
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ t⁻¹) (inv_lt_one_of_one_lt₀ ht)
  refine ⟨_, hg.mul_left 10428, ?_⟩
  intro i X r l u f hr hR
  let Q := (2 : ℕ) ^ i
  let D := t ^ i
  have hq : 0 < Q := by unfold Q; positivity
  have hd : 1 ≤ D := one_le_pow₀ ht.le
  have hd' : D ^ 32 = Q := by
    unfold D Q t
    rw [pow_right_comm, Real.rpow_inv_natCast_pow (by norm_num) (by decide : 32 ≠ 0)]
    push_cast; rfl
  have hl (x : ℤ) (hx : x ∈ X) : Q ^ 3 ≤ 2 ^ l x :=
    (pow_le_pow_right₀ hq (by decide : 3 ≤ 100)).trans (hR x hx).1
  have hu (x : ℤ) (hx : x ∈ X) : Q ^ 3 ≤ 2 ^ u x :=
    (hl x hx).trans (pow_le_pow_right₀ (by norm_num) (hR x hx).2)
  let T (k : ℤ → ℕ) := original r (fun x => 2 ^ k x) f
  have he (x : ℤ) (hx : x ∈ X) : (∑ j ∈ Ico (l x) (u x), annulus f x (2 ^ j) (r x)) =
      T l x - T u x := original_interval r f x _ _ (hR x hx).2
  rw [windowNorm_congr X he]
  refine (windowNorm_sub X (T l) (T u)).trans ((add_le_add
    (original_bound hq hd hd' X r (fun x => 2 ^ l x) f hr hl)
    (original_bound hq hd hd' X r (fun x => 2 ^ u x) f hr hu)).trans_eq ?_)
  unfold D
  rw [inv_pow]; ring

end

end MathlibExt.Analysis.DiscreteQuadratic
