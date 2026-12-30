/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Energy

/-!
# Smoothing upper trees above a stopping cell

Freeze the phase at the tree's frequency and compare prefixes to a low-pass convolution
after modulation. The cutoff width times the time length of the stopping cell is at most one.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- Maximum of the absolute mass within one dyadic length of the center divided by
that length, from the whole period down to a single sample spacing. -/
def maximal {D : ℕ} (f : Point D → ℂ) (x : Point D) : ℝ := by
  classical
  exact (range (D + 7)).sup' (nonempty_range_iff.mpr (by omega)) fun l =>
    (width l : ℝ) * mass (univ.filter fun y => gap x y ≤ len l) fun y => ‖f y‖

/-- Synthesis coefficients with phase evaluated at the top frequency. -/
def frozen (a d : Tile → ℂ) (ν : ℤ) (t p : Tile) : ℂ :=
  d p * a p * phase p.l (ν * (t.b - p.b))

/-- Untruncated upper synthesis. -/
def full {D : ℕ} (a d : Tile → ℂ) (ν : ℤ) (t : Tile) (U : Finset Tile) : Point D → ℂ :=
  combine (frozen a d ν t) ν (upper t U)

/-- Frequency response used for the low-pass comparison. -/
private def response (r : ℕ) : ℤ → ℝ :=
  smooth (width r / 64) (fun i => if 8 * |i| ≤ 7 * (width r : ℤ) then 1 else 0) 2

/-- Kernel with frequency cutoff obtained by smoothing a symmetric interval twice. -/
private def kernel {D : ℕ} (r : ℕ) (x : Point D) : ℂ :=
  ∑ k ∈ Icc (-(width r : ℤ)) (width r : ℤ), (response r k : ℂ) * wave k x

/-- Convolution after modulation and remodulation. -/
private def lowPass {D : ℕ} (r : ℕ) (ξ : ℤ) (f : Point D → ℂ) (x : Point D) : ℂ :=
  (width (D + 6) : ℂ)⁻¹ * ∑ y, kernel r (x - y) * wave ξ (x - y) * f y

private theorem weak_maximal {D : ℕ} (f : Point D → ℂ) (A : Finset (Point D))
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ x ∈ A, b ≤ maximal f x) :
    (A.card : ℝ) * b ^ 2 ≤ 15 * ∑ x, ‖f x‖ ^ 2 := by
  have hex (x : Point D) : ∃ l ≤ D + 6, maximal f x =
      width l * mass (univ.filter fun y => gap x y ≤ len l) (fun y => ‖f y‖) := by
    obtain ⟨l, hl, he⟩ := exists_mem_eq_sup' (s := range (D + 7))
      (nonempty_range_iff.mpr (by omega)) (fun i => (width i : ℝ) *
        mass (univ.filter fun z => gap x z ≤ len i) (fun z => ‖f z‖))
    rw [mem_range] at hl
    exact ⟨l, by omega, he⟩
  choose l hl he using hex
  let U := fun x : Point D => univ.filter fun y => gap x y ≤ len (l x)
  have hn (x : Point D) : x ∈ U x := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp [gap, len, width]
  have hp (x : Point D) (hx : x ∈ A) : b ^ 2 * len (l x) ≤ 3 * mass (U x) (fun y => ‖f y‖ ^ 2) := by
    have hu : vol (U x) ≤ 3 * len (l x) := by
      convert vol_ball_le (hl x) x 1 using 1 <;> norm_num [U]
    have hc : mass (U x) (fun y => ‖f y‖) ^ 2 ≤ vol (U x) * mass (U x) (fun y => ‖f y‖ ^ 2) := by
      have hh := sum_mul_sq_le_sq_mul_sq (U x) (fun _ => (1 : ℝ)) (fun y => ‖f y‖)
      simp only [one_mul, one_pow] at hh
      rw [mass, mul_pow, vol, mass, mass]
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (len (D + 6)))).trans_eq (by ring)
    have he' : b * len (l x) ≤ mass (U x) (fun y => ‖f y‖) := by
      rw [len, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
      exact (h x hx).trans_eq (he x)
    have h0 : 0 ≤ mass (U x) (fun y => ‖f y‖ ^ 2) := by unfold mass len; positivity
    apply (mul_le_mul_iff_left₀ (show 0 < len (l x) by unfold len; positivity)).mp
    convert ((pow_le_pow_left₀ (by unfold len; positivity) he' 2).trans hc).trans
      (mul_le_mul_of_nonneg_right hu h0) using 1 <;> ring
  have ho := packing A l U (fun _ => len (D + 6) * b ^ 2) (fun y => 15 * ‖f y‖ ^ 2)
    (fun _ => by positivity) (fun i _ => ⟨i, hn i⟩) (by
      intro S hS i hi hs
      have hsub : S ⊆ univ.filter fun z => gap i z ≤ 2 * len (l i) := by
        intro j hj
        obtain ⟨hle, hnd⟩ := hs j hj
        obtain ⟨z, hi', hj'⟩ := not_disjoint_iff.mp hnd
        have hz := gap_triangle i z j
        rw [gap_comm z j] at hz
        exact mem_filter.mpr ⟨mem_univ _, by linarith [(mem_filter.mp hi').2,
          (mem_filter.mp hj').2, len_antitone hle]⟩
      have hvol : vol S ≤ 5 * len (l i) := by
        apply (vol_mono hsub).trans
        convert vol_ball_le (hl i) i 2 using 1
        norm_num
      have hloc := hp i (hS hi)
      calc
        _ = vol S * b ^ 2 := by simp only [vol, mass, sum_const, nsmul_eq_mul]; ring
        _ ≤ 5 * len (l i) * b ^ 2 := mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
        _ ≤ 5 * (3 * mass (U i) (fun y => ‖f y‖ ^ 2)) := by linarith
        _ = _ := by rw [mass, mass, ← mul_sum]; ring)
  rw [sum_const, nsmul_eq_mul, mass, ← mul_sum, mul_left_comm] at ho
  exact (mul_le_mul_iff_right₀ (show 0 < len (D + 6) by unfold len; positivity)).mp ho

private theorem sum_maximal {D : ℕ} (f : Point D → ℂ) (A : Finset (Point D)) :
    ∑ x ∈ A, maximal f x ≤ 8 * Real.sqrt A.card * Real.sqrt (∑ x, ‖f x‖ ^ 2) := by
  induction A using Finset.strongInduction with
  | H A ih =>
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨x, hx, hmin⟩ := exists_min_image A (maximal f) hA
  have hm : 0 ≤ maximal f x := by
    unfold maximal
    exact le_sup'_of_le _ (mem_range.mpr (by omega : 0 < D + 7)) (by unfold mass len; positivity)
  have hw := weak_maximal f A _ hm hmin
  let a := Real.sqrt A.card
  let b := Real.sqrt (A.erase x).card
  let c := Real.sqrt (∑ z, ‖f z‖ ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast card_le_card (erase_subset x A))
  have hd : (a - b) * (a + b) = 1 := by
    rw [mul_comm, ← sq_sub_sq, show a ^ 2 = A.card from Real.sq_sqrt (by positivity),
      show b ^ 2 = (A.erase x).card from Real.sq_sqrt (by positivity), sub_eq_iff_eq_add']
    exact_mod_cast (card_erase_add_one hx).symm
  have he : a * maximal f x ≤ 4 * c := by
    apply le_of_sq_le_sq _ (by unfold c; positivity)
    rw [mul_pow, mul_pow, show a ^ 2 = A.card from Real.sq_sqrt (by positivity),
      show c ^ 2 = ∑ z, ‖f z‖ ^ 2 from Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ ∑ z, ‖f z‖ ^ 2 by positivity]
  have hv : maximal f x ≤ 8 * (a - b) * c := by
    have h' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab)
    have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show a + b ≤ 2 * a by linarith) (sub_nonneg.mpr hab)) hm
    rw [hd, one_mul] at he'
    linarith
  rw [← add_sum_erase _ _ hx]
  apply le_trans (add_le_add hv (ih _ (erase_ssubset hx)))
  unfold a b c; exact le_of_eq (by ring)

/-- Localized estimate for the maximal average, with normalized counting measure. -/
theorem mass_maximal_le : ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} (f : Point D → ℂ) (A : Finset (Point D)),
    mass A (maximal f) ≤ C * Real.sqrt (mass A (fun _ => 1)) *
      Real.sqrt (mass univ (fun x => ‖f x‖ ^ 2)) := by
  refine ⟨8, by norm_num, ?_⟩
  intro D f A
  have hl : 0 ≤ len (D + 6) := by unfold len; positivity
  apply (mul_le_mul_of_nonneg_left (sum_maximal f A) hl).trans_eq
  rw [mass, sum_const, nsmul_eq_mul, mul_one, mass, Real.sqrt_mul hl, Real.sqrt_mul hl]
  linear_combination -8 * Real.sqrt A.card * Real.sqrt (∑ x, ‖f x‖ ^ 2) * Real.sq_sqrt hl

private theorem kernel_le {r : ℕ} (hr : 12 ≤ r) {D : ℕ} (x : Point D) :
    ‖kernel r x‖ ≤ (2049 ^ 2 * 3 : ℝ) * width r * weight r x 0 ^ 2 := by
  have hw : 4096 ≤ width r := Nat.pow_le_pow_right (n := 2) (by decide) hr
  have hi : Icc (-(width r : ℤ)) (width r : ℤ) = Ico (-(width r : ℤ)) (width r + 1 : ℤ) := by
    ext k; simp
  rw [kernel, hi]
  refine le_trans (smooth_sum_le (by omega : 0 < width r / 64) (by omega : width r ≤ _)
    (fun i => if 8 * |i| ≤ 7 * (width r : ℤ) then 1 else 0) 2 _ _ ?_ ?_ x) ?_
  · intro k; split <;> simp
  · intro k hk
    split at hk
    · rename_i h
      have := le_abs_self k
      have := neg_le_abs k
      norm_num only [Nat.cast_ofNat]; omega
    · exact (hk rfl).elim
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [mul_assoc (2049 ^ 2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show (Ico (-(width r : ℤ)) (width r + 1 : ℤ)).card ≤ 3 * width r by
      rw [Int.card_Ico]; omega)

private theorem lowPass_sum {ι : Type*} {D : ℕ} (r : ℕ) (ξ : ℤ) (x : Point D) (s : Finset ι)
    (a : ι → ℂ) (f : ι → Point D → ℂ) :
    lowPass r ξ (fun y => ∑ i ∈ s, a i * f i y) x = ∑ i ∈ s, a i * lowPass r ξ (f i) x := by
  simp only [lowPass, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

private theorem lowPass_wave {D r : ℕ} (hr : r ≤ D) (ξ n : ℤ) (x : Point D)
    (hn : |n - ξ| ≤ width D) :
    lowPass r ξ (wave n) x = if n - ξ ∈ Icc (-(width r : ℤ)) (width r : ℤ) then
      (response r (n - ξ) : ℂ) * wave n x else 0 := by
  let S := Icc (-(width r : ℤ)) (width r : ℤ)
  have he (k : ℤ) (y : Point D) : wave k (x - y) * wave ξ (x - y) =
      wave (k + ξ) x * star (wave (k + ξ) y) := by
    unfold wave
    rw [Complex.star_def, Int.cast_add, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← add_mul, mul_sub, sub_eq_add_neg]
  trans ∑ k ∈ S, (response r k : ℂ) * wave (k + ξ) x * pair (wave n) (D := D) (wave (k + ξ))
  · simp only [lowPass, kernel, pair, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
    rw [mul_assoc (response r k : ℂ), he, Complex.star_def]; ring
  · have hh (k : ℤ) (hk : k ∈ S) : |n - (k + ξ)| < width (D + 6) := by
      have ha : width r ≤ width D := Nat.pow_le_pow_right (by decide) hr
      have hd : 0 < width D := by unfold width; positivity
      have hD : width (D + 6) = width D * 64 := pow_add 2 D 6
      rw [mem_Icc] at hk
      rw [abs_le] at hn
      exact abs_lt.mpr (by omega)
    have hz (k : ℤ) (hk : k ∈ S) (hne : k ≠ n - ξ) :
        (response r k : ℂ) * wave (k + ξ) x * pair (wave n) (D := D) (wave (k + ξ)) = 0 := by
      rw [pair_wave _ _ _ (hh _ hk), ite_eq_right (by omega), mul_zero]
    split_ifs with hk
    · rw [sum_eq_single_of_mem (n - ξ) hk hz, pair_wave _ _ _ (hh _ hk), sub_add_cancel,
        ite_eq_left rfl, mul_one]
    · exact sum_eq_zero fun k h => hz k h (fun he' => hk (he' ▸ h))

private theorem maximal_at {D l : ℕ} (hl : l ≤ D + 6) (f : Point D → ℂ) (y : Point D) :
    width l * mass (univ.filter fun z => gap y z ≤ len l) (fun z => ‖f z‖) ≤ maximal f y := by
  unfold maximal
  exact le_sup' (fun i => (width i : ℝ) * mass (univ.filter fun z => gap y z ≤ len i)
    (fun z => ‖f z‖)) (mem_range.mpr (by omega : l < D + 7))

private theorem gap_one {D : ℕ} (x y : Point D) : gap x y ≤ 1 := by
  rw [gap, len, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (ZMod.natAbs_valMinAbs_le (x - y)).trans (Nat.div_le_self _ _)

private theorem maximal_all {D : ℕ} (f : Point D → ℂ) (y : Point D) :
    mass univ (fun z => ‖f z‖) ≤ maximal f y := by
  have h := maximal_at (by omega : 0 ≤ D + 6) f y
  have he : (univ.filter fun z => gap y z ≤ len 0) = univ :=
    filter_true_of_mem (fun z _ => by simpa [len, width] using gap_one y z)
  rw [he] at h
  simpa [width] using h

private theorem maximal_nonneg {D : ℕ} (f : Point D → ℂ) (y : Point D) : 0 ≤ maximal f y :=
  le_trans (mul_nonneg (by unfold len; positivity) (sum_nonneg (fun _ _ => norm_nonneg _)))
    (maximal_all f y)

private theorem weighted_maximal {D r : ℕ} (hr : r ≤ D + 6) (f : Point D → ℂ) (y : Point D) :
    mass univ (fun z => width r * weight r y z ^ 2 * ‖f z‖) ≤ 16 * maximal f y := by
  have hm := maximal_nonneg f y
  have hlen : 0 ≤ len (D + 6) := by unfold len; positivity
  induction r with
  | zero =>
    apply le_trans _ ((maximal_all f y).trans (by linarith : maximal f y ≤ 16 * maximal f y))
    apply mul_le_mul_of_nonneg_left _ hlen
    refine sum_le_sum fun z _ => ?_
    rw [show width 0 = 1 from rfl, Nat.cast_one, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (weight_mem 0 y z).1
      (weight_mem 0 y z).2)
  | succ r ih =>
    let l := r + 1 - 2
    have hw : (width (r + 1) : ℝ) = 2 * width r := by
      rw [width, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    have hl : width (r + 1) ≤ 4 * width l := by
      have h : width (r + 1) ≤ width (l + 2) :=
        Nat.pow_le_pow_right (by decide) (by unfold l; omega)
      rw [show width (l + 2) = width l * 4 from pow_add 2 l 2] at h
      omega
    have hball := maximal_at (show l ≤ D + 6 by unfold l; omega) f y
    let W := fun (i : ℕ) (z : Point D) => (width i : ℝ) * weight i y z ^ 2 * ‖f z‖
    apply le_trans _ (show 3 / 4 * mass univ (W r) + 4 * (width l * mass
      (univ.filter fun z => gap y z ≤ len l) (fun z => ‖f z‖)) ≤ 16 * maximal f y by
      have : mass univ (W r) ≤ 16 * maximal f y := ih (by omega)
      linarith)
    unfold mass
    rw [sum_filter, mul_left_comm (width l : ℝ) (len (D + 6)), mul_left_comm (4 : ℝ),
      mul_left_comm (3 / 4 : ℝ), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hlen
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have hz : 0 ≤ gap y z := by unfold gap len; positivity
    split_ifs with hb
    · apply le_add_of_nonneg_of_le (by unfold W; positivity)
      rw [← mul_assoc (4 : ℝ)]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (weight_mem _ _ _).1 (weight_mem _ _ _).2)).trans
          (by exact_mod_cast hl)) (norm_nonneg _)
    · simp only [mul_zero, add_zero, W, ← mul_assoc, weight, hw]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hu : 2 ≤ width r * gap y z := by
        have hl' : width (l + 1) = 2 * width l := pow_succ' 2 l
        have hm' : (width (l + 1) : ℝ) ≤ width r := by
          have hr' : 1 ≤ r := by
            by_contra! hr'
            have he : l = 0 := by unfold l; omega
            exact hb (by simpa [he, len, width] using gap_one y z)
          exact_mod_cast (show width (l + 1) ≤ width r from
            Nat.pow_le_pow_right (by decide) (by unfold l; omega))
        rw [hl', Nat.cast_mul, Nat.cast_ofNat] at hm'
        have ht : 1 < width l * gap y z := by
          have he := lt_of_not_ge hb
          rw [len, inv_lt_iff_one_lt_mul₀' (by positivity)] at he
          exact he
        nlinarith [mul_le_mul_of_nonneg_right hm' hz]
      rw [mul_assoc (2 : ℝ) (width r : ℝ)]
      have haux : 2 * (1 + 2 * (width r * gap y z))⁻¹ ^ 2 ≤
          (3 / 4 : ℝ) * (1 + width r * gap y z)⁻¹ ^ 2 := by
        generalize (width r : ℝ) * gap y z = u at hu ⊢
        field_simp
        nlinarith [sq_nonneg (u - 2)]
      convert mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg (width r)) using 1 <;> ring

private theorem conv_bound {D r : ℕ} (hr : 12 ≤ r) (ξ : ℤ) (f : Point D → ℂ) (x : Point D) :
    ‖lowPass r ξ f x‖ ≤ 2049 ^ 2 * 3 * mass univ (fun z => width r * weight r x z ^ 2 * ‖f z‖) := by
  rw [lowPass, norm_mul, norm_inv, Complex.norm_natCast, mass, mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [norm_mul, norm_mul, norm_wave, mul_one]
  have he : weight r (x - z) 0 = weight r x z := by simp [weight, gap]
  exact (mul_le_mul_of_nonneg_right (kernel_le hr (x - z)) (norm_nonneg _)).trans_eq
    (by rw [he]; ring)

/-- Smoothed values are controlled by the maximal average at any nearby point. -/
private theorem lowPass_le : ∃ C : ℝ, 0 < C ∧ ∀ {D r : ℕ}, 12 ≤ r → r ≤ D →
    ∀ (ξ : ℤ) (f : Point D → ℂ) (x y : Point D), gap x y ≤ len r →
      ‖lowPass r ξ f x‖ ≤ C * maximal f y := by
  refine ⟨2049 ^ 2 * 3 * (4 * 16), by positivity, ?_⟩
  intro D r hr hr' ξ f x y hxy
  apply le_trans (conv_bound hr ξ f x)
  rw [mul_assoc (2049 ^ 2 * 3 : ℝ), mul_assoc (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_maximal (by omega : r ≤ D + 6) f y)
    (by norm_num : (0 : ℝ) ≤ 4))
  rw [mass, mass, mul_left_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hw : weight r x z ≤ 2 * weight r y z := by
    have hg := gap_triangle y x z
    rw [gap_comm y x] at hg
    have hp : 0 ≤ gap x z := by unfold gap len; positivity
    have hp' : 0 ≤ gap y z := by unfold gap len; positivity
    rw [weight, weight, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    rw [len, ← one_div, le_div_iff₀ (by positivity)] at hxy
    nlinarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (width r)),
      mul_nonneg (Nat.cast_nonneg (width r)) hp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (weight_mem r x z).1 hw 2) (Nat.cast_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring)

private theorem lowPass_packet {D r : ℕ} (hr : 12 ≤ r) (hr' : r ≤ D) (ξ ν : ℤ)
    (p : Tile) (hl : 12 ≤ p.l) (hl' : p.l ≤ D) (hp : p.right ξ)
    (hfar : p.l ≤ r ∨ r + 3 ≤ p.l) (x : Point D) :
    lowPass r ξ (packet ν p) x = if p.l ≤ r then packet ν p x else 0 := by
  unfold packet
  rw [lowPass_sum r ξ x _ (atom ν p) (fun k => wave (p.b + k))]
  simp only [Tile.right] at hp
  have hw : width p.l ≤ width D := Nat.pow_le_pow_right (by decide) hl'
  have hW : 4096 ≤ width r := Nat.pow_le_pow_right (n := 2) (by decide) hr
  have hstep (k : ℕ) (hk : mask p.l k ≠ 0) :
      lowPass r ξ (wave (p.b + k)) x = if p.l ≤ r then wave (p.b + k) x else 0 := by
    have hs := mask_support hl hk
    rw [lowPass_wave hr' ξ _ x (abs_le.mpr (by omega))]
    by_cases h : p.l ≤ r
    · have hu : width p.l ≤ width r := Nat.pow_le_pow_right (by decide) h
      have he : response r (p.b + k - ξ) = 1 := by
        apply smooth_const (by omega : 0 < width r / 64)
        intro i hi hi'
        norm_num only [Nat.cast_ofNat] at hi
        apply ite_eq_left
        rw [abs_of_nonpos (by omega)]
        omega
      rw [ite_eq_left h, ite_eq_left (mem_Icc.mpr (by omega)), he, Complex.ofReal_one, one_mul]
    · have hu : width (r + 3) ≤ width p.l := Nat.pow_le_pow_right (by decide) (hfar.resolve_left h)
      rw [show width (r + 3) = width r * 8 from pow_add 2 r 3] at hu
      rw [ite_eq_right h, ite_eq_right (by rw [mem_Icc]; omega)]
  split_ifs with h
  · refine sum_congr rfl fun k _ => ?_
    by_cases hk : mask p.l k = 0
    · simp [atom, hk]
    · rw [hstep k hk, ite_eq_left h]
  · refine sum_eq_zero fun k _ => ?_
    by_cases hk : mask p.l k = 0
    · simp [atom, hk]
    · rw [hstep k hk, ite_eq_right h, mul_zero]

/-- A single level in a tree has uniformly bounded absolute synthesis. -/
private theorem scale_sum_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a : Tile → ℂ} {s : ℝ}, 0 < s → Size a U s →
    ∀ (ν : ℤ) (x : Point D) (l : ℕ) (V : Finset Tile), V ⊆ U → (∀ p ∈ V, p.l = l) →
      ∑ p ∈ V, ‖a p‖ * ‖packet ν p x‖ ≤ C * (1 + |(ν : ℝ)|) ^ 12 * s := by
  obtain ⟨A, hA, ha⟩ := packet_le
  obtain ⟨E, hE, he⟩ := sum_centers_le
  refine ⟨A * E, by positivity, ?_⟩
  intro B D τ U hU t ht a s hs hsize ν x l V hv hl
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · rw [sum_empty]; positivity
  have hl' : l ≤ D := (hl p₀ hp₀) ▸ (mem_tiles.mp (hU (hv hp₀))).1.2
  have hb (p : Tile) (hp : p ∈ V) : p.b = base τ l t.b := by
    obtain ⟨n, _, hn⟩ := (mem_tiles.mp (hU (hv hp))).2.2
    have hp' := (ht _ (hv hp)).2
    rw [← hl p hp]
    exact (base_eq (hn ▸ base_modEq τ p.l n) hp'.1 hp'.2).symm
  have hi : Set.InjOn Tile.j ↑V := by
    intro p hp r hr hj
    have hh := (hl p hp).trans (hl r hr).symm
    have hh' := (hb p hp).trans (hb r hr).symm
    cases p; cases r; simp_all only
  let K := A * (1 + |(ν : ℝ)|) ^ 12 * s
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∑ j ∈ range (width l), K * weight l x (center D l j) ^ 2 := by
      refine sum_le_sum_of_injOn Tile.j hi ?_ ?_ (fun j _ _ => mul_nonneg hK (sq_nonneg _))
      · intro j hj
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
        rw [mem_range, ← hl p hp]; exact (mem_tiles.mp (hU (hv hp))).2.1
      · intro p hp
        have hlp := (mem_tiles.mp (hU (hv hp))).1
        apply le_trans (mul_le_mul (coeff_le hU hs.le hsize (hv hp)) (ha ν p hlp.1 hlp.2 x)
          (norm_nonneg _) (by positivity))
        rw [← hl p hp]
        have hm := weight_mem p.l x (center D p.l p.j)
        have hw : Real.sqrt (len p.l) * Real.sqrt (width p.l) = 1 := by
          rw [len, Real.sqrt_inv, inv_mul_cancel₀ (by positivity)]
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hm.1 hm.2 (by decide : 2 ≤ 12)) hK)
        unfold K
        apply le_of_eq
        linear_combination A * (1 + |(ν : ℝ)|) ^ 12 * s * weight p.l x (center D p.l p.j) ^ 12 * hw
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (he (by omega : l ≤ D + 6) x) hK).trans_eq
        (by unfold K; ring)

private theorem lowPass_uniform : ∃ C : ℝ, 0 < C ∧ ∀ {D r : ℕ}, 12 ≤ r → r ≤ D →
    ∀ (ξ : ℤ) (f : Point D → ℂ) (x : Point D) {A : ℝ}, 0 ≤ A → (∀ y, ‖f y‖ ≤ A) →
      ‖lowPass r ξ f x‖ ≤ C * A := by
  obtain ⟨C, hC, hw⟩ := mass_weight_le
  refine ⟨2049 ^ 2 * 3 * C, by positivity, ?_⟩
  intro D r hr hr' ξ f x A hA hf
  apply le_trans (conv_bound hr ξ f x)
  rw [mul_assoc (2049 ^ 2 * 3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hle := hw (by omega : r ≤ D + 6) x
  calc
    _ ≤ width r * mass univ (fun y => weight r y x ^ 2) * A := by
      rw [mass, mass, mul_left_comm (width r : ℝ), mul_assoc (len (D + 6))]
      apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun y _ => ?_
      rw [show weight r x y = weight r y x by rw [weight, weight, gap_comm]]
      exact mul_le_mul_of_nonneg_left (hf y) (by positivity)
    _ ≤ width r * (C * len r) * A := by gcongr
    _ = _ := by rw [len]; field_simp

/-- The low-pass multiplier differs from the prefix only on a bounded number of levels. -/
private theorem prefix_error_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s : ℝ}, 0 < s → Size a U s → (∀ p ∈ U, ‖d p‖ ≤ 1) →
    ∀ (ν : ℤ) {r : ℕ}, 12 ≤ r → r ≤ D → ∀ x : Point D,
      ‖full a d ν t (U.filter fun p => p.l ≤ r) x - lowPass r t.b (full a d ν t U) x‖ ≤
        C * (1 + |(ν : ℝ)|) ^ 12 * s := by
  classical
  obtain ⟨C, hC, hscale⟩ := scale_sum_le
  obtain ⟨K, hK, huni⟩ := lowPass_uniform
  refine ⟨K * (2 * C), by positivity, ?_⟩
  intro B D τ U hU t ht a d s hs hsize hd ν r hr hr' x
  let V := upper t U
  let W := V.filter fun p => r < p.l ∧ p.l < r + 3
  let c := frozen a d ν t
  have hV : V ⊆ U := filter_subset _ _
  have hW : W ⊆ U := (filter_subset _ _).trans hV
  have he : full a d ν t (U.filter fun p => p.l ≤ r) x - lowPass r t.b (full a d ν t U) x =
      -lowPass r t.b (combine c ν W) x := by
    have heq : upper t (U.filter fun p => p.l ≤ r) = V.filter fun p => p.l ≤ r := by
      ext p; simp [upper, V, and_assoc, and_comm]
    unfold full
    rw [heq]
    change combine c ν _ x - lowPass r t.b (combine c ν V) x = _
    unfold combine
    rw [lowPass_sum _ _ _ _ c (packet ν), lowPass_sum _ _ _ _ c (packet ν),
      sum_filter, show W = _ from rfl, sum_filter, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    by_cases hn : r < p.l ∧ p.l < r + 3
    · rw [ite_eq_right (not_le.mpr hn.1), ite_eq_left hn, zero_sub]
    have hl := (mem_tiles.mp (hU (hV hp))).1
    rw [ite_eq_right hn, lowPass_packet hr hr' _ _ _ hl.1 hl.2 (mem_filter.mp hp).2 (by omega)]
    split <;> simp
  rw [he, norm_neg]
  let A := C * (1 + |(ν : ℝ)|) ^ 12 * s
  apply le_trans _ (le_of_eq (show K * (2 * A) = _ by unfold A; ring))
  apply huni hr hr' t.b _ _ (by unfold A; positivity)
  intro y
  have hpt : ‖combine c ν W y‖ ≤ ∑ p ∈ W, ‖a p‖ * ‖packet ν p y‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    simp only [c, frozen, norm_mul, norm_phase, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hd p (hW hp)))
      (norm_nonneg _)
  let L := Ico (r + 1) (r + 3)
  have hL : ∀ p ∈ W, p.l ∈ L := fun p hp => mem_Ico.mpr (mem_filter.mp hp).2
  apply hpt.trans
  rw [← sum_fiberwise_of_maps_to hL]
  apply le_trans (sum_le_card_nsmul L _ A ?_)
  · rw [nsmul_eq_mul, show L.card = 2 by unfold L; rw [Nat.card_Ico]; omega]; norm_num
  · exact fun l _ => hscale hU t ht hs hsize ν y l _ ((filter_subset _ _).trans hW)
      (fun p hp => (mem_filter.mp hp).2)

/-- Freezing the phase costs one extra power of the Fourier mode. -/
private theorem freeze_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s : ℝ}, 0 < s → Size a U s → (∀ p ∈ U, ‖d p‖ ≤ 1) →
    ∀ (ν : ℤ) (m : Point D → ℤ) (x : Point D), ∃ V : Finset Tile,
      (∀ p, p ∈ V ↔ p ∈ upper t U ∧ p.right (m x)) ∧
      ‖model a d ν m (upper t U) x - combine (frozen a d ν t) ν V x‖ ≤
        C * (1 + |(ν : ℝ)|) ^ 13 * s := by
  classical
  obtain ⟨C, hC, hscale⟩ := scale_sum_le
  refine ⟨4 * Real.pi * C, by positivity, ?_⟩
  intro B D τ U hU t ht a d s hs hsize hd ν m x
  let V := (upper t U).filter fun p => p.right (m x)
  have hv : V ⊆ U := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨V, fun p => mem_filter, ?_⟩
  let Δ := |((m x - t.b : ℤ) : ℝ)|
  let K := 2 * Real.pi * |(ν : ℝ)| * Δ
  let A := C * (1 + |(ν : ℝ)|) ^ 12 * s
  have hk : 0 ≤ K := by unfold K Δ; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  let E := fun p : Tile => d p * a p *
    (phase p.l (ν * (m x - p.b)) - phase p.l (ν * (t.b - p.b))) * packet ν p x
  have he : model a d ν m (upper t U) x - combine (frozen a d ν t) ν V x = ∑ p ∈ V, E p := by
    unfold model term combine frozen
    rw [← sum_filter, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by unfold E; ring
  rw [he]
  rcases V.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, norm_zero]; positivity
  let L := V.image Tile.l
  obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image V Tile.l h
  have hΔ : Δ ≤ width p₀.l := by
    obtain ⟨hp, hm⟩ := mem_filter.mp hp₀
    have htop := (mem_filter.mp hp).2
    simp only [Tile.right] at htop hm
    unfold Δ
    rw [← Int.cast_abs]
    exact_mod_cast (show |m x - t.b| ≤ (width p₀.l : ℤ) from abs_le.mpr (by omega))
  have hsum : ∑ l ∈ L, len l ≤ 2 * len p₀.l := by
    apply sum_len_le
    intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
    exact hmin p hp
  calc
    _ ≤ ∑ p ∈ V, ‖E p‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ L, (K * A) * len l := by
      rw [← sum_fiberwise_of_maps_to (s := V) (t := L) (g := Tile.l)
        (fun p hp => mem_image_of_mem Tile.l hp) (fun p => ‖E p‖)]
      refine sum_le_sum fun l _ => ?_
      have hl := hscale hU t ht hs hsize ν x l (V.filter fun p => p.l = l)
        ((filter_subset _ _).trans hv) (fun p hp => (mem_filter.mp hp).2)
      rw [mul_right_comm K A]
      apply le_trans _ (mul_le_mul_of_nonneg_left hl (mul_nonneg hk (by unfold len; positivity)))
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hdp := hd p (hv (mem_filter.mp hp).1)
      rw [← (mem_filter.mp hp).2]
      have he' := phase_sub_le p.l (ν * (m x - p.b)) (ν * (t.b - p.b))
      rw [← mul_sub, sub_sub_sub_cancel_right, Int.cast_mul, abs_mul] at he'
      unfold E
      rw [norm_mul, norm_mul, norm_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right hdp (norm_nonneg _)) he' (norm_nonneg _) (by positivity))
        (norm_nonneg _))
      unfold K Δ len
      apply le_of_eq; ring
    _ ≤ _ := by
      rw [← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hk ha))
      have hlen : Δ * len p₀.l ≤ 1 := by
        rw [len, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]; exact hΔ
      calc
        _ = 4 * Real.pi * A * (|(ν : ℝ)| * (Δ * len p₀.l)) := by unfold K; ring
        _ ≤ 4 * Real.pi * A * (1 + |(ν : ℝ)|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (mul_le_of_le_one_right (abs_nonneg _) hlen).trans
            (le_add_of_nonneg_left zero_le_one)
        _ = _ := by unfold A; ring

private theorem right_in_tree {B D : ℕ} {τ : ℤ} {U : Finset Tile} (hU : U ⊆ tiles B D τ)
    {t : Tile} (ht : ∀ p ∈ U, p.below t) {p r : Tile} (hp : p ∈ U) (hr : r ∈ U)
    {n : ℤ} (hn : p.right n) (hl : p.l < r.l) : r.right n ↔ r.right t.b :=
  (nested (hU hp) (hU hr) hl (ht p hp).2 (ht r hr).2 (Tile.right_contains hn)).2

private theorem selected_suffix {B D : ℕ} {τ : ℤ} {U : Finset Tile} (hU : U ⊆ tiles B D τ)
    {t : Tile} (ht : ∀ p ∈ U, p.below t) (n : ℤ) {V : Finset Tile}
    (hV : ∀ p, p ∈ V ↔ p ∈ upper t U ∧ p.right n) (hne : V.Nonempty) :
    ∃ r : ℕ, 12 ≤ r ∧ r ≤ D ∧ V = (upper t U).filter fun p => r ≤ p.l := by
  classical
  obtain ⟨p, hp, hmin⟩ := exists_min_image V Tile.l hne
  obtain ⟨hpu, hpn⟩ := (hV p).mp hp
  have hpU := (mem_filter.mp hpu).1
  obtain ⟨h₁, h₂⟩ := (mem_tiles.mp (hU hpU)).1
  refine ⟨p.l, h₁, h₂, ?_⟩
  ext q
  refine ⟨fun h => mem_filter.mpr ⟨((hV q).mp h).1, hmin _ h⟩, ?_⟩
  intro hq
  obtain ⟨hqu, hl⟩ := mem_filter.mp hq
  obtain ⟨hqU, hqt⟩ := mem_filter.mp hqu
  refine (hV q).mpr ⟨hqu, ?_⟩
  rcases hl.eq_or_lt with he | he
  · have hb := same_base (hU hpU) (hU hqU) he (ht _ hpU).2 (ht _ hqU).2
    unfold Tile.right at *
    rwa [← hb, ← he]
  · exact (right_in_tree hU ht hpU hqU hpn he).mpr hqt

private theorem prefix_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s : ℝ}, 0 < s → Size a U s → (∀ p ∈ U, ‖d p‖ ≤ 1) →
    ∀ (ν : ℤ) (l : ℕ) (x y : Point D), gap x y ≤ len l → ∀ r : ℕ, r ≤ l →
    ‖full a d ν t (U.filter fun p => p.l ≤ r) x‖ ≤
      C * ((1 + |(ν : ℝ)|) ^ 13 * s + maximal (full a d ν t U) y) := by
  obtain ⟨C, hc, he⟩ := prefix_error_le
  obtain ⟨E, hE, hk⟩ := lowPass_le
  refine ⟨C + E, by positivity, ?_⟩
  intro B D τ U hU t ht a d s hs hsize hd ν l x y hxy r hr
  have hm := maximal_nonneg (full a d ν t U) y
  let q := min r D
  have hq : q ≤ D := min_le_right _ _
  have heq : (U.filter fun p => p.l ≤ r) = U.filter fun p => p.l ≤ q := by
    ext p; simp only [mem_filter, q, le_min_iff]
    exact ⟨fun hh => ⟨hh.1, hh.2, (mem_tiles.mp (hU hh.1)).1.2⟩, fun hh => ⟨hh.1, hh.2.1⟩⟩
  rw [heq]
  by_cases hmin : 12 ≤ q
  · have hxy' : gap x y ≤ len q := hxy.trans (by
      have hw : width q ≤ width l := Nat.pow_le_pow_right (by decide) ((min_le_left _ _).trans hr)
      unfold len
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hw))
    have h₁ := he hU t ht hs hsize hd ν hmin hq x
    have h₂ := hk hmin hq t.b (full a d ν t U) x y hxy'
    apply (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans _)
    rw [pow_succ (1 + |(ν : ℝ)|) 12]
    have hA : 0 ≤ C * (1 + |(ν : ℝ)|) ^ 12 * s := by positivity
    nlinarith [mul_nonneg hA (abs_nonneg (ν : ℝ)), mul_nonneg hc.le hm,
      show 0 ≤ E * ((1 + |(ν : ℝ)|) ^ 12 * (1 + |(ν : ℝ)|) * s) by positivity]
  · have hzero : (U.filter fun p => p.l ≤ q) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      have hh := mem_filter.mp hp
      exact hmin ((mem_tiles.mp (hU hh.1)).1.1.trans hh.2)
    rw [hzero, show full a d ν t ∅ x = 0 by simp [full, combine, upper], norm_zero]; positivity

/-- For a tree of size at most `s > 0` with multipliers of modulus at most one, sum the
terms of time length at least `4 * len l` at `x`. For any `y` within `len l` of `x`, the
modulus is bounded by a constant times `s (1 + |ν|)^13` plus the maximal average of the
untruncated upper synthesis at `y`, with the same constant. -/
theorem long_terms_le : ∃ C : ℝ, 0 < C ∧ ∀ {B D : ℕ} {τ : ℤ} {U : Finset Tile},
    U ⊆ tiles B D τ → ∀ t : Tile, (∀ p ∈ U, p.below t) →
    ∀ {a d : Tile → ℂ} {s : ℝ}, 0 < s → Size a U s → (∀ p ∈ U, ‖d p‖ ≤ 1) →
    ∀ (ν : ℤ) (m : Point D → ℤ) (l : ℕ) (x y : Point D), gap x y ≤ len l →
      ‖model a d ν m (U.filter fun p => p.l + 2 ≤ l) x‖ ≤
        C * ((1 + |(ν : ℝ)|) ^ 13 * s + maximal (full a d ν t U) y) := by
  classical
  obtain ⟨C, hc, hscale⟩ := scale_sum_le
  obtain ⟨E, he, hfreeze⟩ := freeze_le
  obtain ⟨K, hk, hprefix⟩ := prefix_le
  refine ⟨C + E + 2 * K, by positivity, ?_⟩
  intro B D τ U hU t ht a d s hs hsize hd ν m l x y hxy
  let W := U.filter fun p => p.l + 2 ≤ l
  have hw : W ⊆ U := filter_subset _ _
  have hsize' : Size a W s := fun v => le_trans (by
    unfold upperEnergy
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hw) (fun _ _ _ => sq_nonneg _))
      (hsize v)
  let A := (1 + |(ν : ℝ)|) ^ 13 * s + maximal (full a d ν t U) y
  have hm := maximal_nonneg (full a d ν t U) y
  have hA : 0 ≤ A := by unfold A; positivity
  let L := W.filter fun p => ¬p.right t.b ∧ p.right (m x)
  have hL : L ⊆ U := (filter_subset _ _).trans hw
  have hlow : ‖model a d ν m W x - model a d ν m (upper t W) x‖ ≤ C * A := by
    have heq : model a d ν m W x - model a d ν m (upper t W) x =
        ∑ p ∈ L, term a d ν (m x) p x := by
      unfold model upper L
      simp only [sum_filter]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases hu : p.right t.b
      · simp [hu]
      · by_cases hn : p.right (m x) <;> simp [hu, term, hn]
    rw [heq]
    rcases L.eq_empty_or_nonempty with hnil | ⟨p, hp⟩
    · rw [hnil, sum_empty, norm_zero]; positivity
    have hlev (q : Tile) (hq : q ∈ L) : q.l = p.l := by
      obtain ⟨hp₁, hp₂⟩ := (mem_filter.mp hp).2
      obtain ⟨hq₁, hq₂⟩ := (mem_filter.mp hq).2
      exact le_antisymm (le_of_not_gt fun hlt => hq₁
        ((right_in_tree hU ht (hL hp) (hL hq) hp₂ hlt).mp hq₂)) (le_of_not_gt fun hlt =>
          hp₁ ((right_in_tree hU ht (hL hq) (hL hp) hq₂ hlt).mp hp₂))
    apply (norm_sum_le _ _).trans
    apply le_trans _ ((hscale hU t ht hs hsize ν x p.l L hL hlev).trans ?_)
    · refine sum_le_sum fun q hq => ?_
      rw [term, ite_eq_left (mem_filter.mp hq).2.2, norm_mul, norm_mul, norm_mul,
        norm_phase, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hd q (hL hq)))
        (norm_nonneg _)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by decide : 12 ≤ 13))
          hs.le).trans (le_add_of_nonneg_right hm)) hc.le
  obtain ⟨V, hv, herr⟩ := hfreeze (hw.trans hU) t (fun p hp => ht p (hw hp)) hs hsize'
    (fun p hp => hd p (hw hp)) ν m x
  have hupper : ‖combine (frozen a d ν t) ν V x‖ ≤ 2 * K * A := by
    rcases V.eq_empty_or_nonempty with hnil | hne
    · simp only [hnil, combine, sum_empty, norm_zero]; positivity
    obtain ⟨r, hr, _, hV⟩ := selected_suffix (hw.trans hU) (t := t)
      (fun p hp => ht p (hw hp)) _ hv hne
    obtain ⟨p, hp⟩ := hne
    rw [hV, mem_filter, upper, mem_filter] at hp
    have hpl := (mem_filter.mp hp.1.1).2
    have hr' : r ≤ l - 2 := by omega
    have heq : combine (frozen a d ν t) ν V x =
        full a d ν t (U.filter fun q => q.l ≤ l - 2) x -
        full a d ν t (U.filter fun q => q.l ≤ r - 1) x := by
      unfold full combine
      rw [hV, upper, upper, upper, filter_filter, filter_filter, filter_filter, filter_filter,
        sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : q.right t.b
      · simp only [hq, true_and, and_true]
        split_ifs <;> simp_all only [sub_self, sub_zero] <;> omega
      · simp [hq]
    rw [heq, mul_assoc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (hprefix hU t ht hs hsize hd ν l x y hxy (l - 2) (by omega))
      (hprefix hU t ht hs hsize hd ν l x y hxy (r - 1) (by omega)))
  have herr' : ‖model a d ν m (upper t W) x - combine (frozen a d ν t) ν V x‖ ≤ E * A :=
    herr.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) he.le)
  rw [add_mul, add_mul, add_assoc]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hlow
    ((norm_le_norm_sub_add _ _).trans (add_le_add herr' hupper)))

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
