/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Inverse

/-! # Monomial weights and approximation near rational frequencies -/

@[expose] public noncomputable section

open Filter Finset

namespace PolynomialAverages

variable (a : Poly)

def mass (n y : ℕ) : ℝ :=
  min 1 (((y : ℝ) / a.height n) ^ (a.P.natDegree : ℝ)⁻¹)

def weight (n q : ℕ) : Kernel :=
  ∑ j ∈ range (a.height n), Finsupp.single j (mass a n ((j + 1) * q) - mass a n (j * q))

def dilation (w : Kernel) (q : ℕ) : Kernel := w.sum fun i c => Finsupp.single (q * i) c

theorem weight_apply (n q j : ℕ) : weight a n q j = mass a n ((j + 1) * q) - mass a n (j * q) := by
  by_cases hj : j < a.height n
  · simp [weight, Finsupp.single_apply, hj]
  have hz : weight a n q j = 0 := by
    simp [weight, Finsupp.single_apply, hj]
  rw [hz]
  by_cases hzero : q = 0 ∨ a.height n = 0
  · rcases hzero with h | h <;> simp [mass, h]
  push Not at hzero
  have hm (k : ℕ) (hk : j ≤ k) : mass a n (k * q) = 1 := by
    have h : a.height n ≤ k * q :=
      (le_of_not_gt hj).trans (hk.trans (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hzero.1)))
    apply min_eq_left
    refine Real.one_le_rpow ?_ (by positivity)
    rw [one_le_div (by exact_mod_cast Nat.pos_of_ne_zero hzero.2 : 0 < (a.height n : ℝ))]
    exact_mod_cast h
  rw [hm _ (by omega), hm _ le_rfl, sub_self]

theorem weight_mass (n q b : ℕ) :
    ∑ j ∈ range b, weight a n q j = mass a n (b * q) := by
  have hd := a.deg
  simp only [weight_apply]
  rw [sum_range_sub (fun j => mass a n (j * q))]
  simp [mass, Real.zero_rpow (by positivity : (a.P.natDegree : ℝ)⁻¹ ≠ 0)]

theorem weight_anti (n q : ℕ) :
    Antitone (weight a n q) ∧ ∀ j, 0 ≤ weight a n q j := by
  let d := (a.P.natDegree : ℝ)⁻¹
  have hd : d ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast a.deg)
  have hd₀ : 0 ≤ d := by unfold d; positivity
  let x (j : ℕ) := ((j * q : ℕ) : ℝ) / a.height n
  have hx (j : ℕ) : 0 ≤ x j := by unfold x; positivity
  constructor
  · apply antitone_nat_of_succ_le
    intro j
    have h := (Real.concaveOn_rpow hd₀ hd).2 (show x j ∈ Set.Ici (0 : ℝ) from hx j)
      (show x (j + 1 + 1) ∈ Set.Ici (0 : ℝ) from hx _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have he : (1 / 2 : ℝ) * x j + 1 / 2 * x (j + 1 + 1) = x (j + 1) := by
      unfold x
      push_cast
      ring
    simp only [smul_eq_mul, he] at h
    rw [weight_apply, weight_apply]
    change min 1 (x (j + 1 + 1) ^ d) - min 1 (x (j + 1) ^ d) ≤
      min 1 (x (j + 1) ^ d) - min 1 (x j ^ d)
    rcases le_total 1 (x (j + 1) ^ d) with h1 | h1
    · rw [min_eq_left h1]
      linarith [min_le_left 1 (x (j + 1 + 1) ^ d), min_le_left 1 (x j ^ d)]
    · rw [min_eq_right h1]
      linarith [min_le_right 1 (x (j + 1 + 1) ^ d), min_le_right 1 (x j ^ d)]
  · intro j
    rw [weight_apply]
    apply sub_nonneg.mpr
    unfold mass
    exact min_le_min le_rfl (Real.rpow_le_rpow (hx j)
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right q (Nat.le_succ j))
        (by positivity)) hd₀)

theorem group_mass (n q b : ℕ) :
    weight a n q b = ∑ j ∈ Ico (b * q) ((b + 1) * q), weight a n 1 j := by
  rw [sum_Ico_eq_sub _ (Nat.mul_le_mul_right q (Nat.le_succ b)), weight_mass, weight_mass,
    mul_one, mul_one, weight_apply]

theorem height_pos {n : ℕ} (hn : 0 < n) : 0 < a.height n :=
  Nat.mul_pos (Int.natAbs_pos.mpr a.leading_pos.ne') (pow_pos hn _)

theorem weight_total {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    ∑ j ∈ range (a.height n), weight a n q j = 1 := by
  rw [weight_mass, mass, min_eq_left]
  apply Real.one_le_rpow _ (by positivity)
  rw [one_le_div (by exact_mod_cast height_pos a hn : (0 : ℝ) < a.height n)]
  exact_mod_cast Nat.le_mul_of_pos_right (a.height n) hq

theorem orbit_weight {X : Type*} (n q : ℕ) (T : X → X) (f : X → ℝ) (x : X) :
    orbit (weight a n q) T f x = ∑ j ∈ range (a.height n), weight a n q j * f (T^[j] x) := by
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  intro j hj
  by_contra h
  exact (Finsupp.mem_support_iff.mp hj) (by simp [weight, Finsupp.single_apply, h])

theorem weight_zero {n q j : ℕ} (hj : a.height n ≤ j) : weight a n q j = 0 := by
  simp [weight, Finsupp.single_apply, not_lt.mpr hj]

theorem symbol_weight {n q N : ℕ} (hN : a.height n ≤ N) (u : ℝ) :
    symbol (weight a n q) u = ∑ j ∈ range N, (weight a n q j : ℂ) * phase (j * u) := by
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  intro j hj
  rw [mem_range]
  exact lt_of_not_ge fun h => Finsupp.mem_support_iff.mp hj (weight_zero a (hN.trans h))

private theorem tail_sum (w : ℕ → ℝ) (hw : Antitone w) (hw₀ : ∀ j, 0 ≤ w j)
    (u : ℝ) (m n : ℕ) :
    ‖∑ j ∈ range n, (w (m + j) : ℂ) * phase ((↑(m + j) : ℝ) * u)‖ * gap u ≤ w m := by
  let v j := w (m + j)
  let g (j : ℕ) := phase ((↑(m + j) : ℝ) * u)
  have hg (k : ℕ) : ‖∑ j ∈ range k, g j‖ * gap u ≤ 1 := by
    simp only [g, Nat.cast_add, add_mul, phase_add, ← mul_sum, norm_mul, phase_norm, one_mul]
    exact linear_sum _ _
  have hv (j : ℕ) : 0 ≤ v j - v (j + 1) := sub_nonneg.mpr (hw (Nat.add_le_add_left
    (Nat.le_succ j) m))
  have hgap : 0 ≤ gap u := abs_nonneg _
  change ‖∑ j ∈ range n, v j • g j‖ * gap u ≤ _
  rw [sum_range_by_parts]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hgap).trans
  rw [add_mul]
  apply le_trans (b := v (n - 1) + ∑ j ∈ range (n - 1), (v j - v (j + 1)))
  · apply add_le_add
    · rw [norm_smul, Real.norm_of_nonneg (hw₀ _), mul_assoc]
      exact mul_le_of_le_one_right (hw₀ _) (hg n)
    · apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hgap).trans
      rw [sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (hv j), mul_assoc]
      exact mul_le_of_le_one_right (hv j) (hg _)
  · rw [sum_range_sub', add_sub_cancel]
    simp [v]

theorem fourier_decay : ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ), 0 < n → 0 < q → ∀ u : ℝ,
    ‖symbol (weight a n q) u‖ *
      ((a.height n * gap u / q) ^ (a.P.natDegree : ℝ)⁻¹) ≤ C := by
  refine ⟨4, by norm_num, fun n q hn hq u => ?_⟩
  have hH : (0 : ℝ) < a.height n := by exact_mod_cast height_pos a hn
  have hd := a.deg
  let d := (a.P.natDegree : ℝ)⁻¹
  have hd₀ : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hg : 0 ≤ gap u := abs_nonneg _
  rcases hg.eq_or_lt with hz | hg'
  · simp [← hz, Real.zero_rpow (by positivity : (a.P.natDegree : ℝ)⁻¹ ≠ 0)]
  let m := ⌈1 / gap u⌉₊
  have hm : 1 ≤ m * gap u := (div_le_iff₀ hg').mp (Nat.le_ceil _)
  have hm' : m * gap u ≤ 2 := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / gap u))
    have h := mul_lt_mul_of_pos_right hc hg'
    rw [add_mul, div_mul_cancel₀ _ hg'.ne', one_mul] at h
    have hh : gap u ≤ 1 / 2 := abs_sub_round _
    unfold m
    linarith
  let w := weight a n q
  obtain ⟨hw, hw₀⟩ := weight_anti a n q
  have hmw : m * w m ≤ mass a n (m * q) := by
    rw [← weight_mass]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range m) (f := fun _ => w m) (g := w) fun j hj => hw (mem_range.mp hj).le)
  have hbound : ‖symbol w u‖ ≤ 2 * mass a n (m * q) := by
    rw [symbol_weight a (Nat.le_add_left (a.height n) m), sum_range_add, two_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [← weight_mass]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ _), phase_norm, mul_one]
    · have ht := tail_sum w hw hw₀ u m (a.height n)
      apply le_trans _ hmw
      apply le_of_mul_le_mul_right _ hg'
      rw [mul_right_comm]
      exact ht.trans (le_mul_of_one_le_left (hw₀ _) hm)
  let z := (a.height n : ℝ) * gap u / q
  have hz : 0 ≤ z := by unfold z; positivity
  refine (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hz d)).trans ?_
  have ht : mass a n (m * q) ≤ ((m : ℝ) * q / a.height n) ^ d := by
    rw [mass, Nat.cast_mul]; exact min_le_right _ _
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hz d)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [← Real.mul_rpow (by positivity) hz]
  have he : m * (q : ℝ) / a.height n * z = m * gap u := by unfold z; field_simp
  rw [he]
  have hh := Real.rpow_le_rpow_of_exponent_le hm hd₁
  rw [Real.rpow_one] at hh
  linarith

private theorem empirical_range {n : ℕ} (hn : 0 < n) (y : ℕ) :
    (range n).filter (fun j => a.height j < y) = range ⌈n * mass a n y⌉₊ := by
  have hH : (0 : ℝ) < a.height n := by exact_mod_cast height_pos a hn
  have h : (range n).filter (fun j => a.height j < y) = range ⌈n * mass a n y⌉₊ := by
    ext j
    rw [mem_filter, mem_range, mem_range, Nat.lt_ceil, mass,
      mul_min_of_nonneg _ _ (by positivity), mul_one, lt_min_iff, Nat.cast_lt]
    apply and_congr_right
    intro _
    rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (by positivity)
      a.deg.ne', mul_pow,
      Real.rpow_inv_natCast_pow (by positivity) a.deg.ne', ← mul_div_assoc, lt_div_iff₀ hH]
    have he : (j : ℝ) ^ a.P.natDegree * a.height n = (n : ℝ) ^ a.P.natDegree * a.height j := by
      unfold Poly.height
      push_cast
      ring
    rw [he, mul_lt_mul_iff_right₀ (by positivity)]
    exact Nat.cast_lt.symm
  exact h

private theorem complete_norm (r : ℚ) : ‖a.complete r.den r‖ ≤ 1 := by
  rw [Poly.complete, symbol_poly, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀
    (by exact_mod_cast r.den_pos : 0 < (r.den : ℝ)), mul_one]
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

private theorem periodic_error (r : ℚ) (n : ℕ) :
    ‖(∑ j ∈ range n, phase (a.seq j * (r : ℝ))) - (n : ℂ) * a.complete r.den r‖ ≤
      2 * r.den := by
  let f (j : ℕ) := phase (a.seq j * (r : ℝ))
  have he (m : ℕ) (hd : r.den ∣ m) :
      ∑ j ∈ range m, f j = (m : ℂ) * a.complete r.den r := by
    rcases m.eq_zero_or_pos with h | h
    · simp [h]
    rw [← complete_eq a r h hd, Poly.complete, symbol_poly, mul_inv_cancel_left₀
      (by exact_mod_cast h.ne')]
  let m := r.den * (n / r.den)
  have hm : m ≤ n := Nat.mul_div_le _ _
  change ‖∑ j ∈ range n, f j - (n : ℂ) * _‖ ≤ _
  rw [← sum_range_add_sum_Ico f hm, he _ (dvd_mul_right _ _)]
  have hi : ((n - m : ℕ) : ℝ) ≤ r.den := by
    have : n - m = n % r.den := by have := Nat.mod_add_div n r.den; unfold m; omega
    exact_mod_cast this.trans_le (Nat.mod_lt _ r.den_pos).le
  rw [show (m : ℂ) * a.complete r.den r + ∑ j ∈ Ico m n, f j - n * a.complete r.den r =
      (∑ j ∈ Ico m n, f j) - ((n - m : ℕ) : ℂ) * a.complete r.den r by
        rw [Nat.cast_sub hm]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, two_mul]
  apply add_le_add
  · exact (norm_sum_le _ _).trans (by simpa [f, phase_norm] using hi)
  · exact (mul_le_of_le_one_right (by positivity) (complete_norm a r)).trans hi

private theorem cumulative_error {n : ℕ} (hn : 0 < n) (r : ℚ) (b : ℕ) :
    ‖(∑ j ∈ (range n).filter fun j => a.height j < b, phase (a.seq j * (r : ℝ))) -
      ((n : ℂ) * a.complete r.den r) * mass a n b‖ ≤ 3 * r.den := by
  rw [empirical_range a hn]
  let x := n * mass a n b
  have hx : 0 ≤ x := by unfold x mass; positivity
  have h₁ : ‖((⌈x⌉₊ : ℕ) : ℂ) - (x : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil x))]
    linarith [Nat.ceil_lt_add_one hx]
  rw [show (n : ℂ) * a.complete r.den r * mass a n b = (x : ℂ) * a.complete r.den r by
    simp only [x, Complex.ofReal_mul, Complex.ofReal_natCast]; ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((⌈x⌉₊ : ℕ) * a.complete r.den r) _).trans ?_
  rw [← sub_mul, norm_mul]
  have hq : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.den_pos
  apply (add_le_add (periodic_error a r _)
    ((mul_le_of_le_one_right (norm_nonneg _) (complete_norm a r)).trans h₁)).trans
  linarith

theorem phase_diff (j k : ℕ) (u : ℝ) :
    ‖phase (j * u) - phase (k * u)‖ ≤ 2 * Real.pi * |(j : ℝ) - k| * gap u := by
  have he : phase (j * u) - phase (k * u) =
      (phase (((j : ℝ) - k) * u) - 1) * phase (k * u) := by
    rw [sub_mul, one_mul, ← phase_add, sub_mul, sub_add_cancel]
  rw [he, norm_mul, phase_norm, mul_one]
  apply (chord _).2.trans
  rw [mul_assoc (2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (round_le _ (((j : ℤ) - k) * round u)).trans ?_
  rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← mul_sub, abs_mul]
  exact le_rfl

private theorem lower_order : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ j < n,
    |(a.seq j : ℝ) - a.height j| ≤ C * (n : ℝ) ^ (a.P.natDegree - 1) := by
  let K (i : ℕ) := |(a.P.coeff i : ℝ)|
  refine ⟨∑ i ∈ range a.P.natDegree, K i, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro n hn j hj
  have hval : (a.seq j : ℝ) = ∑ i ∈ range (a.P.natDegree + 1), (a.P.coeff i : ℝ) * j ^ i := by
    rw [← Int.cast_natCast, a.cast_seq, Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  have he : (a.height j : ℝ) = (a.P.coeff a.P.natDegree : ℝ) * j ^ a.P.natDegree := by
    unfold Poly.height
    rw [Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast, Int.natAbs_of_nonneg a.leading_pos.le,
      Polynomial.coeff_natDegree]
  rw [hval, he, sum_range_succ, add_sub_cancel_right, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ i)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj.le : (j : ℝ) ≤ n) _).trans
    (pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      (Nat.le_sub_one_of_lt (mem_range.mp hi)))

private theorem abel (f : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, ‖∑ j ∈ range n, f j‖ ≤ C) (H : ℕ) (u : ℝ) :
    ‖∑ j ∈ range H, f j * phase (j * u)‖ ≤ C + C * (2 * Real.pi) * (H * gap u) := by
  have hh := sum_range_by_parts' f (fun j => phase (j * u)) H
  simp only [smul_eq_mul] at hh
  rw [hh]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul, phase_norm, mul_one]; exact hf _
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _j ∈ range (H - 1), C * (2 * Real.pi * gap u))
  · refine sum_le_sum fun j _ => ?_
    rw [norm_mul]
    apply mul_le_mul (hf _) _ (norm_nonneg _) hC
    simpa using phase_diff (j + 1) j u
  rw [sum_const, card_range, nsmul_eq_mul]
  have hg : 0 ≤ gap u := abs_nonneg _
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1 :
    ((H - 1 : ℕ) : ℝ) ≤ H) (by positivity)).trans_eq (by ring)

private theorem monomial_error {n : ℕ} (hn : 0 < n) (r : ℚ) (u : ℝ) :
    ‖(∑ j ∈ range n, phase (a.seq j * (r : ℝ)) * phase (a.height j * u)) -
      n * a.complete r.den r * symbol (weight a n 1) u‖ ≤
      3 * r.den + 3 * r.den * (2 * Real.pi) * (a.height n * gap u) := by
  let H := a.height n
  let p (j : ℕ) := phase (a.seq j * (r : ℝ))
  let f (i : ℕ) := ∑ j ∈ range n, if a.height j = i then p j else 0
  let c := (n : ℂ) * a.complete r.den r
  let d (i : ℕ) := f i - c * weight a n 1 i
  have hd (m : ℕ) : ‖∑ i ∈ range m, d i‖ ≤ 3 * r.den := by
    simp only [d, f, sum_sub_distrib, ← mul_sum, ← Complex.ofReal_sum, weight_mass, mul_one]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_range, ← sum_filter]
    exact cumulative_error a hn r m
  have hlt (j : ℕ) (hj : j ∈ range n) : a.height j < H :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (mem_range.mp hj) a.deg.ne')
      (Int.natAbs_pos.mpr a.leading_pos.ne')
  apply le_trans (le_of_eq ?_) (abel d (by positivity) hd H u)
  congr 1
  rw [symbol_weight a (le_refl H)]
  simp only [d, f, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (hlt j hj))]
  · exact (mul_assoc _ _ _).symm

theorem major_arc : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ (r : ℚ) (u : ℝ),
    ‖symbol (avg a.seq n) (r + u) - a.complete r.den r * symbol (weight a n 1) u‖ ≤
      C * r.den * (1 + a.height n * gap u) / n := by
  obtain ⟨K, hK, hk⟩ := lower_order a
  refine ⟨3 + (3 + K) * (2 * Real.pi), by positivity, ?_⟩
  intro n hn r u
  have hn' : (0 : ℝ) < n := by positivity
  have hg : 0 ≤ gap u := abs_nonneg _
  have hr : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have he : (n : ℝ) ^ a.P.natDegree ≤ a.height n := by
    exact_mod_cast Nat.le_mul_of_pos_left (n ^ a.P.natDegree) (Int.natAbs_pos.mpr a.leading_pos.ne')
  rw [le_div_iff₀ hn', ← Complex.norm_natCast, ← norm_mul, symbol_poly, sub_mul,
    mul_comm ((n : ℂ)⁻¹), mul_assoc _ (n : ℂ)⁻¹, inv_mul_cancel₀ (by exact_mod_cast hn.ne'),
    mul_one, mul_comm _ (n : ℂ), ← mul_assoc]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (∑ j ∈ range n, phase (a.seq j * (r : ℝ)) * phase (a.height j * u)) _).trans
  apply le_trans (add_le_add (b := 2 * Real.pi * K * (a.height n * gap u)) ?_
    (monomial_error a hn r u))
  · have hm := le_mul_of_one_le_left (show 0 ≤ 2 * Real.pi * K * (a.height n * gap u)
      by positivity) hr
    have hz : 0 ≤ (3 + K) * (2 * Real.pi) * r.den := by positivity
    linarith only [hm, hz, show 0 ≤ 3 * r.den * (a.height n * gap u) by positivity]
  · rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    apply le_trans (b := ∑ _j ∈ range n, 2 * Real.pi *
      (K * (n : ℝ) ^ (a.P.natDegree - 1)) * gap u)
    · refine sum_le_sum fun j hj => ?_
      rw [mul_add, phase_add, ← mul_sub, norm_mul, phase_norm, one_mul]
      exact (phase_diff _ _ u).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hk n hn j (mem_range.mp hj)) (by positivity)) hg)
    rw [sum_const, card_range, nsmul_eq_mul]
    have hdeg : (n : ℝ) * (n : ℝ) ^ (a.P.natDegree - 1) ≤ a.height n := by
      rw [← pow_succ', Nat.sub_add_cancel a.deg]; exact he
    have hm := mul_le_mul_of_nonneg_right hdeg (show 0 ≤ 2 * Real.pi * K * gap u by positivity)
    linarith only [hm]

end PolynomialAverages
