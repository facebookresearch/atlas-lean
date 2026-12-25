/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator
public import MathlibExt.Dynamics.BourgainErgodic.Lift

/-! # Comparing the polynomial averages and the sparse model -/

@[expose] public noncomputable section

open Filter Finset

namespace PolynomialAverages

def combine (v w : Kernel) : Kernel :=
  v.sum fun i c => w.sum fun j d => Finsupp.single (i + j) (c * d)

theorem orbit_combine {X : Type*} (v w : Kernel) (T : X → X) (f : X → ℝ) (x : X) :
    orbit (combine v w) T f x = orbit w T (orbit v T f) x := by
  unfold orbit combine
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  simp_rw [Finsupp.sum_sum_index (h := fun j c => c * f (T^[j] x)) (by simp) (by simp [add_mul]),
    Finsupp.sum_single_index (h := fun j c => c * f (T^[j] x)) (by simp),
    Function.iterate_add_apply]
  unfold Finsupp.sum
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem orbit_dilation {X : Type*} (w : Kernel) (q : ℕ) (T : X → X) (f : X → ℝ) (x : X) :
    orbit (dilation w q) T f x = orbit w (T^[q]) f x := by
  unfold orbit dilation
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  simp only [Finsupp.sum_single_index (h := fun j c => c * f (T^[j] x)) (by simp),
    Function.iterate_mul]

def residue (a : Poly) (q : ℕ) := avg (fun j => a.seq j % q) q

def comparison (a : Poly) (q n : ℕ) :=
  combine (residue a q) (dilation (weight a n q) q)

def valid (a : Poly) (m : ℕ) (s : Finset ℕ) (L : ℕ) :=
  ∀ i ∈ s, 4 * a.height (scale m i) < L

def Approximates (a : Poly) (m e A B : ℕ) :=
  ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l], Fits e A t l →
    ∀ i ∈ block (e + 2) t, ∀ j : ZMod l,
    ‖symbol (avg a.seq (scale m i)) (freq j) -
      model a e A t A (weight a (scale m i) 1) j‖ ≤ ((t : ℝ) ^ B)⁻¹ ∧
    ‖symbol (comparison a (period e A t) (scale m i)) (freq j) -
      model a e A t 0 (weight a (scale m i) 1) j‖ ≤ ((t : ℝ) ^ B)⁻¹

variable {e A t L u : ℕ} [NeZero L]

def center (b : ZMod L) : ℚ := Rat.divInt b.val L

omit [NeZero L] in
theorem center_cast (b : ZMod L) : (center b : ℝ) = freq b := by
  simp only [center, freq, Rat.cast_divInt, Int.cast_natCast]

theorem center_den (b : ZMod L) : (center b).den = addOrderOf b := by
  rw [center, Rat.den_divInt, ite_eq_right (by exact_mod_cast NeZero.ne L : (L : ℤ) ≠ 0)]
  have h := ZMod.addOrderOf_coe b.val (NeZero.ne L)
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  simp only [Int.gcd, Int.natAbs_natCast]

omit [NeZero L] in
private theorem mask_le (b : ZMod L) : mask e t b ≤ 1 := by
  have hg : 0 ≤ gap (freq b) := abs_nonneg _
  exact max_le zero_le_one (sub_le_self _ (by positivity))

private theorem mask_unique : ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l],
    ∀ j : ZMod l, ∀ b ∈ grid e A t u l, mask e t (j - b) ≠ 0 →
      ∀ c ∈ grid e A t u l, mask e t (j - c) ≠ 0 → b = c := by
  filter_upwards [separation e A (u + u) 2] with t hs
  intro l hl j b hb hb' c hc hc'
  by_contra hbc
  have hn : b + -c ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hbc
  have h := hs l (b + -c) (grid_add hb (grid_neg.mpr hc)) hn
  rw [show b + -c = (j - c) + -(j - b) by abel, freq_add] at h
  have hu := mul_le_mul_of_nonneg_left (gap_add (freq (j - c)) (freq (-(j - b))))
    (Nat.cast_nonneg (widthDen e t) : 0 ≤ (widthDen e t : ℝ))
  rw [mul_add, freq_neg] at hu
  have hz (b : ZMod l) (h : mask e t b ≠ 0) : widthDen e t * gap (freq b) < 1 := by
    exact lt_of_not_ge fun hn => h (max_eq_left (sub_nonpos.mpr hn))
  rw [Nat.cast_ofNat] at h
  linarith [hz _ hb', hz _ hc']

private theorem model_single (a : Poly) (e A u : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l], ∀ (w : Kernel) (j b : ZMod l),
      b ∈ grid e A t u l → mask e t (j - b) ≠ 0 →
      model a e A t u w j = (mask e t (j - b) : ℂ) * a.complete (period A A t) (freq b) *
        symbol w (freq (j - b)) := by
  filter_upwards [mask_unique (e := e) (A := A) (u := u)] with t h
  intro l hl w j b hb hb'
  refine sum_eq_single_of_mem b hb fun c hc hcb => ?_
  have hz : mask e t (j - c) = 0 := by
    by_contra hh
    exact hcb (h l j c hc hh b hb hb')
  rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]

private theorem model_zero (a : Poly) (w : Kernel) (j : ZMod L)
    (h : ∀ b ∈ grid e A t u L, mask e t (j - b) = 0) : model a e A t u w j = 0 := by
  exact sum_eq_zero fun b hb => by rw [h b hb, Complex.ofReal_zero, zero_mul, zero_mul]

omit [NeZero L] in
private theorem gap_shift (x : ℝ) (n : ℤ) : gap (x + n) = gap x := by
  rw [gap, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]; rfl

private theorem gap_zero_iff (x : ℝ) : gap x = 0 ↔ ∃ n : ℤ, x = n := by
  constructor
  · exact fun h => ⟨round x, sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨n, rfl⟩; simp [gap]

private theorem freq_sub (j b : ZMod L) :
    ∃ z : ℤ, freq (j - b) = (freq j - freq b) + z := by
  have h₁ : ∃ z : ℤ, freq (j - b) = (freq j - freq b) + z := by
    let n := ((j - b).val + b.val) / L
    have hh : (j.val : ℝ) + L * (n : ℝ) = (j - b).val + (b.val : ℝ) := by
      have he := Nat.mod_add_div ((j - b).val + b.val) L
      rw [← ZMod.val_add, sub_add_cancel] at he
      exact_mod_cast he
    refine ⟨n, ?_⟩
    unfold freq
    have hl : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    rw [Int.cast_natCast]
    field_simp
    linarith
  exact h₁

private theorem gap_sub_freq (j b : ZMod L) : gap (freq (j - b)) = gap (freq j - freq b) := by
  obtain ⟨z, hz⟩ := freq_sub j b
  rw [hz, gap_shift]

private theorem symbol_shift (w : Kernel) (x : ℝ) (z : ℤ) : symbol w (x + z) = symbol w x := by
  unfold symbol
  refine Finsupp.sum_congr fun j _ => ?_
  rw [mul_add, phase_add, show (j : ℝ) * z = ((j * z : ℤ) : ℝ) by simp, phase_int, mul_one]

private theorem symbol_freq_sub (w : Kernel) (j b : ZMod L) :
    symbol w (freq (j - b)) = symbol w (freq j - freq b) := by
  obtain ⟨z, hz⟩ := freq_sub j b
  rw [hz, symbol_shift]

theorem symbol_combine (v w : Kernel) (x : ℝ) :
    symbol (combine v w) x = symbol v x * symbol w x := by
  unfold symbol combine
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  simp_rw [Finsupp.sum_sum_index (h := fun (j : ℕ) (c : ℝ) => (c : ℂ) * phase (j * x)) (by simp)
    (by simp [add_mul]), Finsupp.sum_single_index
    (h := fun (j : ℕ) (c : ℝ) => (c : ℂ) * phase (j * x)) (by simp)]
  unfold Finsupp.sum
  simp only [sum_mul, mul_sum, Complex.ofReal_mul, Nat.cast_add, add_mul, phase_add]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem symbol_dilation (w : Kernel) (q : ℕ) (x : ℝ) :
    symbol (dilation w q) x = symbol w (q * x) := by
  unfold symbol dilation
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  simp only [Finsupp.sum_single_index
    (h := fun (j : ℕ) (c : ℝ) => (c : ℂ) * phase (j * x)) (by simp),
    Nat.cast_mul, mul_assoc, mul_left_comm (q : ℝ)]

open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator in
/-- For any sequence `a : ℕ → ℕ`, positive length `q` and real frequency `x`, the symbol
of `avg a q` has norm at most one. This is `CesaroOperator.norm_cesaroMean_le` applied to
the sequence of unit phases. -/
theorem mean_norm (a : ℕ → ℕ) {q : ℕ} (hq : 0 < q) (x : ℝ) : ‖symbol (avg a q) x‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [symbol_poly, inv_mul_eq_div]
  simpa [cesaroMean, phase_norm, show (m : ℝ) + 1 ≠ 0 by positivity] using
    norm_cesaroMean_le (fun k => phase (a k * x)) m

theorem weight_norm (a : Poly) {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (x : ℝ) :
    ‖symbol (weight a n q) x‖ ≤ 1 := by
  rw [symbol_weight a le_rfl]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ((weight_anti a n q).2 _), weight_total a hn hq, le_refl]

theorem residue_center (a : Poly) {q : ℕ} (b : ZMod L) (hb : addOrderOf b ∣ q) :
    symbol (residue a q) (freq b) = a.complete q (freq b) := by
  have hq := addOrderOf_dvd_iff_nsmul_eq_zero.mp hb
  rw [nsmul_eq_mul] at hq
  rw [residue, Poly.complete, symbol_avg, symbol_avg]
  refine expect_congr rfl fun j _ => ?_
  have he := congrArg (fun n : ℕ => (n : ZMod L) * b) (Nat.mod_add_div (a.seq j) q)
  simpa only [Nat.cast_add, Nat.cast_mul, add_mul, mul_right_comm _ _ b, hq, zero_mul, add_zero]
    using congrArg ZMod.stdAddChar he

theorem mean_diff (f : ℕ → ℕ) {q M : ℕ} (hq : 0 < q) (hf : ∀ j < q, f j ≤ M) (x y : ℝ) :
    ‖symbol (avg f q) x - symbol (avg f q) y‖ ≤ 2 * Real.pi * M * gap (x - y) := by
  have hg : 0 ≤ gap (x - y) := abs_nonneg _
  rw [symbol_poly, symbol_poly, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
    Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  suffices h : ∀ j : ℕ, ‖phase (j * x) - phase (j * y)‖ ≤ 2 * Real.pi * j * gap (x - y) by
    simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul (range q)
      (fun j => ‖phase (↑(f j) * x) - phase (↑(f j) * y)‖)
      (2 * Real.pi * M * gap (x - y)) (fun j hj => (h _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hf j (mem_range.mp hj)) (by positivity)) hg))
  intro j
  have he : phase (j * x) - phase (j * y) =
      (phase (j * (x - y)) - phase (0 * (x - y))) * phase (j * y) := by
    rw [sub_mul, ← phase_add, ← phase_add, mul_sub, sub_add_cancel, zero_mul, zero_add]
  rw [he, norm_mul, phase_norm, mul_one]
  simpa using phase_diff j 0 (x - y)

theorem residue_diff (a : Poly) {q : ℕ} (hq : 0 < q) (x y : ℝ) :
    ‖symbol (residue a q) x - symbol (residue a q) y‖ ≤ 2 * Real.pi * q * gap (x - y) :=
  mean_diff _ hq (fun _ _ => (Nat.mod_lt _ hq).le) x y

private theorem grouped_diff (a : Poly) {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (x : ℝ) :
    ‖symbol (weight a n q) (q * x) - symbol (weight a n 1) x‖ ≤ 2 * Real.pi * q * gap x := by
  let H := a.height n
  let w := weight a n 1
  have hN := Nat.le_mul_of_pos_right H hq
  have hs (F : ℕ → ℂ) : ∑ j ∈ range (H * q), F j =
      ∑ i ∈ range H, ∑ j ∈ Ico (i * q) ((i + 1) * q), F j := by
    simp_rw [sum_Ico_eq_sub F (Nat.mul_le_mul_right q (Nat.le_succ _)),
      sum_range_sub (fun i => ∑ j ∈ range (i * q), F j)]
    simp
  have hg : 0 ≤ gap x := abs_nonneg _
  rw [symbol_weight a (le_refl H), symbol_weight a hN, hs, ← sum_sub_distrib]
  let C := 2 * Real.pi * q * gap x
  have hb (i : ℕ) :
      ‖(weight a n q i : ℂ) * phase (i * (q * x)) -
        ∑ j ∈ Ico (i * q) ((i + 1) * q), (w j : ℂ) * phase (j * x)‖ ≤ weight a n q i * C := by
    rw [group_mass, Complex.ofReal_sum, sum_mul, ← sum_sub_distrib, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hj
    have hh : |((i * q : ℕ) : ℝ) - j| ≤ q := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h₁))]
      rw [sub_le_iff_le_add']
      exact_mod_cast (show j ≤ i * q + q by rw [Nat.succ_mul] at h₂; omega)
    change ‖(w j : ℂ) * _ - (w j : ℂ) * _‖ ≤ w j * _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ((weight_anti a n 1).2 _),
      ← mul_assoc (i : ℝ), ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((phase_diff (i * q) j x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hg))
      ((weight_anti a n 1).2 j)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hb i)).trans ?_)
  rw [← sum_mul, weight_total a hn hq, one_mul]

private theorem gap_period (b : ZMod L) {q : ℕ} (hb : addOrderOf b ∣ q) :
    ∃ z : ℤ, q * freq b = (z : ℝ) := by
  have hd : L ∣ q * b.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hb)
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [freq, ← mul_div_assoc, div_eq_iff (by exact_mod_cast NeZero.ne L : (L : ℝ) ≠ 0),
    mul_comm ((z : ℤ) : ℝ)]
  exact_mod_cast hz

private theorem progression_diff (a : Poly) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (b : ZMod L) (hb : addOrderOf b ∣ q) (x : ℝ) :
    ‖symbol (comparison a q n) x - a.complete q (freq b) * symbol (weight a n 1) (x - freq b)‖ ≤
      4 * Real.pi * q * gap (x - freq b) := by
  obtain ⟨z, hz⟩ := gap_period b hb
  rw [comparison, symbol_combine, symbol_dilation, ← residue_center a b hb]
  let v := x - freq b
  have he : q * x = q * v + (z : ℝ) := by unfold v; rw [mul_sub, hz, sub_add_cancel]
  rw [he, symbol_shift]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (symbol (residue a q) (freq b) * symbol (weight a n q) (q * v)) _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
  refine le_trans (add_le_add ?_ ?_) (b :=
    2 * Real.pi * q * gap v + 2 * Real.pi * q * gap v) (by unfold v; exact le_of_eq (by ring))
  · exact (mul_le_of_le_one_right (norm_nonneg _) (weight_norm a hq hn (q * v))).trans
      (residue_diff a hq x (freq b))
  · exact (mul_le_of_le_one_left (norm_nonneg _) (mean_norm (fun j => a.seq j % q) hq
      (freq b))).trans (grouped_diff a hq hn v)

private theorem gap_congr {x y : ℝ} (h : gap (x - y) = 0) (v : ℝ) :
    gap (v - x) = gap (v - y) := by
  obtain ⟨z, hz⟩ := (gap_zero_iff _).mp h
  rw [show v - x = v - y + ((-z : ℤ) : ℝ) by rw [Int.cast_neg]; linarith, gap_shift]

theorem nearest {q : ℕ} (hq : 0 < q) (hd : q ∣ L) (x : ℝ) :
    ∃ b : ZMod L, addOrderOf b ∣ q ∧ gap (x - freq b) ≤ gap (q * x) / q := by
  let z := round (q * x)
  let r := Rat.divInt z q
  have hr : r.den ∣ q := Int.natCast_dvd_natCast.mp (Rat.den_dvd z q)
  obtain ⟨b, hb, he⟩ := rational_center r (hr.trans hd)
  refine ⟨b, hb.trans hr, ?_⟩
  rw [gap_congr he]
  apply le_trans (b := |x - r|) (by simpa [gap] using round_le (x - r) 0)
  rw [le_div_iff₀ (by positivity : 0 < (q : ℝ)), mul_comm, ← abs_of_pos (show 0 < (q : ℝ) by
    positivity), ← abs_mul, mul_sub]
  have hv : (q : ℝ) * r = z := by
    unfold r
    rw [Rat.cast_divInt, Int.cast_natCast, mul_div_cancel₀ _ (by positivity)]
  rw [hv, abs_of_pos (by positivity : (0 : ℝ) < q)]
  exact le_rfl

private theorem cutoff_estimate (a : Poly) (e A u : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l] (j : ZMod l) (n : ℕ), 0 < n →
    ∀ (X : ℂ) (R δ : ℝ), 0 ≤ δ → 0 < R →
      (widthDen e t : ℝ) * R ≤ δ * a.height n → δ < 1 →
      (δ < ‖X‖ → ∃ b ∈ grid e A t u l, a.height n * gap (freq j - freq b) ≤ R) →
      (∀ b ∈ grid e A t u l, a.height n * gap (freq j - freq b) ≤ R →
        ‖X - a.complete (period A A t) (freq b) * symbol (weight a n 1) (freq j - freq b)‖ ≤ δ) →
      (∀ x : ℝ, R < a.height n * gap x → ‖symbol (weight a n 1) x‖ ≤ δ) →
      ‖X - model a e A t u (weight a n 1) j‖ ≤ 2 * δ := by
  filter_upwards [model_single a e A u] with t hs
  intro l hl j n hn X R δ hδ _ hw h₁ hlarge hmain hdec
  have hH : 0 < (a.height n : ℝ) := by exact_mod_cast height_pos a hn
  have hc (b : ZMod l) : ‖a.complete (period A A t) (freq b)‖ ≤ 1 :=
    mean_norm _ (period_pos _ _ _) _
  by_cases h : ∃ b ∈ grid e A t u l, a.height n * gap (freq j - freq b) ≤ R
  · obtain ⟨b, hb, hnear⟩ := h
    have hcut : widthDen e t * gap (freq (j - b)) ≤ δ := by
      rw [gap_sub_freq]
      apply le_of_mul_le_mul_right _ hH
      rw [mul_assoc, mul_comm (gap _)]
      exact (mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg _)).trans hw
    have hm : 0 < mask e t (j - b) := lt_max_of_lt_right (by linarith)
    rw [hs l _ _ b hb hm.ne', symbol_freq_sub, two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hmain b hb hnear) ?_)
    rw [← sub_mul, ← one_sub_mul, norm_mul, norm_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (mask_le _))]
    apply (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (mask_le _)) (norm_nonneg _))
      (weight_norm a one_pos hn _)).trans
    apply (mul_le_of_le_one_right (by linarith [mask_le (e := e) (t := t) (j - b)]) (hc b)).trans
    have hh : 1 - widthDen e t * gap (freq (j - b)) ≤ mask e t (j - b) := le_max_right _ _
    linarith
  · have hX := le_of_not_gt fun hx => h (hlarge hx)
    apply (norm_sub_le _ _).trans
    rw [two_mul]
    refine add_le_add hX ?_
    by_cases hz : ∀ b ∈ grid e A t u l, mask e t (j - b) = 0
    · rw [model_zero a _ _ hz, norm_zero]; exact hδ
    push Not at hz
    obtain ⟨b, hb, hb'⟩ := hz
    rw [hs l _ _ b hb hb', symbol_freq_sub, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ mask e t (j - b) from le_max_left _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (hdec _ (lt_of_not_ge fun h' => h ⟨b, hb, h'⟩))
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_le _)).trans (hc _)

private theorem near_bound {K q W R D n T x : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hK' : 2 * K ≤ T) (hq' : q ≤ W) (hR : 1 ≤ R) (hD : 0 < D) (hn : 0 < n)
    (hsize : W * R * D * T ≤ n) (hx : x ≤ R) : K * q * (1 + x) / n ≤ D⁻¹ := by
  rw [div_le_iff₀ hn, le_inv_mul_iff₀ hD]
  have h := mul_le_mul_of_nonneg_left (show 1 + x ≤ 2 * R by linarith) (mul_nonneg hK hq)
  have h' := mul_le_mul hK' hq' hq (by linarith)
  apply le_trans _ hsize
  linarith only [mul_le_mul_of_nonneg_left h hD.le,
    mul_le_mul_of_nonneg_right h' (mul_nonneg hD.le (zero_le_one.trans hR))]

private theorem far_bound (a : Poly) {n : ℕ} {D T R : ℝ} (hD : 0 < D) (hT : 0 < T)
    (hR : (T * D) ^ a.P.natDegree ≤ R)
    (hdec : ∀ q : ℕ, 0 < q → ∀ u : ℝ,
      ‖symbol (weight a n q) u‖ *
        ((a.height n * gap u / q) ^ (a.P.natDegree : ℝ)⁻¹) ≤ T)
    {q : ℕ} (hq : 0 < q) (u : ℝ) (hu : R < a.height n * gap u / q) :
    ‖symbol (weight a n q) u‖ ≤ D⁻¹ := by
  have hx : 0 < a.height n * gap u / q := (pow_pos (mul_pos hT hD) _).trans_le (hR.trans hu.le)
  have hh : T * D ≤ (a.height n * gap u / q) ^ (a.P.natDegree : ℝ)⁻¹ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) a.deg.ne',
      Real.rpow_inv_natCast_pow hx.le a.deg.ne']
    exact hR.trans hu.le
  apply le_of_mul_le_mul_right _ (mul_pos hT hD)
  rw [mul_comm T D, ← mul_assoc D⁻¹, inv_mul_cancel₀ hD.ne', one_mul, mul_comm D T]
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (hdec _ hq _)

theorem model_error (a : Poly) (m e B : ℕ) (he : 0 < e) :
    ∃ A : ℕ, e ≤ A ∧ Approximates a m e A B := by
  obtain ⟨c, hc⟩ := large_sum a (B + 1)
  obtain ⟨K, hK, hk⟩ := major_arc a
  obtain ⟨U, hU, hdec⟩ := fourier_decay a
  let A := c + e + (B + 2) * a.P.natDegree
  have heA : e ≤ A := by unfold A; omega
  refine ⟨A, heA, ?_⟩
  unfold Approximates
  filter_upwards [hc, cutoff_estimate a e A A, cutoff_estimate a e A 0,
    period_small e A m (A * A), period_small e A m (A + (B + 1) + 1),
    eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * K)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * (4 * Real.pi))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)]
    with t ht hs hs₀ hp hn' ht₂ hk' hπ hu'
  intro l hl hfit i hi j
  let n := scale m i
  let W := widthDen e t
  let Q := period e A t
  let R := (t : ℝ) ^ A
  let D := (t : ℝ) ^ (B + 1)
  have ht₀ : 0 < t := by omega
  have ht₁ : (1 : ℝ) < t := by exact_mod_cast ht₂
  have hW : 0 < W := by unfold W widthDen; positivity
  have hQ : 0 < Q := period_pos _ _ _
  have hR : 1 ≤ R := one_le_pow₀ ht₁.le
  have hD : 1 < D := one_lt_pow₀ ht₁ (by omega)
  have hD₀ := zero_lt_one.trans hD
  have hqW : Q * t ^ (A * A) ≤ W := (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (period_pos _ _ _) (period_dvd _ _ _))).trans hp.1.le
  have hqW' : Q ≤ W := (Nat.le_mul_of_pos_right _ (pow_pos ht₀ _)).trans hqW
  have hsize : W * t ^ (A + (B + 1) + 1) ≤ n := hn'.2.le.trans (scale_mono m (mem_Ico.mp hi).1)
  have hn : t ^ c ≤ n := (Nat.pow_le_pow_right ht₀ (show c ≤ A + (B + 1) + 1 by
    unfold A; omega)).trans ((Nat.le_mul_of_pos_left _ hW).trans hsize)
  have hn₀ := (pow_pos ht₀ _).trans_le hn
  have hn₁ : (0 : ℝ) < n := by positivity
  have hH : (n : ℝ) ≤ a.height n := by exact_mod_cast a.height_ge n
  have hsize' : (W : ℝ) * R * D * t ≤ n := by
    rw [pow_succ t, pow_add, ← mul_assoc, ← mul_assoc] at hsize
    unfold R D
    exact_mod_cast hsize
  have hw : W * R ≤ D⁻¹ * a.height n := by
    rw [le_inv_mul_iff₀ hD₀, mul_comm]
    exact (le_mul_of_one_le_right (by positivity) ht₁.le).trans (hsize'.trans hH)
  have hf : ∀ q : ℕ, 0 < q → ∀ x : ℝ, R < a.height n * gap x / q →
      ‖symbol (weight a n q) x‖ ≤ D⁻¹ := by
    intro q hq
    apply far_bound a hD₀ (zero_lt_one.trans ht₁) _ _ hq
    · unfold D R
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ ht₁.le (Nat.le_add_left ((B + 2) * a.P.natDegree) (c + e))
    · exact fun q hq x => (hdec n q hn₀ hq x).trans hu'
  have hf₁ (x : ℝ) (hx : R < a.height n * gap x) : ‖symbol (weight a n 1) x‖ ≤ D⁻¹ :=
    hf 1 one_pos x (by simpa using hx)
  have hδ : 2 * D⁻¹ ≤ ((t : ℝ) ^ B)⁻¹ := by
    have hb : (2 : ℝ) ≤ t := by exact_mod_cast ht₂
    unfold D
    rw [pow_succ, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    exact hb
  have hD₁ := inv_lt_one_of_one_lt₀ hD
  constructor
  · refine le_trans (hs l j n hn₀ _ R D⁻¹ (by positivity) (by positivity) hw hD₁ ?_ ?_ hf₁) hδ
    · intro hlarge
      obtain ⟨r, hr, hr'⟩ := ht n hn (freq j) hlarge.le
      have hca := Nat.pow_le_pow_right ht₀ (show c ≤ A by unfold A; omega)
      obtain ⟨b, hb, hfreq⟩ := grid_cover he ht₂ hfit r (hr.trans hca)
      refine ⟨b, hb, ?_⟩
      rw [gap_congr hfreq]
      exact hr'.trans (by unfold R; exact_mod_cast hca)
    · intro b hb hnear
      have hden : (center b).den ∣ period A A t := by
        rw [center_den, addOrderOf_dvd_iff_nsmul_eq_zero]; exact (grid_mem.mp hb).1
      have hden' : ((center b).den : ℝ) ≤ W := by
        rw [center_den]
        exact_mod_cast (grid_order ht₀ hb).trans hqW
      have hh := hk n hn₀ (center b) (freq j - freq b)
      rw [center_cast, add_sub_cancel] at hh
      rw [← center_cast b, complete_eq a _ (period_pos _ _ _) hden, center_cast]
      exact hh.trans (near_bound hK.le (by positivity) hk' hden' hR hD₀ hn₁ hsize' hnear)
  · refine le_trans (hs₀ l j n hn₀ _ R D⁻¹ (by positivity) (by positivity) hw hD₁ ?_ ?_ hf₁) hδ
    · intro hlarge
      obtain ⟨b, hb, hnear⟩ := nearest hQ ((period_dvd_full ht₀ heA).trans hfit.1) (freq j)
      refine ⟨b, (grid_zero ht₀ heA).mpr hb, ?_⟩
      by_contra! hh
      apply hlarge.not_ge
      rw [comparison, symbol_combine, symbol_dilation, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (mean_norm _ hQ _)).trans
      apply hf _ hQ
      rw [mul_div_assoc]
      exact hh.trans_le (mul_le_mul_of_nonneg_left hnear (by positivity))
    · intro b hb hnear
      have hbQ := (grid_zero ht₀ heA).mp hb
      have hd : (center b).den ∣ Q := by rw [center_den]; exact hbQ
      rw [← center_cast b, complete_eq a _ (period_pos _ _ _)
        (hd.trans (period_dvd_full ht₀ heA)), ← complete_eq a _ hQ hd, center_cast]
      apply (progression_diff a hn₀ hQ b hbQ _).trans
      apply le_trans _ (near_bound (by positivity) (by positivity) hπ
        (by exact_mod_cast hqW' : (Q : ℝ) ≤ W) hR hD₀ hn₁ hsize' hnear)
      rw [le_div_iff₀ hn₁, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm]
      exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_right hH (abs_nonneg _))

theorem residual_variation (a : Poly) (e A : ℕ) (heA : e ≤ A)
    (hd : Decay a e) :
    ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l], ∀ w : Kernel,
      ∀ C : ℝ, (∀ θ : ℝ, ‖symbol w θ‖ ≤ C) → ∀ j : ZMod l,
        ‖model a e A t A w j - model a e A t 0 w j‖ ≤ C / t := by
  filter_upwards [hd, model_single a e A A, model_single a e A 0,
    eventually_gt_atTop 0] with t ht h₁ h₀ ht₀
  intro l hl w C hC j
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hsub : grid e A t 0 l ⊆ grid e A t A l := by
    intro b hb
    obtain ⟨h, h'⟩ := grid_mem.mp hb
    exact grid_mem.mpr ⟨h, h'.trans (Nat.zero_le _)⟩
  by_cases h : ∀ b ∈ grid e A t 0 l, mask e t (j - b) = 0
  · rw [model_zero a w j h, sub_zero]
    by_cases hh : ∀ b ∈ grid e A t A l, mask e t (j - b) = 0
    · rw [model_zero a w j hh, norm_zero]; positivity
    push Not at hh
    obtain ⟨b, hb, hb'⟩ := hh
    have hq : t ^ e < (center b).den := by
      rw [center_den]
      exact lt_of_not_ge fun hd => hb' (h b ((grid_zero ht₀ heA).mpr
        (small_dvd_period ht₀ heA (addOrderOf_pos _) hd)))
    have hD : (center b).den ∣ period A A t := by
      rw [center_den, addOrderOf_dvd_iff_nsmul_eq_zero]
      exact (grid_mem.mp hb).1
    rw [h₁ l w j b hb hb', ← center_cast b, complete_eq a _ (period_pos _ _ _) hD,
      norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ mask e t (j - b) from le_max_left _ _),
      div_eq_inv_mul]
    apply mul_le_mul _ (hC _) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_le _)).trans (ht _ hq)
  · push Not at h
    obtain ⟨b, hb, hb'⟩ := h
    rw [h₁ l w j b (hsub hb) hb', h₀ l w j b hb hb', sub_self, norm_zero]
    positivity

end PolynomialAverages
