/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Masks
public import MathlibExt.Analysis.HarmonicAnalysis.Carleson.Tiles

/-!
# Fourier packets and the shifted grid identity

Analysis uses unshifted packets. Synthesis includes the mode from inversion of the band,
with the inverse phase evaluated at the selected frequency.
-/

@[expose] public section

noncomputable section

open Finset

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- Coefficient of a single frequency in the packet. -/
def atom (ν : ℤ) (p : Tile) (k : ℕ) : ℂ :=
  (Real.sqrt (len p.l) : ℂ) * mask p.l k * phase p.l (-((p.b + k) * p.j + ν * k))

/-- Wave packet translated by `ν` cells, with the phase relative to its frequency origin. -/
def packet {D : ℕ} (ν : ℤ) (p : Tile) (x : Point D) : ℂ :=
  ∑ k ∈ range (width p.l), atom ν p k * wave (p.b + k) x

/-- Analysis coefficient of an unshifted packet. -/
def coeff {D : ℕ} (f : Point D → ℂ) (p : Tile) : ℂ := pair f (packet 0 p)

/-- Synthesis term with selector frequency `n`. -/
def term {D : ℕ} (a d : Tile → ℂ) (ν n : ℤ) (p : Tile) (x : Point D) : ℂ := by
  classical
  exact if p.right n then d p * a p * phase p.l (ν * (n - p.b)) * packet ν p x else 0

/-- Partial synthesis with a variable choice of frequency. -/
def model {D : ℕ} (a d : Tile → ℂ) (ν : ℤ) (m : Point D → ℤ) (P : Finset Tile)
    (x : Point D) : ℂ := ∑ p ∈ P, term a d ν (m x) p x

/-- Mode coefficient after normalization for averaging over shifts. -/
def factor (ν : ℤ) (p : Tile) : ℂ := multiplier p.l ν / maskMass p.l

/-- Fourier prefix with integer cutoff `m`. -/
def gridPrefix {D : ℕ} (B : ℕ) (a : ℤ → ℂ) (m : ℤ) (x : Point D) : ℂ :=
  ∑ n ∈ Icc (-(B : ℤ)) B with n < m, a n * wave n x

/-- The part of a prefix omitted by the lower cutoff. -/
def residual {D : ℕ} (B : ℕ) (a : ℤ → ℂ) (m : ℤ) (x : Point D) : ℂ :=
  ∑ n ∈ Icc (-(B : ℤ)) B with n < m, a n * wave n x * cutoff 11 (m - n)

private theorem analyze_wave {B D l : ℕ} (h : Fits B D) (hl : 12 ≤ l) (hl' : l ≤ D)
    (b : ℤ) (hb : -(B : ℤ) - width l ≤ b) (hb' : b ≤ (B : ℤ) + 1)
    (n : ℤ) (hn : n ∈ Icc (-(B : ℤ)) B) (j : ℕ) :
    pair (D := D) (wave n) (packet 0 ⟨l, j, b⟩) =
      (Real.sqrt (len l) : ℂ) * mask l (n - b) * phase l (n * j) := by
  unfold packet
  rw [pair_sum_right _ (fun k x => atom 0 ⟨l, j, b⟩ k * wave (b + k) x)]
  have hgap (k : ℕ) (hk : k ∈ range (width l)) : |n - (b + k)| < width (D + 6) := by
    have hw : width (D + 6) = width D * 64 := pow_add 2 D 6
    have hu : width l ≤ width D := Nat.pow_le_pow_right (by decide) hl'
    have := h.2
    rw [mem_Icc] at hn
    rw [mem_range] at hk
    exact abs_lt.mpr (by omega)
  rw [sum_eq_single (n - b).toNat]
  · by_cases hnb : b ≤ n
    · have he := Int.toNat_of_nonneg (by omega : 0 ≤ n - b)
      have hself : b + ↑(n - b).toNat = n := by omega
      rw [pair_mul_right, hself, pair_wave _ _ _ (by simp [width]), ite_eq_left rfl, mul_one]
      simp only [atom, map_mul, Complex.conj_ofReal, zero_mul, add_zero, conj_phase, neg_neg,
        he, show b + (n - b) = n by ring]
    · have hz : mask l (n - b) = 0 := by
        by_contra hnz; have := mask_support hl hnz; omega
      have hzero : mask l 0 = 0 := by
        by_contra hnz
        have := mask_support hl hnz
        have : 0 < width l := by unfold width; positivity
        omega
      rw [pair_mul_right]
      simp [atom, show (n - b).toNat = 0 by omega, hz, hzero]
  · intro k hk hne
    rw [pair_mul_right, pair_wave D _ _ (hgap k hk), ite_eq_right (by omega), mul_zero]
  · intro hk
    have hh : (n - b).toNat ≥ width l := Nat.le_of_not_lt (mt mem_range.mpr hk)
    rw [pair_mul_right]
    have hz' : mask l (↑(n - b).toNat) = 0 := by
      by_contra hnz; have := mask_support hl hnz; omega
    simp only [atom, hz', Complex.ofReal_zero, mul_zero, zero_mul, map_zero]

private theorem synthesize_wave {D l : ℕ} (hl : 12 ≤ l) (b ν n : ℤ) (x : Point D) :
    ∑ j ∈ range (width l),
      ((Real.sqrt (len l) : ℂ) * mask l (n - b) * phase l (n * j)) * packet ν ⟨l, j, b⟩ x =
      wave n x * (mask l (n - b) : ℂ) ^ 2 * phase l (-(ν * (n - b))) := by
  by_cases hn : mask l (n - b) = 0
  · simp [hn]
  have hs := mask_support hl hn
  have hk : (n - b).toNat ∈ range (width l) := mem_range.mpr (by omega)
  have he := Int.toNat_of_nonneg (by omega : 0 ≤ n - b)
  simp only [packet, atom, mul_sum]
  rw [sum_comm]
  have inner (k : ℕ) (hk' : k ∈ range (width l)) :
      ∑ j ∈ range (width l), (Real.sqrt (len l) : ℂ) * mask l (n - b) * phase l (n * j) *
        ((Real.sqrt (len l) : ℂ) * mask l k * phase l (-((b + k) * j + ν * k)) * wave (b + k) x) =
      ((Real.sqrt (len l) : ℂ) ^ 2 * mask l (n - b) * mask l k * wave (b + k) x *
        phase l (-(ν * k))) * (if n - (b + k) = 0 then (width l : ℂ) else 0) := by
    rw [mem_range] at hk'
    rw [← sum_phase_mul _ _ (abs_lt.mpr (by omega)), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show -((b + (k : ℤ)) * j + ν * k) = -(ν * k) + -((b + (k : ℤ)) * j) by ring,
      phase_add, sub_mul, sub_eq_add_neg (n * (j : ℤ)), phase_add]
    ring
  rw [sum_eq_single_of_mem _ hk]
  · rw [inner _ hk, he, show b + (n - b) = n by ring, sub_self, ite_eq_left rfl,
      ← Complex.ofReal_pow, Real.sq_sqrt (by unfold len; positivity), len,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    have hw : (width l : ℂ) ≠ 0 := by simp [width]
    field_simp
  · intro k hk' hne
    rw [inner _ hk', ite_eq_right (by omega), mul_zero]

/-- Summing over time cells leaves only the diagonal of the frequency mask. -/
private theorem sum_packet_eq {B D l : ℕ} (h : Fits B D) (hl : 12 ≤ l) (hl' : l ≤ D)
    (b : ℤ) (hb : -(B : ℤ) - width l ≤ b) (hb' : b ≤ (B : ℤ) + 1)
    (ν : ℤ) (a : ℤ → ℂ) (x : Point D) :
    ∑ j ∈ range (width l), coeff (D := D) (synth B a) ⟨l, j, b⟩ * packet ν ⟨l, j, b⟩ x =
      ∑ n ∈ Icc (-(B : ℤ)) B, a n * wave n x * (mask l (n - b) : ℂ) ^ 2 *
        phase l (-(ν * (n - b))) := by
  unfold coeff synth
  simp only [pair_sum_left _ (fun n x => a n * wave n x), pair_mul_left, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  simp_rw [analyze_wave h hl hl' b hb hb' n hn, mul_assoc (a n), ← mul_sum]
  rw [synthesize_wave hl]

private theorem sum_tiles (B D : ℕ) (τ : ℤ) (F : Tile → ℂ) :
    ∑ p ∈ tiles B D τ, F p = ∑ l ∈ Icc 12 D,
      ∑ b ∈ (Icc (-(B : ℤ)) ((B : ℤ) + 1)).image (base τ l),
        ∑ j ∈ range (width l), F ⟨l, j, b⟩ := by
  unfold tiles
  rw [sum_biUnion]
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_biUnion]
    · exact sum_congr rfl fun b _ => sum_image (by intro i _ j _ h; exact (Tile.mk.inj h).2.1)
    · intro b _ b' _ hne
      simp only [Function.onFun, disjoint_left, mem_image]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, he⟩
      exact hne (Tile.mk.inj he).2.2.symm
  · intro l _ l' _ hne
    simp only [Function.onFun, disjoint_left, mem_biUnion, mem_image]
    rintro _ ⟨b, _, j, _, rfl⟩ ⟨b', _, j', _, he⟩
    exact hne (Tile.mk.inj he).1.symm

private theorem shift_sum (l : ℕ) (n : ℤ) (f : ℤ → ℂ) :
    ∑ τ ∈ range (width l), f (n - base τ l n) = ∑ k ∈ range (width l), f k := by
  have hw : 0 < (width l : ℤ) := by unfold width; positivity
  have he (k : ℕ) : 0 ≤ (n - k) % (width l : ℤ) ∧ (n - k) % (width l : ℤ) < width l :=
    ⟨Int.emod_nonneg _ hw.ne', Int.emod_lt_of_pos _ hw⟩
  refine sum_bij (fun τ _ => ((n - τ) % (width l : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro i _; have := he i; rw [mem_range]; omega
  · intro i hi j hj hij
    have hi' := he i
    have hj' := he j
    have hm : (n - i) ≡ (n - j) [ZMOD width l] := by unfold Int.ModEq; omega
    have hd : (width l : ℤ) ∣ (i : ℤ) - j := by
      simpa only [sub_sub_sub_cancel_left] using Int.modEq_iff_dvd.mp hm
    rw [mem_range] at hi hj
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; omega)
    omega
  · intro j hj
    rw [mem_range] at hj
    have h := he j
    let i := ((n - j) % (width l : ℤ)).toNat
    have hi : (i : ℤ) = (n - j) % (width l : ℤ) := Int.toNat_of_nonneg h.1
    refine ⟨i, mem_range.mpr (by omega), ?_⟩
    have hm : (n - i) ≡ ↑j [ZMOD width l] := by
      rw [hi]
      simpa using (Int.ModEq.refl n).sub (Int.mod_modEq (n - j) (width l))
    rw [hm.eq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · intro i _
    rw [base, sub_sub_cancel, Int.toNat_of_nonneg (he i).1]

private theorem shift_mask {D l : ℕ} (hl : l ≤ D) (n : ℤ) :
    ∑ τ ∈ range (width D), (mask l (n - base τ l n) : ℂ) ^ 2 =
      (width D : ℂ) * maskMass l := by
  induction D, hl using Nat.le_induction with
  | base =>
    rw [shift_sum l n (fun k => (mask l k : ℂ) ^ 2)]
    simp only [maskMass, len, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_pow, mul_inv_cancel_left₀ (by simp [width] :
        (width l : ℂ) ≠ 0)]
  | succ D h ih =>
    have hw : width (D + 1) = width D + width D := by rw [width, pow_succ, mul_two]
    have he (i : ℕ) : base (↑(width D + i)) l n = base i l n := by
      have hd : (width l : ℤ) ∣ (width D : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 2 h
      have hm : n - ↑(width D + i) ≡ n - i [ZMOD width l] := by
        apply Int.modEq_iff_dvd.mpr
        simpa using hd
      rw [base, hm.eq]; rfl
    rw [hw, sum_range_add]
    simp_rw [he, ih, Nat.cast_add, add_mul]

private theorem sum_one_cell {B D l : ℕ} (h : Fits B D) (hl : 12 ≤ l) (hl' : l ≤ D)
    {b τ : ℤ} (hb : b ∈ (Icc (-(B : ℤ)) ((B : ℤ) + 1)).image (base τ l))
    (a : ℤ → ℂ) (m : Point D → ℤ) (x : Point D) :
    ∑ ν ∈ Icc (-(width D : ℤ)) (width D : ℤ), ∑ j ∈ range (width l),
      term (coeff (D := D) (synth B a)) (factor ν) ν (m x) ⟨l, j, b⟩ x =
    ∑ n ∈ Icc (-(B : ℤ)) B, a n * wave n x * (band l (m x - n) : ℂ) *
      (if b = base τ l n then (mask l (n - b) : ℂ) ^ 2 / maskMass l else 0) := by
  obtain ⟨w, hw, he⟩ := mem_image.mp hb
  have hwb := base_bounds τ l w
  rw [mem_Icc] at hw
  have hb₁ : -(B : ℤ) - width l ≤ b := by omega
  have hb₂ : b ≤ (B : ℤ) + 1 := by omega
  have hm : b ≡ τ [ZMOD width l] := he ▸ base_modEq τ l w
  classical
  by_cases hr : (Tile.mk l 0 b).right (m x)
  · have hterm (ν : ℤ) (j : ℕ) :
        term (coeff (D := D) (synth B a)) (factor ν) ν (m x) ⟨l, j, b⟩ x =
        (multiplier l ν / maskMass l * phase l (ν * (m x - b))) *
          (coeff (D := D) (synth B a) ⟨l, j, b⟩ * packet ν ⟨l, j, b⟩ x) := by
      have hj : (Tile.mk l j b).right (m x) := hr
      rw [term, ite_eq_left hj, factor]
      dsimp; ring
    simp_rw [hterm, ← mul_sum, sum_packet_eq h hl hl' b hb₁ hb₂, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : mask l (n - b) = 0
    · simp [hn]
    have hs := mask_support hl hn
    simp only [Tile.right] at hr
    rw [ite_eq_left (base_eq hm (by omega : b ≤ n) (by omega)).symm,
      band_eq_sum hl' (by omega) (by omega), mul_sum, sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    rw [show ν * (m x - n) = ν * (m x - b) + -(ν * (n - b)) by ring, phase_add]
    ring
  · have hz (ν : ℤ) (j : ℕ) :
        term (coeff (D := D) (synth B a)) (factor ν) ν (m x) ⟨l, j, b⟩ x = 0 :=
      ite_eq_right (show ¬(Tile.mk l j b).right (m x) from hr)
    simp only [hz, sum_const_zero]
    symm
    refine sum_eq_zero fun n _ => ?_
    by_cases hn : mask l (n - b) = 0
    · simp [hn]
    have hs := mask_support hl hn
    have hbnd : band l (m x - n) = 0 := by
      by_contra hne
      have := band_support hl hne
      apply hr
      simp only [Tile.right]; omega
    simp [hbnd]

private theorem sum_one_level {B D l : ℕ} (h : Fits B D) (hl : 12 ≤ l) (hl' : l ≤ D)
    (a : ℤ → ℂ) (m : Point D → ℤ) (x : Point D) (τ : ℤ) :
    ∑ ν ∈ Icc (-(width D : ℤ)) (width D : ℤ),
      ∑ b ∈ (Icc (-(B : ℤ)) ((B : ℤ) + 1)).image (base τ l), ∑ j ∈ range (width l),
      term (coeff (D := D) (synth B a)) (factor ν) ν (m x) ⟨l, j, b⟩ x =
    ∑ n ∈ Icc (-(B : ℤ)) B, a n * wave n x * (band l (m x - n) : ℂ) *
      ((mask l (n - base τ l n) : ℂ) ^ 2 / maskMass l) := by
  rw [sum_comm]
  refine (sum_congr rfl (fun b hb => sum_one_cell h hl hl' hb a m x)).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hb : base τ l n ∈ (Icc (-(B : ℤ)) ((B : ℤ) + 1)).image (base τ l) :=
    mem_image_of_mem _ (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, by have := (mem_Icc.mp hn).2; omega⟩)
  rw [← mul_sum, sum_ite_eq', ite_eq_left hb]

/-- For `Fits B D` and `-B ≤ m x ≤ B + 1`, the prefix minus its residual equals the
average over `0 ≤ τ < 2^D` of the models summed over modes `|ν| ≤ 2^D`. -/
theorem gridPrefix_sub_residual {B D : ℕ} (h : Fits B D) (a : ℤ → ℂ) (m : Point D → ℤ)
    (x : Point D) (hm : m x ∈ Icc (-(B : ℤ)) ((B : ℤ) + 1)) :
    gridPrefix B a (m x) x - residual B a (m x) x =
      (width D : ℂ)⁻¹ * ∑ τ ∈ range (width D), ∑ ν ∈ Icc (-(width D : ℤ)) (width D : ℤ),
        model (coeff (D := D) (synth B a)) (factor ν) ν m (tiles B D τ) x := by
  trans ∑ l ∈ Icc 12 D, ∑ n ∈ Icc (-(B : ℤ)) B, a n * wave n x * (band l (m x - n) : ℂ)
  · unfold gridPrefix residual
    rw [← sum_sub_distrib, sum_filter, sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_sum, ← Complex.ofReal_sum]
    have hw := h.2
    rw [mem_Icc] at hn hm
    rw [sum_band h.1 (by omega), Complex.ofReal_sub, Complex.ofReal_one]
    split_ifs with hnm
    · ring
    · have hi : cutoff 11 (m x - n) = 1 := by
        have he := sum_band h.1 (by omega : 2 * (m x - n) ≤ width D)
        rw [sum_eq_zero (fun l hl => by
          by_contra hne; have := band_support (mem_Icc.mp hl).1 hne; omega)] at he
        exact (sub_eq_zero.mp he.symm).symm
      simp [hi]
  · have he (τ : ℕ) :
        ∑ ν ∈ Icc (-(width D : ℤ)) (width D : ℤ),
          model (coeff (D := D) (synth B a)) (factor ν) ν m (tiles B D τ) x =
        ∑ l ∈ Icc 12 D, ∑ n ∈ Icc (-(B : ℤ)) B, a n * wave n x * (band l (m x - n) : ℂ) *
          ((mask l (n - base τ l n) : ℂ) ^ 2 / maskMass l) := by
      simp only [model, sum_tiles]
      rw [sum_comm]
      exact sum_congr rfl fun l hl => sum_one_level h (mem_Icc.mp hl).1 (mem_Icc.mp hl).2 a m x τ
    simp_rw [he]
    conv_rhs => rw [sum_comm, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    conv_rhs => rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← sum_div, shift_mask (mem_Icc.mp hl).2]
    have hM : (maskMass l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 256) (maskMass_ge (mem_Icc.mp hl).1)).ne'
    have hw : (width D : ℂ) ≠ 0 := by simp [width]
    field_simp

/-- The residual has modulus at most `1280` times the coefficient norm. -/
theorem residual_le {D : ℕ} (B : ℕ) (a : ℤ → ℂ) (m : ℤ) (x : Point D) :
    ‖residual B a m x‖ ≤ 1280 * Real.sqrt (energy B a) := by
  let s := (Icc (-(B : ℤ)) B).filter fun n => n < m
  let u := s.filter fun n => m - 1280 < n
  let g := fun n : ℤ => a n * wave n x * cutoff 11 (m - n)
  have he : residual B a m x = ∑ n ∈ u, g n := by
    refine (sum_subset (filter_subset _ s) ?_).symm
    intro n hn hnu
    have hle : n ≤ m - 1280 := le_of_not_gt fun h => hnu (mem_filter.mpr ⟨hn, h⟩)
    have hc : cutoff 11 (m - n) = 0 := cutoff_zero le_rfl (by
      rw [show width 11 = 2048 by decide]; omega)
    simp [hc]
  have hc : u.card ≤ 1280 := by
    have hi : u ⊆ Ico (m - 1280) m := fun n hn => by
      obtain ⟨hs, hl⟩ := mem_filter.mp hn
      exact mem_Ico.mpr ⟨hl.le, (mem_filter.mp hs).2⟩
    exact (card_le_card hi).trans (by rw [Int.card_Ico]; omega)
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul u (fun n => ‖g n‖)
    (Real.sqrt (energy B a)) ?_).trans ?_)
  · intro n hn
    have hni := (mem_filter.mp (mem_filter.mp hn).1).1
    have ha : ‖a n‖ ≤ Real.sqrt (energy B a) :=
      Real.le_sqrt_of_sq_le (single_le_sum (f := fun k => ‖a k‖ ^ 2) (fun _ _ => sq_nonneg _) hni)
    have hcut := cutoff_mem le_rfl (m - n)
    simp only [g, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_of_nonneg hcut.1]
    exact (mul_le_of_le_one_right (norm_nonneg _) hcut.2).trans ha
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.sqrt_nonneg _)

private def shift (D l : ℕ) (ν : ℤ) : Point D := ↑(ν * width (D + 6 - l))

private theorem wave_shift {D l : ℕ} (hl : l ≤ D + 6) (k ν : ℤ) :
    wave k (shift D l ν) = phase l (k * ν) := by
  rw [wave, shift, ← Int.cast_mul, ZMod.stdAddChar_coe, phase, ZMod.stdAddChar_coe]
  have hw : (width l : ℂ) * width (D + 6 - l) = width (D + 6) := by exact_mod_cast width_mul hl
  congr 1
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [← hw]
  have hq : (width (D + 6 - l) : ℂ) ≠ 0 := by simp [width]
  have hl' : (width l : ℂ) ≠ 0 := by simp [width]
  field_simp

private theorem weight_shift {D l : ℕ} (hl : l ≤ D + 6) (x y : Point D) (ν : ℤ) :
    weight l (x - y - shift D l ν) 0 ≤ (1 + |(ν : ℝ)|) * weight l x y := by
  let z := shift D l ν
  have hd : width l * gap z 0 ≤ |(ν : ℝ)| := by
    rw [scaled_gap hl, sub_zero, div_le_iff₀ (by positivity), ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
    have he := ZMod.natAbs_min_of_le_div_two (width (D + 6)) z.valMinAbs
      (ν * width (D + 6 - l)) (ZMod.coe_valMinAbs z) (ZMod.natAbs_valMinAbs_le z)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at he
    exact_mod_cast he
  have ht : gap x y ≤ gap (x - y - z) 0 + gap z 0 := by
    simpa only [gap, sub_zero] using gap_triangle (x - y) z 0
  have hx : 0 < 1 + width l * gap x y := by unfold gap len; positivity
  have hy : 0 < 1 + width l * gap (x - y - z) 0 := by unfold gap len; positivity
  change (1 + width l * gap (x - y - z) 0)⁻¹ ≤ (1 + |(ν : ℝ)|) * (1 + width l * gap x y)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_le_iff₀ hy]
  have hz : 0 ≤ gap (x - y - z) 0 := by unfold gap len; positivity
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (width l)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (width l)) hz) (abs_nonneg (ν : ℝ))]

private theorem packet_translate {D : ℕ} (ν : ℤ) (p : Tile) (hl : p.l ≤ D + 6) (x : Point D) :
    packet ν p x = (Real.sqrt (len p.l) : ℂ) * phase p.l (-(p.b * p.j)) * wave p.b x *
      ∑ k ∈ range (width p.l), (mask p.l k : ℂ) *
        wave k (x - center D p.l p.j - shift D p.l ν) := by
  have he : center D p.l p.j = shift D p.l p.j := by simp [center, shift]
  have hsub (k : ℤ) (x y : Point D) : wave k (x - y) = wave k x * wave (-k) y := by
    simp [wave, Int.cast_neg, sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul]
  rw [packet, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [he, hsub, hsub, wave_shift hl, wave_shift hl,
    show wave (p.b + k) x = wave p.b x * wave k x by
      simp only [wave, Int.cast_add, add_mul, AddChar.map_add_eq_mul], atom,
    show -((p.b + (k : ℤ)) * p.j + ν * k) = -(p.b * p.j) + -↑k * p.j + -↑k * ν by ring,
    phase_add, phase_add]
  ring

/-- At `12 ≤ p.l ≤ D`, the packet is bounded by a constant times the square root
of its width, the twelfth power of the center weight and `(1 + |ν|)^12`. -/
theorem packet_le : ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} (ν : ℤ) (p : Tile),
    12 ≤ p.l → p.l ≤ D → ∀ x : Point D,
    ‖packet ν p x‖ ≤ C * (1 + |(ν : ℝ)|) ^ 12 * Real.sqrt (width p.l) *
      weight p.l x (center D p.l p.j) ^ 12 := by
  obtain ⟨C, hC, hb⟩ := mask_sum_le
  refine ⟨C, hC, ?_⟩
  intro D ν p hl hl' x
  have hle : p.l ≤ D + 6 := by omega
  rw [packet_translate ν p hle, norm_mul, norm_mul, norm_mul, norm_phase, norm_wave,
    mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply le_trans (mul_le_mul_of_nonneg_left (hb hl _) (Real.sqrt_nonneg _))
  have hwt := weight_shift hle x (center D p.l p.j) ν
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (weight_mem _ _ _).1 hwt 12) (by positivity)) (Real.sqrt_nonneg _))
  have hs : Real.sqrt (len p.l) * width p.l = Real.sqrt (width p.l) := by
    rw [len, Real.sqrt_inv, inv_mul_eq_div, div_eq_iff (by positivity),
      Real.mul_self_sqrt (by positivity)]
  rw [mul_pow]
  apply le_of_eq
  linear_combination C * (1 + |(ν : ℝ)|) ^ 12 * weight p.l x (center D p.l p.j) ^ 12 * hs

/-- For packets at a common level at most `D`, translating both by `ν` cells preserves
the mean of the product of their moduli. -/
theorem translated_mass {D : ℕ} (p r : Tile) (h : p.l = r.l) (hl : r.l ≤ D) (ν : ℤ) :
    mass (D := D) univ (fun x => ‖packet ν p x‖ * ‖packet ν r x‖) =
      mass (D := D) univ (fun x => ‖packet 0 p x‖ * ‖packet 0 r x‖) := by
  have ht (q : Tile) (hq : q.l = r.l) (x : Point D) :
      ‖packet ν q x‖ = ‖packet 0 q (x - shift D r.l ν)‖ := by
    have hh : q.l ≤ D + 6 := by omega
    rw [packet_translate ν q hh, packet_translate 0 q hh, hq]
    simp only [norm_mul, norm_phase, norm_wave, show shift D r.l 0 = 0 by simp [shift], sub_zero]
    rw [sub_right_comm x]
  unfold mass
  congr 1
  refine Fintype.sum_equiv (Equiv.subRight (shift D r.l ν)) _ _ (fun x => ?_)
  exact congrArg₂ (· * ·) (ht p h x) (ht r rfl x)

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
