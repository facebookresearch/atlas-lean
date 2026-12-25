/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.DiscreteQuadratic.QuadraticSums
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.NumberTheory.DivRunCountFour

/-!
# Short interval bounds for rational quadratic phases
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset

/-- A common period for the phases with reduced denominator in `[Q, 2Q)`. -/
private def commonPeriod (Q : ℕ) : ℕ := (2 * Q).factorial

open scoped ComplexConjugate

/-- The distinct frequencies on the grid of denominator `q`. -/
def grid (q : ℕ) : Finset ℚ := (range q).image fun j : ℕ => (j : ℚ) / q

/-- Taking the union as a finset identifies frequencies with more than one presentation. -/
def frequencies (Q : ℕ) : Finset ℚ := (Icc 1 (2 * Q)).biUnion grid

/-- The complex character at an integer input. -/
def wave (v : ℚ) (z : ℤ) : ℂ := phase (v * (z : ℝ))

/-- A quadratic phase viewed as a function of the input index. -/
def chirp (r : ℚ) (x z : ℤ) : ℂ := phase (r * ((x : ℝ) - z) ^ 2)

/-- Fourier coefficients of an individual quadratic row on its reduced grid. -/
def row (r : ℚ) (x : ℤ) (v : ℚ) : ℂ :=
  if v ∈ grid r.den then
    (∑ z ∈ range r.den, chirp r x z * conj (wave v z)) / (r.den : ℂ)
  else 0

private lemma phase_one {t : ℝ} : phase t = 1 ↔ ∃ m : ℤ, t = m := by
  change ((Circle.exp (2 * Real.pi * t)) : ℂ) = 1 ↔ _
  rw [Circle.coe_eq_one, Circle.exp_eq_one]
  exact exists_congr fun m => by rw [mul_comm (m : ℝ), mul_right_inj' (by positivity)]

private lemma phase_dvd (r : ℚ) (z : ℤ) : wave r z = 1 ↔ (r.den : ℤ) ∣ z := by
  have he : (r.den : ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  rw [wave, phase_one]
  constructor
  · rintro ⟨m, hm⟩
    apply r.isCoprime_num_den.symm.dvd_of_dvd_mul_left
    refine ⟨m, ?_⟩
    have h : (r.num : ℝ) * z = r.den * (m : ℝ) := by rw [← he, mul_assoc, hm]
    exact_mod_cast h
  · rintro ⟨m, rfl⟩
    refine ⟨r.num * m, ?_⟩
    push_cast
    rw [← he]
    ring

private lemma phase_sum (q : ℕ) (a : ℝ) (hp : phase (a * q) = 1) (h : phase a ≠ 1) :
    ∑ j ∈ range q, phase (a * j) = 0 := by
  let f (j : ℕ) := phase (a * j)
  have he : (phase a - 1) * ∑ j ∈ range q, f j = 0 := by
    calc
      _ = ∑ j ∈ range q, (f (j + 1) - f j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [sub_mul, one_mul]
        unfold f
        rw [← AddChar.map_add_eq_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
      _ = 0 := by rw [sum_range_sub]; simp [f, hp, AddChar.map_zero_eq_one]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)

private lemma grid_sum {q : ℕ} (hq : 0 < q) (z : ℤ) :
    ∑ v ∈ grid q, wave v z = if (q : ℤ) ∣ z then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold grid
  rw [sum_image (by
    intro i _ j _ h
    exact Nat.cast_injective (R := ℚ) ((div_left_inj₀ (by positivity : (q : ℚ) ≠ 0)).mp h))]
  have hw (j : ℕ) : wave ((j : ℚ) / q) z = phase (z / (q : ℝ) * j) := by
    unfold wave
    push_cast
    ring_nf
  simp_rw [hw]
  split
  · rename_i h
    obtain ⟨k, hk⟩ := h
    have he : z / (q : ℝ) = k := by rw [hk]; push_cast; field_simp
    rw [he]
    have hf (j : ℕ) : phase ((k : ℝ) * j) = 1 := by
      simpa only [Int.cast_mul, Int.cast_natCast] using phase_int (k * j)
    simp [hf]
  · rename_i h
    apply phase_sum
    · rw [div_mul_cancel₀ _ hq', phase_int]
    · rw [ne_eq, phase_one]
      rintro ⟨k, hk⟩
      apply h
      have he := (div_eq_iff hq').mp hk
      rw [mul_comm] at he
      exact ⟨k, by exact_mod_cast he⟩

private lemma chirp_period (r : ℚ) (x z k : ℤ) :
    chirp r x (z + r.den * k) = chirp r x z := by
  have h : wave r ((r.den : ℤ) * (k * (2 * (z - x) + r.den * k))) = 1 :=
    (phase_dvd _ _).mpr (dvd_mul_right _ _)
  rw [← mul_one (chirp r x z), ← h]
  unfold chirp wave
  rw [← AddChar.map_add_eq_mul]
  push_cast
  ring_nf

/-- For a rational `r` of reduced denominator in `[Q, 2Q)`, the Fourier expansion over
`frequencies Q` recovers `chirp r x y` for all integers `x, y`, counting each frequency once. -/
lemma row_sum {Q : ℕ} {r : ℚ} (hr : InBand Q r) (x y : ℤ) :
    ∑ v ∈ frequencies Q, row r x v * wave v y = chirp r x y := by
  have hd : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  have hq : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have hg : grid r.den ⊆ frequencies Q := fun v hv =>
    mem_biUnion.mpr ⟨r.den, mem_Icc.mpr ⟨r.den_pos, hr.2.le⟩, hv⟩
  rw [← sum_subset hg (by intro v _ hv; simp [row, hv])]
  have he (v : ℚ) (hv : v ∈ grid r.den) : row r x v * wave v y =
      (∑ z ∈ range r.den, chirp r x z * wave v (y - z)) / r.den := by
    rw [row, ite_eq_left hv, div_mul_eq_mul_div, sum_mul]
    congr 1
    apply sum_congr rfl
    intro z _
    unfold wave
    rw [Int.cast_sub, mul_sub, phase_sub]
    ring
  rw [sum_congr rfl he, ← sum_div, sum_comm]
  simp_rw [← mul_sum, grid_sum r.den_pos]
  let m := (y % r.den).toNat
  have hm : (m : ℤ) = y % r.den := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  have hm' : m ∈ range r.den := by
    rw [mem_range]; have := Int.emod_lt_of_pos y hd; omega
  have hdvd : (r.den : ℤ) ∣ y - m := by
    refine ⟨y / r.den, ?_⟩
    rw [hm]; have := Int.emod_add_mul_ediv y r.den; omega
  rw [sum_eq_single_of_mem m hm' (by
    intro z hz hz'
    have hn : ¬(r.den : ℤ) ∣ y - z := by
      intro h
      have he : (r.den : ℤ) ∣ (m : ℤ) - z := by
        simpa using dvd_sub h hdvd
      rw [mem_range] at hz hm'
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
      omega
    rw [ite_eq_right hn, mul_zero]), ite_eq_left hdvd, mul_div_cancel_right₀ _ hq]
  obtain ⟨k, hk⟩ := hdvd
  exact (chirp_period r x m k).symm.trans (by rw [show (m : ℤ) + r.den * k = y by omega])

private lemma mem_frequencies {Q : ℕ} {v : ℚ} (hv : v ∈ frequencies Q) :
    0 ≤ (v : ℝ) ∧ (v : ℝ) < 1 ∧ v.den ≤ 2 * Q := by
  obtain ⟨q, hq, hv⟩ := mem_biUnion.mp hv
  obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  have hd := Rat.den_dvd (j : ℤ) (q : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hd
  have ht := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at ht
  have hqp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨?_, ?_, (Nat.le_of_dvd hq₁ ht).trans hq₂⟩
  · push_cast; positivity
  · push_cast
    rw [div_lt_one hqp]
    exact_mod_cast mem_range.mp hj

private lemma freq_diff_ne {Q : ℕ} {v w : ℚ} (hv : v ∈ frequencies Q)
    (hw : w ∈ frequencies Q) (hne : v ≠ w) (m : ℤ) : (v : ℝ) - w ≠ m := by
  obtain ⟨hv₀, hv₁, _⟩ := mem_frequencies hv
  obtain ⟨hw₀, hw₁, _⟩ := mem_frequencies hw
  intro h
  have hm : |(m : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm)
  rw [hz, Int.cast_zero] at h
  exact hne (Rat.cast_injective (sub_eq_zero.mp h))

/-- For `Q > 0`, two distinct members of `frequencies Q` differ from each other by at
least `1 / (4 Q²)` modulo one. -/
lemma frequency_gap {Q : ℕ} (hq : 0 < Q) {v w : ℚ} (hv : v ∈ frequencies Q)
    (hw : w ∈ frequencies Q) (hne : v ≠ w) (m : ℤ) :
    1 / (4 * (Q : ℝ) ^ 2) ≤ |(v : ℝ) - w - m| := by
  let r := (v - w) - m
  have hn : (r : ℝ) ≠ 0 := by
    unfold r; push_cast; exact sub_ne_zero.mpr (freq_diff_ne hv hw hne m)
  have hd : r.den ≤ 4 * Q ^ 2 := by
    have h := Nat.le_of_dvd (Nat.mul_pos (v - w).den_pos (m : ℚ).den_pos)
      (Rat.sub_den_dvd (v - w) m)
    rw [Rat.den_intCast, mul_one] at h
    exact h.trans ((Nat.le_of_dvd (Nat.mul_pos v.den_pos w.den_pos) (Rat.sub_den_dvd v w)).trans
      ((Nat.mul_le_mul (mem_frequencies hv).2.2 (mem_frequencies hw).2.2).trans_eq (by ring)))
  have hp : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have he : (r.den : ℝ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  have hb : 1 ≤ |(r.num : ℝ)| := by
    have hu : r.num ≠ 0 := fun h => hn (by rw [Rat.zero_of_num_zero h]; simp)
    exact_mod_cast (not_lt.mp (mt Int.abs_lt_one_iff.mp hu))
  rw [← he, abs_mul, abs_of_pos hp] at hb
  rw [div_le_iff₀ (by positivity), mul_comm]
  have hh : (r : ℝ) = (v : ℝ) - w - m := by unfold r; push_cast; rfl
  rw [← hh]
  exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (abs_nonneg _))

private lemma wave_period {Q : ℕ} {v : ℚ} (hv : v ∈ frequencies Q) :
    wave v (commonPeriod Q) = 1 := by
  rw [phase_dvd]
  exact_mod_cast (Nat.dvd_factorial v.den_pos (mem_frequencies hv).2.2)

private lemma wave_orthogonal {Q : ℕ} {v w : ℚ} (hv : v ∈ frequencies Q)
    (hw : w ∈ frequencies Q) :
    ∑ z ∈ range (commonPeriod Q), wave v z * conj (wave w z) =
      if v = w then (commonPeriod Q : ℂ) else 0 := by
  have he (z : ℕ) : wave v z * conj (wave w z) = phase (((v : ℝ) - w) * z) := by
    unfold wave; rw [← phase_sub, Int.cast_natCast, sub_mul]
  simp_rw [he]
  split
  · rename_i h; simp [h, AddChar.map_zero_eq_one]
  · rename_i h
    apply phase_sum
    · rw [← he, wave_period hv, wave_period hw, map_one, one_mul]
    · rw [ne_eq, phase_one]; exact not_exists.mpr (freq_diff_ne hv hw h)

/-- Inner product of the Fourier rows. -/
def rowGram (Q : ℕ) (r s : ℚ) (x y : ℤ) : ℂ :=
  ∑ v ∈ frequencies Q, row r x v * conj (row s y v)

private lemma gram_identity {Q : ℕ} {r s : ℚ} (hr : InBand Q r) (hs : InBand Q s) (x y : ℤ) :
    ∑ z ∈ range (commonPeriod Q), chirp r x z * conj (chirp s y z) =
      (commonPeriod Q : ℂ) * rowGram Q r s x y := by
  let V := frequencies Q
  let P := commonPeriod Q
  have hv (z : ℕ) : chirp r x z * conj (chirp s y z) =
      ∑ v ∈ V, ∑ w ∈ V, row r x v * conj (row s y w) * (wave v z * conj (wave w z)) := by
    rw [← row_sum hr, ← row_sum hs, map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    rw [map_mul (starRingEnd ℂ)]; ring
  simp_rw [hv]
  rw [sum_comm, rowGram, mul_sum]
  apply sum_congr rfl
  intro v hV
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem v hV (by
    intro w hw hne
    rw [wave_orthogonal hV hw, ite_eq_right (Ne.symm hne), mul_zero]),
    wave_orthogonal hV hV, ite_eq_left rfl, mul_comm]

private def productRow (r s : ℚ) (x y z : ℤ) := chirp r x z * conj (chirp s y z)

private lemma periodic_product {Q : ℕ} {r s : ℚ} (hr : InBand Q r) (hs : InBand Q s)
    (x y z : ℤ) : productRow r s x y (z + commonPeriod Q) = productRow r s x y z := by
  have ht (a : ℚ) (ha : InBand Q a) (w : ℤ) : chirp a w (z + commonPeriod Q) = chirp a w z := by
    obtain ⟨k, hk⟩ := (show a.den ∣ commonPeriod Q from Nat.dvd_factorial a.den_pos ha.2.le)
    rw [hk, Nat.cast_mul, chirp_period]
  unfold productRow
  rw [ht r hr, ht s hs]

private lemma rotate (f : ℤ → ℂ) (P t : ℕ) (hf : ∀ z : ℤ, f (z + P) = f z) :
    ∑ z ∈ range P, f ((z : ℤ) + t) = ∑ z ∈ range P, f z := by
  have he := sum_range_add (fun z => f z) t P
  have he' := sum_range_add (fun z => f z) P t
  rw [add_comm t P] at he
  simp only [Nat.cast_add, add_comm (P : ℤ), hf] at he'
  simp only [Nat.cast_add, add_comm (t : ℤ)] at he
  exact add_left_cancel (he.symm.trans (he'.trans (add_comm _ _)))

private lemma phase_product (r s : ℚ) (x y z : ℤ) :
    productRow r s x y z = phase (r * ((x : ℝ) - z) ^ 2 - s * ((y : ℝ) - z) ^ 2) := by
  unfold productRow chirp
  rw [phase_sub]

private lemma shift_den (r s : ℚ) (x y z : ℤ) :
    productRow r s x y (z + (r - s).den) =
      productRow r s x y z * wave r (2 * (y - x) * (r - s).den) := by
  let d := (r - s).den
  have h : wave (r - s) ((d : ℤ) * (2 * (z - y) + d)) = 1 :=
    (phase_dvd _ _).mpr (dvd_mul_right _ _)
  rw [← mul_one (productRow r s x y z * _), ← h, phase_product, phase_product]
  unfold wave d
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  push_cast
  ring_nf

private lemma gram_divides {Q : ℕ} {r s : ℚ} (hr : InBand Q r) (hs : InBand Q s)
    (x y : ℤ) (hne : rowGram Q r s x y ≠ 0) :
    (r.den : ℤ) ∣ 2 * (r - s).den * (y - x) := by
  have hp : 0 < commonPeriod Q := Nat.factorial_pos _
  have h := rotate _ _ (r - s).den (periodic_product hr hs x y)
  simp_rw [shift_den] at h
  rw [← sum_mul] at h
  have he : (∑ z ∈ range (commonPeriod Q), productRow r s x y z) ≠ 0 := by
    unfold productRow
    rw [gram_identity hr hs]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hne
  rw [show 2 * ((r - s).den : ℤ) * (y - x) = 2 * (y - x) * (r - s).den by ring,
    ← phase_dvd]
  exact mul_left_cancel₀ he (h.trans (mul_one _).symm)

private lemma lag_shift (r s : ℚ) (x y z : ℤ) (t : ℕ) :
    productRow r s x y (z + 1 + t) * conj (productRow r s x y (z + 1)) =
      productRow r s x y (z + t) * conj (productRow r s x y z) * wave (r - s) (2 * t) := by
  simp only [phase_product, wave, ← phase_sub, ← AddChar.map_add_eq_mul]
  push_cast
  ring_nf

private lemma card_scaled {q k U : ℕ} (hq : 0 < q) (hk : 0 < k) (S : Finset ℤ)
    (hb : ∀ z ∈ S, z.natAbs ≤ U) (hd : ∀ z ∈ S, (q : ℤ) ∣ k * z) :
    (S.card : ℝ) * q ≤ 2 * k * (U : ℝ) + q := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : S.card ≤ ((Icc (-((k * U : ℕ) : ℤ)) (k * U)).filter (fun a => (q : ℤ) ∣ a)).card := by
    apply card_le_card_of_injOn (fun z => (k : ℤ) * z)
    · intro z hz
      have ht : ((k : ℤ) * z).natAbs ≤ k * U := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left k (hb z hz)
      exact mem_filter.mpr ⟨mem_Icc.mpr (by push_cast; omega), hd z hz⟩
    · exact fun _ _ _ _ h => mul_left_cancel₀ hk' h
  rw [← Nat.cast_mul, MetaMathlibExt.card_filter_dvd_Icc_neg _ _ hq', Int.natAbs_natCast] at h
  have he : S.card * q ≤ 2 * k * U + q := by
    nlinarith [Nat.mul_le_mul_right q h, Nat.div_mul_le_self (k * U) q]
  exact_mod_cast he

private lemma gram_sq {Q : ℕ} {r s : ℚ} (hr : InBand Q r) (hs : InBand Q s) (x y : ℤ) :
    ‖rowGram Q r s x y‖ ^ 2 * (r - s).den ≤ 5 := by
  let P := commonPeriod Q
  let d := (r - s).den
  let f := productRow r s x y
  let G (t : ℕ) (z : ℤ) := f (z + t) * conj (f z)
  let C (t : ℕ) := ∑ z ∈ range P, G t z
  let T := (range P).filter (fun t : ℕ => (d : ℤ) ∣ 2 * (t : ℤ))
  have hP : 0 < P := Nat.factorial_pos _
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hd : d ∣ P := (Rat.sub_den_dvd_lcm r s).trans (Nat.lcm_dvd
    (Nat.dvd_factorial r.den_pos hr.2.le) (Nat.dvd_factorial s.den_pos hs.2.le))
  have hcard : (T.card : ℝ) * d ≤ 5 * P := by
    have h := card_scaled (U := P) (r - s).den_pos (by decide : 0 < 2)
      (T.image fun t : ℕ => (t : ℤ)) (by
        intro z hz
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        rw [Int.natAbs_natCast]
        exact (mem_range.mp (mem_filter.mp ht).1).le) (by
        intro z hz
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp ht).2)
    rw [card_image_of_injective _ Nat.cast_injective] at h
    change (T.card : ℝ) * d ≤ 2 * ((2 : ℕ) : ℝ) * P + d at h
    push_cast at h
    linarith [show (d : ℝ) ≤ P by exact_mod_cast Nat.le_of_dvd hP hd]
  have hf : ∀ z : ℤ, f (z + P) = f z := periodic_product hr hs x y
  have hzero : ∑ t ∈ T, C t = ∑ t ∈ range P, C t := by
    refine sum_subset (filter_subset _ _) fun t ht ht' => ?_
    have hn : wave (r - s) (2 * t) ≠ 1 := by
      rw [ne_eq, phase_dvd]
      exact fun h => ht' (mem_filter.mpr ⟨ht, h⟩)
    have hp (z : ℤ) : G t (z + P) = G t z := by
      unfold G; rw [hf, add_right_comm, hf]
    have he : C t * wave (r - s) (2 * t) = C t := by
      unfold C
      rw [sum_mul, ← rotate (G t) P 1 hp]
      apply sum_congr rfl
      intro z _
      simpa only [Nat.cast_one] using (lag_shift r s x y z t).symm
    exact (mul_eq_zero.mp (show C t * (wave (r - s) (2 * t) - 1) = 0 by
      rw [mul_sub, mul_one, he, sub_self])).resolve_right (sub_ne_zero.mpr hn)
  have hsum : (∑ t ∈ range P, C t) =
      (∑ z ∈ range P, f z) * conj (∑ z ∈ range P, f z) := by
    unfold C G
    rw [sum_comm, map_sum (starRingEnd ℂ), mul_sum]
    apply sum_congr rfl
    intro z _
    rw [← sum_mul]
    simp_rw [add_comm (z : ℤ)]
    rw [rotate f P z hf]
  have hc (t : ℕ) : ‖C t‖ ≤ P := by
    refine (norm_sum_le _ _).trans ?_
    simp [G, f, productRow, chirp, norm_phase]
  have ht : ‖∑ t ∈ T, C t‖ ≤ T.card * (P : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul T (fun t => ‖C t‖) (P : ℝ) (fun t _ => hc t)
  have he : ∑ z ∈ range P, f z = (P : ℂ) * rowGram Q r s x y := gram_identity hr hs x y
  rw [hzero, hsum, he, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_natCast] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hP')
  change (P : ℝ) ^ 2 * (‖rowGram Q r s x y‖ ^ 2 * d) ≤ _
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hcard hP'.le]

/-- Each entry of the Fourier row Gram matrix in a denominator band has norm at most three. -/
lemma rowGram_le {Q : ℕ} {r s : ℚ} (hr : InBand Q r) (hs : InBand Q s) (x y : ℤ) :
    ‖rowGram Q r s x y‖ ≤ 3 := by
  have h₁ : (1 : ℝ) ≤ (r - s).den := by exact_mod_cast (r - s).den_pos
  have h₂ := le_mul_of_one_le_right (sq_nonneg ‖rowGram Q r s x y‖) h₁
  nlinarith [gram_sq hr hs x y]

private lemma few_offsets {Q U : ℕ} (hq : 0 < Q) (hu : Q ≤ U) {W : ℝ} (hw : 1 ≤ W)
    (hw' : W ^ 8 ≤ Q) (x : ℤ) (r : ℚ) (hr : InBand Q r) (s : ℤ → ℚ) (S : Finset ℤ)
    (hh : ∀ y ∈ S, (x - y).natAbs ≤ U) (hs : ∀ y ∈ S, InBand Q (s y))
    (hb : ∀ y ∈ S, 3 / W < ‖rowGram Q r (s y) x y‖) : (S.card : ℝ) * W ≤ 6 * U := by
  let d (y : ℤ) := (r - s y).den
  let D := Icc 1 ⌊W ^ 2⌋₊
  have hw₀ : 0 < W := by linarith
  have hw₁ : 1 ≤ W ^ 2 := one_le_pow₀ hw
  have hq' : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hmap (y : ℤ) (hy : y ∈ S) : d y ∈ D := by
    refine mem_Icc.mpr ⟨(r - s y).den_pos, Nat.le_floor ?_⟩
    have h := (div_lt_iff₀ hw₀).mp (hb y hy)
    have ht : 9 < ‖rowGram Q r (s y) x y‖ ^ 2 * W ^ 2 := by nlinarith
    have hg := gram_sq hr (hs y hy) x y
    by_contra! hlt
    exact (not_le.mpr ht) ((mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)).trans
      (hg.trans (by norm_num)))
  have hcount (k : ℕ) (hk : k ∈ D) :
      ((S.filter fun y => d y = k).card : ℝ) * Q ≤ 6 * W ^ 2 * U := by
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    have hk' : (k : ℝ) ≤ W ^ 2 := (Nat.cast_le.mpr hk₂).trans (Nat.floor_le (by positivity))
    let T := S.filter fun y => d y = k
    let H := T.image fun y => y - x
    have hH : H.card = T.card := card_image_of_injective _ (by intro i j hij; dsimp at hij; omega)
    have hbound : (H.card : ℝ) * r.den ≤ 2 * (↑(2 * k) : ℝ) * U + r.den := by
      apply card_scaled r.den_pos (by omega : 0 < 2 * k) H
      · intro h hh'
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hh'
        have := hh y (mem_filter.mp hy).1
        omega
      · intro h hh'
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hh'
        obtain ⟨hy, he⟩ := mem_filter.mp hy
        have hn := (div_pos (by norm_num : (0 : ℝ) < 3) hw₀).trans (hb y hy)
        rw [← he, Nat.cast_mul, Nat.cast_ofNat]
        exact gram_divides hr (hs y hy) x y (norm_pos_iff.mp hn)
    rw [hH] at hbound
    push_cast at hbound
    have hle : ((r.den : ℝ)) ≤ 2 * U := by exact_mod_cast (hr.2.le.trans (by omega))
    have hqden : (Q : ℝ) ≤ r.den := by exact_mod_cast hr.1
    change (T.card : ℝ) * Q ≤ _
    have hbound' := (mul_le_mul_of_nonneg_left hqden (Nat.cast_nonneg T.card)).trans hbound
    linarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) U),
      mul_le_mul_of_nonneg_right hw₁ (Nat.cast_nonneg (α := ℝ) U)]
  have hc : (D.card : ℝ) ≤ W ^ 2 := by
    rw [show D.card = ⌊W ^ 2⌋₊ by simp [D, Nat.card_Icc]]
    exact Nat.floor_le (by positivity)
  have hb' : (S.card : ℝ) * Q ≤ W ^ 2 * (6 * W ^ 2 * U) := by
    rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, sum_mul]
    refine (sum_le_card_nsmul D _ _ hcount).trans ?_
    rw [nsmul_eq_mul]; gcongr
  apply le_of_mul_le_mul_right _ hq'
  calc
    _ = S.card * (Q : ℝ) * W := by ring
    _ ≤ W ^ 2 * (6 * W ^ 2 * U) * W := by gcongr
    _ = 6 * U * W ^ 5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hw (by decide : 5 ≤ 8)).trans hw')
      (by positivity)

/-- Let `0 < Q ≤ U`, `1 ≤ W` and `W⁸ ≤ Q`. For a fixed row at `x` and one row per
`y` in a finite subset of `[x - U, x + U]`, all with reduced denominators in `[Q, 2Q)`,
the sum of the absolute Gram entries against the fixed row is at most `27 U / W`. -/
lemma rational_rows {Q U : ℕ} (hq : 0 < Q) (hu : Q ≤ U) {W : ℝ} (hw : 1 ≤ W)
    (hw' : W ^ 8 ≤ Q) (x : ℤ) (r : ℚ) (hr : InBand Q r) (s : ℤ → ℚ) (S : Finset ℤ)
    (hh : ∀ y ∈ S, (x - y).natAbs ≤ U) (hs : ∀ y ∈ S, InBand Q (s y)) :
    ∑ y ∈ S, ‖rowGram Q r (s y) x y‖ ≤ 27 * U / W := by
  let F y := ‖rowGram Q r (s y) x y‖
  let T := S.filter fun y => 3 / W < F y
  have hw₀ : 0 < W := by linarith
  have ht : (T.card : ℝ) * W ≤ 6 * U := by
    apply few_offsets hq hu hw hw' x r hr s T
    · exact fun y hy => hh y (mem_filter.mp hy).1
    · exact fun y hy => hs y (mem_filter.mp hy).1
    · exact fun y hy => (mem_filter.mp hy).2
  have hc : (S.card : ℝ) ≤ 3 * U := by
    have hsub : S ⊆ Icc (x - U) (x + U) := by
      intro y hy
      have := hh y hy
      rw [mem_Icc]; omega
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    exact_mod_cast (show S.card ≤ 3 * U by omega)
  change ∑ y ∈ S, F y ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun y => 3 / W < F y) F]
  refine (add_le_add (sum_le_card_nsmul _ F 3 fun y hy =>
    rowGram_le hr (hs y (mem_filter.mp hy).1) _ _)
    (sum_le_card_nsmul _ F (3 / W) fun y hy => not_lt.mp (mem_filter.mp hy).2)).trans ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, le_div_iff₀ hw₀, add_mul, mul_assoc _ (3 / W),
    div_mul_cancel₀ _ hw₀.ne']
  have htc := (Nat.cast_le.mpr (card_filter_le S fun y => ¬3 / W < F y)).trans hc
  unfold T at ht
  linarith

end

end MathlibExt.Analysis.DiscreteQuadratic
