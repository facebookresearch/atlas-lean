/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Blocks
import MathlibExt.Dynamics.Ergodic.MaximalBirkhoff

/-! # Comparison at successive nested periods -/

@[expose] public noncomputable section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Topology

namespace PolynomialAverages

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {p : ℝ≥0∞} {f : X → ℝ}

private def difference (a : Poly) (q v : ℕ) :=
  residue a v - combine (residue a q) (avg (fun i => q * i) (v / q))

private def smooth (a : Poly) (q v t : ℕ) :=
  combine (difference a q v) (avg (fun i => v * i) t)

private theorem stride_center {q v L : ℕ} [NeZero L] (hq : 0 < q) (hv : 0 < v) (hqv : q ∣ v)
    (b : ZMod L) (hb : addOrderOf b ∣ v) :
    symbol (avg (fun i => q * i) (v / q)) (freq b) = if addOrderOf b ∣ q then 1 else 0 := by
  let z := ZMod.stdAddChar ((q : ZMod L) * b)
  have hz (i : ℕ) : phase (↑(q * i) * freq b) = z ^ i := by
    rw [phase_freq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, mul_comm (q : ZMod L),
      mul_assoc]
  have h := Nat.div_pos (Nat.le_of_dvd hv hqv) hq
  rw [symbol_poly]
  simp_rw [hz]
  split
  · rename_i hd
    have he : z = 1 := by
      unfold z
      rw [← nsmul_eq_mul, addOrderOf_dvd_iff_nsmul_eq_zero.mp hd, AddChar.map_zero_eq_one]
    simp [he, h.ne']
  · rename_i hd
    have he : z ≠ 1 := by
      unfold z
      rw [Ne, AddChar.IsPrimitive.zmod_char_eq_one_iff L (ZMod.isPrimitive_stdAddChar L),
        ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hd
    have hp : z ^ (v / q) = 1 := by
      unfold z
      rw [← AddChar.map_nsmul_eq_pow, ← nsmul_eq_mul q b, smul_smul, Nat.div_mul_cancel hqv,
        addOrderOf_dvd_iff_nsmul_eq_zero.mp hb, AddChar.map_zero_eq_one]
    have hh := geom_sum_mul z (v / q)
    rw [hp, sub_self] at hh
    rw [(mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr he), mul_zero]

private theorem smooth_symbol (a : Poly) (e A : ℕ) (heA : e ≤ A)
    (hd : Decay a e) : ∀ᶠ t : ℕ in atTop, ∀ θ : ℝ,
      ‖symbol (smooth a (period e A t) (period e A (2 * t)) t) θ‖ ≤ 100 / (t : ℝ) := by
  filter_upwards [hd, eventually_gt_atTop 0] with t ht ht₀
  intro θ
  let q := period e A t
  let v := period e A (2 * t)
  have hq : 0 < q := period_pos _ _ _
  have hv : 0 < v := period_pos _ _ _
  have hl : NeZero v := ⟨hv.ne'⟩
  have hqv : q ∣ v := period_dvd _ _ _
  have hle := Nat.le_of_dvd hv hqv
  have hdv := Nat.div_pos hle hq
  obtain ⟨b, hb, hnear⟩ := nearest hv (dvd_refl v) θ
  let φ := freq b
  have hb₀ : (center b).den ∣ v := by rwa [center_den]
  have hcenter : ‖symbol (difference a q v) φ‖ ≤ (t : ℝ)⁻¹ := by
    rw [difference, symbol_sub, symbol_combine, residue_center a b hb, stride_center hq hv hqv b hb]
    split
    · rename_i h
      rw [residue_center a b h, mul_one, ← center_cast, complete_eq a _ hv hb₀,
        complete_eq a _ hq (by rwa [center_den]), sub_self, norm_zero]
      positivity
    · rename_i h
      rw [mul_zero, sub_zero, ← center_cast, complete_eq a _ hv hb₀]
      apply ht
      rw [center_den]
      exact lt_of_not_ge fun h' => h (small_dvd_period ht₀ heA (addOrderOf_pos _) h')
  let J := avg (fun i => q * i) (v / q)
  have hJ (j) (hj : j < v / q) : q * j ≤ v :=
    (Nat.mul_le_mul_left _ hj.le).trans_eq (Nat.mul_div_cancel' hqv)
  have hg : 0 ≤ gap (θ - φ) := abs_nonneg _
  have hmain : ‖symbol (difference a q v) θ‖ ≤ (t : ℝ)⁻¹ + 24 * gap (v * θ) := by
    have hdiff : ‖symbol (difference a q v) θ - symbol (difference a q v) φ‖ ≤
        24 * gap (v * θ) := by
      rw [difference, symbol_sub, symbol_sub, symbol_combine, symbol_combine, sub_sub_sub_comm]
      apply (norm_sub_le _ _).trans
      have h₁ := residue_diff a hv θ φ
      have h₂ := residue_diff a hq θ φ
      have h₃ := mean_diff _ hdv hJ θ φ
      have hprod : ‖symbol (residue a q) θ * symbol J θ - symbol (residue a q) φ * symbol J φ‖ ≤
          2 * Real.pi * q * gap (θ - φ) + 2 * Real.pi * v * gap (θ - φ) := by
        apply (norm_sub_le_norm_sub_add_norm_sub _ (symbol (residue a q) φ * symbol J θ) _).trans
        rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
        exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (mean_norm _ hdv _)).trans h₂)
          ((mul_le_of_le_one_left (norm_nonneg _) (mean_norm _ hq _)).trans h₃)
      have hn : gap (θ - φ) * v ≤ gap (v * θ) := (le_div_iff₀ (by positivity)).mp hnear
      have hq' : (q : ℝ) ≤ v := by exact_mod_cast hle
      refine (add_le_add h₁ hprod).trans ?_
      linarith only [hn, mul_le_mul_of_nonneg_right hq' (show 0 ≤ 2 * Real.pi * gap (θ - φ)
        by positivity), mul_le_mul_of_nonneg_right Real.pi_lt_four.le
          (show 0 ≤ v * gap (θ - φ) by positivity)]
    exact (norm_le_norm_sub_add _ (symbol (difference a q v) φ)).trans (by linarith)
  let M := avg (fun i => v * i) t
  have hM : ‖symbol M θ‖ * gap (v * θ) ≤ (t : ℝ)⁻¹ := by
    unfold M
    rw [symbol_poly, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    simpa only [Nat.cast_mul, mul_comm (v : ℝ), mul_assoc] using linear_sum (v * θ) t
  rw [smooth, symbol_combine, norm_mul]
  apply (mul_le_mul_of_nonneg_right hmain (norm_nonneg _)).trans
  have ht' : 0 < (t : ℝ)⁻¹ := by positivity
  have hM₁ : ‖symbol M θ‖ ≤ 1 := mean_norm _ ht₀ _
  change _ * ‖symbol M θ‖ ≤ _
  rw [div_eq_mul_inv]
  linarith only [hM, ht', mul_le_mul_of_nonneg_left hM₁ ht'.le]

theorem weighted_mono (w g h : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ w i) (hw : Antitone w)
    (hgh : ∀ n : ℕ, |∑ i ∈ range n, g i| ≤ ∑ i ∈ range n, h i) (n : ℕ) :
    |∑ i ∈ range n, w i * g i| ≤ ∑ i ∈ range n, w i * h i := by
  have aux (f : ℕ → ℝ) : ∑ i ∈ range n, w i * f i =
      w (n - 1) * (∑ i ∈ range n, f i) + ∑ j ∈ range (n - 1),
        (w j - w (j + 1)) * ∑ i ∈ range (j + 1), f i := by
    simpa only [smul_eq_mul, sub_eq_add_neg, ← neg_mul, ← sum_neg_distrib, neg_add_rev,
      neg_neg] using sum_range_by_parts w f n
  rw [aux, aux]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul, abs_of_nonneg (h₀ _)]
    exact mul_le_mul_of_nonneg_left (hgh n) (h₀ _)
  · refine sum_le_sum fun j _ => ?_
    have hj := sub_nonneg.mpr (hw (Nat.le_succ j))
    rw [abs_mul, abs_of_nonneg hj]
    exact mul_le_mul_of_nonneg_left (hgh _) hj

private theorem mass_mono (a : Poly) (n : ℕ) : Monotone (mass a n) := by
  intro i j hij
  unfold mass
  exact min_le_min le_rfl (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)) (by positivity))

private theorem uniform_prefix (g : ℕ → ℝ) {C : ℝ} (hg : ∀ j, |g j| ≤ C) (N : ℕ) :
    |∑ j ∈ range N, g j| ≤ N * C := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range N) (fun i _ => hg i)

private theorem weight_prefix (a : Poly) (n q d : ℕ) (g : ℕ → ℝ) {C : ℝ}
    (hg : ∀ j, |g j| ≤ C) (hb : ∀ m, |∑ j ∈ range m, g j| ≤ d * C) :
    |∑ j ∈ range (a.height n), weight a n q j * g j| ≤ C * mass a n (d * q) := by
  have hC := (abs_nonneg _).trans (hg 0)
  let h (i : ℕ) := if i < d then C else 0
  have hh (m : ℕ) : |∑ j ∈ range m, g j| ≤ ∑ j ∈ range m, h j := by
    have hm : (range m).filter (fun i => i < d) = range (min m d) := by
      ext i; simp [lt_min_iff]
    unfold h
    rw [← sum_filter, hm, sum_const, card_range, nsmul_eq_mul]
    rcases le_total m d with h | h
    · rw [min_eq_left h]; exact uniform_prefix g hg _
    · rw [min_eq_right h]; exact hb _
  obtain ⟨hw, hw₀⟩ := weight_anti a n q
  apply (weighted_mono _ _ _ hw₀ hw hh _).trans
  simp only [h, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  rw [mul_comm C, ← weight_mass]
  apply mul_le_mul_of_nonneg_right _ hC
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ => hw₀ _)

private theorem grouped (d M : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ range (M * d), g j = ∑ i ∈ range M, ∑ k ∈ range d, g (i * d + k) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ M]

private def flatten (d : ℕ) (g : ℕ → ℝ) (j : ℕ) :=
  𝔼 k ∈ range d, g (j / d * d + k)

private theorem flatten_bound {d : ℕ} (hd : 0 < d) (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1)
    (a : Poly) (n q : ℕ) :
    |(∑ j ∈ range (a.height n), weight a n q j * flatten d g j) -
      ∑ j ∈ range (a.height n), weight a n q j * g j| ≤ 2 * mass a n (d * q) := by
  let f j := flatten d g j - g j
  have hf (j) : |f j| ≤ 2 := by
    apply (abs_sub _ _).trans
    have hh : |flatten d g j| ≤ 1 := by
      apply (abs_expect_le _ _).trans
      exact (expect_le_expect (fun i _ => hg _)).trans_eq (expect_const (nonempty_range_iff.mpr
        hd.ne') _)
    linarith [hg j]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply weight_prefix a n q d f hf
  intro m
  have hz : (∑ j ∈ range (m / d * d), f j) = 0 := by
    rw [grouped]
    refine sum_eq_zero fun i _ => ?_
    have he (k : ℕ) (hk : k ∈ range d) : flatten d g (i * d + k) =
        (∑ j ∈ range d, g (i * d + j)) / d := by
      have h : (i * d + k) / d = i := Nat.div_eq_of_lt_le (by omega)
        (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (mem_range.mp hk) _)
      rw [flatten, h, expect_eq_sum_div_card, card_range]
    unfold f
    rw [sum_sub_distrib, sum_congr rfl he, sum_const, card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity), sub_self]
  have he : m / d * d + m % d = m := by rw [mul_comm, Nat.div_add_mod]
  have h := sum_range_add f (m / d * d) (m % d)
  rw [he, hz, zero_add] at h
  rw [h]
  exact (uniform_prefix _ (fun i => hf _) _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.mod_lt m hd).le) (by norm_num))

private theorem flatten_eq (a : Poly) (n q d : ℕ) (hd : 0 < d) (g : ℕ → ℝ) :
    (∑ j ∈ range (a.height n), weight a n q j * flatten d g j) =
      ∑ i ∈ range (a.height n), weight a n (d * q) i * (𝔼 k ∈ range d, g (i * d + k)) := by
  let H := a.height n
  let F (j : ℕ) := weight a n q j * flatten d g j
  have hsum : (∑ j ∈ range H, F j) = ∑ j ∈ range (H * d), F j := by
    apply sum_subset (range_mono (Nat.le_mul_of_pos_right _ hd))
    intro j _ hj
    have h : H ≤ j := le_of_not_gt (mt mem_range.mpr hj)
    rw [show F j = _ from rfl]
    unfold F
    rw [weight_zero a h, zero_mul]
  rw [hsum, grouped]
  refine sum_congr rfl fun i _ => ?_
  have hw : weight a n (d * q) i = ∑ k ∈ range d, weight a n q (i * d + k) := by
    have h := sum_range_add (weight a n q) (i * d) d
    rw [weight_mass, weight_mass] at h
    rw [weight_apply, ← mul_assoc, Nat.succ_mul, ← mul_assoc, h, add_sub_cancel_left]
  rw [hw, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have h : (i * d + k) / d = i := Nat.div_eq_of_lt_le (by omega)
    (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (mem_range.mp hk) _)
  simp only [F, flatten, h]

private theorem shift_bound {t : ℕ} (ht : 0 < t) (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 2)
    (a : Poly) (n v : ℕ) :
    |(∑ j ∈ range (a.height n), weight a n v j * g j) -
      ∑ j ∈ range (a.height n), weight a n v j * (𝔼 k ∈ range t, g (k + j))| ≤
        4 * mass a n (t * v) := by
  let f j := g j - 𝔼 k ∈ range t, g (k + j)
  have hf (j) : |f j| ≤ 4 := by
    apply (abs_sub _ _).trans
    have hh : |𝔼 k ∈ range t, g (k + j)| ≤ 2 := (abs_expect_le _ _).trans
      ((expect_le_expect (fun k _ => hg _)).trans_eq
        (expect_const (nonempty_range_iff.mpr ht.ne') _))
    linarith [hg j]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply weight_prefix a n v t f hf
  intro m
  have he : (∑ j ∈ range m, f j) =
      𝔼 k ∈ range t, ((∑ j ∈ range k, g j) - ∑ j ∈ range k, g (m + j)) := by
    unfold f
    rw [sum_sub_distrib, ← expect_sum_comm, ← expect_const (nonempty_range_iff.mpr ht.ne')
      (∑ j ∈ range m, g j), ← expect_sub_distrib]
    refine expect_congr rfl fun k _ => ?_
    have hh := sum_range_add g m k
    rw [add_comm m k, sum_range_add g k m] at hh
    linarith
  rw [he]
  apply (abs_expect_le _ _).trans
  apply le_trans _ (expect_const (nonempty_range_iff.mpr ht.ne') (t * (4 : ℝ))).le
  refine expect_le_expect fun k hk => (abs_sub _ _).trans ?_
  have hh := uniform_prefix (fun j => g (m + j)) (fun i => hg _) k
  have hkt : (k : ℝ) < t := by exact_mod_cast mem_range.mp hk
  linarith [uniform_prefix g hg k]

private def remainder (a : Poly) (q v t n : ℕ) : Kernel :=
  comparison a v n - comparison a q n -
    combine (smooth a q v t) (dilation (weight a n v) v)

private theorem test_remainder (a : Poly) {q v t n : ℕ} (hq : 0 < q) (hv : 0 < v)
    (hqv : q ∣ v) (ht : 0 < t) (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    |orbit (remainder a q v t n) Nat.succ f 0| ≤ 6 * mass a n (t * v) := by
  let d := v / q
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hv hqv) hq
  have hv' : d * q = v := Nat.div_mul_cancel hqv
  let Q := orbit (residue a q) Nat.succ f
  let V := orbit (residue a v) Nat.succ f
  let U := orbit (avg (fun j => q * j) d) Nat.succ Q
  let D := orbit (difference a q v) Nat.succ f
  let F (j : ℕ) := Q (q * j)
  let G (j : ℕ) := D (v * j)
  have hd' (x : ℕ) : D x = V x - U x := by
    unfold D difference
    rw [orbit_sub, orbit_combine]
  have hp (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) (r : ℕ → ℕ) {k : ℕ} (hk : 0 < k) (x : ℕ) :
      |orbit (avg r k) Nat.succ g x| ≤ 1 := by
    rw [orbit_avg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ)⁻¹),
      inv_mul_le_iff₀ (by positivity)]
    exact uniform_prefix _ (fun _ => hg _) _
  have hQ (j : ℕ) : |Q j| ≤ 1 := hp f hf _ hq j
  have hV (j : ℕ) : |V j| ≤ 1 := hp f hf _ hv j
  have hU (j : ℕ) : |U j| ≤ 1 := hp Q hQ _ hd j
  have hG (j : ℕ) : |G j| ≤ 2 := by
    rw [show G j = V (v * j) - U (v * j) from hd' _]
    simpa only [one_add_one_eq_two] using
      (abs_sub _ _).trans (add_le_add (hV (v * j)) (hU (v * j)))
  have hU' (i : ℕ) : U (v * i) = 𝔼 k ∈ range d, F (i * d + k) := by
    unfold U
    rw [orbit_avg, expect_eq_sum_div_card, card_range, inv_mul_eq_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.succ_iterate, show v * i + q * k = q * (i * d + k) by rw [← hv']; ring]
  have hsm (i : ℕ) : orbit (smooth a q v t) Nat.succ f (v * i) =
      𝔼 k ∈ range t, G (k + i) := by
    rw [smooth, orbit_combine, orbit_avg, expect_eq_sum_div_card, card_range, inv_mul_eq_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.succ_iterate, show v * i + v * k = v * (k + i) by ring]
  have h₁ := flatten_bound hd F (fun j => hQ _) a n q
  rw [flatten_eq a _ _ _ hd, hv'] at h₁
  simp_rw [← hU'] at h₁
  have h₂ := shift_bound ht G hG a n v
  let S (w : ℕ → ℝ) := ∑ j ∈ range (a.height n), weight a n v j * w j
  have he : S G = S (fun i => V (v * i)) - S (fun i => U (v * i)) := by
    simp only [S, G, hd', mul_sub, sum_sub_distrib]
  have hm : mass a n v ≤ mass a n (t * v) := mass_mono a n (Nat.le_mul_of_pos_left v ht)
  simp only [remainder, orbit_sub, comparison, orbit_combine, orbit_dilation, orbit_weight,
    ← Function.iterate_mul, Nat.succ_iterate, zero_add, hsm]
  change |S (fun i => V (v * i)) - (∑ j ∈ range (a.height n), weight a n q j * F j) -
    S (fun i => 𝔼 k ∈ range t, G (k + i))| ≤ _
  change |S (fun i => U (v * i)) - _| ≤ _ at h₁
  change |S G - S (fun i => 𝔼 k ∈ range t, G (k + i))| ≤ _ at h₂
  rw [he] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

private theorem reblock (a : Poly) {q v t n : ℕ} (hq : 0 < q) (hv : 0 < v) (hqv : q ∣ v)
    (ht : 0 < t) :
    let w := remainder a q v t n
    ∑ i ∈ w.support, |w i| ≤ 6 * mass a n (t * v) := by
  intro w
  let f (i : ℕ) : ℝ := if 0 ≤ w i then 1 else -1
  have hf (i : ℕ) : |f i| ≤ 1 := by unfold f; split <;> simp
  have he : ∑ i ∈ w.support, |w i| = orbit w Nat.succ f 0 := by
    unfold orbit Finsupp.sum
    refine sum_congr rfl fun i _ => ?_
    simp only [Nat.succ_iterate, zero_add, f]
    split <;> [rw [abs_of_nonneg (by assumption), mul_one];
      rw [abs_of_neg (by linarith), mul_neg, mul_one]]
  rw [he]
  exact (le_abs_self _).trans (test_remainder a hq hv hqv ht f hf)

open StatMech.Birkhoff in
private theorem maximal (a : Poly) (hT : MeasurePreserving T μ μ) (hf : Integrable f μ)
    {v : ℕ} (hv : 0 < v) {ε : ℝ} (hε : 0 < ε) :
    ε * μ.real {x | ∃ n : ℕ, 0 < n ∧ ε < |orbit (dilation (weight a n v) v) T f x|} ≤
      ∫ x, |f x| ∂μ := by
  let g (x : X) := |f x|
  let E := maximalLevelSet (T^[v]) g ε
  have hm : Monotone E := by
    intro i j hij x hx
    obtain ⟨k, hk, he⟩ := exists_eq_maxBirkhoff (T := T^[v]) (f := fun y => g y - ε) i x
    exact lt_of_lt_of_le (he.symm ▸ (show 0 < maxBirkhoff (T^[v]) (fun y => g y - ε) i x from hx)
      : 0 < birkhoffSum (T^[v]) (fun y => g y - ε) k x)
      (birkhoffSum_le_maxBirkhoff (hk.trans hij) x)
  have hbound : ε * μ.real (⋃ i, E i) ≤ ∫ x, g x ∂μ := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hm)
    apply le_of_tendsto' (ht.const_mul ε)
    intro i
    exact (hopf_maximal_inequality (hT.iterate v) hf.abs ε i).trans
      (setIntegral_le_integral hf.abs (ae_of_all μ fun x => abs_nonneg _))
  apply le_trans _ hbound
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro x ⟨n, hn, hx⟩
  by_contra h
  have hsum (i : ℕ) : |∑ j ∈ range i, f ((T^[v])^[j] x)| ≤ ∑ _j ∈ range i, ε := by
    have hz : maxBirkhoff (T^[v]) (fun y => g y - ε) i x ≤ 0 :=
      le_of_not_gt fun he => h (Set.mem_iUnion.mpr ⟨i, he⟩)
    have hh := (birkhoffSum_le_maxBirkhoff le_rfl x).trans hz
    rw [birkhoffSum, sum_sub_distrib, sub_nonpos] at hh
    exact (abs_sum_le_sum_abs _ _).trans hh
  rw [orbit_dilation, orbit_weight] at hx
  obtain ⟨hw, hw₀⟩ := weight_anti a n v
  have hu := weighted_mono _ _ _ hw₀ hw hsum (a.height n)
  rw [← sum_mul, weight_total a hn hv, one_mul] at hu
  exact hx.not_ge hu

omit [IsProbabilityMeasure μ] in
private theorem orbit_l1 (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (w : Kernel) :
    ∫ x, |orbit w T f x| ∂μ ≤ (∑ j ∈ w.support, |w j|) * ∫ x, |f x| ∂μ := by
  have hi (j : ℕ) (hj : j ∈ w.support) : Integrable (fun x => |w j| * |f (T^[j] x)|) μ :=
    ((hT.iterate j).integrable_comp_of_integrable hf.abs).const_mul _
  have h (x : X) : |orbit w T f x| ≤ ∑ j ∈ w.support, |w j| * |f (T^[j] x)| := by
    simpa only [orbit, Finsupp.sum, abs_mul] using
      abs_sum_le_sum_abs (fun j => w j * f (T^[j] x)) w.support
  apply (integral_mono (orbit_integrable hT hf w).abs
    (integrable_finsetSum w.support hi) h).trans_eq
  rw [integral_finsetSum _ hi, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, StatMech.Kingman.integral_comp_iterate T hT
    (fun x => |f x|) hf.abs.aestronglyMeasurable]

private theorem mass_tail (a : Poly) (m e A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ s : ℕ,
      mass a (scale m (t ^ (e + 2) + s)) (t * period e A (2 * t)) ≤
        2 * (ratio m)⁻¹ ^ s / (t : ℝ) ^ 2 := by
  let d := a.P.natDegree
  filter_upwards [period_small e A m (1 + 2 * d), eventually_gt_atTop 0] with t ht ht₀
  intro s
  let i := t ^ (e + 2)
  let v := period e A (2 * t)
  have hr := zero_lt_one.trans (ratio_gt m)
  have hd : 0 < d := a.deg
  have h₁ : t * v * (t ^ 2) ^ d ≤ a.height (scale m i) := by
    rw [← pow_mul, mul_comm t v, mul_assoc, ← pow_succ', add_comm (2 * d) 1]
    exact ht.1.le.trans ((Nat.le_mul_of_pos_right _ (pow_pos ht₀ _)).trans
      (ht.2.le.trans (a.height_ge _)))
  have h₂ := height_growth a m (Nat.le_add_right i s)
  rw [Nat.add_sub_cancel_left] at h₂
  have h₃ : (↑(t * v) : ℝ) * ((t : ℝ) ^ 2) ^ d ≤ a.height (scale m i) := by exact_mod_cast h₁
  have hh : 0 < (a.height (scale m (i + s)) : ℝ) := by
    exact_mod_cast height_pos a (scale_pos _ _)
  apply (min_le_right _ _).trans
  rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity)
    (show 0 < (a.P.natDegree : ℝ) by exact_mod_cast hd), Real.rpow_natCast, div_pow,
    div_le_div_iff₀ hh (by positivity)]
  exact h₃.trans h₂

private theorem smooth_mean (a : Poly) {q v t k : ℕ} (hq : 0 < q) (hv : 0 < v)
    (hqv : q ∣ v) (ht : 0 < t) {L : ℕ} [NeZero L] :
    MeanBound k (2 ^ (2 * k - 1) * (1 + 1)) (symbol (smooth a q v t) ∘ (freq (L := L))) := by
  let M := avg (fun i => v * i) t
  let U := combine (residue a q) (avg (fun i => q * i) (v / q))
  have hM : Contract k M := Contract.avg _ _ ht
  have hQ : Contract k U := Contract.combine (Contract.avg _ _ hq)
    (Contract.avg _ _ (Nat.div_pos (Nat.le_of_dvd hv hqv) hq))
  have hV : Contract k (residue a v) := Contract.avg _ _ hv
  have he : symbol (smooth a q v t) ∘ (freq (L := L)) =
      symbol (combine (residue a v) M) ∘ freq - symbol (combine U M) ∘ freq := by
    funext j
    simp only [Function.comp_apply, Pi.sub_apply, smooth, difference, symbol_combine, symbol_sub,
      sub_mul, U, M]
  rw [he]
  exact (hV.combine hM).mean.sub (hQ.combine hM).mean

private theorem remainder_ae (a : Poly) (m e A : ℕ) (hT : MeasurePreserving T μ μ)
    (hf : Integrable f μ) : ∀ᵐ x ∂μ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ j : ℕ in atTop,
      ∀ i ≥ (2 ^ j) ^ (e + 2), |orbit (remainder a (period e A (2 ^ j))
        (period e A (2 ^ (j + 1))) (2 ^ j) (scale m i)) T f x| ≤ u j := by
  let P (j : ℕ) := period e A (2 ^ j)
  let W (j s : ℕ) := remainder a (P j) (P (j + 1)) (2 ^ j)
    (scale m ((2 ^ j) ^ (e + 2) + s))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1 : ℕ) < 2)).eventually (mass_tail a m e A))
  let F (i : ℕ × ℕ) (x : X) := if N ≤ i.1 then |orbit (W i.1 i.2) T f x| else 0
  have hF (i : ℕ × ℕ) (x : X) : 0 ≤ F i x := by unfold F; split <;> simp
  have hi (i : ℕ × ℕ) : Integrable (F i) μ := by
    by_cases h : N ≤ i.1
    · simpa only [F, ite_eq_left h] using (orbit_integrable hT hf (W i.1 i.2)).abs
    · simp [F, h]
  let r := (ratio m)⁻¹
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans (ratio_gt m))
  have hs := summable_geometric_of_lt_one hr.le (inv_lt_one_of_one_lt₀ (ratio_gt m))
  let M := ∫ x, |f x| ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hsum : Summable (fun i : ℕ × ℕ => ∫ x, F i x ∂μ) := by
    have h₁ := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 ^ 2 : ℝ)⁻¹)
      (by norm_num)
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (hF i)) ?_
      ((h₁.mul_of_nonneg hs (fun _ => by dsimp; positivity)
        (fun _ => by dsimp; positivity)).mul_right (12 * M))
    rintro ⟨j, s⟩
    change (∫ x, F (j, s) x ∂μ) ≤ ((2 ^ 2 : ℝ)⁻¹ ^ j * r ^ s) * (12 * M)
    by_cases h : N ≤ j
    swap
    · simp only [F, ite_eq_right h, integral_zero]; positivity
    simp only [F, ite_eq_left h]
    apply (orbit_l1 hT hf _).trans
    have hd : P j ∣ P (j + 1) := by unfold P; rw [pow_succ']; exact period_dvd _ _ _
    have hmass := hN j h s
    rw [← pow_succ' 2] at hmass
    have hw : ∑ i ∈ (W j s).support, |W j s i| ≤ 6 * (2 * r ^ s / ((2 ^ j : ℕ) : ℝ) ^ 2) :=
      (reblock a (period_pos _ _ _) (period_pos _ _ _) hd (by positivity)).trans
        (mul_le_mul_of_nonneg_left hmass (by norm_num))
    apply (mul_le_mul_of_nonneg_right hw hM).trans_eq
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow ((2 : ℝ) ^ 2), ← pow_mul 2 j 2,
      ← pow_mul 2 2 j, mul_comm j 2]
    ring
  filter_upwards [summable_ae F hF hi hsum] with x hx
  refine ⟨fun j => ∑' i, F (j, i) x, hx.prod, ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  intro i hi'
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hi'
  have hh := ((summable_prod_of_nonneg (f := fun p => F p x) (fun _ => hF _ _)).mp hx).1 j
  have h := hh.le_tsum s fun i _ => hF _ _
  simpa only [F, ite_eq_left hj, W, P] using h

private theorem smooth_l1 (a : Poly) (e A : ℕ) (heA : e ≤ A) (hd : Decay a e)
    (hT : MeasurePreserving T μ μ) (hp : 1 < p) (hpt : p ≠ ∞) (hf : MemLp f p μ) :
    ∃ (r D : ℝ), 0 < r ∧ r < 1 ∧ 0 < D ∧ ∀ᶠ j : ℕ in atTop,
      (∫ x, |orbit (smooth a (period e A (2 ^ j)) (period e A (2 ^ (j + 1))) (2 ^ j)) T f x|
        ∂μ) ≤ D * (r ^ j) ^ 2 := by
  have hp' : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  obtain ⟨k, hk, hkp⟩ := choose_exponent hp'
  let C := 100 + (2 : ℝ) ^ (2 * k - 1) * (1 + 1)
  have hC : 0 < C := by unfold C; positivity
  let M := 1 + ∫ x, ‖f x‖ ^ p.toReal ∂μ
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _)
  let r := (ratio k)⁻¹
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans (ratio_gt k))
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (ratio_gt k)
  refine ⟨Real.sqrt r, 2 * (1 + C ^ 2 + C) * M, Real.sqrt_pos.mpr hr,
    (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hr'), by positivity, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually
    (smooth_symbol a e A heA hd)] with j hj
  let u := ratio k ^ j
  have hu : 0 < u := pow_pos (zero_lt_one.trans (ratio_gt k)) _
  have he : u ^ (k + 1) = ((2 ^ j : ℕ) : ℝ) := by
    unfold u ratio
    rw [← pow_mul, mul_comm j, pow_mul, one_div, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      Real.rpow_inv_natCast_pow (by norm_num) (by omega), Nat.cast_pow, Nat.cast_ofNat]
  let w := smooth a (period e A (2 ^ j)) (period e A (2 ^ (j + 1))) (2 ^ j)
  have he' : (Real.sqrt r ^ j) ^ 2 = u⁻¹ := by
    rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hr.le, inv_pow]
  apply le_trans (b := 2 * ((1 + C ^ 2 + C) / u) * M)
  · have hh := transfer hT hp hpt hf (s := {0}) (singleton_nonempty 0) (fun _ => w)
      (C := (1 + C ^ 2 + C) / u) (by
        apply frequently_atTop.mpr
        intro b
        have hl : NeZero (b + 1) := ⟨by omega⟩
        refine ⟨b + 1, by omega, hl, ?_⟩
        intro g
        have hq : period e A (2 ^ j) ∣ period e A (2 ^ (j + 1)) := by
          rw [pow_succ']; exact period_dvd _ _ _
        have hmean : MeanBound k C (symbol w ∘ (freq (L := b + 1))) :=
          (smooth_mean a (period_pos _ _ _) (period_pos _ _ _) hq (by positivity)).mono
            (le_add_of_nonneg_left (by norm_num))
        have hsym (z : ZMod (b + 1)) : ‖symbol w (freq z)‖ ≤ C / u ^ (k + 1) := by
          unfold w
          rw [he, pow_succ' 2 j]
          exact (hj _).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right
            (by positivity)) (by positivity))
        simpa only [multiplier_symbol, sup'_singleton] using
          truncate hk hkp hC hu (symbol w ∘ freq) hsym hmean g)
    simpa only [sup'_singleton, w, M] using hh
  · rw [he']; exact le_of_eq (by ring)

theorem period_tail_ae (a : Poly) (m e A : ℕ) (heA : e ≤ A) (hd : Decay a e)
    (hT : MeasurePreserving T μ μ) (hp : 1 < p) (hpt : p ≠ ∞) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ j : ℕ in atTop,
      ∀ i ≥ (2 ^ j) ^ (e + 2),
        |orbit (comparison a (period e A (2 ^ (j + 1))) (scale m i)) T f x -
          orbit (comparison a (period e A (2 ^ j)) (scale m i)) T f x| ≤ u j := by
  obtain ⟨r, D, hr, hr', hD, hh⟩ := smooth_l1 a e A heA hd hT hp hpt hf
  let q (j : ℕ) := period e A (2 ^ j)
  let w (j : ℕ) := smooth a (q j) (q (j + 1)) (2 ^ j)
  let g (j : ℕ) := orbit (w j) T f
  let S (j : ℕ) := {x | ∃ n : ℕ, 0 < n ∧ r ^ j <
    |orbit (dilation (weight a n (q (j + 1))) (q (j + 1))) T (g j) x|}
  have hs := summable_geometric_of_lt_one hr.le hr'
  have hi := hf.integrable hp.le
  have hsum : Summable (fun j => μ.real (S j)) := by
    refine Summable.of_norm_bounded_eventually (hs.mul_left D) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hh] with j hj
    rw [Real.norm_of_nonneg measureReal_nonneg]
    apply le_of_mul_le_mul_left _ (pow_pos hr j)
    have hb : r ^ j * μ.real (S j) ≤ ∫ x, |g j x| ∂μ :=
      maximal a hT (orbit_integrable hT hi (w j)) (period_pos _ _ _) (pow_pos hr j)
    exact hb.trans (hj.trans_eq (by ring))
  have htop : ∑' j, μ (S j) ≠ ∞ := by
    have he : ENNReal.ofReal (∑' j, μ.real (S j)) = ∑' j, μ (S j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg) hsum]
      exact tsum_congr fun j => ENNReal.ofReal_toReal (measure_ne_top μ (S j))
    rw [← he]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htop, remainder_ae a m e A hT hi] with x hx hx'
  obtain ⟨u, hu, hu'⟩ := hx'
  refine ⟨fun j => u j + r ^ j, hu.add hs, ?_⟩
  filter_upwards [hx, hu'] with j hj hj'
  intro i hji
  let v := dilation (weight a (scale m i) (q (j + 1))) (q (j + 1))
  have hv : |orbit v T (g j) x| ≤ r ^ j :=
    le_of_not_gt fun h => hj ⟨scale m i, scale_pos m i, h⟩
  have hb := hj' i hji
  rw [remainder, orbit_sub, orbit_sub, orbit_combine] at hb
  have hbound := (abs_add_le _ _).trans (add_le_add hb hv)
  change |(_ - orbit v T (g j) x) + orbit v T (g j) x| ≤ _ at hbound
  rw [sub_add_cancel] at hbound
  exact hbound

end PolynomialAverages
