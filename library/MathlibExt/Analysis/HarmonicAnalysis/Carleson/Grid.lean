/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.PSeries

/-!
# Cyclic grids for Fourier sums

The grid at depth `D` has 64 samples in each of the `2 ^ D` finest time cells.
Frequencies are integers, mapped to residues only when evaluating a character.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace MathlibExt.Analysis.HarmonicAnalysis.Carleson

/-- Frequency width at level `l`. -/
abbrev width (l : ℕ) : ℕ := 2 ^ l

/-- The grid for maximal frequency width `2 ^ D`. -/
abbrev Point (D : ℕ) := ZMod (width (D + 6))

/-- Time length of a cell, in periods. -/
def len (l : ℕ) : ℝ := (width l : ℝ)⁻¹

/-- Left endpoint of time cell `j` at level `l`, in grid units. -/
def center (D l j : ℕ) : Point D := ↑(j * width (D + 6 - l))

/-- Half-open time cell. -/
def cell (D l j : ℕ) : Finset (Point D) :=
  univ.filter fun x => x.val / width (D + 6 - l) = j

/-- Circular distance, in periods. -/
def gap {D : ℕ} (x y : Point D) : ℝ :=
  ((x - y).valMinAbs.natAbs : ℝ) * len (D + 6)

/-- Reciprocal distance weight at scale `2⁻ˡ`. -/
def weight {D : ℕ} (l : ℕ) (x y : Point D) : ℝ := (1 + width l * gap x y)⁻¹

/-- Normalized sum over a set of grid points. -/
def mass {D : ℕ} (s : Finset (Point D)) (f : Point D → ℝ) : ℝ :=
  len (D + 6) * ∑ x ∈ s, f x

/-- Normalized scalar product, linear in the first variable. -/
def pair {D : ℕ} (f g : Point D → ℂ) : ℂ :=
  (width (D + 6) : ℂ)⁻¹ * ∑ x, f x * conj (g x)

/-- Standard character at the residue of `k` modulo `2 ^ l`. -/
def phase (l : ℕ) (k : ℤ) : ℂ := ZMod.stdAddChar (k : ZMod (width l))

/-- A single mode on the sample grid. -/
def wave {D : ℕ} (k : ℤ) (x : Point D) : ℂ := ZMod.stdAddChar ((k : Point D) * x)

/-- Fourier synthesis over integer frequencies in `[-B, B]`. -/
def synth {D : ℕ} (B : ℕ) (a : ℤ → ℂ) (x : Point D) : ℂ :=
  ∑ n ∈ Icc (-(B : ℤ)) B, a n * wave n x

/-- Squared coefficient norm on the frequency interval. -/
def energy (B : ℕ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ Icc (-(B : ℤ)) B, ‖a n‖ ^ 2

/-- A fitting grid has `D ≥ 12` and `4B + 4 ≤ 2 ^ D`, leaving room for the packets. -/
def Fits (B D : ℕ) : Prop := 12 ≤ D ∧ 4 * B + 4 ≤ width D

/-- A grid wave has modulus one by `AddChar.norm_apply` for the standard character. -/
@[simp] theorem norm_wave {D : ℕ} (k : ℤ) (x : Point D) : ‖wave k x‖ = 1 :=
  AddChar.norm_apply ZMod.stdAddChar ((k : Point D) * x)

/-- A scalar phase has modulus one by `AddChar.norm_apply` on `ZMod (width l)`. -/
@[simp] theorem norm_phase (l : ℕ) (k : ℤ) : ‖phase l k‖ = 1 :=
  AddChar.norm_apply ZMod.stdAddChar (k : ZMod (width l))

/-- Phases multiply under addition of integer indices by `AddChar.map_add_eq_mul`. -/
theorem phase_add (l : ℕ) (k k' : ℤ) : phase l (k + k') = phase l k * phase l k' := by
  rw [phase, Int.cast_add, AddChar.map_add_eq_mul]; rfl

/-- Conjugating a phase negates its integer index by `AddChar.map_neg_eq_conj`. -/
@[simp] theorem conj_phase (l : ℕ) (k : ℤ) : conj (phase l k) = phase l (-k) := by
  rw [phase, phase, Int.cast_neg, AddChar.map_neg_eq_conj]

private theorem char_sum (l : ℕ) (n : ℤ) (h : |n| < width l) :
    ∑ x : ZMod (width l), ZMod.stdAddChar ((n : ZMod (width l)) * x) =
      if n = 0 then (width l : ℂ) else 0 := by
  split_ifs with hn
  · simp [hn, ZMod.card]
  have hnz : (n : ZMod (width l)) ≠ 0 := by
    intro he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 n (width l)).mp (by simpa using he.symm)
    have hab := abs_lt.mp h
    exact hn (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (by simpa using hd : (width l : ℤ) ∣ n)
      (by rw [Int.natAbs_natCast]; omega))
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ hnz)

/-- Time summation kills nonzero differences smaller than a frequency cell. -/
theorem sum_phase_mul (l : ℕ) (n : ℤ) (h : |n| < width l) :
    ∑ j ∈ range (width l), phase l (n * j) = if n = 0 then (width l : ℂ) else 0 := by
  rw [← char_sum l n h]
  refine sum_bij (fun j _ => (j : ZMod (width l))) (by simp) ?_ ?_ ?_
  · intro i hi j hj hij
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val hij
  · exact fun x _ => ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val _⟩
  · intro i _
    rw [phase, Int.cast_mul, Int.cast_natCast]

/-- Orthogonality on an interval of length less than the grid order. -/
theorem pair_wave (D : ℕ) (m n : ℤ) (h : |m - n| < width (D + 6)) :
    pair (D := D) (wave m) (wave n) = if m = n then 1 else 0 := by
  unfold pair wave
  simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_mul, ← Int.cast_sub, char_sum _ _ h, sub_eq_zero]
  split_ifs <;> simp [width]

/-- The first slot distributes over finite sums. -/
theorem pair_sum_left {ι : Type*} {D : ℕ} (s : Finset ι) (f : ι → Point D → ℂ)
    (g : Point D → ℂ) : pair (fun x => ∑ i ∈ s, f i x) g = ∑ i ∈ s, pair (f i) g := by
  simp only [pair, sum_mul, ← mul_sum]
  rw [sum_comm]

/-- The second slot distributes over finite sums. -/
theorem pair_sum_right {ι : Type*} {D : ℕ} (s : Finset ι) (g : ι → Point D → ℂ)
    (f : Point D → ℂ) : pair f (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, pair f (g i) := by
  simp only [pair, map_sum, mul_sum]
  rw [sum_comm]

/-- Scalar multiplication in the first slot of the normalized pairing. -/
theorem pair_mul_left {D : ℕ} (c : ℂ) (f g : Point D → ℂ) :
    pair (fun x => c * f x) g = c * pair f g := by
  simp only [pair, mul_assoc, ← mul_sum]
  ring

/-- Scalar multiplication in the second slot conjugates the scalar. -/
theorem pair_mul_right {D : ℕ} (c : ℂ) (f g : Point D → ℂ) :
    pair f (fun x => c * g x) = conj c * pair f g := by
  unfold pair
  simp_rw [map_mul, mul_left_comm (f _) (conj c), ← mul_sum]
  ring

/-- The diagonal pairing is the mean square. -/
theorem pair_self {D : ℕ} (f : Point D → ℂ) :
    pair f f = ↑(mass univ (fun x => ‖f x‖ ^ 2)) := by
  simp [pair, mass, len, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For `Fits B D`, the mean square of synthesis on `[-B,B]` equals the coefficient energy. -/
theorem mass_synth_sq {B D : ℕ} (h : Fits B D) (a : ℤ → ℂ) :
    mass (D := D) univ (fun x => ‖synth B a x‖ ^ 2) = energy B a := by
  apply Complex.ofReal_injective
  rw [← pair_self, energy, Complex.ofReal_sum]
  unfold synth
  rw [pair_sum_left _ (fun n x => a n * wave n x)]
  refine sum_congr rfl fun n hn => ?_
  rw [pair_mul_left, pair_sum_right _ (fun k x => a k * wave k x)]
  have step (k : ℤ) (hk : k ∈ Icc (-(B : ℤ)) B) : |n - k| < width (D + 6) := by
    have h1 := h.2
    have h2 : width D ≤ width (D + 6) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [mem_Icc] at hn hk
    exact abs_lt.mpr (by omega)
  rw [sum_eq_single_of_mem n hn]
  · rw [pair_mul_right, pair_wave _ _ _ (step _ hn), ite_eq_left rfl, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  · intro k hk hkn
    rw [pair_mul_right, pair_wave _ _ _ (step _ hk), ite_eq_right (Ne.symm hkn), mul_zero]

/-- For `l ≤ D + 6`, the number of cells times the samples per cell equals the grid size.
This is `pow_mul_pow_sub` at base two. -/
theorem width_mul {D l : ℕ} (hl : l ≤ D + 6) :
    width l * width (D + 6 - l) = width (D + 6) :=
  pow_mul_pow_sub (2 : ℕ) hl

/-- For `l ≤ D + 6`, scaling the circular distance by `2 ^ l` gives the distance in cells. -/
theorem scaled_gap {D l : ℕ} (hl : l ≤ D + 6) (x y : Point D) :
    width l * gap x y = ((x - y).valMinAbs.natAbs : ℝ) / width (D + 6 - l) := by
  have h : (width l : ℝ) * width (D + 6 - l) = width (D + 6) := by exact_mod_cast width_mul hl
  unfold gap len
  rw [← h]
  field_simp

/-- The circular gap is subadditive. -/
theorem gap_triangle {D : ℕ} (x y z : Point D) : gap x z ≤ gap x y + gap y z := by
  have he := (ZMod.natAbs_valMinAbs_add_le (x - y) (y - z)).trans (Int.natAbs_add_le _ _)
  rw [sub_add_sub_cancel] at he
  unfold gap
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by unfold len; positivity)

/-- Reversing the order preserves the gap by `ZMod.natAbs_valMinAbs_neg`. -/
theorem gap_comm {D : ℕ} (x y : Point D) : gap x y = gap y x := by
  unfold gap
  rw [← neg_sub x y, ZMod.natAbs_valMinAbs_neg]

/-- Weight bounds independent of the level. -/
theorem weight_mem {D : ℕ} (l : ℕ) (x y : Point D) : weight l x y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold weight gap len
  exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))⟩

/-- The number of grid points in a time cell. -/
private theorem card_cell {D l j : ℕ} (hl : l ≤ D + 6) (hj : j < width l) :
    (cell D l j).card = width (D + 6 - l) := by
  let q := width (D + 6 - l)
  have hq : 0 < q := by unfold q width; positivity
  have hu : (j + 1) * q ≤ width (D + 6) :=
    (Nat.mul_le_mul_right q hj).trans_eq (width_mul hl)
  have he : (cell D l j).image ZMod.val = Ico (j * q) ((j + 1) * q) := by
    ext k
    have hk : k / q = j ↔ j * q ≤ k ∧ k < (j + 1) * q := by
      rw [← Nat.le_div_iff_mul_le hq, ← Nat.div_lt_iff_lt_mul hq]; omega
    rw [mem_image, mem_Ico, ← hk]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (mem_filter.mp hx).2
    · intro h
      have hv : (k : Point D).val = k := ZMod.val_natCast_of_lt ((hk.mp h).2.trans_le hu)
      exact ⟨k, mem_filter.mpr ⟨mem_univ _, hv.symm ▸ h⟩, hv⟩
  rw [← card_image_of_injective _ (ZMod.val_injective _), he, Nat.card_Ico, add_mul, one_mul,
    Nat.add_sub_cancel_left]

private def shell (q : ℕ) (v : ℤ) : ℤ := v / (q : ℤ)

private def majorant (i : ℤ) : ℝ := (if i = 0 then 1 else 0) + 1 / (i : ℝ) ^ 2

private theorem maj_nonneg (i : ℤ) : 0 ≤ majorant i := by unfold majorant; split <;> positivity

private theorem maj_sum : Summable majorant := by
  have hs : Summable (fun i : ℤ => if i = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  exact hs.add (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))

private theorem maj_pos : 0 < ∑' i, majorant i :=
  (by norm_num [majorant] : 0 < majorant 0).trans_le (maj_sum.le_tsum 0 (fun i _ => maj_nonneg i))

/-- Uniform bound for finite sums of shifted inverse squares of integers. -/
theorem sum_modes_le : ∃ C : ℝ, 0 < C ∧ ∀ V : Finset ℤ,
    ∑ k ∈ V, (1 + |(k : ℝ)|)⁻¹ ^ 2 ≤ C := by
  refine ⟨_, maj_pos, fun V => le_trans ?_ (maj_sum.sum_le_tsum V fun i _ => maj_nonneg i)⟩
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = 0
  · simp [hi, majorant]
  rw [majorant, ite_eq_right hi, zero_add, one_div, inv_pow, ← sq_abs (i : ℝ)]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)

private theorem weight_le_majorant {D l : ℕ} (hl : l ≤ D + 6) (x y : Point D) :
    weight l x y ^ 2 ≤ majorant (shell (width (D + 6 - l)) (x - y).valMinAbs) := by
  rw [weight, scaled_gap hl]
  generalize (x - y).valMinAbs = v
  let q := width (D + 6 - l)
  have hq : 0 < q := by unfold q width; positivity
  have hr : 0 < (q : ℝ) := by positivity
  have hi : (shell q v).natAbs * q ≤ v.natAbs + q := by
    have he : shell q v * (q : ℤ) = v - v % q := by
      rw [shell, mul_comm]
      exact eq_sub_of_add_eq' (Int.emod_add_mul_ediv v q)
    have hm := Int.emod_nonneg v (by omega : (q : ℤ) ≠ 0)
    have ht := Int.emod_lt_of_pos v (by omega : (0 : ℤ) < q)
    have hn := Int.natAbs_sub_le v (v % q)
    rw [← he, Int.natAbs_mul, Int.natAbs_natCast] at hn
    omega
  have hb : |(shell q v : ℝ)| ≤ 1 + (v.natAbs : ℝ) / q := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← sub_le_iff_le_add', le_div_iff₀ hr,
      sub_mul, one_mul, sub_le_iff_le_add]
    exact_mod_cast hi
  by_cases h : shell q v = 0
  · change (1 + (v.natAbs : ℝ) / q)⁻¹ ^ 2 ≤ majorant (shell q v)
    rw [h, show majorant 0 = 1 by norm_num [majorant]]
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  · change (1 + (v.natAbs : ℝ) / q)⁻¹ ^ 2 ≤ majorant (shell q v)
    rw [majorant, ite_eq_right h, zero_add, one_div, inv_pow, ← sq_abs (shell q v : ℝ)]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ (abs_nonneg _) hb 2)

/-- For `l ≤ D + 6`, the sum of squared weights over all `2 ^ l` centers is uniformly bounded. -/
theorem sum_centers_le : ∃ C : ℝ, 0 < C ∧ ∀ {D l : ℕ}, l ≤ D + 6 → ∀ x : Point D,
    ∑ j ∈ range (width l), weight l x (center D l j) ^ 2 ≤ C := by
  refine ⟨_, maj_pos, ?_⟩
  intro D l hl x
  let q := width (D + 6 - l)
  let v := fun j => (x - center D l j).valMinAbs
  let r := fun j => shell q (v j)
  have hq : 0 < q := by unfold q width; positivity
  have hv (j : ℕ) : v j ≡ (x.val : ℤ) [ZMOD q] := by
    have he : v j ≡ ↑x.val - ↑(j * q) [ZMOD width (D + 6)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [v, ZMod.coe_valMinAbs, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
      rfl
    have hd : (q : ℤ) ∣ (width (D + 6) : ℤ) := by
      exact_mod_cast (show q ∣ width (D + 6) from ⟨width l, by rw [mul_comm, width_mul hl]⟩)
    exact (he.of_dvd hd).trans (Int.modEq_iff_dvd.mpr (by simp))
  have hinj : Set.InjOn r ↑(range (width l)) := by
    intro i hi j hj he
    have hd := Int.emod_add_mul_ediv (v i) q
    have hmod := ((hv i).trans (hv j).symm).eq
    change v i / (q : ℤ) = v j / q at he
    rw [hmod, he, Int.emod_add_mul_ediv] at hd
    have he' := sub_right_injective (ZMod.valMinAbs_inj.mp hd)
    have hcenter (k : ℕ) (hk : k ∈ range (width l)) : (center D l k).val = k * q :=
      ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right (mem_range.mp hk) hq).trans_eq
        (width_mul hl))
    exact Nat.eq_of_mul_eq_mul_right hq (by rw [← hcenter _ hi, ← hcenter _ hj, he'])
  refine (sum_le_sum (fun j _ => weight_le_majorant hl x (center D l j))).trans ?_
  change ∑ j ∈ range (width l), majorant (r j) ≤ _
  rw [← sum_image hinj]
  exact maj_sum.sum_le_tsum _ fun i _ => maj_nonneg i

/-- For `l ≤ D + 6`, the mean squared weight is at most a constant times `len l`. -/
theorem mass_weight_le : ∃ C : ℝ, 0 < C ∧ ∀ {D l : ℕ}, l ≤ D + 6 → ∀ y : Point D,
    mass univ (fun x => weight l x y ^ 2) ≤ C * len l := by
  refine ⟨_, maj_pos, ?_⟩
  intro D l hl y
  let q := width (D + 6 - l)
  let v := fun x : Point D => (x - y).valMinAbs
  let r := fun x => shell q (v x)
  let s := univ.image r
  have hq : 0 < q := by unfold q width; positivity
  have hc (i : ℤ) : (univ.filter fun x => r x = i).card ≤ q := by
    let u := fun x => (v x % (q : ℤ)).toNat
    have hm (x : Point D) : 0 ≤ v x % (q : ℤ) := Int.emod_nonneg _ (by omega)
    refine le_trans (card_le_card_of_injOn u (t := range q) ?_ ?_) (card_range q).le
    · intro x _
      have ht := Int.emod_lt_of_pos (v x) (by omega : (0 : ℤ) < q)
      rw [mem_coe, mem_range]; unfold u; omega
    · intro x hx z hz he
      have hd := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
      have he' : v x % (q : ℤ) = v z % q := by unfold u at he; have := hm x; have := hm z; omega
      have hh := Int.emod_add_mul_ediv (v x) q
      change v x / (q : ℤ) = v z / q at hd
      rw [hd, he', Int.emod_add_mul_ediv] at hh
      exact (sub_left_injective (ZMod.valMinAbs_inj.mp hh)).symm
  have he : len (D + 6) * (q : ℝ) = len l := by
    unfold len
    have hw : (width l : ℝ) * q = width (D + 6) := by exact_mod_cast width_mul hl
    rw [← hw]; field_simp
  calc
    _ ≤ len (D + 6) * ∑ i ∈ s, (q : ℝ) * majorant i := by
      unfold mass
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := s) (g := r)
        (fun x hx => mem_image_of_mem r hx) (fun x => weight l x y ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
      refine sum_le_sum fun i _ => ?_
      refine (sum_le_card_nsmul _ _ (majorant i) ?_).trans ?_
      · intro x hx
        rw [← (mem_filter.mp hx).2]; exact weight_le_majorant hl x y
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) (maj_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc, he, mul_comm]
      exact mul_le_mul_of_nonneg_right (maj_sum.sum_le_tsum s (fun i _ => maj_nonneg i))
        (by unfold len; positivity)

/-- The sum of cell lengths over a finite set of levels `l ≥ r` is at most `2 * len r`. -/
theorem sum_len_le (s : Finset ℕ) (r : ℕ) (h : ∀ l ∈ s, r ≤ l) :
    ∑ l ∈ s, len l ≤ 2 * len r := by
  let n := r + s.sup id + 1
  have hs : s ⊆ Ico r n := by
    intro l hl
    have hh : l ≤ s.sup id := le_sup (f := id) hl
    exact mem_Ico.mpr ⟨h l hl, by unfold n; omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold len; positivity)).trans ?_
  have hd (i : ℕ) : len i = -(2 * len (i + 1) - 2 * len i) := by
    simp only [len, width, Nat.cast_pow, Nat.cast_ofNat, pow_succ, Nat.cast_mul, mul_inv]; ring
  rw [sum_congr rfl (fun l _ => hd l), sum_neg_distrib,
    sum_Ico_sub (fun i => 2 * len i) (show r ≤ n by unfold n; omega)]
  have hn : 0 ≤ len n := by unfold len; positivity
  linarith

/-- Time length is antitone in the level by `inv_pow_anti` at base two. -/
theorem len_antitone : Antitone len := by
  unfold len width
  push_cast
  exact inv_pow_anti (by norm_num : (1 : ℝ) ≤ 2)

/-- Normalized counting measure of a grid subset. -/
def vol {D : ℕ} (s : Finset (Point D)) : ℝ := mass s (fun _ => 1)

/-- Normalized counting measure is monotone by `Finset.sum_le_sum_of_subset_of_nonneg`. -/
theorem vol_mono {D : ℕ} {s t : Finset (Point D)} (h : s ⊆ t) : vol s ≤ vol t :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h (by intros; exact zero_le_one))
    (by unfold len; positivity)

/-- Volume is additive over a finite pairwise disjoint family by `Finset.sum_biUnion`. -/
theorem vol_biUnion {D : ℕ} {ι : Type*} {s : Finset ι} {A : ι → Finset (Point D)}
    (h : (s : Set ι).PairwiseDisjoint A) : vol (s.biUnion A) = ∑ i ∈ s, vol (A i) := by
  simp only [vol, mass, sum_biUnion h, mul_sum]

/-- For `l ≤ D + 6` and `j < 2 ^ l`, cell `j` has volume `len l`. -/
theorem vol_cell {D l j : ℕ} (hl : l ≤ D + 6) (hj : j < width l) :
    vol (cell D l j) = len l := by
  rw [vol, mass, sum_const, nsmul_eq_mul, card_cell hl hj, mul_one, len, len]
  have hw : (width l : ℝ) * width (D + 6 - l) = width (D + 6) := by exact_mod_cast width_mul hl
  rw [← hw]; field_simp

/-- At `l ≤ D + 6`, each sample in cell `j` lies within `len l` of its left endpoint. -/
theorem gap_center_le {D l j : ℕ} (hl : l ≤ D + 6) {x : Point D} (hx : x ∈ cell D l j) :
    gap x (center D l j) ≤ len l := by
  let q := width (D + 6 - l)
  have hq : 0 < q := by unfold q width; positivity
  have h : x.val / q = j := (mem_filter.mp hx).2
  have hj := (Nat.le_div_iff_mul_le hq).mp h.ge
  have hv : (center D l j).val = j * q := ZMod.val_natCast_of_lt (hj.trans_lt x.val_lt)
  have hk := (Nat.div_lt_iff_lt_mul hq).mp (show x.val / q < j + 1 by omega)
  rw [add_mul, one_mul] at hk
  have he : (x - center D l j).valMinAbs.natAbs ≤ q := by
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub (by rw [hv]; exact hj), hv]; omega
  rw [len, ← one_div, le_div_iff₀ (by positivity), mul_comm, scaled_gap hl,
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast he

/-- For a level no finer than the grid, a closed arc of radius `m` cell lengths has
volume at most `2m + 1` cell lengths. -/
theorem vol_ball_le {D l : ℕ} (hl : l ≤ D + 6) (x : Point D) (m : ℕ) :
    vol (univ.filter fun y => gap x y ≤ m * len l) ≤ (2 * (m : ℝ) + 1) * len l := by
  let q := width (D + 6 - l)
  let s := univ.filter fun y => gap x y ≤ m * len l
  have hq : 0 < q := by unfold q width; positivity
  have hc : s.card ≤ (2 * m + 1) * q := by
    let f := fun y => (x - y).valMinAbs
    refine (card_le_card_of_injOn f (t := Icc (-(↑(m * q) : ℤ)) (↑(m * q) : ℤ)) ?_ ?_).trans ?_
    · intro y hy
      have he := (mem_filter.mp hy).2
      rw [len, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, scaled_gap hl,
        div_le_iff₀ (by positivity)] at he
      have hn : (f y).natAbs ≤ m * q := by exact_mod_cast he
      exact mem_Icc.mpr (by omega)
    · intro y _ z _ he; exact sub_right_injective (ZMod.valMinAbs_inj.mp he)
    · rw [Int.card_Icc, add_mul, one_mul, mul_assoc]; omega
  have he : len (D + 6) * q = len l := by
    have hw : (width l : ℝ) * q = width (D + 6) := by exact_mod_cast width_mul hl
    rw [len, ← hw, len]; field_simp
  rw [vol, mass, sum_const, nsmul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_left (show (s.card : ℝ) ≤ (2 * m + 1 : ℝ) * q by exact_mod_cast hc)
    (by unfold len; positivity : 0 ≤ len (D + 6))).trans_eq ?_
  rw [mul_left_comm, he]

/-- For a finite family of nonempty sets, suppose any subfamily with a minimum-level
member meeting every other member has total charge bounded by that member's mass.
For nonnegative mass density the full charge is at most the mass of the grid. -/
theorem packing {D : ℕ} {ι : Type*} (s : Finset ι) (level : ι → ℕ)
    (A : ι → Finset (Point D)) (v : ι → ℝ) (f : Point D → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hne : ∀ i ∈ s, (A i).Nonempty)
    (h : ∀ S ⊆ s, ∀ i ∈ S, (∀ j ∈ S, level i ≤ level j ∧ ¬Disjoint (A i) (A j)) →
      ∑ j ∈ S, v j ≤ mass (A i) f) : ∑ i ∈ s, v i ≤ mass univ f := by
  classical
  suffices ∀ T ⊆ s, ∑ i ∈ T, v i ≤ mass (T.biUnion A) f by
    refine (this s (Subset.refl _)).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => hf i)) (by unfold len; positivity)
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp [mass]
  obtain ⟨i, hi, hmin⟩ := exists_min_image T level ht
  let N := T.filter fun j => ¬Disjoint (A i) (A j)
  have hiN : i ∈ N := mem_filter.mpr ⟨hi, by simpa using (hne i (hT hi)).ne_empty⟩
  have hN : N ⊆ T := filter_subset _ _
  have hR : T \ N ⊂ T := ⟨sdiff_subset, fun hsub => (mem_sdiff.mp (hsub hi)).2 hiN⟩
  have hdis : Disjoint ((T \ N).biUnion A) (A i) := by
    refine disjoint_left.mpr fun x hx hxi => ?_
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,
      fun hd => disjoint_left.mp hd hxi hxj⟩)
  rw [← sum_sdiff hN]
  apply le_trans (add_le_add (ih _ hR (hR.1.trans hT))
    (h N (hN.trans hT) i hiN (fun j hj => ⟨hmin j (hN hj), (mem_filter.mp hj).2⟩)))
  rw [mass, mass, ← mul_add, ← sum_union hdis]
  apply mul_le_mul_of_nonneg_left _ (by unfold len; positivity)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j, hR.1 hj, hxj⟩
  · exact mem_biUnion.mpr ⟨i, hi, hx⟩

/-- For `i ≤ j`, the product of the weights from `x` to `y` at level `j` and to `z` at
level `i` is at most the weight from `y` to `z` at level `i`. -/
theorem weight_mul {D i j : ℕ} (h : i ≤ j) (x y z : Point D) :
    weight j x y * weight i x z ≤ weight i y z := by
  have h₁ : 0 ≤ gap x y := by unfold gap len; positivity
  have h₂ : 0 ≤ gap x z := by unfold gap len; positivity
  have h₃ : 0 ≤ gap y z := by unfold gap len; positivity
  have hw : (width i : ℝ) ≤ width j := by
    exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) h
  have htri := gap_triangle y x z
  rw [gap_comm y x] at htri
  rw [weight, weight, weight, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
  have ht := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (width i))
  nlinarith [ht, mul_le_mul_of_nonneg_right hw h₁,
    show 0 ≤ (width j : ℝ) * gap x y * (width i * gap x z) by positivity]

/-- Moving by at most one cell length decreases a weight by at most a factor of two. -/
theorem weight_near {D l : ℕ} {x y : Point D} (h : gap x y ≤ len l) (z : Point D) :
    weight l y z ≤ 2 * weight l x z := by
  have hw : 1 ≤ 2 * weight l y x := by
    rw [weight, gap_comm y x, ← div_eq_mul_inv,
      le_div_iff₀ (by unfold gap len; positivity), one_mul]
    rw [len, ← one_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hh := weight_mul (le_refl l) y x z
  exact (le_mul_of_one_le_left (weight_mem _ _ _).1 hw).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by norm_num))

/-- For `l ≤ D + 6` and `j < 2 ^ l`, cell `j` contains its left endpoint. -/
theorem center_mem {D l j : ℕ} (hl : l ≤ D + 6) (hj : j < width l) :
    center D l j ∈ cell D l j := by
  have hh : j * width (D + 6 - l) < width (D + 6) :=
    (Nat.mul_lt_mul_of_pos_right hj (by unfold width; positivity)).trans_eq (width_mul hl)
  rw [cell, mem_filter, center, ZMod.val_natCast_of_lt hh, Nat.mul_div_cancel _ (by positivity)]
  exact ⟨mem_univ _, rfl⟩

/-- For `l ≤ D + 6` and `j < 2 ^ l`, a point outside cell `j` is at least as close to
one of the two endpoints as to any given point of the cell. -/
theorem boundary_gap {D l j : ℕ} (hl : l ≤ D + 6) (hj : j < width l)
    {x y : Point D} (hx : x ∉ cell D l j) (hy : y ∈ cell D l j) :
    gap x (center D l j) ≤ gap x y ∨ gap x (center D l (j + 1)) ≤ gap x y := by
  let q := width (D + 6 - l)
  have hq : 0 < q := by unfold q width; positivity
  have hi : (j + 1) * q ≤ width (D + 6) := (Nat.mul_le_mul_right q hj).trans_eq (width_mul hl)
  have he : y.val / q = j := (mem_filter.mp hy).2
  have hlo := (Nat.le_div_iff_mul_le hq).mp he.ge
  have hhi := (Nat.div_lt_iff_lt_mul hq).mp (show y.val / q < j + 1 by omega)
  let z := (x - y).valMinAbs + ↑y.val
  have hz : (z : Point D) = x := by simp [z]
  have hb (k : ℕ) (h : (z - ↑(k * q)).natAbs ≤ (x - y).valMinAbs.natAbs) :
      gap x (center D l k) ≤ gap x y := by
    have he' : ((x - center D l k).valMinAbs : Point D) = ↑(z - ↑(k * q)) := by
      rw [ZMod.coe_valMinAbs, Int.cast_sub, hz, Int.cast_natCast]; rfl
    have hn := ZMod.natAbs_min_of_le_div_two _ _ _ he' (ZMod.natAbs_valMinAbs_le _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.trans h) (by unfold len; positivity)
  by_cases h : z < ↑(j * q)
  · left; apply hb; unfold z at *; omega
  by_cases h' : ↑((j + 1) * q) ≤ z
  · right; apply hb; unfold z at *; omega
  have hval : x.val = z.toNat := by
    rw [← ZMod.val_natCast_of_lt (by omega : z.toNat < width (D + 6)), ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega), hz]
  have h'₁ : x.val < (j + 1) * q := by rw [hval]; omega
  have h'₂ : j * q ≤ x.val := by rw [hval]; omega
  exact (hx (mem_filter.mpr ⟨mem_univ _, le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr h'₁))
    ((Nat.le_div_iff_mul_le hq).mpr h'₂)⟩)).elim

end MathlibExt.Analysis.HarmonicAnalysis.Carleson
