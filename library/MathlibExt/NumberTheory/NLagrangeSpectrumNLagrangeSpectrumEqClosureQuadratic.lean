/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-!
# The closure of the quadratic values of the n-Lagrange spectrum

The main result is `MetaMathlibExt.nLagrangeSpectrum_eq_closure_quadratic`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

section Helpers

private noncomputable def digitStep (a : ℕ) (x : ℝ) : ℝ := ((a : ℝ) + x)⁻¹

private theorem digitStep_mem {a : ℕ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    digitStep a x ∈ Set.Icc 0 1 := by
  have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hden : (1 : ℝ) ≤ a + x := by linarith [hx.1]
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hden⟩

-- Taking two continued-fraction steps gives a uniform contraction on the unit interval.
private theorem digitStep_pair_dist {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    dist (digitStep a (digitStep b x)) (digitStep a (digitStep b y)) ≤ dist x y / 4 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbx : (0 : ℝ) < b + x := by linarith [hx.1]
  have hby : (0 : ℝ) < b + y := by linarith [hy.1]
  have hbx' : (1 : ℝ) ≤ b + x := by linarith [hx.1]
  have hby' : (1 : ℝ) ≤ b + y := by linarith [hy.1]
  have hdx : (2 : ℝ) ≤ a * (b + x) + 1 := by
    nlinarith [mul_le_mul ha' hbx' (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg a)]
  have hdy : (2 : ℝ) ≤ a * (b + y) + 1 := by
    nlinarith [mul_le_mul ha' hby' (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg a)]
  have hformula {z : ℝ} (hz : (0 : ℝ) < b + z) :
      digitStep a (digitStep b z) = (b + z) / (a * (b + z) + 1) := by
    have hz' : (0 : ℝ) < a * (b + z) + 1 := by positivity
    unfold digitStep
    field_simp
  have hdx' : (0 : ℝ) < a * (b + x) + 1 := by linarith
  have hdy' : (0 : ℝ) < a * (b + y) + 1 := by linarith
  rw [Real.dist_eq, Real.dist_eq, hformula hbx, hformula hby,
    div_sub_div _ _ hdx'.ne' hdy'.ne']
  rw [show (b + x) * (a * (b + y) + 1) - (a * (b + x) + 1) * (b + y) = x - y by ring,
    abs_div, abs_of_pos (mul_pos hdx' hdy')]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr hdx) (sub_nonneg.mpr hdy)]

private noncomputable def finiteFraction (a : ℕ → ℕ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => digitStep (a k) (finiteFraction a (k + 1) m)

private theorem finiteFraction_mem {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) (k m : ℕ) :
    finiteFraction a k m ∈ Set.Icc 0 1 := by
  induction m generalizing k with
  | zero => simp [finiteFraction]
  | succ m ih => exact digitStep_mem (ha k) (ih (k + 1))

private theorem finiteFraction_dist {a : ℕ → ℕ} (ha : ∀ k, 0 < a k)
    (p k s t : ℕ) :
    dist (finiteFraction a k (2 * p + s)) (finiteFraction a k (2 * p + t)) ≤
      (1 / 4 : ℝ) ^ p := by
  induction p generalizing k with
  | zero =>
    have hs := finiteFraction_mem ha k s
    have ht := finiteFraction_mem ha k t
    simp only [mul_zero, zero_add, pow_zero, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  | succ p ih =>
    rw [show 2 * (p + 1) + s = 2 * p + s + 1 + 1 by omega,
      show 2 * (p + 1) + t = 2 * p + t + 1 + 1 by omega]
    simp only [finiteFraction, pow_succ]
    exact (digitStep_pair_dist (ha k) (ha (k + 1)) (finiteFraction_mem ha _ _)
      (finiteFraction_mem ha _ _)).trans (by linarith [ih (k + 1 + 1)])

private theorem finiteFraction_cauchy {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) (k : ℕ) :
    CauchySeq (finiteFraction a k) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hlim : Tendsto (fun p : ℕ => (1 / 4 : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨p, hp⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨2 * p, fun s hs t ht => ?_⟩
  have h := finiteFraction_dist ha p k (s - 2 * p) (t - 2 * p)
  rw [Nat.add_sub_of_le hs, Nat.add_sub_of_le ht] at h
  exact h.trans_lt (hp p le_rfl)

private theorem exists_fractional_tails (a : ℕ → ℕ) (ha : ∀ k, 0 < a k) :
    ∃ f : ℕ → ℝ, (∀ k, 0 < f k ∧ f k < 1) ∧
      ∀ k, (f k)⁻¹ = a k + f (k + 1) := by
  choose f hf using fun k => cauchySeq_tendsto_of_complete (finiteFraction_cauchy ha k)
  have hmem (k : ℕ) : f k ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hf k) (Eventually.of_forall (finiteFraction_mem ha k))
  have hrec (k : ℕ) : f k = digitStep (a k) (f (k + 1)) := by
    have hden : (0 : ℝ) < a k + f (k + 1) :=
      add_pos_of_pos_of_nonneg (by exact_mod_cast ha k) (hmem (k + 1)).1
    have h := (tendsto_const_nhds.add (hf (k + 1))).inv₀ hden.ne'
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hf k)) ?_
    exact h
  have hpos (k : ℕ) : 0 < f k := by
    rw [hrec k]
    exact inv_pos.mpr (add_pos_of_pos_of_nonneg (by exact_mod_cast ha k) (hmem (k + 1)).1)
  refine ⟨f, fun k => ⟨hpos k, ?_⟩, fun k => ?_⟩
  · have hdigit : (1 : ℝ) ≤ a k := by exact_mod_cast ha k
    rw [hrec k]
    exact inv_lt_one_of_one_lt₀ (by linarith [hpos (k + 1)])
  · rw [hrec k]
    exact inv_inv _


private theorem tails_determine_digits {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (hzero : Int.fract x = f 0) (hf : ∀ k, 0 < f k ∧ f k < 1)
    (hrec : ∀ k, (f k)⁻¹ = a k + f (k + 1)) :
    Irrational x ∧ ∀ k, (GenContFract.of x).partDens.get? k = some (a k : ℝ) := by
  open GenContFract in
  have hstream (k : ℕ) : IntFractPair.stream x (k + 1) = some ⟨a k, f (k + 1)⟩ := by
    have hnext (j : ℕ) : IntFractPair.of (f j)⁻¹ = ⟨a j, f (j + 1)⟩ := by
      have hfloor : ⌊(f j)⁻¹⌋ = (a j : ℤ) := by
        rw [Int.floor_eq_iff, hrec]
        push_cast
        exact ⟨by linarith [(hf (j + 1)).1], by linarith [(hf (j + 1)).2]⟩
      unfold IntFractPair.of Int.fract
      rw [hfloor, Int.cast_natCast, hrec, add_sub_cancel_left]
    induction k with
    | zero =>
      have hx : IntFractPair.stream x 0 = some ⟨⌊x⌋, f 0⟩ := by
        simp [IntFractPair.stream, IntFractPair.of, hzero]
      exact (IntFractPair.stream_succ_of_some hx (hf 0).1.ne').trans
        (congrArg some (hnext 0))
    | succ k ih =>
      exact (IntFractPair.stream_succ_of_some ih (hf (k + 1)).1.ne').trans
        (congrArg some (hnext (k + 1)))
  open GenContFract in
  have hnt : ¬(GenContFract.of x).Terminates := by
    rintro ⟨k, hk⟩
    have hnone := of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp hk
    rw [hstream k] at hnone
    contradiction
  refine ⟨?_, fun k => ?_⟩
  · rintro ⟨r, rfl⟩
    exact hnt ((GenContFract.terminates_iff_rat _).mpr ⟨r, rfl⟩)
  · change ((GenContFract.of x).s.get? k).map GenContFract.Pair.b = _
    simp [GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (hstream k)]

private theorem Irrational.fract' {x : ℝ} (hx : Irrational x) : Irrational (Int.fract x) := by
  simpa only [Int.fract] using hx.sub_intCast ⌊x⌋

private theorem exists_tails_of_irrational {x : ℝ} (hx : Irrational x) :
    ∃ (a : ℕ → ℕ) (f : ℕ → ℝ), Int.fract x = f 0 ∧
      (∀ k, 0 < a k) ∧ (∀ k, 0 < f k ∧ f k < 1) ∧
      ∀ k, (f k)⁻¹ = a k + f (k + 1) := by
  let f : ℕ → ℝ := fun k => (fun t : ℝ => Int.fract t⁻¹)^[k] (Int.fract x)
  have hstep (k : ℕ) : f (k + 1) = Int.fract (f k)⁻¹ := Function.iterate_succ_apply' _ _ _
  have hirr (k : ℕ) : Irrational (f k) := by
    induction k with
    | zero => exact Irrational.fract' hx
    | succ k ih => rw [hstep]; exact Irrational.fract' ih.inv
  have hint (k : ℕ) : 0 ≤ f k ∧ f k < 1 := by
    cases k with
    | zero => exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    | succ k => rw [hstep]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hf (k : ℕ) : 0 < f k ∧ f k < 1 := by
    have hne : f k ≠ 0 := by simpa using (hirr k).ne_int 0
    exact ⟨lt_of_le_of_ne (hint k).1 hne.symm, (hint k).2⟩
  have hone (k : ℕ) : 1 ≤ ⌊(f k)⁻¹⌋ := by
    apply Int.le_floor.mpr
    simpa using (one_lt_inv₀ (hf k).1).mpr (hf k).2 |>.le
  let a (k : ℕ) := ⌊(f k)⁻¹⌋.toNat
  have ha (k : ℕ) : (a k : ℤ) = ⌊(f k)⁻¹⌋ :=
    Int.toNat_of_nonneg (by have := hone k; omega)
  refine ⟨a, f, rfl, fun k => ?_, hf, fun k => ?_⟩
  · have h := hone k
    rw [← ha] at h
    exact_mod_cast h
  · rw [hstep, ← Int.cast_natCast, ha, Int.floor_add_fract]

private def contNumerator (z : ℤ) (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => z
  | k + 2 => (a k : ℤ) * contNumerator z a (k + 1) + contNumerator z a k

private def contDenominator (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => a k * contDenominator a (k + 1) + contDenominator a k

private theorem contDenominator_mono {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) :
    Monotone (contDenominator a) := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => simp [contDenominator]
  | succ k =>
    change contDenominator a (k + 1) ≤ a k * contDenominator a (k + 1) + _
    exact (Nat.le_mul_of_pos_left _ (ha k)).trans (Nat.le_add_right _ _)

private theorem contDenominator_pos {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) (k : ℕ) :
    0 < contDenominator a (k + 1) :=
  (contDenominator_mono ha (by omega : 1 ≤ k + 1) : 1 ≤ contDenominator a (k + 1))

private theorem contDenominator_unbounded {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) (k : ℕ) :
    k ≤ contDenominator a (k + 1) := by
  induction k with
  | zero => simp [contDenominator]
  | succ k ih =>
    cases k with
    | zero => exact (contDenominator_pos ha 1)
    | succ k =>
      rw [contDenominator]
      have h₁ := contDenominator_pos ha k
      have h₂ := Nat.le_mul_of_pos_left (contDenominator a (k + 1 + 1)) (ha (k + 1))
      omega

private theorem contDet (z : ℤ) (a : ℕ → ℕ) (k : ℕ) :
    contNumerator z a k * contDenominator a (k + 1) -
      contNumerator z a (k + 1) * contDenominator a k = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp [contNumerator, contDenominator]
  | succ k ih =>
    simp only [contDenominator, contNumerator, Nat.cast_add, Nat.cast_mul, pow_succ]
    linear_combination -ih

private theorem tail_mobius {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (hzero : Int.fract x = f 0) (hf : ∀ k, 0 < f k)
    (hrec : ∀ k, (f k)⁻¹ = a k + f (k + 1)) (k : ℕ) :
    x * (contDenominator a (k + 1) + contDenominator a k * f k) =
      contNumerator ⌊x⌋ a (k + 1) + contNumerator ⌊x⌋ a k * f k := by
  induction k with
  | zero => simp [contDenominator, contNumerator, ← hzero]
  | succ k ih =>
    have hscaled := congrArg (fun r : ℝ => r * (f k)⁻¹) ih
    have hcancel : f k * (f k)⁻¹ = 1 := mul_inv_cancel₀ (hf k).ne'
    simp only [contNumerator, contDenominator, Nat.cast_add, Nat.cast_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination hscaled +
      (contNumerator ⌊x⌋ a (k + 1) - x * contDenominator a (k + 1)) * hrec k +
      (contNumerator ⌊x⌋ a k - x * contDenominator a k) * hcancel


private theorem tails_close_of_agree {a b : ℕ → ℕ} {f g : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, f j ∈ Set.Icc 0 1) (hg : ∀ j, g j ∈ Set.Icc 0 1)
    (hfstep : ∀ j, f j = digitStep (a j) (f (j + 1)))
    (hgstep : ∀ j, g j = digitStep (b j) (g (j + 1)))
    (k l p : ℕ) (hab : ∀ j < 2 * p, a (k + j) = b (l + j)) :
    dist (f k) (g l) ≤ (1 / 4 : ℝ) ^ p := by
  induction p generalizing k l with
  | zero =>
    rw [pow_zero, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [(hf k).1, (hg l).2], by linarith [(hf k).2, (hg l).1]⟩
  | succ p ih =>
    have h₀ : a k = b l := by simpa using hab 0 (by omega)
    have h₁ : a (k + 1) = b (l + 1) := hab 1 (by omega)
    have htail : dist (f (k + 1 + 1)) (g (l + 1 + 1)) ≤ (1 / 4 : ℝ) ^ p := by
      apply ih
      intro j hj
      convert hab (j + 2) (by omega) using 2 <;> omega
    rw [hfstep k, hgstep l, hfstep (k + 1), hgstep (l + 1), ← h₀, ← h₁, pow_succ]
    exact (digitStep_pair_dist (ha k) (ha (k + 1)) (hf _) (hg _)).trans (by linarith)

private noncomputable def denominatorRatio (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  (contDenominator a k : ℝ) / contDenominator a (k + 1)

private theorem denominatorRatio_mem {a : ℕ → ℕ} (ha : ∀ j, 0 < a j) (k : ℕ) :
    denominatorRatio a k ∈ Set.Icc 0 1 := by
  unfold denominatorRatio
  exact ⟨by positivity, (div_le_one (by exact_mod_cast contDenominator_pos ha k)).mpr
    (by exact_mod_cast contDenominator_mono ha (Nat.le_succ k))⟩

private theorem denominatorRatio_succ {a : ℕ → ℕ} (ha : ∀ j, 0 < a j) (k : ℕ) :
    denominatorRatio a (k + 1) = digitStep (a k) (denominatorRatio a k) := by
  have hk : 0 < (contDenominator a (k + 1) : ℝ) := by
    exact_mod_cast contDenominator_pos ha k
  have hk' : 0 < (contDenominator a (k + 1 + 1) : ℝ) := by
    exact_mod_cast contDenominator_pos ha (k + 1)
  unfold denominatorRatio digitStep
  rw [contDenominator] at hk' ⊢
  push_cast at hk' ⊢
  field_simp

private theorem weighted_error_in_basis {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (hzero : Int.fract x = f 0) (hf : ∀ k, 0 < f k)
    (hrec : ∀ k, (f k)⁻¹ = a k + f (k + 1)) (k : ℕ) (u v : ℤ) :
    let Q : ℝ := contDenominator a (k + 1)
    let R : ℝ := contDenominator a k
    let P : ℝ := contNumerator ⌊x⌋ a (k + 1)
    let S : ℝ := contNumerator ⌊x⌋ a k
    ((u * P + v * S) - (u * Q + v * R) * x) * (Q + R * f k) =
      (-1 : ℝ) ^ k * (v - u * f k) := by
  dsimp only
  have hdet : (contNumerator ⌊x⌋ a k : ℝ) * contDenominator a (k + 1) -
      (contNumerator ⌊x⌋ a (k + 1) : ℝ) * contDenominator a k = (-1 : ℝ) ^ k := by
    exact_mod_cast contDet ⌊x⌋ a k
  linear_combination
    -(u * (contDenominator a (k + 1) : ℝ) + v * (contDenominator a k : ℝ)) *
      tail_mobius hzero hf hrec k + (v - u * f k) * hdet

private theorem exists_coefficients (a b c d p q s : ℤ) (hdet : a * d - b * c = s)
    (hs : s * s = 1) :
    ∃ u v : ℤ, p = a * u + b * v ∧ q = c * u + d * v := by
  refine ⟨s * (p * d - b * q), s * (a * q - p * c), ?_, ?_⟩
  · linear_combination -p * hs - p * s * hdet
  · linear_combination -q * hs - q * s * hdet


private noncomputable def weightedScore (n : ℕ) (x : ℝ) (q : ℚ) : ℝ :=
  (q.den.gcd n : ℝ) / ((q.den : ℝ) ^ 2 * |(q : ℝ) - x|)

private abbrev ratApproach (x : ℝ) := comap ((↑) : ℚ → ℝ) (𝓝[≠] x)

private theorem ratApproach_eq {x : ℝ} (hx : Irrational x) :
    ratApproach x = comap ((↑) : ℚ → ℝ) (𝓝 x) := by
  have he : ((↑) : ℚ → ℝ) ⁻¹' ({x}ᶜ : Set ℝ) = Set.univ := by
    ext q
    simp [ne_comm, hx.ne_rat]
  unfold ratApproach nhdsWithin
  rw [comap_inf, comap_principal, he, principal_univ, inf_top_eq]

private theorem rat_cast_num (q : ℚ) : (q.num : ℝ) = (q : ℝ) * q.den := by
  exact_mod_cast q.mul_den_eq_num.symm

private theorem weightedScore_eq_using_num (n : ℕ) (x : ℝ) (q : ℚ) :
    weightedScore n x q = (q.den.gcd n : ℝ) / ((q.den : ℝ) * |(q.num : ℝ) - q.den * x|) := by
  have h : (q.num : ℝ) - q.den * x = (q.den : ℝ) * ((q : ℝ) - x) := by
    rw [rat_cast_num]
    ring
  have habs : |(q.num : ℝ) - q.den * x| = (q.den : ℝ) * |(q : ℝ) - x| := by
    rw [h, abs_mul (q.den : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.den)]
  rw [weightedScore, habs, ← mul_assoc, ← pow_two]


private theorem exists_denominator_band {a : ℕ → ℕ} (ha : ∀ k, 0 < a k) (q : ℚ) :
    ∃ k : ℕ, contDenominator a (k + 1) ≤ q.den ∧ q.den < contDenominator a (k + 2) := by
  have h : ∃ k : ℕ, q.den < contDenominator a (k + 2) :=
    ⟨q.den, lt_of_lt_of_le (Nat.lt_succ_self _) (contDenominator_unbounded ha (q.den + 1))⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases hk : Nat.find h with
  | zero => exact q.pos
  | succ k => exact le_of_not_gt (Nat.find_min h (by omega : k < Nat.find h))

-- Between consecutive convergent denominators, a rational of score above one has
-- bounded integer coordinates in the basis of the two convergents.
private theorem coefficient_bound {n M : ℕ} (hn : 0 < n) {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1))
    (k : ℕ) (hM : a k ≤ M) (q : ℚ) (hq : 1 < weightedScore n x q)
    (hlo : contDenominator a (k + 1) ≤ q.den)
    (hhi : q.den < contDenominator a (k + 2)) :
    ∃ u v : ℤ, |u| ≤ (n : ℤ) + 2 * M + 2 ∧ |v| ≤ (n : ℤ) + 2 * M + 2 ∧
      q.num = contNumerator ⌊x⌋ a (k + 1) * u + contNumerator ⌊x⌋ a k * v ∧
      (q.den : ℤ) = contDenominator a (k + 1) * u + contDenominator a k * v := by
  have hs : ((-1 : ℤ) ^ k) * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  obtain ⟨u, v, hp, hd⟩ := exists_coefficients
    (contNumerator ⌊x⌋ a (k + 1)) (contNumerator ⌊x⌋ a k)
    (contDenominator a (k + 1)) (contDenominator a k) q.num q.den (-((-1 : ℤ) ^ k))
    (by linear_combination -contDet ⌊x⌋ a k) (by simpa only [neg_mul_neg] using hs)
  let Q : ℝ := contDenominator a (k + 1)
  let R : ℝ := contDenominator a k
  let P : ℝ := contNumerator ⌊x⌋ a (k + 1)
  let S : ℝ := contNumerator ⌊x⌋ a k
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast contDenominator_pos ha k
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hRQ : R ≤ Q := by dsimp [Q, R]; exact_mod_cast contDenominator_mono ha (Nat.le_succ k)
  have hg : (q.den.gcd n : ℝ) ≤ n := by exact_mod_cast Nat.gcd_le_right _ hn
  have hlo' : Q ≤ q.den := by dsimp [Q]; exact_mod_cast hlo
  have hhi' : (q.den : ℝ) ≤ ((M : ℝ) + 1) * Q := by
    rw [contDenominator] at hhi
    have hi : (q.den : ℝ) ≤ (a k : ℝ) * Q + R := by dsimp [Q, R]; exact_mod_cast hhi.le
    have hM' : (a k : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith [mul_le_mul_of_nonneg_right hM' hQ.le]
  have hp' : (q.num : ℝ) = P * u + S * v := by dsimp [P, S]; exact_mod_cast hp
  have hd' : (q.den : ℝ) = Q * u + R * v := by dsimp [Q, R]; exact_mod_cast hd
  have hdet : S * Q - P * R = (-1 : ℝ) ^ k := by
    dsimp [S, Q, P, R]
    exact_mod_cast contDet ⌊x⌋ a k
  have haerr := weighted_error_in_basis hz (fun j => (hf j).1) hrec k 1 0
  have hpe : (P - Q * x) * (Q + R * f k) = -((-1 : ℝ) ^ k * f k) := by
    dsimp only at haerr
    push_cast at haerr
    simpa [P, Q, R, S] using haerr
  have hpe' : |P - Q * x| * (Q + R * f k) = f k := by
    have he := congrArg abs hpe
    rwa [abs_mul, abs_of_pos (add_pos_of_pos_of_nonneg hQ (mul_nonneg hR (hf k).1.le)), abs_neg,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hf k).1] at he
  have hpeQ : |P - Q * x| * Q ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hR (hf k).1.le))
      (abs_nonneg _)).trans (hpe'.trans_le (hf k).2.le)
  have herr : (q.den : ℝ) * |(q.num : ℝ) - q.den * x| < n := by
    rw [weightedScore_eq_using_num] at hq
    have hs' : 0 < (q.den : ℝ) * |(q.num : ℝ) - q.den * x| :=
      lt_of_le_of_ne (by positivity) (by
        intro he
        rw [← he, div_zero] at hq
        linarith)
    have hpq := (lt_div_iff₀ hs').mp hq
    linarith
  have hvdet : (v : ℝ) * (-1 : ℝ) ^ k =
      ((q.num : ℝ) - q.den * x) * Q - (P - Q * x) * q.den := by
    linear_combination -v * hdet - Q * hp' + P * hd'
  have hv : |(v : ℝ)| ≤ (n : ℝ) + M + 1 := by
    have h := abs_sub_le (((q.num : ℝ) - q.den * x) * Q) 0 ((P - Q * x) * q.den)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg hQ.le, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.den)] at h
    have hb₁ : |(q.num : ℝ) - q.den * x| * Q ≤ n := by
      calc
        _ ≤ |(q.num : ℝ) - q.den * x| * q.den :=
          mul_le_mul_of_nonneg_left hlo' (abs_nonneg _)
        _ ≤ _ := by linarith
    have hb₂ : |P - Q * x| * q.den ≤ M + 1 := by
      calc
        _ ≤ |P - Q * x| * ((M + 1) * Q) :=
          mul_le_mul_of_nonneg_left hhi' (abs_nonneg _)
        _ = (M + 1) * (|P - Q * x| * Q) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hpeQ (by positivity : 0 ≤ (M : ℝ) + 1)
    rw [← hvdet, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one] at h
    linarith
  have hu : |(u : ℝ)| ≤ (n : ℝ) + 2 * M + 2 := by
    have he : (u : ℝ) * Q = q.den - (v : ℝ) * R := by linarith [hd']
    have h := abs_sub_le (q.den : ℝ) 0 ((v : ℝ) * R)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hR,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.den)] at h
    rw [← he, abs_mul, abs_of_nonneg hQ.le] at h
    apply le_of_mul_le_mul_right _ hQ
    nlinarith [mul_le_mul hv hRQ hR (by positivity : (0 : ℝ) ≤ n + M + 1)]
  refine ⟨u, v, ?_, ?_, hp, hd⟩
  · exact_mod_cast hu
  · exact_mod_cast hv.trans (by linarith [Nat.cast_nonneg (α := ℝ) M] :
      (n : ℝ) + M + 1 ≤ (n : ℝ) + 2 * M + 2)


private theorem gcd_basis {A B C D e : ℤ} (hdet : A * D - B * C = e)
    (he : e * e = 1) (u v : ℤ) :
    Int.gcd (A * u + B * v) (C * u + D * v) = Int.gcd u v := by
  let p := A * u + B * v
  let q := C * u + D * v
  have hu : u = e * (D * p - B * q) := by
    dsimp only [p, q]
    linear_combination -u * he - u * e * hdet
  have hv : v = e * (A * q - C * p) := by
    dsimp only [p, q]
    linear_combination -v * he - v * e * hdet
  have hp : (Int.gcd p q : ℤ) ∣ p := Int.gcd_dvd_left p q
  have hq : (Int.gcd p q : ℤ) ∣ q := Int.gcd_dvd_right p q
  have hdu : (Int.gcd u v : ℤ) ∣ u := Int.gcd_dvd_left u v
  have hdv : (Int.gcd u v : ℤ) ∣ v := Int.gcd_dvd_right u v
  apply Nat.dvd_antisymm
  · have hd₁ : (Int.gcd p q : ℤ) ∣ u := by
      rw [hu]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hp D)
        (dvd_mul_of_dvd_right hq B)) e
    have hd₂ : (Int.gcd p q : ℤ) ∣ v := by
      rw [hv]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hq A)
        (dvd_mul_of_dvd_right hp C)) e
    exact_mod_cast Int.dvd_coe_gcd hd₁ hd₂
  · have hd₁ : (Int.gcd u v : ℤ) ∣ p :=
      dvd_add (dvd_mul_of_dvd_right hdu A) (dvd_mul_of_dvd_right hdv B)
    have hd₂ : (Int.gcd u v : ℤ) ∣ q :=
      dvd_add (dvd_mul_of_dvd_right hdu C) (dvd_mul_of_dvd_right hdv D)
    exact_mod_cast Int.dvd_coe_gcd hd₁ hd₂

private theorem weightedScore_divInt {n : ℕ} (p q : ℤ) (hq : q ≠ 0)
    (hcop : Int.gcd p q = 1) (x : ℝ) :
    weightedScore n x (Rat.divInt p q) =
      (Int.gcd q n : ℝ) / (|(q : ℝ)| * |(p : ℝ) - q * x|) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hden : (Rat.divInt p q).den = q.natAbs := by
    simp [Rat.den_divInt, hq, Int.gcd_comm q p, hcop]
  have habs : (q.natAbs : ℝ) = |(q : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h : |(p : ℝ) / q - x| = |(p : ℝ) - q * x| / |(q : ℝ)| := by
    rw [div_sub' hq', abs_div]
  change weightedScore n x _ = (q.natAbs.gcd n : ℝ) / _
  rw [weightedScore, hden, Rat.cast_divInt, h, habs, pow_two, mul_assoc, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (abs_ne_zero.mpr hq')]

private theorem local_error_product {a : ℕ → ℕ} {x : ℝ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1)) (k : ℕ) (u v : ℤ) :
    let Q : ℝ := contDenominator a (k + 1)
    let R : ℝ := contDenominator a k
    let P : ℝ := contNumerator ⌊x⌋ a (k + 1)
    let S : ℝ := contNumerator ⌊x⌋ a k
    let y := denominatorRatio a k
    |u * Q + v * R| * |u * P + v * S - (u * Q + v * R) * x| =
      |u + v * y| * |v - u * f k| / (1 + y * f k) := by
  intro Q R P S y
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast contDenominator_pos ha k
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hy : 0 ≤ y := (denominatorRatio_mem ha k).1
  have hyQ : y * Q = R := div_mul_cancel₀ R hQ.ne'
  have hpos : 0 < 1 + y * f k := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy (hf k).le)
  have habsDen : |u * Q + v * R| = |u + v * y| * Q := by
    rw [← hyQ]
    calc
      |u * Q + v * (y * Q)| = |(u + v * y) * Q| := by congr 1; ring
      _ = _ := by rw [abs_mul, abs_of_pos hQ]
  have habsErr := congrArg abs (weighted_error_in_basis hz hf hrec k u v)
  change |(u * P + v * S - (u * Q + v * R) * x) * (Q + R * f k)| =
    |(-1 : ℝ) ^ k * (v - u * f k)| at habsErr
  rw [abs_mul, abs_of_nonneg (add_nonneg hQ.le (mul_nonneg hR (hf k).le)),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habsErr
  rw [habsDen]
  apply (eq_div_iff hpos.ne').mpr
  linear_combination |(u : ℝ) + v * y| * habsErr +
    |(u : ℝ) + v * y| * |u * P + v * S - (u * Q + v * R) * x| * f k * hyQ


private def basisNumerator (z : ℤ) (a : ℕ → ℕ) (k : ℕ) (u v : ℤ) : ℤ :=
  contNumerator z a (k + 1) * u + contNumerator z a k * v

private def basisDenominator (a : ℕ → ℕ) (k : ℕ) (u v : ℤ) : ℤ :=
  contDenominator a (k + 1) * u + contDenominator a k * v

private theorem basis_gcd (z : ℤ) (a : ℕ → ℕ) (k : ℕ) (u v : ℤ) :
    Int.gcd (basisNumerator z a k u v) (basisDenominator a k u v) = Int.gcd u v := by
  refine gcd_basis (e := -((-1 : ℤ) ^ k)) ?_ ?_ u v
  · linear_combination -contDet z a k
  · rw [neg_mul_neg, ← mul_pow]
    norm_num

private theorem tendsto_basis_error {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1)) (u v : ℤ) :
    Tendsto (fun k => (basisNumerator ⌊x⌋ a k u v : ℝ) -
      (basisDenominator a k u v : ℝ) * x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((|(v : ℝ)| + |(u : ℝ)|) / ε)
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  let Q : ℝ := contDenominator a (k + 1)
  let R : ℝ := contDenominator a k
  let e : ℝ := (basisNumerator ⌊x⌋ a k u v : ℝ) - (basisDenominator a k u v : ℝ) * x
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast contDenominator_pos ha k
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hQk : (k : ℝ) ≤ Q := by dsimp [Q]; exact_mod_cast contDenominator_unbounded ha k
  have habs : |e| * (Q + R * f k) = |(v : ℝ) - u * f k| := by
    have h : e * (Q + R * f k) = (-1 : ℝ) ^ k * (v - u * f k) := by
      unfold e basisNumerator basisDenominator Q R
      push_cast
      simpa only [mul_comm (u : ℝ), mul_comm (v : ℝ)] using
        weighted_error_in_basis hz (fun j => (hf j).1) hrec k u v
    have he := congrArg abs h
    rwa [abs_mul, abs_of_pos (add_pos_of_pos_of_nonneg hQ (mul_nonneg hR (hf k).1.le)),
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at he
  have hbound : |(v : ℝ) - u * f k| ≤ |(v : ℝ)| + |(u : ℝ)| := by
    calc
      _ ≤ |(v : ℝ)| + |(u : ℝ)| * f k := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (hf k).1] using
          abs_sub_le (v : ℝ) 0 ((u : ℝ) * f k)
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hf k).2.le (abs_nonneg (u : ℝ))
        linarith
  have hlt : |e| * Q < ε * Q := calc
    _ ≤ |e| * (Q + R * f k) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hR (hf k).1.le)) (abs_nonneg _)
    _ ≤ |(v : ℝ)| + |(u : ℝ)| := habs.trans_le hbound
    _ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((show (N : ℝ) ≤ k by exact_mod_cast hk).trans hQk) hε.le |>.trans_eq (mul_comm _ _)
  simpa only [Real.dist_eq, sub_zero, e] using lt_of_mul_lt_mul_right hlt hQ.le

private theorem basisDenominator_eventually_ne_zero {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1)) {u v : ℤ} (hcop : Int.gcd u v = 1) :
    ∀ᶠ k in atTop, basisDenominator a k u v ≠ 0 := by
  have hl := tendsto_basis_error ha hf hz hrec u v
  have he := (Metric.tendsto_nhds.mp hl) 1 zero_lt_one
  filter_upwards [he] with k hk hq
  have hp : (basisNumerator ⌊x⌋ a k u v).natAbs = 1 := by
    simpa [hq, hcop] using basis_gcd ⌊x⌋ a k u v
  have habs : |(basisNumerator ⌊x⌋ a k u v : ℝ)| = 1 := by
    exact_mod_cast (Int.natCast_natAbs (basisNumerator ⌊x⌋ a k u v)).symm.trans
      (by exact_mod_cast hp)
  simp [hq, Real.dist_eq, habs] at hk

private theorem periodic_fractional_tails {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hf : ∀ k, f k ∈ Set.Icc 0 1)
    (hrec : ∀ k, f k = digitStep (a k) (f (k + 1)))
    {k p : ℕ} (hper : ∀ i ≥ k, a (i + p) = a i) : f (k + p) = f k := by
  apply dist_eq_zero.mp
  have hlim : Tendsto (fun j : ℕ => (1 / 4 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim ?_) dist_nonneg
  intro j
  apply tails_close_of_agree ha hf hf hrec hrec _ _ j
  intro i _
  rw [Nat.add_right_comm k p i, hper _ (by omega)]


private def basisRational (z : ℤ) (a : ℕ → ℕ) (k : ℕ) (u v : ℤ) : ℚ :=
  Rat.divInt (basisNumerator z a k u v) (basisDenominator a k u v)

private theorem tendsto_basisRational {x : ℝ} (hx : Irrational x) {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1)) {u v : ℤ} (hcop : Int.gcd u v = 1) :
    Tendsto (fun k => basisRational ⌊x⌋ a k u v) atTop (ratApproach x) := by
  rw [ratApproach_eq hx]
  apply tendsto_comap_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hdist := (Metric.tendsto_nhds.mp (tendsto_basis_error ha hf hz hrec u v)) ε hε
  filter_upwards [basisDenominator_eventually_ne_zero ha hf hz hrec hcop, hdist] with k hq hk
  let p := basisNumerator ⌊x⌋ a k u v
  let q := basisDenominator a k u v
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqa : (1 : ℝ) ≤ |(q : ℝ)| := by
    have hq'' : 1 ≤ |q| := Int.add_one_le_iff.mpr (abs_pos.mpr hq)
    exact_mod_cast hq''
  change dist ((Rat.divInt p q : ℚ) : ℝ) x < ε
  rw [Real.dist_eq, Rat.cast_divInt, div_sub' hq', abs_div]
  exact (div_le_self (abs_nonneg _) hqa).trans_lt (by simpa [Real.dist_eq, p, q] using hk)

private noncomputable def basisScore (n : ℕ) (a : ℕ → ℕ) (f : ℕ → ℝ) (k : ℕ)
    (u v : ℤ) : ℝ :=
  (Int.gcd (basisDenominator a k u v) n : ℝ) * (1 + denominatorRatio a k * f k) /
    (|(u : ℝ) + v * denominatorRatio a k| * |(v : ℝ) - u * f k|)

private theorem basisScore_eq {n : ℕ} {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1)) (k : ℕ) {u v : ℤ} (hcop : Int.gcd u v = 1)
    (hq : basisDenominator a k u v ≠ 0) :
    basisScore n a f k u v = weightedScore n x (basisRational ⌊x⌋ a k u v) := by
  unfold basisScore basisRational
  rw [weightedScore_divInt _ _ hq ((basis_gcd ⌊x⌋ a k u v).trans hcop)]
  have h := local_error_product ha hf hz hrec k u v
  dsimp only at h
  have h' : |(basisDenominator a k u v : ℝ)| *
      |(basisNumerator ⌊x⌋ a k u v : ℝ) - (basisDenominator a k u v : ℝ) * x| =
      |(u : ℝ) + v * denominatorRatio a k| * |(v : ℝ) - u * f k| /
        (1 + denominatorRatio a k * f k) := by
    unfold basisDenominator basisNumerator
    push_cast
    simpa only [mul_comm (u : ℝ), mul_comm (v : ℝ)] using h
  rw [h', div_div_eq_mul_div, mul_comm (Int.gcd (basisDenominator a k u v) n : ℝ)]

private theorem eventually_digit_le_of_value_lt {n M : ℕ} {x : ℝ}
    (hx : Irrational x) {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1))
    (hM : nLagrangeApproximability n x < ((M : ℝ) : EReal)) :
    ∀ᶠ k in atTop, a k ≤ M := by
  have hcop : Int.gcd 1 0 = 1 := by decide
  have hQ (k : ℕ) : basisDenominator a k 1 0 = contDenominator a (k + 1) := by
    simp [basisDenominator]
  have he := (tendsto_basisRational hx ha hf hz hrec hcop).eventually
    (eventually_lt_of_limsup_lt hM)
  filter_upwards [he] with k hk
  change (weightedScore n x (basisRational ⌊x⌋ a k 1 0) : EReal) < ((M : ℝ) : EReal) at hk
  rw [← basisScore_eq ha (fun i => (hf i).1) hz hrec k hcop (by
    rw [hQ]
    exact_mod_cast (contDenominator_pos ha k).ne'), EReal.coe_lt_coe_iff] at hk
  have hge : (a k : ℝ) ≤ basisScore n a f k 1 0 := by
    unfold basisScore
    rw [hQ]
    simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, abs_one, one_mul, zero_sub,
      abs_neg, abs_of_pos (hf k).1]
    have hg : (1 : ℝ) ≤ Int.gcd (contDenominator a (k + 1) : ℤ) (n : ℤ) := by
      change (1 : ℝ) ≤ ((contDenominator a (k + 1)).gcd n : ℝ)
      exact_mod_cast Nat.gcd_pos_of_pos_left n (contDenominator_pos ha k)
    have hm : (a k : ℝ) ≤ (f k)⁻¹ := by linarith [hrec k, (hf (k + 1)).1]
    refine hm.trans ?_
    rw [inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ (hf k).1.le
    exact one_le_mul_of_one_le_of_one_le hg
      (le_add_of_nonneg_right (mul_nonneg (denominatorRatio_mem ha k).1 (hf k).1.le))
  exact_mod_cast (hge.trans hk.le)


private theorem eventually_large_denominator {x : ℝ} (hx : Irrational x) (D : ℕ) :
    ∀ᶠ q in ratApproach x, D < q.den := by
  have hnear : Tendsto ((↑) : ℚ → ℝ) (ratApproach x) (𝓝 x) := by
    rw [ratApproach_eq hx]
    exact tendsto_comap
  have havoid (d : ℕ) (hd : 0 < d) :
      ∀ᶠ q : ℚ in ratApproach x, (d : ℝ) * q ∉ Set.range ((↑) : ℤ → ℝ) := by
    have hirr := irrational_natCast_mul_iff.mpr ⟨hd.ne', hx⟩
    have hnot : (d : ℝ) * x ∉ Set.range ((↑) : ℤ → ℝ) := by
      rintro ⟨i, hi⟩
      exact hirr.ne_int i hi.symm
    exact (tendsto_const_nhds.mul hnear).eventually
      (Real.isClosed_range_intCast.isOpen_compl.mem_nhds hnot)
  have hev := (eventually_all_finset (Finset.Icc 1 D)).mpr fun d hd =>
    havoid d ((Finset.mem_Icc.mp hd).1 : 0 < d)
  filter_upwards [hev] with q hq
  by_contra! hD
  apply hq q.den (Finset.mem_Icc.mpr ⟨q.pos, hD⟩)
  exact ⟨q.num, (rat_cast_num q).trans (mul_comm _ _)⟩

private def coefficientBox (n M : ℕ) : Finset (ℤ × ℤ) :=
  let K : ℤ := (n : ℤ) + 2 * M + 2
  ((Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K)).filter fun uv => Int.gcd uv.1 uv.2 = 1

private noncomputable def cutScore (n M : ℕ) (a : ℕ → ℕ) (f : ℕ → ℝ) (k : ℕ) : EReal :=
  (coefficientBox n M).sup fun uv => (basisScore n a f k uv.1 uv.2 : EReal)

private theorem cutScore_at_least_one {n M : ℕ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (k : ℕ) :
    (1 : EReal) ≤ cutScore n M a f k := by
  have hmem : ((1, 0) : ℤ × ℤ) ∈ coefficientBox n M := by
    simp [coefficientBox]
    omega
  have hbound : (1 : ℝ) ≤ basisScore n a f k 1 0 := by
    have hQ : basisDenominator a k 1 0 = contDenominator a (k + 1) := by simp [basisDenominator]
    unfold basisScore
    rw [hQ]
    simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, abs_one, one_mul, zero_sub,
      abs_neg, abs_of_pos (hf k).1]
    have hg : (1 : ℝ) ≤ Int.gcd (contDenominator a (k + 1) : ℤ) (n : ℤ) := by
      change (1 : ℝ) ≤ ((contDenominator a (k + 1)).gcd n : ℝ)
      exact_mod_cast Nat.gcd_pos_of_pos_left n (contDenominator_pos ha k)
    have hmul : (1 : ℝ) ≤ Int.gcd (contDenominator a (k + 1) : ℤ) (n : ℤ) *
        (1 + denominatorRatio a k * f k) :=
      one_le_mul_of_one_le_of_one_le hg
        (le_add_of_nonneg_right (mul_nonneg (denominatorRatio_mem ha k).1 (hf k).1.le))
    exact (le_div_iff₀ (hf k).1).mpr (by simpa only [one_mul] using (hf k).2.le.trans hmul)
  have hbound' : (1 : EReal) ≤ (basisScore n a f k 1 0 : EReal) := by
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    exact hbound
  have hsup : (basisScore n a f k 1 0 : EReal) ≤ cutScore n M a f k :=
    Finset.le_sup (s := coefficientBox n M) (b := (1, 0))
      (f := fun uv => (basisScore n a f k uv.1 uv.2 : EReal)) hmem
  exact hbound'.trans hsup

private theorem limsup_cutScore_eq {n M : ℕ} (hn : 0 < n) {x : ℝ} (hx : Irrational x)
    {a : ℕ → ℕ} {f : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1)
    (hz : Int.fract x = f 0) (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1))
    (hM : ∀ᶠ j in atTop, a j ≤ M) :
    nLagrangeApproximability n x = limsup (cutScore n M a f) atTop := by
  apply le_antisymm
  · refine (limsup_le_iff).mpr fun b hb => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_lt_of_limsup_lt hb).and hM)
    filter_upwards [eventually_large_denominator hx (contDenominator a (N + 1))] with q hq
    change (weightedScore n x q : EReal) < b
    by_cases hgood : 1 < weightedScore n x q
    · obtain ⟨k, hlo, hhi⟩ := exists_denominator_band ha q
      have hk : N ≤ k := by
        by_contra! h
        exact (not_lt_of_ge (contDenominator_mono ha (by omega : k + 2 ≤ N + 1))) (hq.trans hhi)
      obtain ⟨u, v, hu, hv, hp, hd⟩ := coefficient_bound hn ha hf hz hrec k (hN k hk).2 q
        hgood hlo hhi
      have hcop : Int.gcd u v = 1 := by
        rw [← basis_gcd ⌊x⌋ a k u v]
        rw [← (show q.num = basisNumerator ⌊x⌋ a k u v from hp),
          ← (show (q.den : ℤ) = basisDenominator a k u v from hd)]
        exact q.reduced
      have hpair : (u, v) ∈ coefficientBox n M := by
        simp only [coefficientBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hcop,
          and_true]
        exact ⟨abs_le.mp hu, abs_le.mp hv⟩
      have heq : q = basisRational ⌊x⌋ a k u v := by
        rw [← Rat.num_divInt_den q]
        exact congrArg₂ Rat.divInt hp hd
      have hden : basisDenominator a k u v ≠ 0 := by
        rw [← (show (q.den : ℤ) = basisDenominator a k u v from hd)]
        exact_mod_cast q.pos.ne'
      rw [heq, ← basisScore_eq ha (fun j => (hf j).1) hz hrec k hcop hden]
      have hle : (basisScore n a f k u v : EReal) ≤ cutScore n M a f k :=
        Finset.le_sup (s := coefficientBox n M) (b := (u, v))
          (f := fun uv => (basisScore n a f k uv.1 uv.2 : EReal)) hpair
      exact hle.trans_lt (hN k hk).1
    · have hle : (weightedScore n x q : EReal) ≤ (1 : EReal) := by
        rw [← EReal.coe_one, EReal.coe_le_coe_iff]
        exact le_of_not_gt hgood
      exact (hle.trans (cutScore_at_least_one ha hf N)).trans_lt (hN N le_rfl).1
  · unfold cutScore
    rw [limsup_finset_sup]
    refine Finset.sup_le fun uv huv => ?_
    have hcop := (Finset.mem_filter.mp huv).2
    have heq : ∀ᶠ k in atTop,
        (basisScore n a f k uv.1 uv.2 : EReal) =
          (weightedScore n x (basisRational ⌊x⌋ a k uv.1 uv.2) : EReal) :=
      (basisDenominator_eventually_ne_zero ha hf hz hrec hcop).mono fun k hk =>
        congrArg Real.toEReal (basisScore_eq ha (fun j => (hf j).1) hz hrec k hcop hk)
    rw [limsup_congr heq]
    exact (tendsto_basisRational hx ha hf hz hrec hcop).limsup_comp_le_limsup
      (u := fun q => (weightedScore n x q : EReal))


private theorem denominatorRatio_close_of_agree {a b : ℕ → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k l p : ℕ)
    (hab : ∀ j < 2 * p, a (k + j) = b (l + j)) :
    dist (denominatorRatio a (k + 2 * p)) (denominatorRatio b (l + 2 * p)) ≤
      (1 / 4 : ℝ) ^ p := by
  induction p with
  | zero =>
    rw [pow_zero, Real.dist_eq, mul_zero, add_zero, add_zero]
    have hk := denominatorRatio_mem ha k
    have hl := denominatorRatio_mem hb l
    exact abs_le.mpr ⟨by linarith [hk.1, hl.2], by linarith [hk.2, hl.1]⟩
  | succ p ih =>
    have h₀ : a (k + 2 * p) = b (l + 2 * p) := hab (2 * p) (by omega)
    have h₁ : a (k + 2 * p + 1) = b (l + 2 * p + 1) := by
      simpa only [Nat.add_assoc] using hab (2 * p + 1) (by omega)
    have h := ih (fun j hj => hab j (by omega))
    rw [show k + 2 * (p + 1) = k + 2 * p + 1 + 1 by omega,
      show l + 2 * (p + 1) = l + 2 * p + 1 + 1 by omega,
      denominatorRatio_succ ha, denominatorRatio_succ hb, denominatorRatio_succ ha,
      denominatorRatio_succ hb, ← h₀, ← h₁, pow_succ]
    exact (digitStep_pair_dist (ha _) (ha _)
      (denominatorRatio_mem ha _) (denominatorRatio_mem hb _)).trans (by linarith)

private theorem coefficientBox_nonempty (n M : ℕ) : (coefficientBox n M).Nonempty := by
  refine ⟨(1, 0), ?_⟩
  simp [coefficientBox]
  omega

private def denominatorState (n : ℕ) (a : ℕ → ℕ) (k : ℕ) : ZMod n × ZMod n :=
  (contDenominator a (k + 1), contDenominator a k)

private theorem denominatorState_succ (n : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    denominatorState n a (k + 1) =
      (a k * (denominatorState n a k).1 + (denominatorState n a k).2,
        (denominatorState n a k).1) := by
  simp [denominatorState, contDenominator]

private def congruenceWeight {n : ℕ} (d : ZMod n × ZMod n) (u v : ℤ) : ℕ :=
  ((u : ZMod n) * d.1 + (v : ZMod n) * d.2).val.gcd n

private theorem congruenceWeight_eq {n : ℕ} [NeZero n] (a : ℕ → ℕ) (k : ℕ) (u v : ℤ) :
    congruenceWeight (denominatorState n a k) u v = Int.gcd (basisDenominator a k u v) n := by
  have hc : (basisDenominator a k u v : ZMod n) =
      (u : ZMod n) * (denominatorState n a k).1 + (v : ZMod n) * (denominatorState n a k).2 := by
    simp [basisDenominator, denominatorState, mul_comm]
  unfold congruenceWeight
  rw [← hc, ← Int.gcd_emod (basisDenominator a k u v) n, ← ZMod.val_intCast]
  rfl

-- Clipping extends the score continuously to the whole square of fractional tails.
private noncomputable def clippedQuality (B : ℝ) (g : ℕ) (u v : ℤ) (yz : ℝ × ℝ) : ℝ :=
  let G := (g : ℝ) * (1 + yz.1 * yz.2)
  G / max (G / B) (|(u : ℝ) + v * yz.1| * |(v : ℝ) - u * yz.2|)

private theorem clippedQuality_eq_min {B G d : ℝ} (hB : 0 < B) (hG : 0 < G) (hd : 0 < d) :
    G / max (G / B) d = min B (G / d) := by
  by_cases h : G / B ≤ d
  · rw [max_eq_right h, min_eq_right]
    exact (div_le_iff₀ hd).mpr (by linarith [(div_le_iff₀ hB).mp h])
  · rw [max_eq_left (le_of_not_ge h), min_eq_left]
    · field_simp
    · exact (le_div_iff₀ hd).mpr (by linarith [(le_div_iff₀ hB).mp (le_of_not_ge h)])

private noncomputable def localCutScore (n M : ℕ) (B : ℝ) (d : ZMod n × ZMod n)
    (yz : ℝ × ℝ) : ℝ :=
  (coefficientBox n M).sup' (coefficientBox_nonempty n M) fun uv =>
    clippedQuality B (congruenceWeight d uv.1 uv.2) uv.1 uv.2 yz

private theorem localCutScore_continuousOn {n M : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    (d : ZMod n × ZMod n) :
    ContinuousOn (localCutScore n M B d) ((Set.Icc 0 1 : Set ℝ) ×ˢ (Set.Icc 0 1 : Set ℝ)) := by
  unfold localCutScore
  apply ContinuousOn.finset_sup'_apply
  intro uv _
  unfold clippedQuality
  have hg : (0 : ℝ) < congruenceWeight d uv.1 uv.2 := by
    unfold congruenceWeight
    exact_mod_cast Nat.gcd_pos_of_pos_right _ hn
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun yz hyz => ?_
  apply ne_of_gt
  apply lt_max_of_lt_left
  apply div_pos _ hB
  exact mul_pos hg (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hyz.1.1 hyz.2.1))

private theorem localCutScore_eq_min {n M : ℕ} [NeZero n] {B : ℝ} (hB : 0 < B)
    {x : ℝ} (hx : Irrational x) {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1)) :
    ∀ᶠ k in atTop,
      (localCutScore n M B (denominatorState n a k) (denominatorRatio a k, f k) : EReal) =
        min (B : EReal) (cutScore n M a f k) := by
  have he := (eventually_all_finset (coefficientBox n M)).mpr fun (uv : ℤ × ℤ) huv =>
    basisDenominator_eventually_ne_zero ha hf hz hrec ((Finset.mem_filter.mp huv).2)
  filter_upwards [he] with k hk
  unfold localCutScore cutScore
  have hmono : Monotone Real.toEReal := fun _ _ h => EReal.coe_le_coe_iff.mpr h
  rw [Finset.apply_sup'_eq_sup'_comp _ Real.toEReal hmono.map_sup,
    ← Finset.sup'_eq_sup (coefficientBox_nonempty n M)]
  change _ = (B : EReal) ⊓ _
  rw [Finset.sup'_inf_distrib_left]
  apply Finset.sup'_congr (coefficientBox_nonempty n M) rfl
  intro uv huv
  dsimp only [Function.comp_apply, clippedQuality]
  rw [congruenceWeight_eq]
  have hg : (0 : ℝ) < Int.gcd (basisDenominator a k uv.1 uv.2) n := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (hk uv huv)
  have hG : 0 < (Int.gcd (basisDenominator a k uv.1 uv.2) n : ℝ) *
      (1 + denominatorRatio a k * f k) := mul_pos hg
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (denominatorRatio_mem ha k).1 (hf k).1.le))
  have hd : 0 < |(uv.1 : ℝ) + uv.2 * denominatorRatio a k| * |(uv.2 : ℝ) - uv.1 * f k| := by
    apply lt_of_le_of_ne (by positivity)
    intro hzero
    have hs : basisScore n a f k uv.1 uv.2 = 0 := by simp [basisScore, ← hzero]
    rw [basisScore_eq ha (fun j => (hf j).1) hz hrec k (Finset.mem_filter.mp huv).2
      (hk uv huv)] at hs
    have hp (q : ℚ) : 0 < weightedScore n x q := div_pos
      (by exact_mod_cast Nat.gcd_pos_of_pos_left n q.pos)
      (mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat q).symm)))
    exact (hp _).ne' hs
  rw [clippedQuality_eq_min hB hG hd, hmono.map_min]
  rfl


private theorem contDenominator_coprime (a : ℕ → ℕ) (k : ℕ) :
    (contDenominator a (k + 1)).Coprime (contDenominator a k) := by
  induction k with
  | zero => simp [contDenominator]
  | succ k ih =>
    change (a k * contDenominator a (k + 1) + contDenominator a k).Coprime
      (contDenominator a (k + 1))
    rw [Nat.Coprime, Nat.gcd_mul_right_add_left]
    exact ih.symm

private theorem contDenominator_strict {a : ℕ → ℕ} (ha : ∀ j, 0 < a j) {k : ℕ} (hk : 0 < k) :
    contDenominator a (k + 1) < contDenominator a (k + 2) := by
  rw [contDenominator]
  have hp : 0 < contDenominator a k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact contDenominator_pos ha j
  have hm := Nat.le_mul_of_pos_left (contDenominator a (k + 1)) (ha k)
  omega

private theorem integer_quadratic_of_periodic_digits {x : ℝ} {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1))
    {k p : ℕ} (hp : 0 < p) (hper : ∀ j ≥ k, a (j + p) = a j) :
    ∃ A B C : ℤ, A ≠ 0 ∧ (A : ℝ) * x ^ 2 + B * x + C = 0 := by
  let i := k + 1
  let j := i + p
  have hrec' (m : ℕ) : f m = digitStep (a m) (f (m + 1)) := by
    rw [digitStep, ← hrec, inv_inv]
  have htail : f j = f i :=
    periodic_fractional_tails ha (fun m => ⟨(hf m).1.le, (hf m).2.le⟩) hrec'
      (fun m hm => hper m (by omega))
  let Q := contDenominator a (i + 1)
  let R := contDenominator a i
  let P := contNumerator ⌊x⌋ a (i + 1)
  let S := contNumerator ⌊x⌋ a i
  let Q' := contDenominator a (j + 1)
  let R' := contDenominator a j
  let P' := contNumerator ⌊x⌋ a (j + 1)
  let S' := contNumerator ⌊x⌋ a j
  have hQ : Q < Q' := (contDenominator_strict ha (by omega : 0 < i)).trans_le
    (contDenominator_mono ha (by omega : i + 2 ≤ j + 1))
  have hA : ((Q' : ℤ) * R - (Q : ℤ) * R') ≠ 0 := by
    intro h
    have he' := sub_eq_zero.mp h
    have he : Q * R' = Q' * R := by exact_mod_cast he'.symm
    have hdvd : Q' ∣ Q := (contDenominator_coprime a j).dvd_of_dvd_mul_right ⟨R, he⟩
    exact (not_le_of_gt hQ) (Nat.le_of_dvd (contDenominator_pos ha i) hdvd)
  refine ⟨Q' * R - Q * R', -P' * R + Q * S' + P * R' - Q' * S, P' * S - P * S', hA, ?_⟩
  have hi' : (P : ℝ) - x * Q = (x * R - S) * f i := by
    linear_combination -(tail_mobius hz (fun m => (hf m).1) hrec i)
  have hj' : (P' : ℝ) - x * Q' = (x * R' - S') * f i := by
    have h := tail_mobius hz (fun m => (hf m).1) hrec j
    rw [htail] at h
    linear_combination -h
  push_cast
  linear_combination (x * (R' : ℝ) - S') * hi' - (x * (R : ℝ) - S) * hj'


private noncomputable def observation (n M : ℕ) (B : ℝ) (a : ℕ → ℕ) (f : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  localCutScore n M B (denominatorState n a k) (denominatorRatio a k, f k)

private theorem limsup_observation {n M : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    {x : ℝ} (hx : Irrational x) {a : ℕ → ℕ} {f : ℕ → ℝ}
    (ha : ∀ j, 0 < a j) (hf : ∀ j, 0 < f j ∧ f j < 1) (hz : Int.fract x = f 0)
    (hrec : ∀ j, (f j)⁻¹ = a j + f (j + 1)) (hM : ∀ᶠ j in atTop, a j ≤ M) :
    limsup (fun k => (observation n M B a f k : EReal)) atTop =
      min (B : EReal) (nLagrangeApproximability n x) := by
  have : NeZero n := ⟨hn.ne'⟩
  unfold observation
  rw [limsup_congr (localCutScore_eq_min (M := M) hB hx ha hf hz hrec),
    limsup_cutScore_eq hn hx ha hf hz hrec hM]
  have hmono : Monotone (fun x : EReal => min (B : EReal) x) :=
    fun _ _ h => min_le_min_left _ h
  symm
  exact hmono.map_limsup_of_continuousAt (cutScore n M a f)
    (continuous_const.min continuous_id).continuousAt

private def digitState (n : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ × (ZMod n × ZMod n) :=
  (a k, denominatorState n a k)

private theorem observation_window {n M : ℕ} (hn : 0 < n) {B ε : ℝ}
    (hB : 0 < B) (hε : 0 < ε) :
    ∃ p : ℕ, ∀ (a b : ℕ → ℕ) (f g : ℕ → ℝ),
      (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      (∀ i, f i ∈ Set.Icc 0 1) → (∀ i, g i ∈ Set.Icc 0 1) →
      (∀ i, f i = digitStep (a i) (f (i + 1))) →
      (∀ i, g i = digitStep (b i) (g (i + 1))) →
      ∀ k l : ℕ, (∀ j ≤ 4 * p, digitState n a (k + j) = digitState n b (l + j)) →
        dist (observation n M B a f (k + 2 * p)) (observation n M B b g (l + 2 * p)) ≤ ε := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcompact : IsCompact ((Set.Icc 0 1 : Set ℝ) ×ˢ (Set.Icc 0 1 : Set ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcontinuous (d : ZMod n × ZMod n) :
      UniformContinuousOn (localCutScore n M B d)
        ((Set.Icc 0 1 : Set ℝ) ×ˢ (Set.Icc 0 1 : Set ℝ)) :=
    IsCompact.uniformContinuousOn_of_continuous (f := localCutScore n M B d) hcompact
      (localCutScore_continuousOn hn hB d)
  have hu (d : ZMod n × ZMod n) := Metric.uniformContinuousOn_iff_le.mp (hcontinuous d) ε hε
  choose δ hδ hcontrol using hu
  have hlim : Tendsto (fun j : ℕ => (1 / 4 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ j : ℕ in atTop, ∀ d, (1 / 4 : ℝ) ^ j ≤ δ d :=
    eventually_all.mpr fun d => (hlim.eventually_lt_const (hδ d)).mono fun _ h => h.le
  obtain ⟨p, hp⟩ := hev.exists
  refine ⟨p, fun a b f g ha hb hf hg hfr hgr k l heq => ?_⟩
  have hstate : denominatorState n a (k + 2 * p) = denominatorState n b (l + 2 * p) :=
    congrArg Prod.snd (heq (2 * p) (by omega))
  have hleft := denominatorRatio_close_of_agree ha hb k l p fun j hj =>
    congrArg Prod.fst (heq j (by omega))
  have hright := tails_close_of_agree ha hf hg hfr hgr (k + 2 * p) (l + 2 * p) p fun j hj => by
    simpa only [digitState, Nat.add_assoc] using congrArg Prod.fst (heq (2 * p + j) (by omega))
  unfold observation
  rw [← hstate]
  apply hcontrol _ _ ⟨denominatorRatio_mem ha _, hf _⟩ _ ⟨denominatorRatio_mem hb _, hg _⟩
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨hleft.trans (hp _), hright.trans (hp _)⟩

private def repeatIndex (i p t : ℕ) : ℕ := if t < i then t else i + (t - i) % p

private theorem repeatIndex_succ {i p : ℕ} (hp : 0 < p) (t : ℕ) :
    repeatIndex i p (t + 1) = repeatIndex i p t + 1 ∨
      (repeatIndex i p t + 1 = i + p ∧ repeatIndex i p (t + 1) = i) := by
  by_cases ht : t < i
  · left
    by_cases ht' : t + 1 < i
    · simp [repeatIndex, ht, ht']
    · have hit : t + 1 = i := by omega
      simp [repeatIndex, ht, hit]
  · simp only [repeatIndex, ht, ite_false, show ¬t + 1 < i by omega]
    have ht' : t + 1 - i = (t - i) + 1 := by omega
    have hm := Nat.mod_lt (t - i) hp
    rw [ht', ← Nat.mod_add_mod]
    by_cases h : (t - i) % p + 1 < p
    · left
      rw [Nat.mod_eq_of_lt h, Nat.add_assoc]
    · right
      have he : (t - i) % p + 1 = p := by omega
      simp only [he, Nat.mod_self, add_zero, Nat.add_assoc, and_self]

private theorem state_repeatIndex (n : ℕ) (a : ℕ → ℕ) {i p : ℕ} (hp : 0 < p)
    (hstate : denominatorState n a (i + p) = denominatorState n a i) (t : ℕ) :
    denominatorState n (fun j => a (repeatIndex i p j)) t =
      denominatorState n a (repeatIndex i p t) := by
  induction t with
  | zero =>
    have h : repeatIndex i p 0 = 0 := by
      by_cases hi : 0 < i
      · simp [repeatIndex, hi]
      · have : i = 0 := by omega
        simp [repeatIndex, this]
    simp [h, denominatorState, contDenominator]
  | succ t ih =>
    rw [denominatorState_succ, ih, ← denominatorState_succ]
    obtain he | ⟨he, he'⟩ := repeatIndex_succ (i := i) hp t
    · rw [he]
    · rw [he, he', hstate]

private theorem window_repeatIndex {n : ℕ} {a : ℕ → ℕ} {i p L t : ℕ}
    (hp : 0 < p) (hLp : L < p) (ht : i ≤ t)
    (hstate : denominatorState n a (i + p) = denominatorState n a i)
    (hwindow : ∀ r ≤ L, digitState n a (i + p + r) = digitState n a (i + r)) :
    ∀ r ≤ L, digitState n (fun j => a (repeatIndex i p j)) (t + r) =
      digitState n a (repeatIndex i p t + r) := by
  intro r hr
  have he : digitState n (fun j => a (repeatIndex i p j)) (t + r) =
      digitState n a (repeatIndex i p (t + r)) :=
    Prod.ext rfl (state_repeatIndex n a hp hstate _)
  rw [he, repeatIndex, ite_eq_right (by omega : ¬t + r < i),
    repeatIndex, ite_eq_right (by omega : ¬t < i)]
  have he' : t + r - i = (t - i) + r := by omega
  rw [he', ← Nat.mod_add_mod]
  let q := (t - i) % p
  change digitState n a (i + (q + r) % p) = digitState n a (i + q + r)
  have hq : q < p := Nat.mod_lt _ hp
  by_cases hh : q + r < p
  · rw [Nat.mod_eq_of_lt hh, Nat.add_assoc]
  · let r' := q + r - p
    have hrr : r' ≤ L := by dsimp [r']; omega
    have hr' : r' < p := hrr.trans_lt hLp
    have he' : q + r = r' + p := by dsimp [r']; omega
    rw [Nat.add_assoc i q r, he', Nat.add_mod_right, Nat.mod_eq_of_lt hr']
    simpa only [Nat.add_assoc, Nat.add_comm p r'] using (hwindow r' hrr).symm


private theorem exists_repeated_window {n M L : ℕ} (hn : 0 < n) {a : ℕ → ℕ}
    {good : ℕ → Prop} (hgood : ∃ᶠ k in atTop, good k)
    (hM : ∀ᶠ k in atTop, a k ≤ M) (N : ℕ) :
    ∃ i j : ℕ, N ≤ i ∧ i + L < j ∧ good i ∧ (∀ k ≥ i, a k ≤ M) ∧
      ∀ r ≤ L, digitState n a (j + r) = digitState n a (i + r) := by
  have : NeZero n := ⟨hn.ne'⟩
  let pattern (k : ℕ) (r : Fin (L + 1)) : Fin (M + 1) × (ZMod n × ZMod n) :=
    (⟨min (a (k + r)) M, Nat.lt_succ_of_le (min_le_right _ _)⟩, denominatorState n a (k + r))
  have hfreq : ∃ᶠ k in atTop, ∃ w, pattern k = w ∧ good k :=
    hgood.mono fun k hk => ⟨pattern k, rfl, hk⟩
  obtain ⟨w, hw⟩ := frequently_exists.mp hfreq
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hM
  obtain ⟨i, hi, hwi, hgi⟩ := frequently_atTop.mp hw (max N N')
  obtain ⟨j, hj, hwj, _⟩ := frequently_atTop.mp hw (i + L + 1)
  have hiM (k : ℕ) (hk : i ≤ k) : a k ≤ M := hN' k ((le_max_right N N').trans (hi.trans hk))
  refine ⟨i, j, (le_max_left N N').trans hi, by omega, hgi, hiM, fun r hr => ?_⟩
  let r' : Fin (L + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have he := congrFun (hwj.trans hwi.symm) r'
  have he' : min (a (j + r)) M = min (a (i + r)) M := congrArg (fun z => z.1.val) he
  exact Prod.ext
    ((min_eq_left (hiM (j + r) (by omega))).symm.trans
      (he'.trans (min_eq_left (hiM (i + r) (by omega)))))
    (congrArg (fun z : Fin (M + 1) × (ZMod n × ZMod n) => z.2) he)

set_option maxHeartbeats 700000 in
-- The argument compares the two limsups through the same finite windows.
private theorem quadratic_values_dense {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : α ∈ nLagrangeSpectrum n) :
    α ∈ closure {β : ℝ | ∃ x : ℝ, Irrational x ∧
      (∃ A B C : ℤ, A ≠ 0 ∧ (A : ℝ) * x ^ 2 + B * x + C = 0) ∧
      nLagrangeApproximability n x = β} := by
  obtain ⟨x, hx, hvalue⟩ := (mem_nLagrangeSpectrum n α).mp hα
  obtain ⟨a, f, hzero, ha, hf, hrec⟩ := exists_tails_of_irrational hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let B := max (α + 2 * δ + 1) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hBα : α + 2 * δ < B := (lt_add_one _).trans_le (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt α
  have hMa := eventually_digit_le_of_value_lt hx ha hf hzero hrec (hvalue ▸
    EReal.coe_lt_coe_iff.mpr hM)
  let F := observation n M B a f
  have hF : limsup (fun k => (F k : EReal)) atTop = (α : EReal) := by
    rw [limsup_observation hn hB hx ha hf hzero hrec hMa, hvalue, min_eq_right]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  obtain ⟨p, hp⟩ := observation_window (M := M) hn hB hδ
  have hu : ∀ᶠ k in atTop, F k < α + δ := by
    have ht : limsup (fun k => (F k : EReal)) atTop < ((α + δ : ℝ) : EReal) := by
      rw [hF, EReal.coe_lt_coe_iff]
      linarith
    simpa only [EReal.coe_lt_coe_iff] using eventually_lt_of_limsup_lt ht
  have hl : ∃ᶠ k in atTop, α - δ < F (k + 2 * p) := by
    have ht : ((α - δ : ℝ) : EReal) < limsup (fun k => (F (k + 2 * p) : EReal)) atTop := by
      rw [limsup_nat_add (fun k => (F k : EReal)) (2 * p), hF, EReal.coe_lt_coe_iff]
      linarith
    simpa only [EReal.coe_lt_coe_iff] using frequently_lt_of_lt_limsup isCobounded_le_of_bot ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  obtain ⟨i, j, hi, hj, hhigh, haM, hword⟩ :=
    exists_repeated_window hn hl hMa (L := 4 * p) N
  let q := j - i
  have hjq : i + q = j := by dsimp [q]; omega
  have hqp : 4 * p < q := by dsimp [q]; omega
  have hq : 0 < q := (Nat.zero_le _).trans_lt hqp
  have hstate : denominatorState n a (i + q) = denominatorState n a i := by
    simpa only [digitState, hjq, add_zero] using congrArg Prod.snd (hword 0 (Nat.zero_le _))
  let a' := fun k => a (repeatIndex i q k)
  have ha' (k : ℕ) : 0 < a' k := ha _
  obtain ⟨g, hg, hgrec⟩ := exists_fractional_tails a' ha'
  let y := g 0
  have hyzero : Int.fract y = g 0 := by
    dsimp only [y]
    rw [Int.fract, Int.floor_eq_zero_iff.mpr ⟨(hg 0).1.le, (hg 0).2⟩, Int.cast_zero, sub_zero]
  have hy : Irrational y := (tails_determine_digits hyzero hg hgrec).1
  have hper (k : ℕ) (hk : i ≤ k) : a' (k + q) = a' k := by
    change a (repeatIndex i q (k + q)) = a (repeatIndex i q k)
    rw [repeatIndex, ite_eq_right (by omega : ¬k + q < i),
      repeatIndex, ite_eq_right (by omega : ¬k < i),
      show k + q - i = (k - i) + q by omega, Nat.add_mod_right]
  have hquadratic := integer_quadratic_of_periodic_digits ha' hg hyzero hgrec hq hper
  have ha'M : ∀ᶠ k in atTop, a' k ≤ M := eventually_atTop.mpr ⟨i, fun k hk => by
    apply haM
    simp [repeatIndex, Nat.not_lt.mpr hk]⟩
  have hfr (k : ℕ) : f k = digitStep (a k) (f (k + 1)) := by
    rw [digitStep, ← hrec, inv_inv]
  have hgr (k : ℕ) : g k = digitStep (a' k) (g (k + 1)) := by
    rw [digitStep, ← hgrec, inv_inv]
  let G := observation n M B a' g
  have hclose (k : ℕ) (hk : i ≤ k) :
      |G (k + 2 * p) - F (repeatIndex i q k + 2 * p)| ≤ δ := by
    have hmatch := window_repeatIndex hq hqp hk hstate (by simpa only [hjq] using hword)
    exact hp a' a g f ha' ha (fun k => ⟨(hg k).1.le, (hg k).2.le⟩)
      (fun k => ⟨(hf k).1.le, (hf k).2.le⟩) hgr hfr k (repeatIndex i q k) hmatch
  have hub : limsup (fun k => (G k : EReal)) atTop ≤ ((α + 2 * δ : ℝ) : EReal) := by
    rw [← limsup_nat_add (fun k => (G k : EReal)) (2 * p)]
    apply limsup_le_of_le isCobounded_le_of_bot
    refine eventually_atTop.mpr ⟨i, fun k hk => EReal.coe_le_coe_iff.mpr ?_⟩
    have hidx : i ≤ repeatIndex i q k := by simp [repeatIndex, Nat.not_lt.mpr hk]
    have hupper := hN (repeatIndex i q k + 2 * p) (by omega)
    linarith [(abs_le.mp (hclose k hk)).2]
  have hlb : ((α - 2 * δ : ℝ) : EReal) ≤ limsup (fun k => (G k : EReal)) atTop := by
    rw [← limsup_nat_add (fun k => (G k : EReal)) (2 * p)]
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun K => ?_) isBounded_le_of_top
    let k := i + K * q
    have hk : K ≤ k := (Nat.le_mul_of_pos_right K hq).trans (Nat.le_add_left _ _)
    have hki : i ≤ k := Nat.le_add_right _ _
    refine ⟨k, hk, EReal.coe_le_coe_iff.mpr ?_⟩
    have hidx : repeatIndex i q k = i := by simp [k, repeatIndex]
    have h := hclose k hki
    rw [hidx] at h
    linarith [(abs_le.mp h).1]
  have hcap := limsup_observation hn hB hy ha' hg hyzero hgrec ha'M
  have hyB : nLagrangeApproximability n y < (B : EReal) := by
    by_contra! h
    rw [hcap, min_eq_left h] at hub
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hBα)) hub
  rw [hcap, min_eq_right hyB.le] at hub hlb
  have htop := hyB.trans (EReal.coe_lt_top B)
  have hbot := (EReal.bot_lt_coe (α - 2 * δ)).trans_le hlb
  let β := (nLagrangeApproximability n y).toReal
  have hβ : nLagrangeApproximability n y = (β : EReal) :=
    (EReal.coe_toReal htop.ne hbot.ne').symm
  rw [hβ, EReal.coe_le_coe_iff] at hub hlb
  refine ⟨β, ⟨y, hy, hquadratic, hβ⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  dsimp [δ] at hub hlb
  constructor <;> linarith


private structure ApproximationBlock (n M : ℕ) (B α δ : ℝ) (p L : ℕ) where
  digits : ℕ → ℕ
  tails : ℕ → ℝ
  start : ℕ
  length : ℕ
  length_gt : L < length
  positive : ∀ k, 0 < digits k
  bounded : ∀ k ≥ start, digits k ≤ M
  interior : ∀ k, tails k ∈ Set.Icc 0 1
  recurrence : ∀ k, tails k = digitStep (digits k) (tails (k + 1))
  overlap : ∀ k ≤ L, digitState n digits (start + length + k) = digitState n digits (start + k)
  upper : ∀ k ≥ start, observation n M B digits tails k ≤ α + δ
  lower : α - δ ≤ observation n M B digits tails (start + 2 * p)

set_option maxHeartbeats 500000 in
-- Use the limsup at the center of the window and the uniform bound on the entire tail.
private theorem exists_approximationBlock {n M p L : ℕ} (hn : 0 < n) {B α δ β x : ℝ}
    (hB : 0 < B) (hβB : β < B) (hβM : β < M) (hβl : α - δ < β) (hβu : β < α + δ)
    (hx : Irrational x) (hval : nLagrangeApproximability n x = β) :
    Nonempty (ApproximationBlock n M B α δ p L) := by
  obtain ⟨a, f, hz, ha, hf, hrec⟩ := exists_tails_of_irrational hx
  have hM := eventually_digit_le_of_value_lt hx ha hf hz hrec
    (hval ▸ EReal.coe_lt_coe_iff.mpr hβM)
  let F := fun k => (observation n M B a f k : EReal)
  have hF : limsup F atTop = (β : EReal) := by
    rw [limsup_observation hn hB hx ha hf hz hrec hM, hval,
      min_eq_right (EReal.coe_le_coe_iff.mpr hβB.le)]
  have hupper : ∀ᶠ k in atTop, observation n M B a f k < α + δ :=
    (eventually_lt_of_limsup_lt (hF.symm ▸ EReal.coe_lt_coe_iff.mpr hβu)).mono
      fun k h => EReal.coe_lt_coe_iff.mp h
  have hlower : ∃ᶠ k in atTop, α - δ < observation n M B a f (k + 2 * p) := by
    have hlt : ((α - δ : ℝ) : EReal) < limsup (fun k => F (k + 2 * p)) atTop := by
      rw [limsup_nat_add F, hF]
      exact EReal.coe_lt_coe_iff.mpr hβl
    exact (frequently_lt_of_lt_limsup isCobounded_le_of_bot hlt).mono
      fun k h => EReal.coe_lt_coe_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hupper
  obtain ⟨i, j, hi, hj, hl, hb, hwindow⟩ := exists_repeated_window (L := L) hn hlower hM N
  have hj' : i + (j - i) = j := by omega
  exact ⟨⟨a, f, i, j - i, by omega, ha, hb, fun k => ⟨(hf k).1.le, (hf k).2.le⟩,
    fun k => by rw [digitStep, ← hrec, inv_inv],
    fun k hk => by simpa only [hj'] using hwindow k hk,
    fun k hk => (hN k (hi.trans hk)).le, hl.le⟩⟩

private theorem exists_prefix_subsequence {A : Type*} [Finite A] (w : ℕ → ℕ → A) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ i, w (σ i) 0 = w (σ 0) 0) ∧
      ∀ L : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t ≤ L, w (σ i) t = w (σ j) t := by
  let inst : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨v, τ, hτ, ht⟩ := CompactSpace.tendsto_subseq w
  have hcoord (t : ℕ) : ∀ᶠ i in atTop, w (τ i) t = v t := by
    have h := ((continuous_apply t).tendsto v).comp ht
    rw [nhds_discrete A, tendsto_pure] at h
    exact h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hcoord 0)
  refine ⟨fun i => τ (i + N₀), fun i j hij => hτ (by omega : i + N₀ < j + N₀),
    fun i => (hN₀ _ (by omega)).trans (hN₀ _ (by omega)).symm, fun L => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_all_finset (Finset.range (L + 1))).mpr fun t _ => hcoord t)
  refine ⟨N, fun i hi j hj t ht => ?_⟩
  have hmem : t ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  exact (hN (i + N₀) (by omega) t hmem).trans (hN (j + N₀) (by omega) t hmem).symm

private def blockStart (initialLength : ℕ) (length : ℕ → ℕ) : ℕ → ℕ
  | 0 => initialLength
  | i + 1 => blockStart initialLength length i + length i

private theorem blockStart_strict {initialLength : ℕ} {length : ℕ → ℕ} (hl : ∀ i, 0 < length i) :
    StrictMono (blockStart initialLength length) :=
  strictMono_nat_of_lt_succ fun i => Nat.lt_add_of_pos_right (hl i)

private theorem blockStart_le {initialLength : ℕ} {length : ℕ → ℕ}
    (hl : ∀ i, 0 < length i) (i : ℕ) :
    i ≤ blockStart initialLength length i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (blockStart_strict hl (Nat.lt_succ_self _)))

private theorem exists_block {initialLength : ℕ} {length : ℕ → ℕ} (hl : ∀ i, 0 < length i) {t : ℕ}
    (ht : initialLength ≤ t) :
    ∃ i, blockStart initialLength length i ≤ t ∧ t < blockStart initialLength length (i + 1) := by
  have h : ∃ i, t < blockStart initialLength length (i + 1) :=
    ⟨t, (Nat.lt_succ_self t).trans_le (blockStart_le hl (t + 1))⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases he : Nat.find h with
  | zero => exact ht
  | succ i => exact le_of_not_gt (Nat.find_min h (by omega : i < Nat.find h))

-- Each block ends in its starting residue state. Blocks with the same starting
-- state therefore preserve the denominator recurrence when concatenated.
private theorem exists_glued_digits {n M : ℕ} (a : ℕ → ℕ → ℕ) (s l : ℕ → ℕ)
    (hl : ∀ i, 0 < l i) (ha : ∀ i t, 0 < a i t) (hb : ∀ i t, s i ≤ t → a i t ≤ M)
    (hend : ∀ i, denominatorState n (a i) (s i + l i) = denominatorState n (a i) (s i))
    (hstart : ∀ i, denominatorState n (a i) (s i) = denominatorState n (a 0) (s 0)) :
    ∃ b : ℕ → ℕ, (∀ t, 0 < b t) ∧ (∀ᶠ t in atTop, b t ≤ M) ∧
      ∀ i r, r < l i →
        digitState n b (blockStart (s 0) l i + r) = digitState n (a i) (s i + r) := by
  let P (t : ℕ) := ∃ i, t < blockStart (s 0) l (i + 1)
  have hex (t : ℕ) : P t := ⟨t, (Nat.lt_succ_self t).trans_le (blockStart_le hl (t + 1))⟩
  let idx (t : ℕ) := Nat.find (hex t)
  let b (t : ℕ) := if t < s 0 then a 0 t else
    a (idx t) (s (idx t) + (t - blockStart (s 0) l (idx t)))
  have hidx {i t : ℕ} (hlo : blockStart (s 0) l i ≤ t)
      (hhi : t < blockStart (s 0) l (i + 1)) : idx t = i := by
    apply le_antisymm (Nat.find_min' (hex t) hhi)
    change i ≤ idx t
    by_contra! H
    have hd := Nat.find_spec (hex t)
    change t < blockStart (s 0) l (idx t + 1) at hd
    exact (not_lt_of_ge (le_trans ((blockStart_strict hl).monotone (by omega :
      idx t + 1 ≤ i)) hlo)) hd
  have hprefix {t : ℕ} (ht : t < s 0) : b t = a 0 t := by simp [b, ht]
  have hblock (i r : ℕ) (hr : r < l i) :
      b (blockStart (s 0) l i + r) = a i (s i + r) := by
    have hlo : blockStart (s 0) l i ≤ blockStart (s 0) l i + r := Nat.le_add_right _ _
    have hhi : blockStart (s 0) l i + r < blockStart (s 0) l (i + 1) :=
      Nat.add_lt_add_left hr _
    have hsi : s 0 ≤ blockStart (s 0) l i := (blockStart_strict hl).monotone (Nat.zero_le i)
    simp [b, Nat.not_lt.mpr (hsi.trans hlo), hidx hlo hhi]
  have hstatesPrefix (t : ℕ) (ht : t ≤ s 0) :
      denominatorState n b t = denominatorState n (a 0) t := by
    induction t with
    | zero => simp [denominatorState, contDenominator]
    | succ t ih =>
      rw [denominatorState_succ, denominatorState_succ n (a 0), ih (by omega),
        hprefix (by omega)]
  have hstatesWithin (i : ℕ)
      (hbase : denominatorState n b (blockStart (s 0) l i) = denominatorState n (a i) (s i))
      (r : ℕ) (hr : r ≤ l i) :
      denominatorState n b (blockStart (s 0) l i + r) =
        denominatorState n (a i) (s i + r) := by
    induction r with
    | zero => simpa using hbase
    | succ r ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, denominatorState_succ,
        denominatorState_succ n (a i), ih (by omega), hblock i r (by omega)]
  have hstates (i : ℕ) :
      denominatorState n b (blockStart (s 0) l i) = denominatorState n (a i) (s i) := by
    induction i with
    | zero => exact hstatesPrefix _ le_rfl
    | succ i ih =>
      rw [blockStart, hstatesWithin i ih (l i) le_rfl, hend, hstart i, hstart (i + 1)]
  refine ⟨b, fun t => ?_, eventually_atTop.mpr ⟨s 0, fun t ht => ?_⟩, fun i r hr => ?_⟩
  · by_cases ht : t < s 0
    · rw [hprefix ht]; exact ha _ _
    · simp only [b, ht, ite_false]
      exact ha _ _
  · obtain ⟨i, hlo, hhi⟩ := exists_block hl ht
    simp only [b, Nat.not_lt.mpr ht, ite_false, hidx hlo hhi]
    exact hb _ _ (Nat.le_add_right _ _)
  · exact Prod.ext (hblock i r hr) (hstatesWithin i (hstates i) r hr.le)


set_option maxHeartbeats 1000000 in
-- Compare all sufficiently late windows for the upper bound and one in each block for the lower.
private theorem closure_quadratic_values_subset {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : α ∈ closure {β : ℝ | ∃ x : ℝ, Irrational x ∧
      (∃ A B C : ℤ, A ≠ 0 ∧ (A : ℝ) * x ^ 2 + B * x + C = 0) ∧
      nLagrangeApproximability n x = β}) :
    α ∈ nLagrangeSpectrum n := by
  have : NeZero n := ⟨hn.ne'⟩
  let B := max (α + 2) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hBα : α + 1 < B := (by linarith : α + 1 < α + 2).trans_le (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt (α + 1)
  let δ (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδ₁ (j : ℕ) : δ j ≤ 1 := by
    dsimp only [δ]
    exact (div_le_one (by positivity : 0 < (j : ℝ) + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hδmono {i j : ℕ} (h : i ≤ j) : δ j ≤ δ i :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  choose p hp using fun j => observation_window (M := M) hn hB (hδ j)
  let L (j : ℕ) := (Finset.range (j + 1)).sup fun i => 4 * p i
  have hL {i j : ℕ} (h : i ≤ j) : 4 * p i ≤ L j :=
    Finset.le_sup (f := fun t => 4 * p t) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hex (j : ℕ) : Nonempty (ApproximationBlock n M B α (δ j) (p j) (L j)) := by
    obtain ⟨β, ⟨x, hx, _, hval⟩, hdist⟩ := Metric.mem_closure_iff.mp hα (δ j) (hδ j)
    rw [Real.dist_eq, abs_lt] at hdist
    have hlow : α - δ j < β := by linarith [hdist.2]
    have hupp : β < α + δ j := by linarith [hdist.1]
    exact exists_approximationBlock hn hB (by linarith [hδ₁ j]) (by linarith [hδ₁ j])
      hlow hupp hx hval
  let A (j : ℕ) := Classical.choice (hex j)
  let code (j r : ℕ) : Fin (M + 1) × (ZMod n × ZMod n) :=
    (⟨(A j).digits ((A j).start + r),
      Nat.lt_succ_of_le ((A j).bounded _ (Nat.le_add_right _ _))⟩,
      denominatorState n (A j).digits ((A j).start + r))
  obtain ⟨σ, hσ, hσzero, hσagree⟩ := exists_prefix_subsequence code
  let a (i : ℕ) := (A (σ i)).digits
  let s (i : ℕ) := (A (σ i)).start
  let l (i : ℕ) := (A (σ i)).length
  let f (i : ℕ) := (A (σ i)).tails
  have hl (i : ℕ) : 0 < l i := (Nat.zero_le _).trans_lt (A (σ i)).length_gt
  have hbound {k i : ℕ} (h : k ≤ i) : 4 * p k < l i :=
    (hL (h.trans (hσ.id_le i))).trans_lt (A (σ i)).length_gt
  have hOverlap (i : ℕ) {r : ℕ} (hr : r ≤ L (σ i)) :
      digitState n (a i) (s i + l i + r) = digitState n (a i) (s i + r) :=
    (A (σ i)).overlap r hr
  have hs₀ (i : ℕ) : denominatorState n (a i) (s i) = denominatorState n (a 0) (s 0) := by
    simpa only [code, add_zero, a, s] using
      congrArg (fun v : Fin (M + 1) × (ZMod n × ZMod n) => v.2) (hσzero i)
  have hjoin (k : ℕ) : ∃ N : ℕ, ∀ i ≥ N, ∀ r ≤ 4 * p k,
      digitState n (a (i + 1)) (s (i + 1) + r) = digitState n (a i) (s i + r) := by
    obtain ⟨N, hN⟩ := hσagree (4 * p k)
    refine ⟨N, fun i hi r hr => ?_⟩
    have h := hN (i + 1) (by omega) i hi r hr
    exact Prod.ext
      (congrArg (fun v : Fin (M + 1) × (ZMod n × ZMod n) => v.1.val) h)
      (congrArg (fun v : Fin (M + 1) × (ZMod n × ZMod n) => v.2) h)
  obtain ⟨b, hb, hbM, hglue⟩ := exists_glued_digits a s l hl
    (fun i => (A (σ i)).positive) (fun i => (A (σ i)).bounded)
    (fun i => by
      have h := congrArg Prod.snd (hOverlap i (r := 0) (Nat.zero_le _))
      simpa only [digitState, add_zero] using h)
    hs₀
  let t := blockStart (s 0) l
  have ht : StrictMono t := blockStart_strict hl
  obtain ⟨g, hg, hrec⟩ := exists_fractional_tails b hb
  let x := g 0
  have hzero : Int.fract x = g 0 := by
    dsimp only [x]
    rw [Int.fract, Int.floor_eq_zero_iff.mpr ⟨(hg 0).1.le, (hg 0).2⟩, Int.cast_zero, sub_zero]
  have hx : Irrational x := (tails_determine_digits hzero hg hrec).1
  have hgrec (i : ℕ) : g i = digitStep (b i) (g (i + 1)) := by
    rw [digitStep, ← hrec, inv_inv]
  have hgI (j : ℕ) : g j ∈ Set.Icc 0 1 := ⟨(hg j).1.le, (hg j).2.le⟩
  let G := fun j => (observation n M B b g j : EReal)
  have hub (k : ℕ) : limsup G atTop ≤ ((α + 2 * δ k : ℝ) : EReal) := by
    rw [← limsup_nat_add G (2 * p k)]
    apply limsup_le_of_le isCobounded_le_of_bot
    obtain ⟨N, hN⟩ := hjoin k
    refine eventually_atTop.mpr ⟨t (max N k), fun j hj => ?_⟩
    obtain ⟨i, hi, hi'⟩ := exists_block (initialLength := s 0) hl
      ((ht.monotone (Nat.zero_le _)).trans hj)
    change t i ≤ j at hi
    change j < t (i + 1) at hi'
    have hi₀ : max N k ≤ i := by
      by_contra! h
      exact (not_lt_of_ge ((ht.monotone (by omega : i + 1 ≤ max N k)).trans hj)) hi'
    have hki : k ≤ i := (le_max_right N k).trans hi₀
    let r := j - t i
    have hr : r < l i := by
      have he : t (i + 1) = t i + l i := rfl
      dsimp only [r]
      omega
    have hj' : j = t i + r := (Nat.add_sub_of_le hi).symm
    have hw (u : ℕ) (hu : u ≤ 4 * p k) :
        digitState n b (j + u) = digitState n (a i) (s i + r + u) := by
      by_cases hh : r + u < l i
      · simpa only [hj', Nat.add_assoc] using hglue i (r + u) hh
      · let v := r + u - l i
        have hv : v ≤ 4 * p k := by dsimp only [v]; omega
        have hvi : v < l (i + 1) := hv.trans_lt (hbound (by omega : k ≤ i + 1))
        have he₁ : j + u = t (i + 1) + v := by
          have he : t (i + 1) = t i + l i := rfl
          dsimp only [v]
          omega
        have he₂ : s i + r + u = s i + l i + v := by dsimp only [v]; omega
        rw [he₁, he₂, hglue (i + 1) v hvi, hN i (by omega) v hv]
        exact (hOverlap i (hv.trans (hL (hki.trans (hσ.id_le i))))).symm
    have hclose := hp k b (a i) g (f i) hb (A (σ i)).positive hgI (A (σ i)).interior
      hgrec (A (σ i)).recurrence j (s i + r) hw
    have hu := (A (σ i)).upper (s i + r + 2 * p k) (by omega : s i ≤ s i + r + 2 * p k)
    have hd := hδmono (hki.trans (hσ.id_le i))
    apply EReal.coe_le_coe_iff.mpr
    rw [Real.dist_eq] at hclose
    change observation n M B (a i) (f i) (s i + r + 2 * p k) ≤ α + δ (σ i) at hu
    linarith [(abs_le.mp hclose).2]
  have hlb (k : ℕ) : ((α - 2 * δ k : ℝ) : EReal) ≤ limsup G atTop := by
    refine le_limsup_of_frequently_le (frequently_atTop.mpr fun N => ?_) isBounded_le_of_top
    let i := max k N
    refine ⟨t i + 2 * p (σ i), (le_max_right k N).trans
      ((blockStart_le hl i).trans (Nat.le_add_right _ _)), EReal.coe_le_coe_iff.mpr ?_⟩
    have hlen : 4 * p (σ i) < l i := (hL le_rfl).trans_lt (A (σ i)).length_gt
    have hclose := hp (σ i) b (a i) g (f i) hb (A (σ i)).positive hgI (A (σ i)).interior
      hgrec (A (σ i)).recurrence (t i) (s i) (fun u hu => hglue i u (hu.trans_lt hlen))
    have hlow := (A (σ i)).lower
    have hd := hδmono ((le_max_left k N).trans (hσ.id_le i))
    rw [Real.dist_eq] at hclose
    change α - δ (σ i) ≤ observation n M B (a i) (f i) (s i + 2 * p (σ i)) at hlow
    linarith [(abs_le.mp hclose).1]
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have huT : Tendsto (fun k => ((α + 2 * δ k : ℝ) : EReal)) atTop (𝓝 (α : EReal)) :=
    EReal.tendsto_coe.mpr (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hδlim))
  have hlT : Tendsto (fun k => ((α - 2 * δ k : ℝ) : EReal)) atTop (𝓝 (α : EReal)) :=
    EReal.tendsto_coe.mpr (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hδlim))
  have hvalue : limsup G atTop = (α : EReal) :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds huT hub)
      (le_of_tendsto_of_tendsto' hlT tendsto_const_nhds hlb)
  rw [limsup_observation hn hB hx hb hg hzero hrec hbM] at hvalue
  have hvalB : nLagrangeApproximability n x < (B : EReal) := by
    by_contra! hc
    rw [min_eq_left hc] at hvalue
    exact (ne_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith : α < B))) hvalue
  exact (mem_nLagrangeSpectrum n α).mpr ⟨x, hx, (min_eq_right hvalB.le).symm.trans hvalue⟩

end Helpers

/-- **The $n$-Lagrange spectrum is the closure of its quadratic-irrational values.** Let $n \ge 1$,
let $\lambda_n$ be the $n$-Lagrange approximability, and let $P_n$ be the set of real numbers
$\alpha$ such that $\alpha = \lambda_n(\xi)$ for some quadratic irrational $\xi$, that is, an
irrational real number with $a\xi^2 + b\xi + c = 0$ for some integers $a \ne 0$, $b$, $c$. Then
the $n$-Lagrange spectrum $L_n$ is the closure of $P_n$ in $\mathbb{R}$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 20 (`integers-2025-A47-prop-20`). -/
public theorem nLagrangeSpectrum_eq_closure_quadratic (n : ℕ) (hn : 1 ≤ n) :
    nLagrangeSpectrum n = closure {α : ℝ | ∃ ξ : ℝ, Irrational ξ ∧
      (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * ξ ^ 2 + b * ξ + c = 0) ∧
      nLagrangeApproximability n ξ = α}
    := by
  apply Set.Subset.antisymm
  · intro α hα
    exact quadratic_values_dense hn hα
  · intro α hα
    exact closure_quadratic_values_subset hn hα

end

end MetaMathlibExt
