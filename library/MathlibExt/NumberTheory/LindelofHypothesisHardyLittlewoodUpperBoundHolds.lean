/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry2Faulhaber
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hardy–Littlewood bound for the Riemann zeta function

Short shifts and a second-difference estimate bound exponential sums in the alternating
Dirichlet series. Summation by parts gives a bound for the weighted sums. Absorbing the
logarithmic factor into an arbitrary positive power yields `hardyLittlewoodUpperBound_holds`, which
bounds the infimal growth exponent on the critical line by `1/6`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

noncomputable section

open scoped ComplexConjugate Topology

/-- The point `1/2 + it` on the critical line. -/
def criticalLinePoint (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (t : ℂ)

/-- A nonnegative exponent `θ` is admitted when every positive `ε` has one
positive constant, chosen before `t`, giving the global pointwise bound. -/
def IsAdmissibleExponent (θ : ℝ) : Prop :=
  0 ≤ θ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ,
          ‖riemannZeta (criticalLinePoint t)‖ ≤
            C * Real.rpow (1 + |t|) (θ + ε)

/-- The infimal nonnegative pointwise-growth exponent `μ_ζ`. -/
noncomputable def lindelofPointwiseGrowthExponent : ENNReal :=
  sInf {x : ENNReal |
    ∃ θ : ℝ, IsAdmissibleExponent θ ∧ x = ENNReal.ofReal θ}

/-- The constant `C₆₂ₐ = μ_ζ` of the catalogue Optimization Constants in Mathematics. -/
noncomputable abbrev C62a : ENNReal :=
  lindelofPointwiseGrowthExponent

/-- The Hardy–Littlewood upper bound `C₆₂ₐ ≤ 1/6`. -/
def hardyLittlewoodUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (1 / 6 : ℝ)


private theorem criticalLinePoint_re (t : ℝ) : (criticalLinePoint t).re = 1 / 2 := by
  simp [criticalLinePoint, Complex.mul_re]

private theorem criticalLinePoint_ne_one (t : ℝ) : criticalLinePoint t ≠ 1 := by
  intro h
  have hr := congrArg Complex.re h
  rw [criticalLinePoint_re, Complex.one_re] at hr
  norm_num at hr

private theorem continuous_norm_zeta_criticalLine :
    Continuous fun t : ℝ => ‖riemannZeta (criticalLinePoint t)‖ := by
  have hp : Continuous criticalLinePoint := by
    unfold criticalLinePoint
    fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    ((differentiableAt_riemannZeta (criticalLinePoint_ne_one t)).continuousAt.comp
      hp.continuousAt).norm

/-- An eventual bound by `|t| ^ (θ + ε)` for every `ε > 0` makes `θ` admissible. -/
private theorem isAdmissibleExponent_of_eventual_bound {θ : ℝ} (hθ : 0 ≤ θ)
    (hζ : ∀ ε : ℝ, 0 < ε → ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
      ‖riemannZeta (criticalLinePoint t)‖ ≤ C * |t| ^ (θ + ε)) :
    IsAdmissibleExponent θ := by
  refine ⟨hθ, fun ε hε => ?_⟩
  obtain ⟨C, T, hlarge⟩ := hζ ε hε
  let R := max T 1
  have hR : 1 ≤ R := le_max_right _ _
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (neg_le_self hR₀)) continuous_norm_zeta_criticalLine.continuousOn
  let K := max 1 (max C ‖riemannZeta (criticalLinePoint t₀)‖)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hexp : 0 ≤ θ + ε := add_nonneg hθ hε.le
  refine ⟨K, zero_lt_one.trans_le hK, fun t => ?_⟩
  by_cases ht : R ≤ |t|
  · calc
      ‖riemannZeta (criticalLinePoint t)‖ ≤ C * |t| ^ (θ + ε) :=
        hlarge t ((le_max_left _ _).trans ht)
      _ ≤ K * |t| ^ (θ + ε) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
      _ ≤ K * (1 + |t|) ^ (θ + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hexp) hK₀
  · have hnorm : 1 ≤ (1 + |t|) ^ (θ + ε) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) hexp
    calc
      ‖riemannZeta (criticalLinePoint t)‖ ≤ ‖riemannZeta (criticalLinePoint t₀)‖ :=
        hmax (abs_le.mp (le_of_not_ge ht))
      _ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ K * (1 + |t|) ^ (θ + ε) := le_mul_of_one_le_right hK₀ hnorm

private def circlePhase (x : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

private theorem norm_circlePhase (x : ℝ) : ‖circlePhase x‖ = 1 := by
  rw [circlePhase, mul_comm, Complex.norm_exp_I_mul_ofReal]

private theorem circlePhase_add (x y : ℝ) :
    circlePhase (x + y) = circlePhase x * circlePhase y := by
  simp only [circlePhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem circlePhase_int (k : ℤ) : circlePhase k = 1 := by
  rw [circlePhase]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem sin_pi_mul_lower {δ x : ℝ} (hδ : 0 < δ)
    (hx : δ ≤ x) (hy : x ≤ 1 - δ) : 2 * δ ≤ Real.sin (Real.pi * x) := by
  have h (y : ℝ) (hy₁ : δ ≤ y) (hy₂ : y ≤ 1 / 2) :
      2 * δ ≤ Real.sin (Real.pi * y) := by
    have hsin := Real.mul_le_sin
      (mul_nonneg Real.pi_pos.le (hδ.le.trans hy₁))
      (show Real.pi * y ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * y) = 2 * y := by
      field_simp [Real.pi_pos.ne']
    rw [he] at hsin
    linarith
  by_cases hx' : x ≤ 1 / 2
  · exact h x hx hx'
  · rw [← Real.sin_pi_sub, ← mul_one_sub]
    exact h (1 - x) (by linarith) (by linarith)

private def halfAngleCot (x : ℝ) : ℝ := Real.cos (Real.pi * x) / Real.sin (Real.pi * x)

private theorem halfAngleCot_antitone : AntitoneOn halfAngleCot (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hs (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1)
      (by simpa using mul_lt_mul_of_pos_left hu.2 Real.pi_pos)
  rw [halfAngleCot, halfAngleCot, div_le_div_iff₀ (hs y hy) (hs x hx)]
  have h : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hxy))
      (by nlinarith [mul_pos Real.pi_pos hx.1, mul_lt_mul_of_pos_left hy.2 Real.pi_pos])
  rw [mul_sub, Real.sin_sub] at h
  linarith

private def phaseWeight (x : ℝ) : ℂ := (1 + Complex.I * (halfAngleCot x : ℂ)) / 2

private theorem phaseWeight_mul_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    phaseWeight x * (1 - circlePhase x) = 1 := by
  have hs : Real.sin (Real.pi * x) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hx.1)
    (by simpa using mul_lt_mul_of_pos_left hx.2 Real.pi_pos)).ne'
  have hexp : circlePhase x =
      (Real.cos (2 * (Real.pi * x)) : ℂ) + Complex.I * (Real.sin (2 * (Real.pi * x)) : ℂ) := by
    rw [circlePhase, mul_assoc, Complex.exp_mul_I, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos]
    ring
  rw [hexp, phaseWeight, halfAngleCot, Real.sin_two_mul, Real.cos_two_mul]
  apply Complex.ext <;>
    simp only [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat] <;>
    field_simp [hs] <;> ring_nf
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x),
    congrArg (· * Real.cos (Real.pi * x)) (Real.sin_sq_add_cos_sq (Real.pi * x))]

private theorem sum_weighted_sub (z w : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range n, w i * (z i - z (i + 1))) =
      w 0 * z 0 - w n * z n +
        ∑ i ∈ Finset.range n, (w (i + 1) - w i) * z (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private theorem norm_phase_sum_of_gap (f : ℕ → ℝ) (n : ℕ) (k : ℤ) {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ i ≤ n, f (i + 1) - f i - k ∈ Set.Icc δ (1 - δ))
    (hmon : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic n)) :
    ‖∑ i ∈ Finset.range n, circlePhase (f i)‖ ≤ 3 / δ := by
  let d (i : ℕ) := f (i + 1) - f i - k
  let q (i : ℕ) := halfAngleCot (d i)
  let z (i : ℕ) := circlePhase (f i)
  let w (i : ℕ) := phaseWeight (d i)
  have hδ' : δ ≤ 1 / 2 := by linarith [(hd 0 (Nat.zero_le _)).1, (hd 0 (Nat.zero_le _)).2]
  have hd' (i : ℕ) (hi : i ≤ n) : d i ∈ Set.Ioo 0 1 :=
    ⟨hδ.trans_le (hd i hi).1, (hd i hi).2.trans_lt (by linarith)⟩
  have hq (i : ℕ) (hi : i ≤ n) : |q i| ≤ 1 / (2 * δ) := by
    have hs := sin_pi_mul_lower hδ (hd i hi).1 (hd i hi).2
    have hs₀ : 0 < Real.sin (Real.pi * d i) := by linarith
    dsimp [q, halfAngleCot]
    rw [abs_div, abs_of_pos hs₀]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hs₀.le).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hs)
  have hw (i : ℕ) (hi : i ≤ n) : ‖w i‖ ≤ 1 / δ := by
    change ‖((1 : ℂ) + Complex.I * (q i : ℂ)) / 2‖ ≤ 1 / δ
    rw [norm_div, Complex.norm_ofNat]
    have hh := norm_add_le (1 : ℂ) (Complex.I * (q i : ℂ))
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hh
    calc
      _ ≤ (1 + 1 / (2 * δ)) / 2 :=
        div_le_div_of_nonneg_right (hh.trans (add_le_add le_rfl (hq i hi))) (by norm_num)
      _ ≤ 1 / δ := by
        field_simp [hδ.ne']
        linarith
  have hterm (i : ℕ) (hi : i < n) : w i * (z i - z (i + 1)) = z i := by
    have hz : z (i + 1) = z i * circlePhase (d i) := by
      have hf : f (i + 1) = f i + (d i + k) := by dsimp [d]; ring
      change circlePhase (f (i + 1)) = circlePhase (f i) * circlePhase (d i)
      rw [hf, circlePhase_add, circlePhase_add (d i), circlePhase_int, mul_one]
    rw [hz, ← mul_one_sub, mul_left_comm, phaseWeight_mul_sub (hd' i hi.le), mul_one]
  have hdiff (i : ℕ) (hi : i < n) : ‖w (i + 1) - w i‖ = (q i - q (i + 1)) / 2 := by
    have hmono : q (i + 1) ≤ q i :=
      halfAngleCot_antitone (hd' i hi.le) (hd' (i + 1) (Nat.succ_le_of_lt hi))
        (sub_le_sub_right (hmon hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ i)) _)
    have heq : w (i + 1) - w i = Complex.I * ((q (i + 1) - q i : ℝ) : ℂ) / 2 := by
      dsimp [w, phaseWeight, q]
      push_cast
      ring
    rw [heq, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
  have hsum :
      ‖∑ i ∈ Finset.range n, (w (i + 1) - w i) * z (i + 1)‖ ≤ 1 / δ := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ‖(w (i + 1) - w i) * z (i + 1)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range n, (q i - q (i + 1)) / 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        change ‖(w (i + 1) - w i) * circlePhase (f (i + 1))‖ = _
        rw [norm_mul, norm_circlePhase, mul_one, hdiff i (Finset.mem_range.mp hi)]
      _ = (q 0 - q n) / 2 := by
        rw [← Finset.sum_div, Finset.sum_range_sub']
      _ ≤ 1 / δ := by
        have h0 := (le_abs_self _).trans (hq 0 (Nat.zero_le n))
        have hn := (neg_le_abs _).trans (hq n le_rfl)
        have hinv : 1 / (2 * δ) = (1 / δ) / 2 := by ring
        rw [hinv] at h0 hn
        linarith only [h0, hn, one_div_pos.mpr hδ]
  calc
    _ = ‖∑ i ∈ Finset.range n, w i * (z i - z (i + 1))‖ := by
      congr 1
      exact Finset.sum_congr rfl fun i hi => (hterm i (Finset.mem_range.mp hi)).symm
    _ ≤ ‖w 0 * z 0‖ + ‖w n * z n‖ + 1 / δ := by
      rw [sum_weighted_sub]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hsum)
    _ ≤ 3 / δ := by
      change ‖w 0 * circlePhase (f 0)‖ + ‖w n * circlePhase (f n)‖ + 1 / δ ≤ _
      simp only [norm_mul, norm_circlePhase, mul_one]
      rw [show 3 / δ = 3 * (1 / δ) by ring]
      linarith [hw 0 (Nat.zero_le n), hw n le_rfl]

private theorem norm_phase_sum_Icc_of_gap (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (k : ℤ) {δ : ℝ}
    (hδ : 0 < δ)
    (hd : ∀ i ∈ Finset.Icc a b, f (i + 1) - f i - k ∈ Set.Icc δ (1 - δ))
    (hmon : MonotoneOn (fun i => f (i + 1) - f i) (Set.Icc a b)) :
    ‖∑ i ∈ Finset.Icc a b, circlePhase (f i)‖ ≤ 3 / δ + 1 := by
  have hin (i : ℕ) (hi : i ≤ b - a) : i + a ∈ Finset.Icc a b :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h := norm_phase_sum_of_gap (fun i => f (i + a)) (b - a) k hδ
    (fun i hi => by simpa [Nat.add_right_comm i 1 a] using hd (i + a) (hin i hi))
    (fun i hi j hj hij => by
      simpa [Nat.add_right_comm _ 1 a] using
        hmon (Finset.mem_Icc.mp (hin i hi)) (Finset.mem_Icc.mp (hin j hj)) (by omega))
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hab,
    Finset.sum_Ico_eq_sum_range]
  exact (norm_add_le _ _).trans (add_le_add (by simpa [Nat.add_comm] using h)
    (norm_circlePhase _).le)

-- The increment is assigned to an integer cell, with the near-integer part at its left.
private theorem norm_phase_sum_of_increment_bounds (f : ℕ → ℝ) (n : ℕ) {lam Λ δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ)
    (hstep : ∀ i j : ℕ, i ≤ j → j ≤ n →
      lam * ((j : ℝ) - i) ≤ (f (j + 1) - f j) - (f (i + 1) - f i) ∧
        (f (j + 1) - f j) - (f (i + 1) - f i) ≤ Λ * ((j : ℝ) - i)) :
    ‖∑ i ∈ Finset.range (n + 1), circlePhase (f i)‖ ≤
      (Λ * n + 2) * (2 * δ / lam + 1 + (3 / δ + 1)) := by
  classical
  let d (i : ℕ) := f (i + 1) - f i
  let cell (i : ℕ) := ⌊d i + δ⌋
  let cells := Finset.Icc (cell 0) (cell n)
  let fiber (k : ℤ) := (Finset.range (n + 1)).filter (fun i => cell i = k)
  have hm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : d i ≤ d j := by
    have h : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
    linarith [mul_nonneg hlam.le h, (hstep i j hij hj).1]
  have hmaps (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : cell i ∈ cells := by
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (add_le_add_left (hm 0 i (Nat.zero_le i) hin) _),
        Int.floor_mono (add_le_add_left (hm i n hin le_rfl) _)⟩
  have hcard : (cells.card : ℝ) ≤ Λ * n + 2 := by
    have hcn : cell 0 ≤ cell n :=
      Int.floor_mono (add_le_add_left (hm 0 n (Nat.zero_le n) le_rfl) _)
    have hfloor₀ := Int.lt_floor_add_one (d 0 + δ)
    have hfloorn := Int.floor_le (d n + δ)
    change (d 0 + δ) < ((cell 0 : ℤ) : ℝ) + 1 at hfloor₀
    change ((cell n : ℤ) : ℝ) ≤ d n + δ at hfloorn
    have hd := (hstep 0 n (Nat.zero_le n) le_rfl).2
    change d n - d 0 ≤ Λ * ((n : ℝ) - (0 : ℕ)) at hd
    dsimp [cells]
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    simpa using (show (cell n : ℝ) + 1 - (cell 0 : ℝ) ≤ Λ * n + 2 by
      push_cast at hd
      linarith)
  have hcell (i : ℕ) (k : ℤ) (hi : cell i = k) : (k : ℝ) - δ ≤ d i ∧ d i < k + 1 - δ := by
    have hleft := Int.floor_le (d i + δ)
    have hright := Int.lt_floor_add_one (d i + δ)
    change ((cell i : ℤ) : ℝ) ≤ d i + δ at hleft
    change d i + δ < ((cell i : ℤ) : ℝ) + 1 at hright
    rw [hi] at hleft hright
    constructor <;> linarith
  have hfiber (k : ℤ) :
      ‖∑ i ∈ fiber k, circlePhase (f i)‖ ≤ 2 * δ / lam + 1 + (3 / δ + 1) := by
    let good := (fiber k).filter (fun i => (k : ℝ) + δ ≤ d i)
    let bad := (fiber k).filter (fun i => ¬ (k : ℝ) + δ ≤ d i)
    have hg (i : ℕ) (hi : i ∈ good) :
        i ≤ n ∧ d i - k ∈ Set.Icc δ (1 - δ) := by
      have ⟨hf, hg⟩ := Finset.mem_filter.mp hi
      have ⟨hr, hfk⟩ := Finset.mem_filter.mp hf
      exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hr),
        ⟨by linarith, by linarith [(hcell i k hfk).2]⟩⟩
    have hb (i : ℕ) (hi : i ∈ bad) :
        i ≤ n ∧ (k : ℝ) - δ ≤ d i ∧ d i < k + δ := by
      have ⟨hf, hb⟩ := Finset.mem_filter.mp hi
      have ⟨hr, hfk⟩ := Finset.mem_filter.mp hf
      exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hr),
        (hcell i k hfk).1, lt_of_not_ge hb⟩
    have hbad : (bad.card : ℝ) ≤ 2 * δ / lam + 1 := by
      rcases bad.eq_empty_or_nonempty with he | hne
      · rw [he, Finset.card_empty, Nat.cast_zero]
        positivity
      let a := bad.min' hne
      let b := bad.max' hne
      have ha := Finset.min'_mem bad hne
      have hb' := Finset.max'_mem bad hne
      have hab := Finset.min'_le bad b hb'
      have hdiam := (hstep a b hab (hb b hb').1).1
      change lam * ((b : ℝ) - a) ≤ d b - d a at hdiam
      have hreal : (b : ℝ) - a ≤ 2 * δ / lam := by
        rw [le_div_iff₀ hlam]
        nlinarith [(hb b hb').2.2, (hb a ha).2.1]
      have hsub : bad ⊆ Finset.Icc a b := fun i hi => Finset.mem_Icc.mpr
        ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
      calc
        _ ≤ ((Finset.Icc a b).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (b : ℝ) - a + 1 := by
          rw [Nat.card_Icc, Nat.cast_sub (by omega : a ≤ b + 1)]
          push_cast
          ring
        _ ≤ _ := by linarith
    have hgood : ‖∑ i ∈ good, circlePhase (f i)‖ ≤ 3 / δ + 1 := by
      rcases good.eq_empty_or_nonempty with he | hne
      · rw [he, Finset.sum_empty, norm_zero]
        positivity
      let a := good.min' hne
      let b := good.max' hne
      have ha := Finset.min'_mem good hne
      have hb' := Finset.max'_mem good hne
      have hab := Finset.min'_le good b hb'
      have hbn := (hg b hb').1
      have he : good = Finset.Icc a b := by
        ext i
        constructor
        · intro hi
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
        · intro hi
          obtain ⟨hai, hib⟩ := Finset.mem_Icc.mp hi
          have hin := hib.trans hbn
          have haf : cell a = k := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have hbf : cell b = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
          have hcell' : cell i = k := by
            refine le_antisymm ?_ ?_
            · rw [← hbf]
              exact Int.floor_mono (add_le_add_left (hm i b hib hbn) _)
            · rw [← haf]
              exact Int.floor_mono (add_le_add_left (hm a i hai hin) _)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcell'⟩,
              by have := (hg a ha).2.1; linarith [hm a i hai hin]⟩
      rw [he]
      exact norm_phase_sum_Icc_of_gap f hab k hδ
        (fun i hi => (hg i (he.symm ▸ hi)).2)
        (fun i _ j hj hij => hm i j hij (hj.2.trans hbn))
    have hbad' : ‖∑ i ∈ bad, circlePhase (f i)‖ ≤ 2 * δ / lam + 1 := by
      refine (norm_sum_le _ _).trans ?_
      simpa [norm_circlePhase] using hbad
    rw [← Finset.sum_filter_add_sum_filter_not (fiber k) (fun i => (k : ℝ) + δ ≤ d i)]
    exact (norm_add_le _ _).trans (by linarith)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => circlePhase (f i))]
  calc
    _ ≤ ∑ k ∈ cells, ‖∑ i ∈ fiber k, circlePhase (f i)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ cells, (2 * δ / lam + 1 + (3 / δ + 1)) :=
      Finset.sum_le_sum fun k _ => hfiber k
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem norm_phase_sum_of_second_difference (f : ℕ → ℝ) (m : ℕ) {μ : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hstep : ∀ i j : ℕ, i ≤ j → j < m →
      (μ / 512) * ((j : ℝ) - i) ≤ (f (j + 1) - f j) - (f (i + 1) - f i) ∧
        (f (j + 1) - f j) - (f (i + 1) - f i) ≤ (8 * μ) * ((j : ℝ) - i)) :
    ‖∑ i ∈ Finset.range m, circlePhase (f i)‖ ≤ 10000 * (m * Real.sqrt μ + 1 / Real.sqrt μ) := by
  have hpos : 0 < Real.sqrt μ := Real.sqrt_pos_of_pos hμ
  cases m with
  | zero => simp
  | succ n =>
    have hb := norm_phase_sum_of_increment_bounds f n (lam := μ / 512) (Λ := 8 * μ)
      (δ := Real.sqrt μ) (by positivity) hpos
      (fun i j hij hj => hstep i j hij (Nat.lt_succ_of_le hj))
    refine hb.trans ?_
    let r := Real.sqrt μ
    have hr : 0 < r := hpos
    have hr₁ : r ≤ 1 := by simpa [r] using Real.sqrt_le_sqrt hμ₁
    have hsq : r ^ 2 = μ := Real.sq_sqrt hμ.le
    change ((8 * μ) * n + 2) * (2 * r / (μ / 512) + 1 + (3 / r + 1)) ≤
      10000 * ((n + 1 : ℕ) * r + 1 / r)
    have heq : 2 * r / (μ / 512) = 1024 / r := by
      rw [← hsq]
      field_simp [hr.ne']
      ring
    rw [heq]
    calc
      _ ≤ ((8 * μ) * n + 2) * (1029 / r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        field_simp [hr]
        linarith
      _ = 1029 * (8 * n * r + 2 / r) := by
        rw [← hsq]
        field_simp [hr.ne']
      _ ≤ _ := by
        push_cast
        simp only [div_eq_mul_inv, one_mul]
        nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hr.le, inv_pos.mpr hr]

private theorem circlePhase_sub (x y : ℝ) :
    circlePhase (x - y) = circlePhase x * conj (circlePhase y) := by
  simp only [circlePhase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [mul_sub, Complex.ofReal_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem norm_shift_difference (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1) (n p : ℕ) :
    ‖(∑ i ∈ Finset.range n, z (i + p)) - (∑ i ∈ Finset.range n, z i)‖ ≤ 2 * p := by
  have he :
      (∑ i ∈ Finset.range n, z (i + p)) - (∑ i ∈ Finset.range n, z i) =
        ∑ i ∈ Finset.range p, (z (i + n) - z i) := by
    rw [Finset.sum_sub_distrib]
    have hn := Finset.sum_range_add z n p
    have hp := Finset.sum_range_add z p n
    rw [Nat.add_comm n p] at hn
    simp only [Nat.add_comm] at hn hp ⊢
    linear_combination hn - hp
  rw [he]
  calc
    _ ≤ ∑ i ∈ Finset.range p, ‖z (i + n) - z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range p, (2 : ℝ) :=
      Finset.sum_le_sum fun i _ => by
        simpa [hz, one_add_one_eq_two] using norm_sub_le (z (i + n)) (z i)
    _ = _ := by simp [mul_comm]

-- Averaging over short shifts and applying Cauchy–Schwarz reduces the sum to correlations.
private theorem norm_phase_sum_of_correlations (f : ℕ → ℝ) {n H : ℕ} (hH : 0 < H)
    (V : ℕ → ℝ) (hV : ∀ d, 0 ≤ V d)
    (hcor : ∀ p q : ℕ, q < p → p < H →
      ‖∑ i ∈ Finset.range n, circlePhase (f (i + q) - f (i + p))‖ ≤ V (p - q))
    {B : ℝ} (hB : 0 ≤ B)
    (hbudget : n * ((n : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 H, V d) ≤ (H : ℝ) * B ^ 2) :
    ‖∑ i ∈ Finset.range n, circlePhase (f i)‖ ≤ B + 2 * H := by
  classical
  let z (i : ℕ) := circlePhase (f i)
  let S := ∑ i ∈ Finset.range n, z i
  let A := ∑ i ∈ Finset.range n, ∑ p ∈ Finset.range H, z (i + p)
  have hH₀ : 0 < (H : ℝ) := by exact_mod_cast hH
  have hnear : ‖A - (H : ℂ) * S‖ ≤ (H : ℝ) * (2 * H) := by
    have he : A - (H : ℂ) * S =
        ∑ p ∈ Finset.range H, ((∑ i ∈ Finset.range n, z (i + p)) - S) := by
      rw [Finset.sum_sub_distrib]
      dsimp only [A]
      rw [Finset.sum_comm]
      simp
    rw [he]
    calc
      _ ≤ ∑ p ∈ Finset.range H, ‖(∑ i ∈ Finset.range n, z (i + p)) - S‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _p ∈ Finset.range H, 2 * (H : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact (norm_shift_difference z (fun i => norm_circlePhase _) n p).trans
          (by gcongr; exact_mod_cast (Finset.mem_range.mp hp).le)
      _ = _ := by simp [nsmul_eq_mul]
  let cor (p q : ℕ) := ‖∑ i ∈ Finset.range n, z (i + p) * conj (z (i + q))‖
  have hsym (p q : ℕ) : cor p q = cor q p := by
    dsimp [cor]
    rw [← Complex.norm_conj]
    simp only [map_sum, map_mul, Complex.conj_conj, mul_comm]
  have hcor' (p q : ℕ) (hqp : q < p) (hp : p < H) : cor p q ≤ V (p - q) := by
    rw [hsym]
    simpa only [cor, z, ← circlePhase_sub] using hcor p q hqp hp
  have hdiag (p : ℕ) : cor p p = n := by
    dsimp only [cor]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, z, norm_circlePhase]
  have hrow (p : ℕ) (hp : p < H) :
      (∑ q ∈ Finset.range H, cor p q) ≤ (n : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 H, V d := by
    have hleft :
        (∑ q ∈ Finset.range p, cor p q) ≤ ∑ d ∈ Finset.Icc 1 H, V d := by
      refine Finset.sum_le_sum_of_injOn (fun q => p - q) ?_ ?_ ?_ (fun d _ _ => hV d)
      · intro q hq r hr h
        have hq' := Finset.mem_range.mp hq
        have hr' := Finset.mem_range.mp hr
        change p - q = p - r at h
        omega
      · apply Finset.image_subset_iff.mpr
        intro q hq
        have hq' := Finset.mem_range.mp hq
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact fun q hq => hcor' p q (Finset.mem_range.mp hq) hp
    have hright :
        (∑ q ∈ Finset.Ico (p + 1) H, cor p q) ≤ ∑ d ∈ Finset.Icc 1 H, V d := by
      refine Finset.sum_le_sum_of_injOn (fun q => q - p) ?_ ?_ ?_ (fun d _ _ => hV d)
      · intro q hq r hr h
        have hq' := (Finset.mem_Ico.mp hq).1
        have hr' := (Finset.mem_Ico.mp hr).1
        change q - p = r - p at h
        omega
      · apply Finset.image_subset_iff.mpr
        intro q hq
        have ⟨hl, hr⟩ := Finset.mem_Ico.mp hq
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro q hq
        rw [hsym]
        exact hcor' q p (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2
    rw [← Finset.sum_range_add_sum_Ico _ hp.le, Finset.sum_eq_sum_Ico_succ_bot hp, hdiag]
    linarith
  have hsq : ‖A‖ ^ 2 ≤ (n : ℝ) * (H * ((n : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 H, V d)) := by
    let W (i : ℕ) := ∑ p ∈ Finset.range H, z (i + p)
    have hW : (∑ i ∈ Finset.range n, ‖W i‖ ^ 2) ≤ ∑ p ∈ Finset.range H,
        ∑ q ∈ Finset.range H, cor p q := by
      have he : ((∑ i ∈ Finset.range n, ‖W i‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ Finset.range H, ∑ q ∈ Finset.range H,
            ∑ i ∈ Finset.range n, z (i + p) * conj (z (i + q)) := by
        simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, W,
          map_sum, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      calc
        _ = ‖((∑ i ∈ Finset.range n, ‖W i‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ ∑ p ∈ Finset.range H, ∑ q ∈ Finset.range H, cor p q := by
          rw [he]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    calc
      _ ≤ (∑ i ∈ Finset.range n, ‖W i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (n : ℝ) * ∑ i ∈ Finset.range n, ‖W i‖ ^ 2 := by
        simpa [mul_comm] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ)) (fun i => ‖W i‖)
      _ ≤ (n : ℝ) * (H * ((n : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 H, V d)) := by
        refine mul_le_mul_of_nonneg_left (hW.trans ?_) (Nat.cast_nonneg n)
        simpa [nsmul_eq_mul, mul_add] using Finset.sum_le_sum (s := Finset.range H)
          (fun p hp => hrow p (Finset.mem_range.mp hp))
  have hA : ‖A‖ ≤ (H : ℝ) * B := by
    have hh : ‖A‖ ^ 2 ≤ ((H : ℝ) * B) ^ 2 := by
      calc
        _ ≤ (n : ℝ) * (H * ((n : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 H, V d)) := hsq
        _ = H * ((n : ℝ) * ((n : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 H, V d)) := by ring
        _ ≤ ((H : ℝ) * B) ^ 2 := by
          rw [mul_pow, sq (H : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left hbudget hH₀.le
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh
  have hS : (H : ℝ) * ‖S‖ ≤ H * (B + 2 * H) := by
    calc
      _ = ‖(H : ℂ) * S‖ := by rw [norm_mul, Complex.norm_natCast]
      _ ≤ ‖A‖ + ‖A - (H : ℂ) * S‖ := by
        rw [norm_sub_rev A ((H : ℂ) * S)]
        have he : A + ((H : ℂ) * S - A) = (H : ℂ) * S := by ring
        simpa only [he] using norm_add_le A ((H : ℂ) * S - A)
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left hS hH₀

private def logPhase (R x : ℝ) : ℝ := (x - 1) / 2 - R * Real.log x

private def logIncrement (R x : ℝ) : ℝ :=
  1 / 2 - R * (Real.log (x + 1) - Real.log x)

private theorem logPhase_step (R x : ℝ) : logPhase R (x + 1) - logPhase R x = logIncrement R x := by
  unfold logPhase logIncrement
  ring

private theorem hasDerivAt_logIncrement (R : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logIncrement R) (R / (x * (x + 1))) x := by
  have h₁ : HasDerivAt (fun y : ℝ => Real.log (y + 1)) (x + 1)⁻¹ x := by
    exact (Real.hasDerivAt_log (by positivity : x + 1 ≠ 0)).comp_add_const x 1
  have h₂ := Real.hasDerivAt_log hx.ne'
  have hd := (hasDerivAt_const x (1 / 2 : ℝ)).sub ((h₁.sub h₂).const_mul R)
  change HasDerivAt (logIncrement R) (0 - R * ((x + 1)⁻¹ - x⁻¹)) x at hd
  have he : 0 - R * ((x + 1)⁻¹ - x⁻¹) = R / (x * (x + 1)) := by
    field_simp [hx.ne', show x + 1 ≠ 0 by positivity]
    ring
  rwa [he] at hd

private theorem difference_bounds {F D : ℝ → ℝ} {a b l L : ℝ}
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (D x) x)
    (hD : ∀ x ∈ Set.Icc a b, l ≤ D x ∧ D x ≤ L)
    {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
    l * (y - x) ≤ F y - F x ∧ F y - F x ≤ L * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hxy'
  · simp
  have hs : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx hy
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F D hxy'
    (fun z hz => (hF z (hs hz)).continuousAt.continuousWithinAt)
    (fun z hz => hF z (hs (Set.Ioo_subset_Icc_self hz)))
  obtain ⟨hl, hL⟩ := hD c (hs (Set.Ioo_subset_Icc_self hc))
  rw [he] at hl hL
  exact ⟨(le_div_iff₀ (sub_pos.mpr hxy')).1 hl, (div_le_iff₀ (sub_pos.mpr hxy')).1 hL⟩

private theorem logIncrement_deriv_bounds {R N x : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hx : N ≤ x) (hx' : x ≤ 2 * N) :
    (R / N ^ 2) / 256 ≤ R / (x * (x + 1)) ∧
      R / (x * (x + 1)) ≤ 8 * (R / N ^ 2) := by
  have hN₀ : 0 < N := by linarith
  have hx₀ : 0 < x := hN₀.trans_le hx
  have hlo : N ^ 2 ≤ x * (x + 1) := by
    rw [sq]
    gcongr; linarith
  have hhi : x * (x + 1) ≤ 256 * N ^ 2 := by
    calc
      _ ≤ (3 * N) * (3 * N) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith [sq_nonneg N]
  constructor
  · rw [div_div, mul_comm (N ^ 2)]
    exact div_le_div_of_nonneg_left hR (by positivity) hhi
  · calc
      _ ≤ R / N ^ 2 := div_le_div_of_nonneg_left hR (by positivity) hlo
      _ ≤ _ := by nlinarith [div_nonneg hR (sq_nonneg N)]

private theorem logIncrement_correlation_deriv_bounds {R N x h : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hx : N ≤ x) (hx' : x + h ≤ 3 * N) (hh : 0 < h) :
    (R * h / N ^ 3) / 256 ≤ R / (x * (x + 1)) - R / ((x + h) * (x + h + 1)) ∧
      R / (x * (x + 1)) - R / ((x + h) * (x + h + 1)) ≤ 8 * (R * h / N ^ 3) := by
  have hN₀ : 0 < N := by linarith
  have hx₀ : 0 < x := hN₀.trans_le hx
  let D := x * (x + 1) * ((x + h) * (x + h + 1))
  have hD : 0 < D := by dsimp [D]; positivity
  have he :
      R / (x * (x + 1)) - R / ((x + h) * (x + h + 1)) =
        (R * h) * (2 * x + h + 1) / D := by
    dsimp [D]
    field_simp [hx₀.ne', show x + 1 ≠ 0 by positivity, show x + h ≠ 0 by positivity,
      show x + h + 1 ≠ 0 by positivity]
    ring
  have hlo : N ^ 4 ≤ D := by
    change N ^ 4 ≤ x * (x + 1) * ((x + h) * (x + h + 1))
    rw [show N ^ 4 = N * N * (N * N) by ring]
    gcongr <;> linarith
  have hhi : D ≤ (4 * N) ^ 4 := by
    change x * (x + 1) * ((x + h) * (x + h + 1)) ≤ (4 * N) ^ 4
    rw [show (4 * N) ^ 4 = (4 * N) * (4 * N) * ((4 * N) * (4 * N)) by ring]
    gcongr <;> linarith
  rw [he]
  constructor
  · calc
      _ = (R * h) * N / (4 * N) ^ 4 := by field_simp [hN₀.ne']; ring
      _ ≤ (R * h) * N / D :=
        div_le_div_of_nonneg_left (by positivity) hD hhi
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ (R * h) * (8 * N) / D := by gcongr; linarith
      _ ≤ (R * h) * (8 * N) / N ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = _ := by field_simp [hN₀.ne']

private theorem sum_inverse_sqrt_le (H : ℕ) :
    ∑ d ∈ Finset.Icc 1 H, 1 / Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ H + 1),
      Finset.Ico_add_one_right_eq_Icc]
    have hstep : 1 / Real.sqrt ((H + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((H + 1 : ℕ) : ℝ) - Real.sqrt (H : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [Real.sq_sqrt (show 0 ≤ (H : ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (H : ℝ) + 1 by positivity),
        sq_nonneg (Real.sqrt ((H : ℝ) + 1) - Real.sqrt (H : ℝ))]
    linarith

private def shiftedLogPhase (R : ℝ) (N p q i : ℕ) : ℝ :=
  logPhase R ((N : ℝ) + i + q) - logPhase R ((N : ℝ) + i + p)

private theorem shiftedLogPhase_step (R : ℝ) (N p q i : ℕ) :
    shiftedLogPhase R N p q (i + 1) - shiftedLogPhase R N p q i =
      logIncrement R ((N : ℝ) + i + q) - logIncrement R ((N : ℝ) + i + p) := by
  unfold shiftedLogPhase
  push_cast
  rw [show (N : ℝ) + (i + 1) + q = ((N : ℝ) + i + q) + 1 by ring,
    show (N : ℝ) + (i + 1) + p = ((N : ℝ) + i + p) + 1 by ring]
  rw [show ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) by intros; ring,
    logPhase_step, logPhase_step]

private theorem norm_logPhase_correlation {R μ : ℝ} {N n p q : ℕ} (hR : 0 < R)
    (hN : 1 ≤ N) (hn : n ≤ N) (hp : p ≤ N) (hqp : q < p)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hscale : μ / 2 ≤ R * ((p : ℝ) - q) / (N : ℝ) ^ 3)
    (hscale' : R * ((p : ℝ) - q) / (N : ℝ) ^ 3 ≤ μ) :
    ‖∑ i ∈ Finset.range n, circlePhase (shiftedLogPhase R N p q i)‖ ≤
      10000 * (n * Real.sqrt μ + 1 / Real.sqrt μ) := by
  apply norm_phase_sum_of_second_difference _ _ hμ hμ₁
  intro i j hij hjn
  simp only [shiftedLogPhase_step]
  let h := (p : ℝ) - q
  have hh : 0 < h := sub_pos.mpr (by exact_mod_cast hqp)
  let F (x : ℝ) := logIncrement R x - logIncrement R (x + h)
  let D (x : ℝ) := R / (x * (x + 1)) - R / ((x + h) * (x + h + 1))
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast hjn.le.trans hn
  have hp' : (p : ℝ) ≤ N := by exact_mod_cast hp
  have hD (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) ((N : ℝ) + j + q)) :
      HasDerivAt F (D x) x := by
    have hx₀ : 0 < x := by linarith [hx.1]
    have hshift : HasDerivAt (fun y : ℝ => logIncrement R (y + h))
        (R / ((x + h) * (x + h + 1))) x := by
      exact (hasDerivAt_logIncrement R (show 0 < x + h by positivity)).comp_add_const x h
    exact (hasDerivAt_logIncrement R hx₀).sub hshift
  have hlo (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) ((N : ℝ) + j + q)) :
      μ / 512 ≤ D x ∧ D x ≤ 8 * μ := by
    have hb := logIncrement_correlation_deriv_bounds hR.le hN₁ hx.1
      (show x + h ≤ 3 * N by dsimp [h]; linarith [hx.2]) hh
    change (R * h / (N : ℝ) ^ 3) / 256 ≤ D x ∧ D x ≤ 8 * (R * h / (N : ℝ) ^ 3) at hb
    constructor <;> linarith [hb.1, hb.2, hscale, hscale']
  have hle : (N : ℝ) + i + q ≤ (N : ℝ) + j + q := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hb := difference_bounds hD hlo
    (show (N : ℝ) ≤ (N : ℝ) + i + q by
      linarith [(Nat.cast_nonneg i : 0 ≤ (i : ℝ)), (Nat.cast_nonneg q : 0 ≤ (q : ℝ))]) le_rfl hle
  simpa only [F, show ∀ k : ℕ, (N : ℝ) + k + q + h = (N : ℝ) + k + p by
    intro k; dsimp [h]; ring,
    show (N : ℝ) + j + q - ((N : ℝ) + i + q) = (j : ℝ) - i by ring] using hb

private theorem norm_logPhase_sums_medium {u : ℝ} (hu : 1 ≤ u) {N n : ℕ}
    (huN : u ≤ N) (hNu : (N : ℝ) ≤ u ^ 2) (hn : n ≤ N) :
    ‖∑ i ∈ Finset.range n, circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ ≤
      302 * Real.sqrt ((N : ℝ) * u) := by
  let H := ⌊(N : ℝ) / u⌋₊
  have hu₀ : 0 < u := by linarith
  have hN₁ : 1 ≤ (N : ℝ) := hu.trans huN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hH : 1 ≤ H := Nat.le_floor (by rwa [Nat.cast_one, le_div_iff₀ hu₀, one_mul])
  have hH₁ : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hH₀ : 0 < (H : ℝ) := by positivity
  have hHtop : (H : ℝ) * u ≤ N := (le_div_iff₀ hu₀).1 (Nat.floor_le (by positivity))
  have hHbot : (N : ℝ) ≤ 2 * H * u := by
    have hb : (N : ℝ) / u < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl := (div_lt_iff₀ hu₀).1 hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hH₁) hu₀.le]
  have hHN : H ≤ N := by
    exact_mod_cast (show (H : ℝ) ≤ N by
      nlinarith [mul_nonneg hH₀.le (sub_nonneg.mpr hu)])
  have hfac : 1 / 2 ≤ u * H / (N : ℝ) ∧ u * H / (N : ℝ) ≤ 1 := by
    constructor
    · rw [le_div_iff₀ hN₀]
      linarith
    · rw [div_le_one hN₀]
      rwa [mul_comm]
  let V (d : ℕ) := 10000 * u * (1 + Real.sqrt (H : ℝ) / Real.sqrt (d : ℝ))
  let f (i : ℕ) := logPhase (u ^ 3) ((N : ℝ) + i)
  have hcor (p q : ℕ) (hqp : q < p) (hp : p < H) :
      ‖∑ i ∈ Finset.range n, circlePhase (f (i + q) - f (i + p))‖ ≤ V (p - q) := by
    let d := ((p - q : ℕ) : ℝ)
    have hd₀ : 0 < d := by dsimp [d]; exact_mod_cast Nat.sub_pos_of_lt hqp
    have hdH : d ≤ H := by dsimp [d]; exact_mod_cast (show p - q ≤ H by omega)
    let μ := (u / (N : ℝ)) ^ 2 * (d / (H : ℝ))
    have hμ : 0 < μ := by dsimp [μ]; positivity
    have hμ₁ : μ ≤ 1 := by
      dsimp [μ]
      exact (mul_le_mul_of_nonneg_left ((div_le_one hH₀).2 hdH) (sq_nonneg _)).trans
        (by simpa using pow_le_one₀ (div_nonneg hu₀.le hN₀.le) ((div_le_one hN₀).2 huN) (n := 2))
    have hscaled : u ^ 3 * ((p : ℝ) - q) / (N : ℝ) ^ 3 =
        μ * (u * H / (N : ℝ)) := by
      dsimp [μ, d]
      rw [Nat.cast_sub hqp.le]
      field_simp [hN₀.ne', hH₀.ne']
    have hl : μ / 2 ≤ u ^ 3 * ((p : ℝ) - q) / (N : ℝ) ^ 3 := by
      rw [hscaled]
      linarith [mul_le_mul_of_nonneg_left hfac.1 hμ.le]
    have hr : u ^ 3 * ((p : ℝ) - q) / (N : ℝ) ^ 3 ≤ μ := by
      rw [hscaled]
      simpa using mul_le_mul_of_nonneg_left hfac.2 hμ.le
    have hbound := norm_logPhase_correlation (by positivity : 0 < u ^ 3)
      (by exact_mod_cast hN₁) hn (hp.le.trans hHN) hqp hμ hμ₁ hl hr
    have he (i : ℕ) : f (i + q) - f (i + p) = shiftedLogPhase (u ^ 3) N p q i := by
      simp [f, shiftedLogPhase, Nat.cast_add, add_assoc]
    simp_rw [he]
    refine hbound.trans ?_
    have hds : 0 < Real.sqrt d := Real.sqrt_pos_of_pos hd₀
    have hHs : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos_of_pos hH₀
    have hroot : Real.sqrt μ = u / (N : ℝ) * (Real.sqrt d / Real.sqrt (H : ℝ)) := by
      dsimp [μ]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div hd₀.le]
    have hmain : (n : ℝ) * Real.sqrt μ ≤ u := by
      rw [hroot]
      calc
        _ ≤ (N : ℝ) * (u / (N : ℝ) * 1) := by
          gcongr
          exact (div_le_one hHs).2 (Real.sqrt_le_sqrt hdH)
        _ = _ := by field_simp [hN₀.ne']
    have hinv : 1 / Real.sqrt μ ≤ u * (Real.sqrt (H : ℝ) / Real.sqrt d) := by
      rw [hroot]
      calc
        _ = ((N : ℝ) / u) * (Real.sqrt (H : ℝ) / Real.sqrt d) := by
          field_simp [hu₀.ne', hN₀.ne', hds.ne', hHs.ne']
        _ ≤ _ := by
          gcongr
          exact (div_le_iff₀ hu₀).2 (by simpa [pow_two] using hNu)
    dsimp only [V]
    rw [mul_assoc, mul_add u, mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add hmain hinv) (by norm_num)
  have hvSum : (∑ d ∈ Finset.Icc 1 H, V d) ≤ 30000 * u * H := by
    have hcard : (Finset.Icc 1 H).card = H := by simp [Nat.card_Icc]
    have hinv := sum_inverse_sqrt_le H
    calc
      _ = 10000 * u * (H + Real.sqrt (H : ℝ) *
          ∑ d ∈ Finset.Icc 1 H, 1 / Real.sqrt (d : ℝ)) := by
        simp only [V, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hcard,
          nsmul_eq_mul, mul_one]
        rw [Finset.mul_sum (s := Finset.Icc 1 H) (a := Real.sqrt (H : ℝ))]
        simp only [mul_one_div]
      _ ≤ 10000 * u * (H + Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ))) := by
        gcongr
      _ = _ := by
        rw [show Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ)) =
          2 * Real.sqrt (H : ℝ) ^ 2 by ring, Real.sq_sqrt hH₀.le]
        ring
  have hbudget : n * ((n : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 H, V d) ≤
      H * (300 * Real.sqrt ((N : ℝ) * u)) ^ 2 := by
    calc
      _ ≤ (N : ℝ) * (2 * H * u + 2 * (30000 * u * H)) := by
        have hn' := hnr.trans hHbot
        gcongr
      _ ≤ _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hH₀.le hN₀.le) hu₀.le]
  have hS := norm_phase_sum_of_correlations f (show 0 < H by omega) V
    (fun d => by dsimp [V]; positivity) hcor (by positivity) hbudget
  refine hS.trans ?_
  have hHsmall : (H : ℝ) ≤ u := by
    apply le_of_mul_le_mul_right _ hu₀
    simpa [pow_two] using hHtop.trans hNu
  have huRoot : u ≤ Real.sqrt ((N : ℝ) * u) := by
    apply (sq_le_sq₀ hu₀.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right huN hu₀.le
  linarith

private theorem norm_logPhase_sums_large {u : ℝ} (hu : 1 ≤ u) {N n : ℕ}
    (huN : u ^ 2 ≤ N) (hNu : (N : ℝ) ≤ 6 * u ^ 3) (hn : n ≤ N) :
    ‖∑ i ∈ Finset.range n, circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ ≤
      40000 * Real.sqrt ((N : ℝ) * u) := by
  have hu₀ : 0 < u := by linarith
  have hN₁ : 1 ≤ (N : ℝ) := (one_le_pow₀ hu).trans huN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
  let μ := u ^ 3 / (N : ℝ) ^ 2
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμ₁ : μ ≤ 1 := by
    dsimp [μ]
    apply (div_le_one (by positivity)).2
    calc
      _ ≤ (u ^ 2) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hu (pow_nonneg hu₀.le 3)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) huN 2
  let f (i : ℕ) := logPhase (u ^ 3) ((N : ℝ) + i)
  have hS := norm_phase_sum_of_second_difference f n hμ hμ₁ (by
    intro i j hij hjn
    have hj : (j : ℝ) ≤ N := by exact_mod_cast hjn.le.trans hn
    have hi : (i : ℝ) ≤ j := by exact_mod_cast hij
    have he (k : ℕ) : f (k + 1) - f k = logIncrement (u ^ 3) ((N : ℝ) + k) := by
      simpa [f, Nat.cast_add, ← add_assoc] using logPhase_step (u ^ 3) ((N : ℝ) + k)
    rw [he i, he j]
    have hD (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) (2 * N)) :
        HasDerivAt (logIncrement (u ^ 3)) (u ^ 3 / (x * (x + 1))) x :=
      hasDerivAt_logIncrement _ (hN₀.trans_le hx.1)
    have hB (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) (2 * N)) :
        μ / 512 ≤ u ^ 3 / (x * (x + 1)) ∧ u ^ 3 / (x * (x + 1)) ≤ 8 * μ := by
      have hb := logIncrement_deriv_bounds (pow_nonneg hu₀.le 3) hN₁ hx.1 hx.2
      have hl : μ / 256 ≤ u ^ 3 / (x * (x + 1)) := hb.1
      exact ⟨by linarith, hb.2⟩
    have hb := difference_bounds hD hB (show (N : ℝ) ≤ (N : ℝ) + i by simp)
      (show (N : ℝ) + j ≤ 2 * N by linarith) (show (N : ℝ) + i ≤ (N : ℝ) + j by linarith)
    simpa only [add_sub_add_left_eq_sub] using hb)
  refine hS.trans ?_
  let w := Real.sqrt μ
  let b := Real.sqrt ((N : ℝ) * u)
  have hw : 0 < w := Real.sqrt_pos_of_pos hμ
  have hb : 0 < b := by dsimp [b]; positivity
  have hwsq : w ^ 2 = μ := Real.sq_sqrt hμ.le
  have hbsq : b ^ 2 = (N : ℝ) * u := Real.sq_sqrt (by positivity)
  have hterm : (n : ℝ) * w ≤ b := by
    apply (mul_le_mul_of_nonneg_right hnr hw.le).trans
    apply (sq_le_sq₀ (by positivity) hb.le).mp
    rw [mul_pow, hwsq, hbsq]
    dsimp [μ]
    rw [mul_comm ((N : ℝ) ^ 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN₀.ne')]
    nlinarith [mul_le_mul_of_nonneg_right huN hu₀.le]
  have hinv : 1 / w ≤ 3 * b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, hwsq, mul_pow, hbsq]
    rw [show 1 ^ 2 / μ = (N : ℝ) ^ 2 / u ^ 3 by simp [μ]]
    calc
      _ ≤ 6 * (N : ℝ) := by
        rw [div_le_iff₀ (by positivity : 0 < u ^ 3)]
        nlinarith [mul_le_mul_of_nonneg_right hNu hN₀.le]
      _ ≤ _ := by nlinarith [mul_nonneg hN₀.le (sub_nonneg.mpr hu)]
  change 10000 * ((n : ℝ) * w + 1 / w) ≤ 40000 * b
  linarith

private theorem norm_logPhase_sums {u : ℝ} (hu : 1 ≤ u) {N n : ℕ}
    (hN : 1 ≤ N) (hn : n ≤ N) (hNu : (N : ℝ) ≤ 6 * u ^ 3) :
    ‖∑ i ∈ Finset.range n, circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ ≤
      40000 * Real.sqrt ((N : ℝ) * u) := by
  by_cases hs : (N : ℝ) ≤ u
  · calc
      _ ≤ ∑ i ∈ Finset.range n, ‖circlePhase (logPhase (u ^ 3) ((N : ℝ) + i))‖ := norm_sum_le _ _
      _ = (n : ℝ) := by simp [norm_circlePhase]
      _ ≤ N := by exact_mod_cast hn
      _ ≤ Real.sqrt ((N : ℝ) * u) := by
        apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by positivity), sq]
        exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg ((N : ℝ) * u)]
  · by_cases hm : (N : ℝ) ≤ u ^ 2
    · exact (norm_logPhase_sums_medium hu (le_of_not_ge hs) hm hn).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    · exact norm_logPhase_sums_large hu (le_of_not_ge hm) hNu hn

private theorem norm_logPhase_sums_tail {R : ℝ} (hR : 0 ≤ R) {N : ℕ} (hN : 1 ≤ N)
    (hRN : 4 * R ≤ N) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, circlePhase (logPhase R ((N : ℝ) + i))‖ ≤ 12 := by
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let f (i : ℕ) := logPhase R ((N : ℝ) + i)
  have hstep (i : ℕ) : f (i + 1) - f i = logIncrement R ((N : ℝ) + i) := by
    simpa [f, Nat.cast_add, ← add_assoc] using logPhase_step R ((N : ℝ) + i)
  have hg (i : ℕ) (_ : i ≤ n) : f (i + 1) - f i - (0 : ℤ) ∈ Set.Icc (1 / 4) (1 - 1 / 4) := by
    rw [hstep, Int.cast_zero, sub_zero, logIncrement]
    let x := (N : ℝ) + i
    have hx : 0 < x := by dsimp [x]; positivity
    have hlog₀ : 0 ≤ Real.log (x + 1) - Real.log x :=
      sub_nonneg.mpr (Real.log_le_log hx (by linarith))
    have hlog₁ : Real.log (x + 1) - Real.log x ≤ 1 / x := by
      calc
        _ = Real.log ((x + 1) / x) := (Real.log_div (by positivity) hx.ne').symm
        _ ≤ (x + 1) / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = _ := by field_simp [hx.ne']; ring
    have hlogR : R * (Real.log (x + 1) - Real.log x) ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_left hlog₁ hR).trans ?_
      rw [mul_one_div, div_le_iff₀ hx]
      dsimp [x]
      nlinarith [(Nat.cast_nonneg i : 0 ≤ (i : ℝ))]
    change 1 / 4 ≤ 1 / 2 - R * (Real.log (x + 1) - Real.log x) ∧
      1 / 2 - R * (Real.log (x + 1) - Real.log x) ≤ 1 - 1 / 4
    constructor <;> linarith [mul_nonneg hR hlog₀]
  have hm : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic n) := by
    intro i _ j _ hij
    change f (i + 1) - f i ≤ f (j + 1) - f j
    rw [hstep, hstep]
    have hF (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) ((N : ℝ) + j)) :
        HasDerivAt (logIncrement R) (R / (x * (x + 1))) x :=
      hasDerivAt_logIncrement _ (hN₀.trans_le hx.1)
    have hD (x : ℝ) (hx : x ∈ Set.Icc (N : ℝ) ((N : ℝ) + j)) :
        0 ≤ R / (x * (x + 1)) ∧ R / (x * (x + 1)) ≤ R := by
      have hx₁ : 1 ≤ x := (show 1 ≤ (N : ℝ) by exact_mod_cast hN).trans hx.1
      have hx₀ : 0 < x := by linarith
      exact ⟨by positivity, (div_le_self hR (by nlinarith [sq_nonneg (x - 1)]))⟩
    have h := difference_bounds hF hD (show (N : ℝ) ≤ (N : ℝ) + i by simp) le_rfl
      (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith)
    linarith [h.1]
  convert norm_phase_sum_of_gap f n 0 (δ := 1 / 4) (by norm_num) hg hm using 1
  norm_num

private theorem norm_weighted_prefix (z : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) {B : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w)
    (hB : ∀ k ≤ n, ‖∑ i ∈ Finset.range k, z i‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, (w i : ℂ) * z i‖ ≤ B * w 0 := by
  let P (k : ℕ) := ∑ i ∈ Finset.range k, z i
  have hp (k : ℕ) : P (k + 1) = P k + z k := Finset.sum_range_succ z k
  have hsum : (∑ i ∈ Finset.range n, (w i : ℂ) * z i) =
      (w n : ℂ) * P n + ∑ i ∈ Finset.range n, ((w i - w (i + 1) : ℝ) : ℂ) * P (i + 1) := by
    clear hB
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hp]
      push_cast
      ring
  rw [hsum]
  calc
    _ ≤ ‖(w n : ℂ) * P n‖ +
        ∑ i ∈ Finset.range n, ‖((w i - w (i + 1) : ℝ) : ℂ) * P (i + 1)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ w n * B + ∑ i ∈ Finset.range n, (w i - w (i + 1)) * B := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n)]
        exact mul_le_mul_of_nonneg_left (hB n le_rfl) (hw n)
      · refine Finset.sum_le_sum fun i hi => ?_
        have hwi : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hm (Nat.le_succ i))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwi]
        exact mul_le_mul_of_nonneg_left (hB _ (Finset.mem_range.mp hi)) hwi
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_sub']; ring

private def weightedLogTerm (R : ℝ) (j : ℕ) : ℂ :=
  ((1 / Real.sqrt (j + 1 : ℝ) : ℝ) : ℂ) * circlePhase (logPhase R (j + 1 : ℝ))

private theorem norm_weightedLogBlock {R B : ℝ} {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (hB : ∀ k ≤ n, ‖∑ i ∈ Finset.range k, circlePhase (logPhase R ((N : ℝ) + i))‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, weightedLogTerm R (i + (N - 1))‖ ≤ B / Real.sqrt N := by
  let w (i : ℕ) : ℝ := 1 / Real.sqrt ((N : ℝ) + i)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm : Antitone w := by
    intro i j hij
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.sqrt_le_sqrt (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith))
  have h := norm_weighted_prefix (fun i => circlePhase (logPhase R ((N : ℝ) + i))) w n
    (fun _ => by dsimp [w]; positivity) hm hB
  have he (i : ℕ) : weightedLogTerm R (i + (N - 1)) =
      (w i : ℂ) * circlePhase (logPhase R ((N : ℝ) + i)) := by
    have hi : ((i + (N - 1) : ℕ) : ℝ) + 1 = (N : ℝ) + i := by
      exact_mod_cast (show i + (N - 1) + 1 = N + i by omega)
    simp only [weightedLogTerm, w, hi]
  simpa only [he, w, Nat.cast_zero, add_zero, mul_one_div] using h

private theorem norm_short_weightedLogSum {u : ℝ} (hu : 1 ≤ u) (n : ℕ)
    (hn : (n : ℝ) ≤ 6 * u ^ 3) :
    ‖∑ i ∈ Finset.range n, weightedLogTerm (u ^ 3) i‖ ≤
      40000 * Real.sqrt u * (Real.log ((n : ℝ) + 1) / Real.log (3 / 2)) := by
  have hu₀ : 0 < u := by linarith
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn₀ : n = 0
    · simp [hn₀]
    let m := n / 2
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hmr : (m : ℝ) ≤ n := by exact_mod_cast hm.le
    let N := m + 1
    have hN : 1 ≤ N := by omega
    have hN₀ : 0 < (N : ℝ) := by positivity
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hm
    have hnN : n - m ≤ N := by dsimp [N, m]; omega
    have hhalf := ih m hm (hmr.trans hn)
    have hblock := norm_weightedLogBlock hN (n - m) (B := 40000 * Real.sqrt ((N : ℝ) * u))
      (R := u ^ 3) (fun k hk => norm_logPhase_sums hu hN (hk.trans hnN) (hNn.trans hn))
    have hb : ‖∑ i ∈ Finset.range (n - m), weightedLogTerm (u ^ 3) (m + i)‖ ≤
        40000 * Real.sqrt u := by
      have he : 40000 * Real.sqrt ((N : ℝ) * u) / Real.sqrt N = 40000 * Real.sqrt u := by
        rw [Real.sqrt_mul (by positivity)]
        field_simp [Real.sqrt_ne_zero'.2 hN₀]
      rw [he] at hblock
      simpa [N, add_comm m] using hblock
    have hratio : (3 / 2 : ℝ) * ((m : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have hl : 3 * (m + 1) ≤ 2 * (n + 1) := by dsimp [m]; omega
      have h : (3 : ℝ) * ((m : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by exact_mod_cast hl
      linarith
    have hlogstep : Real.log (3 / 2) + Real.log ((m : ℝ) + 1) ≤
        Real.log ((n : ℝ) + 1) := by
      rw [← Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (by positivity)]
      exact Real.log_le_log (by positivity) hratio
    have hsum : (∑ i ∈ Finset.range n, weightedLogTerm (u ^ 3) i) =
        (∑ i ∈ Finset.range m, weightedLogTerm (u ^ 3) i) +
          ∑ i ∈ Finset.range (n - m), weightedLogTerm (u ^ 3) (m + i) := by
      simpa only [Nat.add_sub_cancel' hm.le, Nat.add_comm] using
        (Finset.sum_range_add (weightedLogTerm (u ^ 3)) m (n - m))
    rw [hsum]
    calc
      _ ≤ 40000 * Real.sqrt u * (Real.log ((m : ℝ) + 1) / Real.log (3 / 2)) +
          40000 * Real.sqrt u := (norm_add_le _ _).trans (add_le_add hhalf hb)
      _ = 40000 * Real.sqrt u *
          ((Real.log (3 / 2) + Real.log ((m : ℝ) + 1)) / Real.log (3 / 2)) := by
        field_simp [hlog.ne']; ring
      _ ≤ _ := by gcongr

private theorem norm_weightedLogSum {u : ℝ} (hu : 1 ≤ u) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, weightedLogTerm (u ^ 3) i‖ ≤
      40000 * Real.sqrt u * (Real.log (6 * u ^ 3) / Real.log (3 / 2)) + 12 := by
  let L := ⌊4 * u ^ 3⌋₊ + 1
  have hu₀ : 0 < u := by linarith
  have hR₁ : 1 ≤ u ^ 3 := one_le_pow₀ hu
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hL : (L : ℝ) + 1 ≤ 6 * u ^ 3 := by
    have hf := Nat.floor_le (show (0 : ℝ) ≤ 4 * u ^ 3 by positivity)
    dsimp [L]
    push_cast
    linarith
  have hshort (k : ℕ) (hk : k ≤ L) :
      ‖∑ i ∈ Finset.range k, weightedLogTerm (u ^ 3) i‖ ≤
        40000 * Real.sqrt u * (Real.log (6 * u ^ 3) / Real.log (3 / 2)) := by
    have hkr : (k : ℝ) ≤ L := by exact_mod_cast hk
    refine (norm_short_weightedLogSum hu k (by linarith)).trans ?_
    gcongr
    linarith
  by_cases hn : n ≤ L
  · exact (hshort n hn).trans (le_add_of_nonneg_right (by norm_num))
  have hLn : L ≤ n := le_of_not_ge hn
  let N := L + 1
  have hN : 1 ≤ N := by omega
  have hNR : 4 * u ^ 3 ≤ N := by
    have hf := Nat.lt_floor_add_one (4 * u ^ 3)
    dsimp [N, L]
    push_cast
    linarith
  have ht := norm_weightedLogBlock hN (n - L) (B := 12) (R := u ^ 3)
    (fun k _ => norm_logPhase_sums_tail (by positivity) hN hNR k)
  have ht' : ‖∑ i ∈ Finset.range (n - L), weightedLogTerm (u ^ 3) (L + i)‖ ≤ 12 := by
    have hNs : 1 ≤ Real.sqrt (N : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ (N : ℝ) by exact_mod_cast hN)
    have hh := ht.trans (div_le_self (by norm_num) hNs)
    simpa [N, add_comm L] using hh
  have heq : (∑ i ∈ Finset.range n, weightedLogTerm (u ^ 3) i) =
      (∑ i ∈ Finset.range L, weightedLogTerm (u ^ 3) i) +
        ∑ i ∈ Finset.range (n - L), weightedLogTerm (u ^ 3) (L + i) := by
    simpa only [Nat.add_sub_cancel' hLn, Nat.add_comm] using
      (Finset.sum_range_add (weightedLogTerm (u ^ 3)) L (n - L))
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (hshort L le_rfl) ht')

open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry2Faulhaber

private theorem circlePhase_half_nat (j : ℕ) : circlePhase ((j : ℝ) / 2) = (-1 : ℂ) ^ j := by
  rw [circlePhase, show 2 * Real.pi * ((j : ℝ) / 2) = (j : ℝ) * Real.pi by ring]
  push_cast
  rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private theorem etaTerm_eq_weightedLogTerm (R : ℝ) (j : ℕ) :
    chapter7EtaTerm (criticalLinePoint (2 * Real.pi * R)) j = weightedLogTerm R j := by
  let a : ℝ := (j : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hra : 1 / Real.sqrt a = Real.exp (-(Real.log a) / 2) := by
    rw [one_div, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, ← Real.exp_neg]
    congr 1
    ring
  rw [weightedLogTerm, logPhase]
  change chapter7EtaTerm (criticalLinePoint (2 * Real.pi * R)) j =
    ((1 / Real.sqrt a : ℝ) : ℂ) * circlePhase ((a - 1) / 2 - R * Real.log a)
  rw [show a - 1 = (j : ℝ) by dsimp [a]; ring, sub_eq_add_neg, circlePhase_add,
    circlePhase_half_nat, hra, Complex.ofReal_exp]
  change (-1 : ℂ) ^ j / (((j + 1 : ℕ) : ℂ) ^ criticalLinePoint (2 * Real.pi * R)) = _
  rw [div_eq_mul_inv, ← Complex.cpow_neg, Nat.cast_add, Nat.cast_one]
  have haC : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [show (j : ℂ) + 1 = (a : ℂ) by simp [a]]
  rw [Complex.cpow_def_of_ne_zero haC, ← Complex.ofReal_log ha.le]
  unfold criticalLinePoint
  have he : (Real.log a : ℂ) * -((1 : ℂ) / 2 + Complex.I * (↑(2 * Real.pi * R) : ℂ)) =
      ((-(Real.log a) / 2 : ℝ) : ℂ) + (↑(2 * Real.pi * (-(R * Real.log a))) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add, ← circlePhase]
  ring

private theorem norm_eta_factor_lower (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - (2 : ℂ) ^ (1 - criticalLinePoint t)‖ := by
  have hnorm : ‖(2 : ℂ) ^ (1 - criticalLinePoint t)‖ = Real.sqrt 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.sub_re, Complex.one_re,
      criticalLinePoint_re, Real.sqrt_eq_rpow]
    norm_num
  have h := norm_sub_norm_le ((2 : ℂ) ^ (1 - criticalLinePoint t)) 1
  rw [hnorm, norm_one, norm_sub_rev] at h
  have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

private theorem norm_zeta_at_pos_height {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 2 * Real.pi ≤ t →
      ‖riemannZeta (criticalLinePoint t)‖ ≤ C * t ^ (1 / 6 + ε) := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  let K := (6 : ℝ) ^ ε / (ε * Real.log (3 / 2))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨4 * (40000 * K + 12), fun t ht => ?_⟩
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have ht₁ : 1 ≤ t := hpi.trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  let R := t / (2 * Real.pi)
  have hR₁ : 1 ≤ R := (le_div_iff₀ (by positivity)).2 (by simpa using ht)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hRt : R ≤ t := div_le_self ht₀.le hpi
  let u := R ^ (1 / 3 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hR₁ (by norm_num)
  have hu3 : u ^ 3 = R := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀.le]
    norm_num
  have htt : 2 * Real.pi * R = t := by dsimp [R]; field_simp [Real.pi_pos.ne']
  have hroot : Real.sqrt u ≤ t ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    dsimp [u]
    rw [← Real.rpow_mul hR₀.le]
    norm_num
    exact Real.rpow_le_rpow hR₀.le hRt (by norm_num)
  have hlogt : Real.log (6 * u ^ 3) / Real.log (3 / 2) ≤ K * t ^ ε := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (show 0 < 6 * t by positivity) ε)
    rw [Real.log_rpow (by positivity), Real.mul_rpow (by norm_num) ht₀.le] at hl
    calc
      _ ≤ Real.log (6 * t) / Real.log (3 / 2) := by
        rw [hu3]
        gcongr
      _ ≤ ((6 : ℝ) ^ ε * t ^ ε / ε) / Real.log (3 / 2) := by
        refine div_le_div_of_nonneg_right ?_ hlog.le
        rw [le_div_iff₀ hε]
        linarith
      _ = _ := by dsimp [K]; ring
  have hone : 1 ≤ t ^ (1 / 6 + ε) := Real.one_le_rpow ht₁ (by positivity)
  have hc : ∀ n : ℕ, ‖chapter7EtaPartialSum (criticalLinePoint t) n‖ ≤
      (40000 * K + 12) * t ^ (1 / 6 + ε) := by
    intro n
    have h := norm_weightedLogSum hu n
    have he : chapter7EtaPartialSum (criticalLinePoint t) n =
        ∑ i ∈ Finset.range n, weightedLogTerm (u ^ 3) i := by
      rw [chapter7EtaPartialSum, ← htt, hu3]
      simp_rw [etaTerm_eq_weightedLogTerm]
    rw [he]
    refine h.trans ?_
    calc
      _ ≤ 40000 * t ^ (1 / 6 : ℝ) * (K * t ^ ε) + 12 := by
        have hlog₀ : 0 ≤ Real.log (6 * u ^ 3) / Real.log (3 / 2) := by
          have hR₁' : 1 ≤ 6 * u ^ 3 := by nlinarith [one_le_pow₀ hu (n := 3)]
          exact div_nonneg (Real.log_nonneg hR₁') hlog.le
        gcongr
      _ = 40000 * K * t ^ (1 / 6 + ε) + 12 := by
        rw [Real.rpow_add ht₀]; ring
      _ ≤ _ := by linarith
  have hlim := ramanujan_part1_ch7_entry2_faulhaber.1 (criticalLinePoint t)
    (by rw [criticalLinePoint_re]; norm_num)
  have hb := le_of_tendsto hlim.norm (Filter.Eventually.of_forall hc)
  simp only [chapter7Eta, ite_eq_right (criticalLinePoint_ne_one t), norm_mul] at hb
  change ‖(1 : ℂ) - (2 : ℂ) ^ (1 - criticalLinePoint t)‖ *
    ‖riemannZeta (criticalLinePoint t)‖ ≤ _ at hb
  have hlow := mul_le_mul_of_nonneg_right (norm_eta_factor_lower t)
    (norm_nonneg (riemannZeta (criticalLinePoint t)))
  linarith

private theorem norm_zeta_criticalLine_neg (t : ℝ) :
    ‖riemannZeta (criticalLinePoint (-t))‖ = ‖riemannZeta (criticalLinePoint t)‖ := by
  have h : criticalLinePoint (-t) = conj (criticalLinePoint t) := by
    simp [criticalLinePoint, Complex.conj_I, map_ofNat]
  rw [h, riemannZeta_conj, Complex.norm_conj]

private theorem hardyLittlewood_admissible : IsAdmissibleExponent (1 / 6) := by
  apply isAdmissibleExponent_of_eventual_bound (by norm_num)
  intro ε hε
  obtain ⟨C, hC⟩ := norm_zeta_at_pos_height hε
  refine ⟨C, 2 * Real.pi, fun t ht => ?_⟩
  have hb := hC |t| ht
  have he : ‖riemannZeta (criticalLinePoint |t|)‖ = ‖riemannZeta (criticalLinePoint t)‖ := by
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, norm_zeta_criticalLine_neg]
  rwa [he] at hb

/--
The statement that `C62a ≤ ENNReal.ofReal (1 / 6)` (`hardyLittlewoodUpperBound`).

Harper (2020, §2; quoted from the seminar text, p. 8) writes that "long ago Hardy and Littlewood
proved the bound" with exponent `1/6 + ε`; the catalogue Optimization Constants in Mathematics lists
`1/6` as the Hardy–Littlewood bound for its constant C₆₂ₐ.

Source: A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin,
Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422
(2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March
2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf); Optimization Constants in Mathematics
(crowdsourced repository teorth/optimizationproblems), constant C₆₂ₐ, `constants/62a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, known
upper bounds.
-/
public theorem hardyLittlewoodUpperBound_holds : hardyLittlewoodUpperBound := by
  exact sInf_le ⟨1 / 6, hardyLittlewood_admissible, rfl⟩

end

end MathlibExt.NumberTheory.LindelofHypothesisWanted
