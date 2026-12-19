/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Upper bound for Brennan's exponent

`MathlibExt.Analysis.BrennanIntegrabilityWanted.upperBoundFour_holds` follows by testing
universal integrability on the slit plane.
-/

@[expose] public section

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- The boundary of `Omega` in the one-point compactification of the complex
plane, so a boundary point at infinity is retained. -/
def extendedBoundary (Omega : Set ℂ) : Set (OnePoint ℂ) :=
  frontier ((fun z : ℂ => (z : OnePoint ℂ)) '' Omega)

/-- The domain is open and simply connected, with at least two distinct boundary points in the
extended complex plane. -/
def AdmissibleDomain (Omega : Set ℂ) : Prop :=
  IsOpen Omega ∧ IsSimplyConnected Omega ∧
    ∃ a ∈ extendedBoundary Omega, ∃ b ∈ extendedBoundary Omega, a ≠ b

/-- A holomorphic conformal bijection from an open, simply connected `Omega ⊆ ℂ` with at least two
distinct boundary points in the extended complex plane (`AdmissibleDomain`) onto the open unit disk.
The global function is constrained only on `Omega`. -/
def IsConformalEquivToUnitDisk (Omega : Set ℂ) (phi : ℂ → ℂ) : Prop :=
  AdmissibleDomain Omega ∧
    BijOn phi Omega (ball 0 1) ∧
    ∀ z ∈ Omega, DifferentiableAt ℂ phi z ∧ deriv phi z ≠ 0

/-- The area integral `∫_Omega |phi'(z)|^p dA(z)`. -/
def derivativePowerIntegral (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Omega, ENNReal.ofReal (Real.rpow ‖deriv phi z‖ p) ∂volume

/-- Finiteness of the derivative-power area integral. -/
def DerivativeIntegrable (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : Prop :=
  derivativePowerIntegral Omega phi p < ∞

/-- Integrability at `p` for every open, simply connected `Omega ⊆ ℂ` with at least two distinct
boundary points in the extended complex plane and every conformal map of `Omega` onto the open unit
disk. -/
def UniversalIntegrability (p : ℝ) : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi → DerivativeIntegrable Omega phi p

/-- Brennan's conjecture: for every `p` with `4 / 3 < p < 4`, the derivative of every conformal map
from an open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points in the
extended complex plane onto the open unit disk is `p`-integrable over `Omega`
(`UniversalIntegrability p`). -/
def conjecture : Prop :=
  ∀ p : ℝ, 4 / 3 < p → p < 4 → UniversalIntegrability p

/-- Real exponents satisfying universal integrability, embedded in the
extended real line before taking a supremum. -/
def admissibleExponentSet : Set EReal :=
  (fun p : ℝ => (p : EReal)) '' {p | UniversalIntegrability p}

/-- Brennan's exponent `B_Bre`, the supremum of universally admissible real
exponents in the complete lattice `EReal`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def B_Bre : EReal :=
  sSup admissibleExponentSet

/-- Optimization Problems constant (not read; unverified): `C67 := B_Bre`. -/
def C67 : EReal :=
  B_Bre

/-- The source's non-strict upper bound `C67 ≤ 4` (not read; unverified). -/
def upperBoundFour : Prop :=
  C67 ≤ (4 : EReal)

section Helpers

open Complex

private lemma boundaryPoint (x : ℝ) (hx : x ≤ 0) :
    ((x : ℂ) : OnePoint ℂ) ∈ extendedBoundary slitPlane := by
  change (x : ℂ) ∈ (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' frontier _
  rw [OnePoint.isOpenMap_coe.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe,
    preimage_image_eq _ OnePoint.coe_injective, frontier, isOpen_slitPlane.interior_eq]
  refine ⟨Metric.mem_closure_iff.mpr ?_, by simp [mem_slitPlane_iff, hx.not_gt]⟩
  intro ε hε
  refine ⟨x + (ε / 2 : ℝ) * I, mem_slitPlane_iff.mpr (.inr ?_), ?_⟩
  · simp [hε.ne']
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith

private lemma slitAdmissible : AdmissibleDomain slitPlane := by
  refine ⟨isOpen_slitPlane, ?_, _, boundaryPoint 0 le_rfl, _, boundaryPoint (-1) (by norm_num),
    OnePoint.coe_injective.ne (by norm_num)⟩
  let _ := starConvex_one_slitPlane.contractibleSpace ⟨1, one_mem_slitPlane⟩
  exact inferInstanceAs (SimplyConnectedSpace slitPlane)

private lemma rootSquare (z : ℂ) : z.sqrt ^ 2 = z := by
  simp [Complex.sqrt]

private lemma rootPositive {z : ℂ} (hz : z ∈ slitPlane) : 0 < z.sqrt.re := by
  rw [Complex.sqrt, cpow_inv_two_re, Real.sqrt_pos]
  rcases mem_slitPlane_iff.mp hz with h | h
  · positivity
  · nlinarith [sq_norm_sub_sq_re z, sq_pos_of_ne_zero h, norm_nonneg z]

private lemma squareSlit {w : ℂ} (hw : 0 < w.re) : w ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff, pow_two, mul_re, mul_im]
  by_cases h : w.im = 0
  · left
    simp [h, hw]
  · right
    rw [mul_comm w.im, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hw.ne' h)

private lemma denominator {w : ℂ} (hw : 0 < w.re) : 1 + w ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- Cayley transform exchanging the disk and the right half-plane. -/
private def cayley (w : ℂ) := (1 - w) / (1 + w)

private lemma cayleyTwice {w : ℂ} (hw : 1 + w ≠ 0) : cayley (cayley w) = w := by
  have hn : 1 + cayley w ≠ 0 := by
    unfold cayley
    field_simp
    ring_nf
    norm_num [hw]
  rw [cayley, div_eq_iff hn]
  unfold cayley
  field_simp
  ring

private lemma cayleyBall {w : ℂ} (hw : 1 + w ≠ 0) :
    cayley w ∈ ball 0 1 ↔ 0 < w.re := by
  rw [mem_ball_zero_iff, cayley, norm_div, div_lt_one (norm_pos_iff.mpr hw),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im]
  constructor <;> intro h <;> linarith

/-- The disk map on the slit plane. -/
private def diskMap (z : ℂ) := cayley z.sqrt

private lemma diskBij : BijOn diskMap slitPlane (ball 0 1) := by
  refine ⟨fun z hz => (cayleyBall (denominator (rootPositive hz))).mpr (rootPositive hz),
    ?_, ?_⟩
  · intro z hz w hw h
    have he := congrArg cayley h
    unfold diskMap at he
    rw [cayleyTwice (denominator (rootPositive hz)),
      cayleyTwice (denominator (rootPositive hw))] at he
    rw [← rootSquare z, he, rootSquare]
  · intro w hw
    have hn : 1 + w ≠ 0 := by
      intro h
      rw [mem_ball_zero_iff, show w = -1 by linear_combination h] at hw
      simp at hw
    have hd : 1 + cayley w ≠ 0 := by
      intro h
      unfold cayley at h
      field_simp at h
      ring_nf at h
      norm_num at h
    have hp := (cayleyBall hd).mp (by rwa [cayleyTwice hn])
    have hs := squareSlit hp
    refine ⟨_, hs, ?_⟩
    have he : (cayley w ^ 2).sqrt = cayley w := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (rootSquare (cayley w ^ 2)) with h | h
      · exact h
      · have := rootPositive hs
        rw [h, neg_re] at this
        linarith
    rw [diskMap, he, cayleyTwice hn]

private lemma diskDerivative {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt diskMap (-1 / (z.sqrt * (1 + z.sqrt) ^ 2)) z := by
  have hd := (differentiableAt_sqrt hz).hasDerivAt
  have hs := hd.pow 2
  rw [show Complex.sqrt ^ 2 = id from funext rootSquare] at hs
  have he := hs.unique (hasDerivAt_id z)
  norm_num at he
  have hn := denominator (rootPositive hz)
  have hr : z.sqrt ≠ 0 := fun h => (rootPositive hz).ne' (by rw [h, zero_re])
  convert ((hasDerivAt_const z (1 : ℂ)).sub hd).div
    ((hasDerivAt_const z (1 : ℂ)).add hd) hn using 1
  · rfl
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  linear_combination he

private lemma diskConformal : IsConformalEquivToUnitDisk slitPlane diskMap := by
  refine ⟨slitAdmissible, diskBij, fun z hz => ⟨(diskDerivative hz).differentiableAt, ?_⟩⟩
  rw [(diskDerivative hz).deriv]
  have hr : z.sqrt ≠ 0 := fun h => (rootPositive hz).ne' (by rw [h, zero_re])
  exact div_ne_zero (by simp) (mul_ne_zero hr (pow_ne_zero _ (denominator (rootPositive hz))))

private lemma tangentBall {r : ℝ} {z : ℂ} (hz : z ∈ ball (r : ℂ) r) :
    z ∈ slitPlane ∧ ‖z‖ < 2 * r := by
  rw [mem_ball, dist_comm, dist_eq_norm] at hz
  have h := (re_le_norm _).trans_lt hz
  rw [sub_re, ofReal_re] at h
  refine ⟨mem_slitPlane_iff.mpr (.inl (by linarith)), ?_⟩
  have hr := (norm_nonneg _).trans_lt hz
  have he := norm_sub_le (r : ℂ) ((r : ℂ) - z)
  rw [sub_sub_cancel, norm_real, Real.norm_eq_abs, abs_of_pos hr] at he
  linarith

private lemma largeDerivative {t : ℝ} (ht : 1 ≤ t) {z : ℂ}
    (hz : z ∈ ball ((1 / (64 * t ^ 2) : ℝ) : ℂ) (1 / (64 * t ^ 2))) :
    t ≤ ‖deriv diskMap z‖ := by
  obtain ⟨hs, hb⟩ := tangentBall hz
  have ht' : 0 < t := by linarith
  have hsq : ‖z.sqrt‖ ^ 2 = ‖z‖ := by rw [← norm_pow, rootSquare]
  have hsmall : t * ‖z.sqrt‖ ≤ 1 / 4 := by
    field_simp at hb
    nlinarith [show (t * ‖z.sqrt‖) ^ 2 = t ^ 2 * ‖z‖ by rw [mul_pow, hsq]]
  have hsum : ‖1 + z.sqrt‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    nlinarith [norm_nonneg z.sqrt]
  have hr : z.sqrt ≠ 0 := fun h => (rootPositive hs).ne' (by rw [h, zero_re])
  have hn := denominator (rootPositive hs)
  rw [(diskDerivative hs).deriv, norm_div, norm_neg, norm_one, norm_mul, norm_pow,
    le_div_iff₀ (by positivity), ← mul_assoc]
  exact (mul_le_mul hsmall (pow_le_pow_left₀ (norm_nonneg _) hsum 2)
    (by positivity) (by norm_num)).trans (by norm_num)

private lemma integralBound {p t : ℝ} (hp : 4 < p) (ht : 1 ≤ t)
    (hf : DerivativeIntegrable slitPlane diskMap p) :
    t ^ (p - 4) * Real.pi / 4096 ≤ (derivativePowerIntegral slitPlane diskMap p).toReal := by
  let r := 1 / (64 * t ^ 2)
  have ht' : 0 < t := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hb : ball (r : ℂ) r ⊆ slitPlane := fun _ hz => (tangentBall hz).1
  have hle : ENNReal.ofReal (t ^ p) * volume (ball (r : ℂ) r) ≤
      derivativePowerIntegral slitPlane diskMap p := by
    rw [← setLIntegral_const]
    refine le_trans (setLIntegral_mono' measurableSet_ball ?_) (lintegral_mono_set hb)
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht'.le (largeDerivative ht hz) (by linarith))
  have h := ENNReal.toReal_mono hf.ne hle
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.coe_toReal] at h
  change t ^ p * (r ^ 2 * Real.pi) ≤ _ at h
  rw [Real.rpow_sub ht', show t ^ (4 : ℝ) = t ^ (4 : ℕ) by norm_cast]
  refine le_trans (le_of_eq ?_) h
  unfold r
  field_simp
  ring

private lemma exponentBound {p : ℝ} (hu : UniversalIntegrability p) : p ≤ 4 := by
  by_contra! hp
  have hf := hu _ _ diskConformal
  let a := (derivativePowerIntegral slitPlane diskMap p).toReal
  obtain ⟨t, ht, hb⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually
      (Filter.eventually_gt_atTop (a * 4096 / Real.pi)))).exists
  have h := integralBound hp ht hf
  change a * 4096 / Real.pi < t ^ (p - 4) at hb
  rw [div_lt_iff₀ Real.pi_pos] at hb
  change _ ≤ a at h
  linarith

end Helpers

end

/--
The statement that `C67 ≤ 4`, an upper bound (`upperBoundFour`).

For the Koebe function the integral diverges when `q ≥ 4`, as Bertilsson's thesis notes.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261.
-/
public theorem upperBoundFour_holds : upperBoundFour
    := by
  apply sSup_le
  rintro _ ⟨p, hp, rfl⟩
  change (p : EReal) ≤ 4
  exact EReal.coe_le_coe (exponentBound hp)

end MathlibExt.Analysis.BrennanIntegrabilityWanted
