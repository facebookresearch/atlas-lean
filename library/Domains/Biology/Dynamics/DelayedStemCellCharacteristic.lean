/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DelayedStemCells
public import MathlibExt.Analysis.ODE.ScalarDelayCharacteristic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Characteristic roots and the principal imaginary-root phase

The full determinant contains a stable factor `z+d`. Only the other factor
can cross the imaginary axis for positive mortality.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (10)–(15), (20)–(28).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Dynamics.DelayedStemCells

/-- The product `β(S)N` has the indicated first variation along any
scalar perturbation of both compartments.

Derived here from the product rule, without replacing `N` by `S`.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (10)–(12). -/
theorem recruitment_variation {q : Recruitment} {s b N ds dn : ℝ}
    (hb : HasDerivAt q.beta b s) :
    HasDerivAt (fun t : ℝ => q.beta (s + t * ds) * (N + t * dn))
      (N * b * ds + q.beta s * dn) 0 := by
  have hS := ((hasDerivAt_id' (0 : ℝ)).mul_const ds).const_add s
  have hN := ((hasDerivAt_id' (0 : ℝ)).mul_const dn).const_add N
  have hb' : HasDerivAt q.beta b (s + 0 * ds) := by simpa using hb
  have h := (hb'.comp 0 hS).fun_mul hN
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, zero_mul, add_zero, one_mul]
    ring

/-- The linearization has instantaneous first row `(-d,0)`, instantaneous
second row `(-Nβ′,−d−β)`, and delayed rows equal to survival times
`(Nβ′,β)` and twice that row.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (10)–(12). -/
noncomputable def linearizedDrift (q : Recruitment) (d delay S N slope : ℝ)
    (u v : ℝ × ℝ) : ℝ × ℝ :=
  let birth := survival d delay * (N * slope * v.1 + q.beta S * v.2)
  (-d * u.1 + birth, -(d + q.beta S) * u.2 - N * slope * u.1 + 2 * birth)

/-- The derivative of the two-compartment right-hand side along independent
present and delayed perturbations has the asserted linearization.

Derived here by differentiating the two recruitment products at the common state.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (10)–(12). -/
theorem drift_variation {q : Recruitment} {d delay S N slope : ℝ}
    (hβ : HasDerivAt q.beta slope S) (u v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => drift q d delay (S + t * u.1, N + t * u.2)
      (S + t * v.1, N + t * v.2)) (linearizedDrift q d delay S N slope u v) 0 := by
  let s := survival d delay
  have bi := recruitment_variation (N := N) (ds := u.1) (dn := u.2) hβ
  have bd := (recruitment_variation (N := N) (ds := v.1) (dn := v.2) hβ).const_mul s
  have hS := (((hasDerivAt_id' (0 : ℝ)).mul_const u.1).const_add S).const_mul (-d)
  have hN := (((hasDerivAt_id' (0 : ℝ)).mul_const u.2).const_add N).const_mul (-d)
  have h := (hS.fun_add bd).prodMk ((hN.fun_sub bi).fun_add (bd.const_mul 2))
  convert h using 1
  · funext t
    apply Prod.ext <;> dsimp [drift, s] <;> ring
  · apply Prod.ext <;> dsimp [linearizedDrift, s] <;> ring

/-- The instantaneous damping in the scalar factor of the linearization.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (20). -/
def damping (q : Recruitment) (d s : ℝ) : ℝ := d + q.beta s

/-- The coefficient of the delayed term in the scalar factor. The caller
supplies the slope of recruitment at the equilibrium.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (12), (20). -/
noncomputable def delayedCoeff (q : Recruitment) (d delay s N slope : ℝ) : ℝ :=
  (2 * q.beta s + N * slope) * survival d delay

/-- The scalar characteristic quasi-polynomial `z+A−Be^(−zτ)`.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (14), (20). -/
noncomputable def characteristic (A B delay : ℝ) (z : ℂ) : ℂ :=
  z + A - B * Complex.exp (-(z * delay))

/-- The two-by-two characteristic determinant from the two instantaneous and
delayed Jacobians; `alpha = N β′(S)`.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (10)–(13). -/
noncomputable def fullCharacteristic (d b alpha a delay : ℝ) (z : ℂ) : ℂ :=
  let e := a * Complex.exp (-(z * delay))
  (z + d - e * alpha) * (z + d + b - 2 * e * b) - (-e * b) * (alpha - 2 * e * alpha)

/-- The determinant has the additional stable factor `z+d`. The parameter
`a` is survival, not the net recruitment gain.

Derived here by expanding the two-by-two determinant before simplification.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (13). -/
theorem fullCharacteristic_factor (d b alpha a delay : ℝ) (z : ℂ) :
    fullCharacteristic d b alpha a delay z =
      (z + d) * characteristic (d + b) ((2 * b + alpha) * a) delay z := by
  unfold fullCharacteristic characteristic
  push_cast
  ring

/-- At zero delay the scalar characteristic function is linear and has
exactly one root, even if that root is zero.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Lemma 5.1. -/
theorem characteristic_zero_delay (A B : ℝ) (z : ℂ) :
    characteristic A B 0 z = 0 ↔ z = (B : ℂ) - A := by
  simp only [characteristic, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  constructor <;> intro h <;> linear_combination h

/-- At the positive equilibrium the delayed coefficient is the instantaneous
damping plus the survival gain times the recruitment elasticity `S β′(S)`.

Derived here by substituting the exact equilibrium balances.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (21). -/
theorem delayedCoeff_at_equilibrium (q : Recruitment) (d delay s N slope : ℝ)
    (he : gain d delay * q.beta s = d) (hN : N = gain d delay / survival d delay * s) :
    delayedCoeff q d delay s N slope = damping q d s + gain d delay * s * slope := by
  have hsur : survival d delay ≠ 0 := (Real.exp_pos _).ne'
  unfold delayedCoeff damping
  rw [hN]
  calc _ = (gain d delay * q.beta s + q.beta s) + gain d delay * s * slope := by
         field_simp [hsur]
         unfold gain
         ring
       _ = _ := by rw [he]

/-- At a purely imaginary value the exact root equations include both
cosine and sine; checking the cosine alone can select the wrong branch.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (22)–(23). -/
theorem characteristic_imag_iff (A B delay w : ℝ) :
    characteristic A B delay ((w : ℂ) * Complex.I) = 0 ↔
      A - B * Real.cos (w * delay) = 0 ∧ w + B * Real.sin (w * delay) = 0 := by
  rw [characteristic, Complex.ext_iff]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]

/-- Any nonzero imaginary root satisfies `ω²=B²−A²`. When `B<A` and
`A>0`, this places `B` on the negative, not the positive, branch.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (26). -/
theorem imaginary_frequency_sq {A B delay w : ℝ}
    (h : characteristic A B delay ((w : ℂ) * Complex.I) = 0) : w ^ 2 = B ^ 2 - A ^ 2 := by
  obtain ⟨hr, hi⟩ := (characteristic_imag_iff A B delay w).mp h
  have hA : A = B * Real.cos (w * delay) := by linarith
  have hw : w = -(B * Real.sin (w * delay)) := by linarith
  calc w ^ 2 = B ^ 2 * Real.sin (w * delay) ^ 2 := by
         linear_combination (norm := ring) congrArg (fun z : ℝ => z ^ 2) hw
    _ = B ^ 2 - A ^ 2 := by
      rw [hA]
      nlinarith [congrArg (B ^ 2 * ·) (Real.sin_sq_add_cos_sq (w * delay))]

/-- The frequency of a possible imaginary crossing. It is used only under
`B<−A<0`, not as an assertion that `sqrt 0` gives a Hopf frequency.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (26). -/
noncomputable def frequency (A B : ℝ) : ℝ := Real.sqrt (B ^ 2 - A ^ 2)

/-- The phase-matching delay for the `k`th branch. In the variable-coefficient
problem this is evaluated at the same delay as the coefficients; zeros of
`delay−branchDelay` are the critical delays.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (27)–(28). -/
noncomputable def branchDelay (A B : ℝ) (k : ℕ) : ℝ :=
  (Real.arccos (A / B) + 2 * (k : ℝ) * Real.pi) / frequency A B

/-- The principal arccos phase is in quadrant II under the crossing regime,
with positive sine matching the sign of the imaginary-part equation.

Derived here using `sin²+cos²=1` and the principal arccos interval.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (27). -/
theorem principal_phase {A B : ℝ} (hA : 0 < A) (hB : B < -A) :
    0 < frequency A B ∧ Real.pi / 2 < Real.arccos (A / B) ∧
      Real.arccos (A / B) < Real.pi ∧
      Real.cos (Real.arccos (A / B)) = A / B ∧
      Real.sin (Real.arccos (A / B)) = -(frequency A B) / B := by
  have hb : B < 0 := hB.trans (neg_lt_zero.mpr hA)
  have hr : -1 < A / B := (lt_div_iff_of_neg hb).2 (by linarith)
  have hn : A / B < 0 := div_neg_of_pos_of_neg hA hb
  have hsq : 0 < B ^ 2 - A ^ 2 := by
    nlinarith [mul_pos (show 0 < -B - A by linarith) (show 0 < -B + A by linarith)]
  have hf : 0 < frequency A B := Real.sqrt_pos.2 hsq
  have hupper := Real.arccos_lt_pi.2 hr
  have hquarter : Real.pi / 2 < Real.arccos (A / B) := by
    rw [Real.arccos]
    linarith [Real.arcsin_lt_zero.mpr hn]
  have hcos := Real.cos_arccos hr.le (hn.le.trans zero_le_one)
  have hsin : 0 < Real.sin (Real.arccos (A / B)) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 (hn.trans zero_lt_one)) hupper
  have hsq' : (-(frequency A B) / B) ^ 2 = 1 - (A / B) ^ 2 := by
    unfold frequency
    rw [div_pow, neg_sq, Real.sq_sqrt hsq.le, div_pow]
    field_simp [hb.ne]
  have he : Real.sin (Real.arccos (A / B)) ^ 2 = (-(frequency A B) / B) ^ 2 := by
    rw [hsq']
    linarith [Real.sin_sq_add_cos_sq (Real.arccos (A / B)), congrArg (fun x : ℝ => x ^ 2) hcos]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact ⟨hf, hquarter, hupper, hcos, h⟩
  · linarith [div_pos_of_neg_of_neg (neg_lt_zero.mpr hf) hb]

/-- At any critical branch phase the positive imaginary root is present.
For fixed coefficients, `k=0` is the smallest candidate in this family.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (27)–(28). -/
theorem imaginary_at_branchDelay {A B : ℝ} (hA : 0 < A) (hB : B < -A) (k : ℕ) :
    characteristic A B (branchDelay A B k) ((frequency A B : ℂ) * Complex.I) = 0 := by
  obtain ⟨hf, _, _, hc, hs⟩ := principal_phase hA hB
  have hb : B ≠ 0 := (hB.trans (neg_lt_zero.mpr hA)).ne
  have ht : frequency A B * branchDelay A B k = Real.arccos (A / B) + (k : ℝ) * (2 * Real.pi) := by
    unfold branchDelay
    field_simp [hf.ne']
  apply (characteristic_imag_iff A B _ _).2
  rw [ht, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, hc, hs]
  constructor <;> field_simp [hb] <;> ring

/-- All positive imaginary roots in the negative-feedback regime have the
principal phase plus a nonnegative integer number of turns. The other
cosine branch has the wrong sign of the sine.

Derived here by checking both root equations and the nonnegative delay.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (25)–(28). -/
theorem imaginary_iff_branch {A B delay w : ℝ} (hA : 0 < A) (hB : B < -A)
    (ht : 0 ≤ delay) (hw : 0 < w) :
    characteristic A B delay ((w : ℂ) * Complex.I) = 0 ↔
      w = frequency A B ∧ ∃ k : ℕ, delay = branchDelay A B k := by
  obtain ⟨hf, _, hπ, hc, hs⟩ := principal_phase hA hB
  have hb : B < 0 := hB.trans (neg_lt_zero.mpr hA)
  constructor
  · intro h
    have hsq := imaginary_frequency_sq h
    have he : w = frequency A B := by rw [frequency, ← hsq, Real.sqrt_sq hw.le]
    refine ⟨he, ?_⟩
    obtain ⟨hr, hi⟩ := (characteristic_imag_iff A B delay w).mp h
    have hcos : Real.cos (Real.arccos (A / B)) = Real.cos (w * delay) := by
      rw [hc, div_eq_iff hb.ne]
      linarith only [hr]
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
    · have hk₀ : 0 ≤ k := by
        by_contra! hneg
        have hkn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hprod := mul_le_mul_of_nonneg_right hkn Real.pi_pos.le
        nlinarith [mul_nonneg hw.le ht, Real.pi_pos]
      refine ⟨k.toNat, ?_⟩
      have hk' : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₀
      rw [branchDelay, eq_div_iff hf.ne', hk', ← he, mul_comm delay w, hk]
      ring
    · have hf' : 0 < Real.sin (Real.arccos (A / B)) := by
        rw [hs]
        exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hf) hb
      have hk' : w * delay = (k : ℝ) * (2 * Real.pi) - Real.arccos (A / B) := by
        rw [hk]
        ring
      rw [hk', Real.sin_int_mul_two_pi_sub] at hi
      nlinarith [mul_pos (neg_pos.mpr hb) hf']
  · rintro ⟨rfl, k, rfl⟩
    exact imaginary_at_branchDelay hA hB k

/-- With fixed coefficients in the crossing regime, branch zero is the
smallest positive candidate delay.

Derived here because only the nonnegative number of full turns varies.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Lemma 5.3, Eq. (28). -/
theorem branchDelay_order {A B : ℝ} (hA : 0 < A) (hB : B < -A) (k : ℕ) :
    0 < branchDelay A B 0 ∧ branchDelay A B 0 ≤ branchDelay A B k := by
  obtain ⟨hf, hp, _, _, _⟩ := principal_phase hA hB
  constructor
  · unfold branchDelay
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact div_pos ((by positivity : (0 : ℝ) < Real.pi / 2).trans hp) hf
  · apply div_le_div_of_nonneg_right _ hf.le
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith [mul_nonneg (show 0 ≤ (2 : ℝ) * k by positivity) Real.pi_pos.le]

/-- Positive-frequency crossings with `B<A` necessarily have `B<−A`.
The zero-frequency root is governed by the separate condition `A=B`.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eqs. (22)–(26). -/
theorem negative_feedback_of_imaginary {A B delay w : ℝ} (hb : B < A)
    (hw : w ≠ 0) (h : characteristic A B delay ((w : ℂ) * Complex.I) = 0) : B < -A := by
  have hs := imaginary_frequency_sq h
  have hp := sq_pos_of_ne_zero hw
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (show 0 ≤ A + B by linarith)]

/-- At the trivial equilibrium, all roots of the scalar factor are strictly
stable exactly below the threshold. Equality leaves the zero root, so it
cannot be handled by this strict spectral result.

Derived here by specializing the existing scalar-delay criterion.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (15), Proposition 4.1. -/
theorem zero_spectral_iff (q : Recruitment) (d delay slope : ℝ) (ht : 0 ≤ delay) :
    (∀ z : ℂ, characteristic (damping q d 0) (delayedCoeff q d delay 0 0 slope) delay z = 0 →
      z.re < 0) ↔ gain d delay * q.beta 0 < d := by
  have hsur : 0 ≤ survival d delay := (Real.exp_pos _).le
  have hB : 0 ≤ delayedCoeff q d delay 0 0 slope := by
    simp only [delayedCoeff, zero_mul, add_zero]
    exact mul_nonneg (by linarith [q.positive 0 le_rfl]) hsur
  rw [show (∀ z : ℂ,
      characteristic (damping q d 0) (delayedCoeff q d delay 0 0 slope) delay z = 0 →
        z.re < 0) ↔ delayedCoeff q d delay 0 0 slope < damping q d 0 from
    MathlibExt.Analysis.ODE.ScalarDelayCharacteristic.forall_re_neg_iff ht hB]
  unfold delayedCoeff damping gain
  simp only [zero_mul, add_zero]
  constructor <;> intro h <;> linarith

end Domains.Biology.Dynamics.DelayedStemCells
