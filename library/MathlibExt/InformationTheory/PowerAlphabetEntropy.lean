/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Normalized entropy for a power alphabet

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Corollary 3.3.6, p. 65, with Lemma 3.3.5, pp. 64–65.
-/

namespace InformationTheory

open Real Set

-- At the uniform distribution the unnormalized entropy is `log A`.
private lemma entropy_at_uniform {A : ℝ} (hA : 1 < A) :
    let z := 1 - 1 / A
    z * log (A - 1) + binEntropy z = log A := by
  intro z
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hz : z = (A - 1) / A := by dsimp [z]; field_simp
  have h₁ : 1 - z = 1 / A := by dsimp [z]; ring
  have hlz : log z = log (A - 1) - log A := by rw [hz, log_div (sub_pos.mpr hA).ne' hA₀.ne']
  have hl₁ : log (1 - z) = -log A := by simp [h₁, one_div]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, hlz, hl₁]
  ring

-- At the right endpoint, Jensen for `log` compares the two alphabet sizes.
private lemma endpoint_le_log {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    let z := 1 - 1 / A
    z * log (B - 1) + binEntropy z ≤ log B := by
  intro z
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hB : 1 < B := hA.trans_le hAB
  have ht : 0 < (B - 1) / (A - 1) := div_pos (sub_pos.mpr hB) (sub_pos.mpr hA)
  have hz₀ : 0 ≤ z := sub_nonneg.mpr ((div_le_one hA₀).mpr hA.le)
  have hz₁ : 0 ≤ 1 - z := sub_nonneg.mpr (sub_le_self _ (by positivity))
  have hmix : z * ((B - 1) / (A - 1)) + (1 - z) * 1 = B / A := by
    dsimp [z]; field_simp [(sub_pos.mpr hA).ne']; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (B - 1) / (A - 1) ∈ Ioi 0 from ht)
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) hz₀ hz₁ (by ring)
  simp only [smul_eq_mul, hmix, log_one, mul_zero, add_zero,
    log_div (sub_pos.mpr hB).ne' (sub_pos.mpr hA).ne',
    log_div (zero_lt_one.trans hB).ne' hA₀.ne'] at h
  have hz : z * log (A - 1) + binEntropy z = log A := entropy_at_uniform hA
  linarith

private lemma normalized_entropy_le_of_base_le {A B p : ℝ} (hA : 1 < A) (hAB : A ≤ B)
    (hp : 0 ≤ p) (hpz : p ≤ 1 - 1 / A) :
    (p * log (B - 1) + binEntropy p) / log B ≤ (p * log (A - 1) + binEntropy p) / log A := by
  let z := 1 - 1 / A
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hz : 0 < z := sub_pos.mpr ((div_lt_one hA₀).mpr hA)
  have hz₁ : z ≤ 1 := sub_le_self _ (by positivity)
  let G (t : ℝ) := (t * log (A - 1) + binEntropy t) * log B -
    (t * log (B - 1) + binEntropy t) * log A
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) G := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := strictConcave_binEntropy.concaveOn.2 hx hy ha hb hab
    simp only [smul_eq_mul, G] at h ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hA₀ hAB))]
  have hGz : 0 ≤ G z := by
    change 0 ≤ (_ + _) * log B - (_ + _) * log A
    rw [show z * log (A - 1) + binEntropy z = log A from entropy_at_uniform hA]
    exact sub_nonneg.mpr (by simpa only [mul_comm (log A)] using
      mul_le_mul_of_nonneg_right (endpoint_le_log hA hAB) (log_nonneg hA.le))
  have hw : 0 ≤ p / z := div_nonneg hp hz.le
  have hw' : 0 ≤ 1 - p / z := sub_nonneg.mpr ((div_le_one hz).mpr hpz)
  have h := hconc.2 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show z ∈ Icc 0 1 from ⟨hz.le, hz₁⟩) hw' hw (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ p hz.ne',
    show G 0 = 0 by simp [G]] at h
  exact (div_le_div_iff₀ (log_pos (hA.trans_le hAB)) (log_pos hA)).mpr
    (sub_nonneg.mp ((mul_nonneg hw hGz).trans h))

/-- **Power-alphabet entropy bound.** Let $q ≥ 3$ be an integer, $m ≥ 2$ real, and
$0 ≤ ρ ≤ 1-1/q$. Then $H_{q^m}(ρ) ≤ H_q(ρ)$, where each entropy uses the logarithm
in its own base. For real $B=q^m$, the left side is $(ρ\log(B-1)+h(ρ))/\log B$,
with $h$ the binary entropy in nats.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Corollary 3.3.6, p. 65, and Lemma 3.3.5, pp. 64–65. -/
public theorem normalized_qaryEntropy_rpow_le {q : ℕ} {m ρ : ℝ} (hq : 3 ≤ q) (hm : 2 ≤ m)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 - 1 / (q : ℝ)) :
    (ρ * log ((q : ℝ) ^ m - 1) + binEntropy ρ) / log ((q : ℝ) ^ m) ≤
      qaryEntropy q ρ / log q := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hB : (q : ℝ) ≤ (q : ℝ) ^ m := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hq'.le (show 1 ≤ m by linarith)
  have h := normalized_entropy_le_of_base_le hq' hB hρ₀ hρ₁
  convert h using 2
  rw [MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

end InformationTheory
