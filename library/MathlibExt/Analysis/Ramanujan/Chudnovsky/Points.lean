/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.KleinJ
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber41
import MathlibExt.Analysis.Ramanujan.Chudnovsky.PointsData
import Mathlib.Tactic.LinearCombination

/-!
# The CM point and the fixed point of the degree-41 correspondence

`tauP = (1 + i√163)/2` (`q = -e^{-π√163}`) and `tauStar = (81 + i√163)/82`. They satisfy
`tauStar = 1 - 1/tauP` (the matrix `[[1, -1], [1, 0]]`, written below as `[[-1, 1], [-1, 0]]`)
and `41 tauStar = tauP + 40`, so `j(tauStar) = j(41 tauStar) = j(tauP)`: `tauStar` is a fixed
point of the correspondence `(j(z), j(41 z))`.

`cubic x = x³ - 4x² + 28x + 2` has one real root `u₀ ≈ -0.0707` and two complex roots, one of
them `v₀ ≈ 2.0354 - 4.9138 i`; these are Guillera's `u₀`, `v₀` (arXiv:2003.06668, §5.2.3).
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex
open scoped Real
open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103 PolyCert

noncomputable section

/-- **The CM point** $\tau' = (1 + i\sqrt{163})/2$. -/
def tauP : ℂ := (1 + I * ((√163 : ℝ) : ℂ)) / 2

/-- **The fixed point** $\tau^* = (81 + i\sqrt{163})/82$ of the degree-41 correspondence. -/
def tauStar : ℂ := (81 + I * ((√163 : ℝ) : ℂ)) / 82

/-- **The singular value.** $J_0 = -640320^3$, the value of $j(\tau')$ (`kleinJ_tauP`). -/
def J0 : ℂ := -(640320 : ℂ) ^ 3

/-- **Guillera's cubic.** $x^3 - 4x^2 + 28x + 2$, whose roots are Guillera's $u_0$ (real) and
$v_0$, $\bar v_0$. -/
def cubic (x : ℂ) : ℂ := x ^ 3 - 4 * x ^ 2 + 28 * x + 2

/-- **The Chudnovsky value of the normalized quasi-period.**
$s_2(\tau') = E_4 E_2^*/E_6 = 1 - 6 \cdot 13591409/545140134$. -/
def s2 : ℝ := 1 - 6 * 13591409 / 545140134

-- `(√163)² = 163` in `ℂ`.
private theorem sqrt163_sq : ((√163 : ℝ) : ℂ) ^ 2 = 163 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

-- The cubic `c(u) = u³ - 4u² + 28u + 2` as rows.
private def cubicRows : Rows := [(0, [(2, 0), (28, 1), (-4, 2), (1, 3)])]

-- `h(u, v) = (c(v) - c(u))/(v - u) = v² + uv + u² - 4u - 4v + 28` as rows.
private def cubicDiffRows : Rows := [(0, [(28, 0), (-4, 1), (1, 2)]), (1, [(-4, 0), (1, 1)]),
  (2, [(1, 0)])]

-- The certificate `P = A c + B h` (generated data in `PointsData`), checked by Kronecker
-- substitution at `(10⁴¹, 10^(41·83))`.
private theorem P41_eq_cert (u v : ℂ) :
    P41 u v = evalM (flat cubicCertA) u v * (u ^ 3 - 4 * u ^ 2 + 28 * u + 2) +
      evalM (flat cubicCertB) u v * (v ^ 2 + u * v + u ^ 2 - 4 * u - 4 * v + 28) := by
  have key : ∀ u v : ℂ, evalM (flat Prows ++ lneg (lmul (flat cubicCertA) (flat cubicRows)) ++
      lneg (lmul (flat cubicCertB) (flat cubicDiffRows))) u v = 0 :=
    kronecker_zero _ (10 ^ 41) 83 ?_ ?_ ?_
  · have h := key u v
    rw [evalM_append, evalM_append, evalM_lneg, evalM_lneg, evalM_lmul, evalM_lmul] at h
    have hc : evalM (flat cubicRows) u v = u ^ 3 - 4 * u ^ 2 + 28 * u + 2 := by
      simp [cubicRows, flat, evalM]; ring
    have hh : evalM (flat cubicDiffRows) u v = v ^ 2 + u * v + u ^ 2 - 4 * u - 4 * v + 28 := by
      simp [cubicDiffRows, flat, evalM]; ring
    rw [hc, hh] at h
    unfold P41 Pmonos
    linear_combination h
  · intro m hm
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact lt_of_le_of_lt (le_maxU h) (by decide +kernel)
      · simp only [lneg, List.mem_map] at h
        obtain ⟨m', hm', rfl⟩ := h
        exact lt_of_le_of_lt
          (mem_lmul_le (fun m hm => le_maxU hm) (fun m hm => le_maxU hm) m' hm')
          (by decide +kernel)
    · simp only [lneg, List.mem_map] at h
      obtain ⟨m', hm', rfl⟩ := h
      exact lt_of_le_of_lt
        (mem_lmul_le (fun m hm => le_maxU hm) (fun m hm => le_maxU hm) m' hm')
        (by decide +kernel)
  · simp only [l1_append, l1_lneg, l1_lmul]; decide +kernel
  · rw [evalM_append, evalM_append, evalM_lneg, evalM_lneg, evalM_lmul, evalM_lmul]
    simp only [← evalRK_eq]
    decide +kernel

/-- **The CM point lies in the upper half-plane.** $\operatorname{Im} \tau' = \sqrt{163}/2 > 0$. -/
theorem tauP_im_pos : 0 < tauP.im := by
  have h : tauP.im = √163 / 2 := by simp [tauP]
  rw [h]; positivity

/-- **The fixed point lies in the upper half-plane.**
$\operatorname{Im} \tau^* = \sqrt{163}/82 > 0$. -/
theorem tauStar_im_pos : 0 < tauStar.im := by
  have h : tauStar.im = √163 / 82 := by simp [tauStar]
  rw [h]; positivity

/-- **The quadratic equation of $\tau'$.** $\tau'^2 = \tau' - 41$. -/
theorem tauP_sq : tauP ^ 2 = tauP - 41 := by
  unfold tauP
  linear_combination (-1 / 4 : ℂ) * sqrt163_sq + (((√163 : ℝ) : ℂ) ^ 2 / 4) * I_sq

/-- **The SL₂(ℤ) relation.** $\tau^* = (-\tau' + 1)/(-\tau' + 0)$. -/
theorem tauStar_eq : tauStar = ((-1 : ℤ) * tauP + (1 : ℤ)) / ((-1 : ℤ) * tauP + (0 : ℤ)) := by
  have hne : tauP ≠ 0 := fun h => by simpa [h] using tauP_im_pos
  push_cast
  rw [eq_div_iff (by simpa using hne)]
  unfold tauStar tauP
  linear_combination (1 / 164 : ℂ) * sqrt163_sq + (-((√163 : ℝ) : ℂ) ^ 2 / 164) * I_sq

/-- **The degree-41 relation.** $41\tau^* = \tau' + 40$. -/
theorem forty_one_mul_tauStar : 41 * tauStar = tauP + 40 := by
  unfold tauStar tauP
  ring

/-- **$\tau^*$ is a fixed point of the correspondence.** $j(\tau^*) = j(41\tau^*) = j(\tau')$. -/
theorem kleinJ_tauStar : kleinJ tauStar = kleinJ tauP ∧ kleinJ (41 * tauStar) = kleinJ tauP := by
  refine ⟨?_, ?_⟩
  · rw [tauStar_eq]
    exact kleinJ_moebius (-1) 1 (-1) 0 (by norm_num) tauP_im_pos
  · rw [forty_one_mul_tauStar]
    simpa using kleinJ_moebius 1 40 0 1 (by norm_num) tauP_im_pos

/-- **The exact value of $j$ at the roots of the cubic.** If `cubic x = 0` then
$(x^{12} - 16)^3 = -640320^3\, x^{12}$, i.e. $j$ takes the value `J0` at the point `-x`. -/
theorem weber_R_of_cubic {x : ℂ} (hx : cubic x = 0) :
    ((-x) ^ 12 - 16) ^ 3 = J0 * (-x) ^ 12 := by
  unfold cubic at hx
  unfold J0
  rw [show (-x) ^ 12 = x ^ 12 by ring]
  linear_combination (x ^ 33 + 4 * x ^ 32 - 12 * x ^ 31 - 162 * x ^ 30 - 320 * x ^ 29
    + 3280 * x ^ 28 + 22404 * x ^ 27 - 1584 * x ^ 26 - 640208 * x ^ 25 - 2561288 * x ^ 24
    + 7683840 * x ^ 23 + 103731840 * x ^ 22 + 204902368 * x ^ 21 - 2100249728 * x ^ 20
    - 14345728896 * x ^ 19 + 1014272064 * x ^ 18 + 409937996800 * x ^ 17
    + 1640043827200 * x ^ 16 - 4920117145728 * x ^ 15 - 66421571738112 * x ^ 14
    - 131203094526464 * x ^ 13 + 1344831864852736 * x ^ 12 + 9185857249628160 * x ^ 11
    - 649457028311040 * x ^ 10 + 45917808230656 * x ^ 9 - 3246473624576 * x ^ 8
    + 229531665408 * x ^ 7 - 16228311552 * x ^ 6 + 1147371520 * x ^ 5 - 81121280 * x ^ 4
    + 5735424 * x ^ 3 - 405504 * x ^ 2 + 28672 * x - 2048) * hx

/-- **Guillera's root is a point of the curve.** Two distinct roots of the cubic give a zero of
`P` (with the sign change of `P41_neg`). -/
theorem P41_of_cubic {x y : ℂ} (hx : cubic x = 0) (hy : cubic y = 0) (hxy : x ≠ y) :
    P41 x y = 0 := by
  unfold cubic at hx hy
  have h2 : y ^ 2 + x * y + x ^ 2 - 4 * x - 4 * y + 28 = 0 := by
    have hm : (y - x) * (y ^ 2 + x * y + x ^ 2 - 4 * x - 4 * y + 28) = 0 := by
      linear_combination hy - hx
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hxy.symm)
  rw [P41_eq_cert]
  linear_combination evalM (flat cubicCertA) x y * hx + evalM (flat cubicCertB) x y * h2

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
