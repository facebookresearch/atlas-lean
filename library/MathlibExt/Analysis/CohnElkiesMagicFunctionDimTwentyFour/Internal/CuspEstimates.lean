/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.AxisInequality
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Estimates for the numerators near the cusp

For `|exp(π i τ)| ≤ 1 / 28`, this file bounds the values of the polynomials `numF`, `numA`, `numB`
and `numG` at `E₂`, `E₄`, `E₆` and the forms of level two, and compares those of `numA` and `numB`
with `Δ²`. The bounds come from the terms of order at most three of the expansions, with explicit
errors of fourth order (`Near`). At the points `i t` with `t ≥ 10 / (3 π)` they give an inequality
between these values (`late_bound`).
-/

open UpperHalfPlane hiding I
open Complex ModularForm EisensteinSeries
open scoped Real

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

public section

/-- The number `f` agrees with `a + b x + c x² + d x³` up to `E |x|⁴`. -/
private def Near (x f : ℂ) (a b c d E : ℝ) : Prop :=
  ‖f - (a + b * x + c * x ^ 2 + d * x ^ 3)‖ ≤ E * ‖x‖ ^ 4

variable {x f g : ℂ} {a b c d E a' b' c' d' E' A B C D F r : ℝ}

private lemma norm_cubic_le (hx : ‖x‖ ≤ r) :
    ‖(a + b * x + c * x ^ 2 + d * x ^ 3 : ℂ)‖ ≤ |a| + |b| * r + |c| * r ^ 2 + |d| * r ^ 3 := by
  have h (y : ℝ) (k : ℕ) : ‖(y * x ^ k : ℂ)‖ ≤ |y| * r ^ k := by
    rw [norm_mul, norm_real, norm_pow, Real.norm_eq_abs]
    gcongr
  have h0 := h a 0
  have h1 := h b 1
  rw [pow_zero, pow_zero, mul_one, mul_one] at h0
  rw [pow_one, pow_one] at h1
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h0 h1)) (h c 2))) (h d 3))

private lemma Near.mul (hf : Near x f a b c d E) (hg : Near x g a' b' c' d' E') (hx : ‖x‖ ≤ r)
    (hE : 0 ≤ E') (hA : a * a' = A) (hB : a * b' + b * a' = B) (hC : a * c' + b * b' + c * a' = C)
    (hD : a * d' + b * c' + c * b' + d * a' = D)
    (hF : E * (|a'| + |b'| * r + |c'| * r ^ 2 + |d'| * r ^ 3 + E' * r ^ 4) +
      (|a| + |b| * r + |c| * r ^ 2 + |d| * r ^ 3) * E' +
      (|b * d' + c * c' + d * b'| + |c * d' + d * c'| * r + |d * d'| * r ^ 2) ≤ F) :
    Near x (f * g) A B C D F := by
  have h1 := norm_cubic_le (a := a) (b := b) (c := c) (d := d) hx
  have h2 := norm_cubic_le (a := a') (b := b') (c := c') (d := d') hx
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have h3 : ‖((b * d' + c * c' + d * b' : ℝ) + (c * d' + d * c' : ℝ) * x +
      (d * d' : ℝ) * x ^ 2 : ℂ)‖ ≤
        |b * d' + c * c' + d * b'| + |c * d' + d * c'| * r + |d * d'| * r ^ 2 := by
    simpa using norm_cubic_le (a := b * d' + c * c' + d * b') (b := c * d' + d * c')
      (c := d * d') (d := 0) hx
  unfold Near at *
  set p : ℂ := a + b * x + c * x ^ 2 + d * x ^ 3
  set p' : ℂ := a' + b' * x + c' * x ^ 2 + d' * x ^ 3
  have h4 : ‖g‖ ≤ |a'| + |b'| * r + |c'| * r ^ 2 + |d'| * r ^ 3 + E' * r ^ 4 := by
    have h5 : E' * ‖x‖ ^ 4 ≤ E' * r ^ 4 := by gcongr
    calc ‖g‖ = ‖p' + (g - p')‖ := by rw [add_sub_cancel]
      _ ≤ ‖p'‖ + ‖g - p'‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have h5 := mul_le_mul hf h4 (norm_nonneg _) ((norm_nonneg _).trans hf)
  have h6 := mul_le_mul h1 hg (norm_nonneg _) ((norm_nonneg _).trans h1)
  have h7 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg x) 4)
  rw [← norm_mul] at h5 h6
  rw [← norm_pow, ← norm_mul] at h7
  have h8 := mul_le_mul_of_nonneg_right hF (pow_nonneg (norm_nonneg x) 4)
  have e : f * g - (A + B * x + C * x ^ 2 + D * x ^ 3) = (f - p) * g + p * (g - p') +
      ((b * d' + c * c' + d * b' : ℝ) + (c * d' + d * c' : ℝ) * x + (d * d' : ℝ) * x ^ 2) *
        x ^ 4 := by
    rw [← hA, ← hB, ← hC, ← hD]
    push_cast
    ring
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_pow] at h7
  linarith

private lemma Near.add (hf : Near x f a b c d E) (hg : Near x g a' b' c' d' E') :
    Near x (f + g) (a + a') (b + b') (c + c') (d + d') (E + E') := by
  refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans ((add_le_add hf hg).trans
    (le_of_eq (by ring))))
  congr 1
  push_cast
  ring

private lemma Near.const_mul (hf : Near x f a b c d E) (k : ℝ) :
    Near x (k * f) (k * a) (k * b) (k * c) (k * d) (|k| * E) := by
  have h := mul_le_mul_of_nonneg_left hf (abs_nonneg k)
  rw [← Real.norm_eq_abs, ← norm_real, ← norm_mul, ← mul_assoc] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by rw [norm_real, Real.norm_eq_abs])))
  congr 1
  push_cast
  ring

variable {τ : ℍ}

private lemma norm_sq_nome_le (h : ‖nome τ‖ ≤ 1 / 28) : ‖nome τ ^ 2‖ ≤ 1 / 784 :=
  (norm_pow (nome τ) 2).trans_le (by nlinarith [norm_nonneg (nome τ)])

private lemma near_E2 (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (E2 τ) 1 (-24) (-72) (-96) 480 := by
  refine le_trans (le_of_eq ?_) (norm_E2_sub_le (qParam_eq τ)
    ((norm_sq_nome_le h).trans (by norm_num)))
  congr 1
  push_cast
  ring

private lemma near_E4 (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (E₄ τ) 1 240 2160 6720 76800 := by
  refine le_trans (le_of_eq ?_) (norm_E4_sub_le (qParam_eq τ)
    ((norm_sq_nome_le h).trans (by norm_num)))
  congr 1

private lemma near_E6 (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (E₆ τ) 1 (-504) (-16632) (-122976) 2580480 := by
  refine le_trans (le_of_eq ?_) (norm_E6_sub_le (qParam_eq τ)
    ((norm_sq_nome_le h).trans (by norm_num)))
  congr 1
  push_cast
  ring

private lemma near_E4_sq (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (E₄ τ * E₄ τ) 1 480 61920 1050240 8200000 := by
  refine (near_E4 h).mul (near_E4 h) (norm_sq_nome_le h) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

private lemma near_E4_cube (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (E₄ τ * E₄ τ * E₄ τ) 1 720 179280 16954560 404000000 := by
  refine (near_E4_sq h).mul (near_E4 h) (norm_sq_nome_le h) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

private lemma near_E6_sq (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (E₆ τ * E₆ τ) 1 (-1008) 220752 16519104 415000000 := by
  refine (near_E6 h).mul (near_E6 h) (norm_sq_nome_le h) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

private lemma Near.congr (hf : Near x f a b c d E) (hfg : g = f) (hA : a = A) (hB : b = B)
    (hC : c = C) (hD : d = D) (hE : E ≤ F) : Near x g A B C D F := by
  subst hfg hA hB hC hD
  exact hf.trans (by gcongr)

private lemma near_numB (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (numB (E₄ τ) (E₆ τ)) 24 60480 3265920 417795840 30200000000 := by
  refine (((near_E4_cube h).const_mul 49).add ((near_E6_sq h).const_mul (-25))).congr ?_ ?_ ?_ ?_
    ?_ ?_ <;> [(rw [numB]; push_cast; ring); norm_num; norm_num; norm_num; norm_num; norm_num]

private lemma near_discriminant (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (discriminant τ) 0 1 (-24) 252 474000 := by
  refine (((near_E4_cube h).add ((near_E6_sq h).const_mul (-1))).const_mul (1 / 1728)).congr
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    [(rw [discriminant_eq, E4_eq, E6_eq]; push_cast; ring); norm_num; norm_num; norm_num; norm_num;
      norm_num]

private lemma near_discriminant_sq (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (discriminant τ ^ 2) 0 0 1 (-48) 2400 := by
  rw [sq (discriminant τ)]
  refine (near_discriminant h).mul (near_discriminant h) (norm_sq_nome_le h) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num

private lemma near_mixed (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (E₄ τ * E₄ τ * E₆ τ) 1 (-24) (-196632) (-38263776) 1700000000 := by
  refine (near_E4_sq h).mul (near_E6 h) (norm_sq_nome_le h) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

private lemma near_numB_mul (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (numB (E₄ τ) (E₆ τ) * E2 τ) 24 59904 1812672 335056896 42000000000 := by
  refine (near_numB h).mul (near_E2 h) (norm_sq_nome_le h) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

private lemma near_numA (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (numA (E2 τ) (E₄ τ) (E₆ τ)) 0 120960 13063680 2506775040 170000000000 := by
  refine (((near_numB_mul h).const_mul 2).add ((near_mixed h).const_mul (-48))).congr
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    [(rw [numA, numB]; push_cast; ring); norm_num; norm_num; norm_num; norm_num; norm_num]

private lemma near_numF (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ ^ 2) (numF (E2 τ) (E₄ τ) (E₆ τ)) 0 0 0 3657830400 570000000000 := by
  have hx := norm_sq_nome_le h
  have h1 : Near (nome τ ^ 2) (numB (E₄ τ) (E₆ τ) * E2 τ * E2 τ) 24 59328 373248 287237376
      52000000000 := by
    refine (near_numB_mul h).mul (near_E2 h) hx ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h2 : Near (nome τ ^ 2) (E₄ τ * E₄ τ * E₆ τ * E2 τ) 1 (-48) (-196128) (-33542976)
      2800000000 := by
    refine (near_mixed h).mul (near_E2 h) hx ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h3 : Near (nome τ ^ 2) (E₄ τ * E₄ τ * E₄ τ * E₄ τ) 1 960 354240 61543680 5100000000 := by
    refine (near_E4_cube h).mul (near_E4 h) hx ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h4 : Near (nome τ ^ 2) (E₆ τ * E₆ τ * E₄ τ) 1 (-768) (-19008) 67329024 5100000000 := by
    refine (near_E6_sq h).mul (near_E4 h) hx ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  refine (((h1.add (h2.const_mul (-48))).add (h3.const_mul (-25))).add (h4.const_mul 49)).congr
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    [(rw [numF, numB]; push_cast; ring); norm_num; norm_num; norm_num; norm_num; norm_num]

private lemma near_numG (h : ‖nome τ‖ ≤ 1 / 28) :
    Near (nome τ) (numG (formW τ) (formV τ)) 2 0 (-560) 0 1200000 := by
  have hV : Near (nome τ) (formV τ) 0 16 0 64 320 := by
    refine le_trans (le_of_eq ?_) (norm_formV_sub_le (h.trans (by norm_num)))
    congr 1
    push_cast
    ring
  have hW : Near (nome τ) (formW τ) 1 (-8) 24 (-32) 200 := by
    refine le_trans (le_of_eq ?_) (norm_formW_sub_le (h.trans (by norm_num)))
    congr 1
    push_cast
    ring
  have h1 : Near (nome τ) (formW τ * formW τ) 1 (-16) 112 (-448) 1700 := by
    refine hW.mul hW h ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h2 : Near (nome τ) (formW τ * formW τ * (formW τ * formW τ)) 1 (-32) 480 (-4480)
      37000 := by
    refine h1.mul h1 h ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h3 : Near (nome τ) (formW τ * formW τ * (formW τ * formW τ) * formW τ) 1 (-40) 760 (-9120)
      104000 := by
    refine h2.mul hW h ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h4 : Near (nome τ) (formV τ * formW τ) 0 16 (-128) 448 1700 := by
    refine hV.mul hW h ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h5 : Near (nome τ) (formV τ * formV τ) 0 0 256 0 2500 := by
    refine hV.mul hV h ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  have h6 : Near (nome τ) (2 * (formW τ * formW τ) + 7 * (formV τ * formW τ) +
      7 * (formV τ * formV τ)) 2 80 1120 2240 33000 := by
    refine (((h1.const_mul 2).add (h4.const_mul 7)).add (h5.const_mul 7)).congr
      ?_ ?_ ?_ ?_ ?_ ?_ <;> [(push_cast; ring); norm_num; norm_num; norm_num; norm_num; norm_num]
  refine Near.congr (E := 1200000) (h3.mul h6 h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)) ?_ rfl rfl rfl rfl le_rfl
  rw [numG]
  ring

/-! ### Bounds in the upper half plane -/

private lemma Near.norm_sub_quadratic_le (hf : Near x f a b c d E) (hE : 0 ≤ E) (hx : ‖x‖ ≤ r) :
    ‖f - (a + b * x + c * x ^ 2)‖ ≤ (|d| + E * r) * ‖x‖ ^ 3 := by
  have h1 : ‖(d * x ^ 3 : ℂ)‖ = |d| * ‖x‖ ^ 3 := by
    rw [norm_mul, norm_real, norm_pow, Real.norm_eq_abs]
  have h2 : E * ‖x‖ ^ 4 ≤ E * r * ‖x‖ ^ 3 := by
    calc E * ‖x‖ ^ 4 = E * (‖x‖ * ‖x‖ ^ 3) := by ring
      _ ≤ E * (r * ‖x‖ ^ 3) := by gcongr
      _ = _ := by ring
  have e : f - (a + b * x + c * x ^ 2) =
      (f - (a + b * x + c * x ^ 2 + d * x ^ 3)) + d * x ^ 3 := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hf (le_of_eq h1)).trans ?_)
  linarith

private lemma norm_discriminant_sq_sub_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖discriminant τ ^ 2 - (nome τ ^ 2) ^ 2‖ ≤ 52 * ‖nome τ ^ 2‖ ^ 3 := by
  have h1 := (near_discriminant_sq h).norm_sub_quadratic_le (by norm_num) (norm_sq_nome_le h)
  refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · congr 1
    push_cast
    ring
  · norm_num

-- If `|exp(π i τ)| ≤ 1 / 28`, the value of `numF` at `E₂`, `E₄`, `E₆` is at most a constant times
-- `|q|³`, where `q = exp(2 π i τ)`.
lemma norm_numF_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖numF (E2 τ) (E₄ τ) (E₆ τ)‖ ≤ 4400000000 * ‖nome τ ^ 2‖ ^ 3 := by
  have h1 := (near_numF h).norm_sub_quadratic_le (by norm_num) (norm_sq_nome_le h)
  refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · congr 1
    push_cast
    ring
  · norm_num

-- If `|exp(π i τ)| ≤ 1 / 28`, the product of `q = exp(2 π i τ)` with the value of `numA` at `E₂`,
-- `E₄`, `E₆` differs from `(120960 + 18869760 q) Δ²` by at most a constant times `|q|⁴`.
lemma norm_numA_mul_sub_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖numA (E2 τ) (E₄ τ) (E₆ τ) * nome τ ^ 2 - (120960 + 18869760 * nome τ ^ 2) *
      discriminant τ ^ 2‖ ≤ 5000000000 * ‖nome τ ^ 2‖ ^ 4 := by
  have hx := norm_sq_nome_le h
  have h1 := (near_numA h).norm_sub_quadratic_le (by norm_num) hx
  have h2 := near_discriminant_sq h
  unfold Near at h2
  generalize nome τ ^ 2 = x at *
  generalize numA (E2 τ) (E₄ τ) (E₆ τ) = A at *
  generalize discriminant τ ^ 2 = D at *
  have h3 : ‖(120960 + 18869760 * x : ℂ)‖ ≤ 150000 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith
  have h4 := mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)
  have h5 := mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
  rw [← norm_mul] at h4 h5
  have e : A * x - (120960 + 18869760 * x) * D =
      (A - (((0 : ℝ) : ℂ) + (120960 : ℝ) * x + (13063680 : ℝ) * x ^ 2)) * x -
        (120960 + 18869760 * x) * (D - (((0 : ℝ) : ℂ) + (0 : ℝ) * x + (1 : ℝ) * x ^ 2 +
          (-48 : ℝ) * x ^ 3)) + 905748480 * x ^ 4 := by push_cast; ring
  have h6 : ‖(905748480 * x ^ 4 : ℂ)‖ = 905748480 * ‖x‖ ^ 4 := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) h6.le).trans ?_)
  refine (add_le_add (add_le_add h5 h4) le_rfl).trans ?_
  norm_num
  nlinarith [pow_nonneg (norm_nonneg x) 4]

-- If `|exp(π i τ)| ≤ 1 / 28`, let `B` be the value of `numB` at `E₄`, `E₆` and `G` the value of
-- `numG` at `formW`, `formV`. The product of `q = exp(2 π i τ)` with `B - 12 G` differs from
-- `67200 Δ²` by at most a constant times `|q|³`.
lemma norm_numB_mul_sub_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖(numB (E₄ τ) (E₆ τ) - 12 * numG (formW τ) (formV τ)) * nome τ ^ 2 -
      67200 * discriminant τ ^ 2‖ ≤ 30000000 * ‖nome τ ^ 2‖ ^ 3 := by
  have hx := norm_sq_nome_le h
  have h1 := (near_numB h).norm_sub_quadratic_le (by norm_num) hx
  have h2 := norm_discriminant_sq_sub_le h
  have h3 := near_numG h
  unfold Near at h3
  rw [show ‖nome τ‖ ^ 4 = ‖nome τ ^ 2‖ ^ 2 by rw [norm_pow]; ring] at h3
  have e : (numB (E₄ τ) (E₆ τ) - 12 * numG (formW τ) (formV τ)) * nome τ ^ 2 -
      67200 * discriminant τ ^ 2 =
      (numB (E₄ τ) (E₆ τ) - (((24 : ℝ) : ℂ) + (60480 : ℝ) * nome τ ^ 2 +
        (3265920 : ℝ) * (nome τ ^ 2) ^ 2)) * nome τ ^ 2 -
      12 * ((numG (formW τ) (formV τ) - (((2 : ℝ) : ℂ) + (0 : ℝ) * nome τ +
        (-560 : ℝ) * nome τ ^ 2 + (0 : ℝ) * nome τ ^ 3)) * nome τ ^ 2) -
      67200 * (discriminant τ ^ 2 - (nome τ ^ 2) ^ 2) + 3265920 * (nome τ ^ 2) ^ 3 := by
    push_cast; ring
  rw [e]
  generalize nome τ ^ 2 = x at *
  have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
  have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
  rw [← norm_mul] at h4 h5
  have h6 : ‖(3265920 * x ^ 3 : ℂ)‖ = 3265920 * ‖x‖ ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) h6.le).trans ?_)
  rw [norm_mul 12, norm_mul 67200, Complex.norm_ofNat, Complex.norm_ofNat]
  have h7 : ‖x‖ ^ 3 * ‖x‖ ≤ 1 / 784 * ‖x‖ ^ 3 := by
    rw [mul_comm]; gcongr
  norm_num at h4 h5 ⊢
  nlinarith [pow_nonneg (norm_nonneg x) 3]

-- If `|exp(π i τ)| ≤ 1 / 28`, then `|Δ⁻²| ≤ 2 |q|⁻²`, where `q = exp(2 π i τ)`.
lemma norm_inv_discriminant_sq_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖(discriminant τ ^ 2)⁻¹‖ ≤ 2 * (‖nome τ ^ 2‖ ^ 2)⁻¹ := by
  have hx := norm_sq_nome_le h
  have h1 := norm_discriminant_sq_sub_le h
  have h0 : 0 < ‖nome τ ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 (nome_ne_zero τ))
  have h2 := norm_sub_norm_le ((nome τ ^ 2) ^ 2) (discriminant τ ^ 2)
  rw [norm_sub_rev, norm_pow (nome τ ^ 2)] at h2
  have h3 : ‖nome τ ^ 2‖ ^ 3 ≤ 1 / 784 * ‖nome τ ^ 2‖ ^ 2 := by
    rw [pow_succ']; gcongr
  rw [norm_inv, show 2 * (‖nome τ ^ 2‖ ^ 2)⁻¹ = (1 / 2 * ‖nome τ ^ 2‖ ^ 2)⁻¹ by
    rw [mul_inv]; norm_num]
  gcongr
  linarith [sq_nonneg ‖nome τ ^ 2‖]

-- If `|exp(π i τ)| ≤ 1 / 28`, the value of `numG` at `formV`, `formW` is at most a constant times
-- `|exp(π i τ)|⁵`.
lemma norm_numG_le (h : ‖nome τ‖ ≤ 1 / 28) :
    ‖numG (formV τ) (formW τ)‖ ≤ 100000000 * ‖nome τ‖ ^ 5 := by
  have hv := norm_formV_sub_le (h.trans (by norm_num))
  have hw := norm_formW_sub_le (h.trans (by norm_num))
  have h0 : 0 ≤ ‖nome τ‖ := norm_nonneg _
  have hv' : ‖formV τ‖ ≤ 17 * ‖nome τ‖ := by
    have h1 := norm_add_le (formV τ - (16 * nome τ + 64 * nome τ ^ 3))
      (16 * nome τ + 64 * nome τ ^ 3)
    have h2 := norm_add_le (16 * nome τ) (64 * nome τ ^ 3)
    rw [sub_add_cancel] at h1
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat] at h2
    generalize ‖nome τ‖ = y at *
    have h3 : y ^ 3 ≤ y * (1 / 28) ^ 2 := by rw [pow_succ']; gcongr
    have h4 : y ^ 4 ≤ y * (1 / 28) ^ 3 := by rw [pow_succ']; gcongr
    linarith
  have hw' : ‖formW τ‖ ≤ 2 := by
    have h1 := norm_add_le (formW τ - (1 - 8 * nome τ + 24 * nome τ ^ 2 - 32 * nome τ ^ 3))
      (1 - 8 * nome τ + 24 * nome τ ^ 2 - 32 * nome τ ^ 3)
    have h2 := norm_cubic_le (a := 1) (b := -8) (c := 24) (d := -32) h
    rw [sub_add_cancel] at h1
    rw [show ((1 : ℝ) + (-8 : ℝ) * nome τ + (24 : ℝ) * nome τ ^ 2 + (-32 : ℝ) * nome τ ^ 3 : ℂ) =
      1 - 8 * nome τ + 24 * nome τ ^ 2 - 32 * nome τ ^ 3 by push_cast; ring] at h2
    have h4 : ‖nome τ‖ ^ 4 ≤ (1 / 28) ^ 4 := by gcongr
    norm_num at h2 h4
    linarith
  have hv1 : ‖formV τ‖ ≤ 1 := hv'.trans (by linarith)
  rw [numG, norm_mul, norm_pow]
  calc ‖formV τ‖ ^ 5 * ‖2 * formV τ ^ 2 + 7 * formV τ * formW τ + 7 * formW τ ^ 2‖
      ≤ (17 * ‖nome τ‖) ^ 5 * (2 * 1 ^ 2 + 7 * 1 * 2 + 7 * 2 ^ 2) := by
        gcongr
        refine (norm_add₃_le).trans ?_
        simp only [norm_mul, norm_pow, Complex.norm_ofNat]
        gcongr
    _ ≤ _ := by
        rw [mul_pow]
        nlinarith [pow_nonneg h0 5]

-- If `|exp(π i τ)| ≤ 1 / 28`, the value of `numG` at `formW`, `formV` has absolute value at most
-- `10`.
lemma norm_numG_swap_le (h : ‖nome τ‖ ≤ 1 / 28) : ‖numG (formW τ) (formV τ)‖ ≤ 10 := by
  have h1 := near_numG h
  unfold Near at h1
  have h2 := norm_cubic_le (a := 2) (b := 0) (c := -560) (d := 0) h
  have h3 := norm_add_le _ _ |>.trans (add_le_add h1 h2)
  rw [sub_add_cancel] at h3
  have h4 : ‖nome τ‖ ^ 4 ≤ (1 / 28) ^ 4 := by gcongr
  norm_num at h3 h4
  linarith

/-! ### The imaginary axis near the cusp -/

-- The polynomial in `axV t` and `axW t` that gives `Δ(i t)`.
noncomputable def axD (t : ℝ) : ℝ := (axV t * axW t * (axV t + axW t)) ^ 2 / 256

-- For `t > 0`, the value `Δ(i t)` is the real number `axD t`.
lemma discriminant_axisPoint {t : ℝ} (ht : 0 < t) : discriminant (axisPoint t) = axD t := by
  simp [discriminant_eq, formV_axisPoint ht, formW_axisPoint ht, axD]

-- For `t > 0`, the value `Δ(i t)` is positive.
lemma axD_pos {t : ℝ} (ht : 0 < t) : 0 < axD t :=
  div_pos (pow_pos (mul_pos (mul_pos (axV_pos ht) (axW_pos ht))
    (add_pos (axV_pos ht) (axW_pos ht))) 2) (by norm_num)

private lemma Near.real {x f : ℝ} (hf : Near x f a b c d E) (hx : 0 ≤ x) :
    |f - (a + b * x + c * x ^ 2 + d * x ^ 3)| ≤ E * x ^ 4 := by
  have h : ‖((f - (a + b * x + c * x ^ 2 + d * x ^ 3) : ℝ) : ℂ)‖ ≤ E * ‖(x : ℂ)‖ ^ 4 := by
    refine le_trans (le_of_eq ?_) hf
    push_cast
    rfl
  rwa [norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hx] at h

private lemma le_numG {r v w : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 28)
    (hv : |v - (16 * r + 64 * r ^ 3)| ≤ 320 * r ^ 4)
    (hw : |w - (1 - 8 * r + 24 * r ^ 2 - 32 * r ^ 3)| ≤ 200 * r ^ 4) :
    2 - 560 * r ^ 2 ≤ numG w v := by
  have key : ∀ k : ℕ, r ^ (k + 4) ≤ (1 / 28) ^ k * r ^ 4 := fun k ↦ by
    rw [pow_add]
    gcongr
  have pos : ∀ k : ℕ, 0 < r ^ k := fun k ↦ by positivity
  have hv' : 16 * r + 64 * r ^ 3 - 320 * r ^ 4 ≤ v := by linarith [(abs_le.mp hv).1]
  have hw' : 1 - 8 * r + 24 * r ^ 2 - 32 * r ^ 3 - 200 * r ^ 4 ≤ w := by
    linarith [(abs_le.mp hw).1]
  have hv0 : 0 ≤ 16 * r + 64 * r ^ 3 - 320 * r ^ 4 := by nlinarith [pos 3]
  have hw0 : 0 ≤ 1 - 8 * r + 24 * r ^ 2 - 32 * r ^ 3 - 200 * r ^ 4 := by
    nlinarith [pos 2, pos 3, pow_le_one₀ h0.le (h.trans (by norm_num)) (n := 3)]
  have hw1 : 0 ≤ w := hw0.trans hw'
  have h1 : numG (1 - 8 * r + 24 * r ^ 2 - 32 * r ^ 3 - 200 * r ^ 4)
      (16 * r + 64 * r ^ 3 - 320 * r ^ 4) ≤ numG w v := by
    unfold numG
    gcongr
  refine le_trans ?_ h1
  unfold numG
  linarith [pos 4, key 1, pos 6, key 3, pos 8, key 5, pos 10, key 7, pos 12, key 9, pos 14, pos 15,
    key 12, pos 17, key 14, pos 19, pos 20, key 17, pos 22, pos 23, key 20, pos 25, pos 26,
    key 23, key 24]

-- Bounds for `exp(-X)` and `X² exp(-X)` when `X ≥ 10 / 3`.
lemma exp_bounds {X : ℝ} (hX : 10 / 3 ≤ X) :
    rexp (-X) ≤ 1 / 28 ∧ X ^ 2 * rexp (-X) ≤ 100 / 252 := by
  have h1 : (28 : ℝ) ≤ rexp (10 / 3) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (Real.exp_pos _).le ?_
    have h2 : rexp (10 / 3) ^ 3 = rexp 1 ^ 10 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    rw [h2]
    calc (28 : ℝ) ^ 3 ≤ 2.718 ^ 10 := by norm_num
      _ ≤ rexp 1 ^ 10 := by gcongr; linarith [Real.exp_one_gt_d9]
  have h3 := Real.quadratic_le_exp_of_nonneg (x := X - 10 / 3) (by linarith)
  have h4 : rexp X = rexp (10 / 3) * rexp (X - 10 / 3) := by rw [← Real.exp_add]; ring_nf
  have h5 : 28 * (1 + (X - 10 / 3) + (X - 10 / 3) ^ 2 / 2) ≤ rexp X := by
    rw [h4]
    gcongr
  have h6 := Real.exp_pos X
  rw [Real.exp_neg]
  constructor
  · rw [inv_le_comm₀ h6 (by norm_num)]
    nlinarith [sq_nonneg (X - 10 / 3)]
  · rw [← div_eq_mul_inv, div_le_iff₀ h6]
    nlinarith [sq_nonneg (X - 10 / 3)]

-- Let `F`, `A`, `B` be the values of `numF`, `numA`, `numB` at `i t`, and `G` the value of `numG`
-- with its arguments exchanged. For `t ≥ 10 / (3 π)`, the number
-- `t² F - (6 t / π) A + (36 / π²) B - (432 / π²) G` is at most
-- `-(725760 / π) (t - 10 / (3 π)) Δ(i t)² exp(2 π t)`.
lemma late_bound {t : ℝ} (ht : 10 / (3 * π) ≤ t) :
    t ^ 2 * numF (axE t) (axP t) (axQ t) - 6 * t / π * numA (axE t) (axP t) (axQ t) +
      36 / π ^ 2 * numB (axP t) (axQ t) - 432 / π ^ 2 * numG (axW t) (axV t) +
      725760 / π * (t - 10 / (3 * π)) * (axD t ^ 2 / rexp (-(π * t)) ^ 2) ≤ 0 := by
  have hπ := Real.pi_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hX : 10 / 3 ≤ π * t := by
    rw [div_le_iff₀ (by positivity)] at ht
    linarith
  obtain ⟨hr, hXr⟩ := exp_bounds hX
  have hn := nome_axisPoint ht0
  have hn' : ‖nome (axisPoint t)‖ ≤ 1 / 28 := by
    rwa [hn, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hr0 := Real.exp_pos (-(π * t))
  have hexp := axis_expansions ht0 rfl (hr.trans (by norm_num))
  have hG := le_numG hr0 hr hexp.2.2.2.1 hexp.2.2.2.2
  have hF := near_numF hn'
  have hA := near_numA hn'
  have hB := near_numB hn'
  have hD := near_discriminant_sq hn'
  rw [E2_axisPoint ht0, E4_axisPoint ht0, E6_axisPoint ht0, hn,
    show numF (axE t : ℂ) (axP t) (axQ t) = (numF (axE t) (axP t) (axQ t) : ℝ) by
      simp only [numF]; push_cast; rfl, ← ofReal_pow] at hF
  rw [E2_axisPoint ht0, E4_axisPoint ht0, E6_axisPoint ht0, hn,
    show numA (axE t : ℂ) (axP t) (axQ t) = (numA (axE t) (axP t) (axQ t) : ℝ) by
      simp only [numA]; push_cast; rfl, ← ofReal_pow] at hA
  rw [E4_axisPoint ht0, E6_axisPoint ht0, hn,
    show numB (axP t : ℂ) (axQ t) = (numB (axP t) (axQ t) : ℝ) by
      simp only [numB]; push_cast; rfl, ← ofReal_pow] at hB
  rw [discriminant_axisPoint ht0, hn, ← ofReal_pow, ← ofReal_pow] at hD
  have hF' := (abs_le.mp (hF.real (by positivity))).2
  have hA' := (abs_le.mp (hA.real (by positivity))).1
  have hB' := (abs_le.mp (hB.real (by positivity))).2
  have hD' := abs_le.mp (hD.real (by positivity))
  generalize numF (axE t) (axP t) (axQ t) = F at *
  generalize numA (axE t) (axP t) (axQ t) = A at *
  generalize numB (axP t) (axQ t) = B at *
  generalize numG (axW t) (axV t) = G at *
  generalize axD t ^ 2 = D at *
  generalize rexp (-(π * t)) = r at *
  have hx : r ^ 2 ≤ 1 / 784 := (pow_le_pow_left₀ hr0.le hr 2).trans (by norm_num)
  have pos : ∀ k : ℕ, 0 < r ^ k := fun k ↦ by positivity
  have p8 : r ^ 8 ≤ 1 / 784 * r ^ 6 := by nlinarith [pos 6]
  have p6 : r ^ 6 ≤ 1 / 784 * r ^ 4 := by nlinarith [pos 4]
  -- the four estimates
  have eD1 : D / r ^ 2 ≤ r ^ 2 - 48 * r ^ 4 + 2400 * r ^ 6 := by
    rw [div_le_iff₀ (pos 2)]
    linarith [hD'.2]
  have eD2 : r ^ 2 - 48 * r ^ 4 - 2400 * r ^ 6 ≤ D / r ^ 2 := by
    rw [le_div_iff₀ (pos 2)]
    linarith [hD'.1]
  have eF : F ≤ 4400000000 * r ^ 6 := by linarith
  have eA : 18869760 * r ^ 4 ≤ A - 120960 * (D / r ^ 2) := by linarith
  have eB : B - 12 * G - 67200 * (D / r ^ 2) ≤ 7300000 * r ^ 4 := by linarith
  generalize D / r ^ 2 = Y at *
  have h1 : (π * t) ^ 2 * F ≤ 36 * (1740000 * r ^ 4) := by
    have h2 : (π * t) ^ 2 * r ^ 2 ≤ 100 / 252 * (1 / 28) := by
      calc (π * t) ^ 2 * r ^ 2 = (π * t) ^ 2 * r * r := by ring
        _ ≤ _ := by gcongr
    calc (π * t) ^ 2 * F ≤ (π * t) ^ 2 * (4400000000 * r ^ 6) := by gcongr
      _ = 4400000000 * ((π * t) ^ 2 * r ^ 2) * r ^ 4 := by ring
      _ ≤ 4400000000 * (100 / 252 * (1 / 28)) * r ^ 4 := by gcongr
      _ ≤ _ := by nlinarith [pos 4]
  have h2 : 10 / 3 * (18869760 * r ^ 4) ≤ π * t * (A - 120960 * Y) := by
    gcongr
  have h3 : ((π * t) ^ 2 * F - 6 * (π * t * (A - 120960 * Y)) + 36 * (B - 12 * G - 67200 * Y)) /
      π ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [pos 4]) (by positivity)
  refine le_trans (le_of_eq ?_) h3
  field_simp
  ring

end

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
