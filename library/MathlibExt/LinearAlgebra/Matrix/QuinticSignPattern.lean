/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quintics realized by a five-by-five sign pattern

The signs alone exclude precisely those monic quintics whose quartic and quadratic terms
both vanish but whose constant term does not. A sparse determinant expansion shows the
obstruction for arbitrary positive entry magnitudes. In the reverse direction we set four
superdiagonal entries to one and solve for the remaining positive magnitudes.
-/

open Matrix Polynomial

/-- **A five-by-five real matrix with eleven prescribed nonzero signs.**
For positive $u_0,\ldots,u_{10}$, this matrix ranges over all realizations of the sign pattern
$S$: list the magnitudes of the nonzero entries from left to right, row by row. The entries
in the last row have negative sign, and the other nonzero entries have positive sign.

Source: M. Cavers, J. Fischer and K. N. Vander Meulen, *Spectral Properties of Sign Patterns*,
Electronic Journal of Linear Algebra 36 (2020), 183–197,
§3, displayed pattern $S$, p. 186
([publisher PDF](https://journals.uwyo.edu/index.php/ela/article/download/5057/5039)).
The row-major parameterization is used here. -/
@[expose] public def Matrix.cfvQuinticMatrix (u : Fin 11 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![u 0, u 1, 0, 0, u 2; 0, 0, u 3, 0, u 4; 0, 0, 0, u 5, 0;
    0, 0, u 6, 0, u 7; -(u 8), -(u 9), 0, 0, -(u 10)]

namespace CFVQuintic

private noncomputable def quintic (r₁ r₂ r₃ r₄ r₅ : ℝ) : ℝ[X] :=
  X ^ 5 + C r₁ * X ^ 4 + C r₂ * X ^ 3 + C r₃ * X ^ 2 + C r₄ * X + C r₅

private def coeffs (u : Fin 11 → ℝ) : Fin 5 → ℝ :=
  let t := u 10 - u 0
  let d := u 5 * u 6
  let v := u 8 * u 2 - u 0 * u 10 + u 9 * u 4
  let j := u 1 * u 8 - u 0 * u 9
  let k := u 3 * u 5 * u 7
  ![t, v - d, u 4 * j - d * t, k * u 9 - d * v, (k - d * u 4) * j]

section Determinant

variable {R : Type*} [CommRing R]

/- Common shape of the two minors from expanding the third row of the quintic matrix. -/
private def reduced (a b e x h c z w g f l : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, b, 0, e; 0, x, h, c; 0, 0, z, w; g, f, 0, l]

private lemma det_reduced (a b e x h c z w g f l : R) :
    (reduced a b e x h c z w g f l).det =
      z * (x * (a * l - e * g) + c * (b * g - a * f)) - w * h * (b * g - a * f) := by
  let M := reduced a b e x h c z w g f l
  have hrow : M.det = z * (M.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove).det -
      w * (M.submatrix (2 : Fin 4).succAbove (3 : Fin 4).succAbove).det := by
    rw [det_succ_row M 2, Fin.sum_univ_four]
    change (-1 : R) ^ 2 * 0 * _ + (-1) ^ 3 * 0 * _ + (-1) ^ 4 * z * _ +
      (-1) ^ 5 * w * _ = _
    ring
  rw [show (reduced a b e x h c z w g f l).det = _ from hrow]
  simp only [det_fin_three]
  change z * (a * x * l - a * c * f - b * 0 * l + b * c * g + e * 0 * f - e * x * g) -
    w * (a * x * 0 - a * h * f - b * 0 * 0 + b * h * g + 0 * 0 * f - 0 * x * g) = _
  ring

private def sparse (a b e x h c y z w g f l : R) : Matrix (Fin 5) (Fin 5) R :=
  !![a, b, 0, 0, e; 0, x, h, 0, c; 0, 0, x, y, 0; 0, 0, z, x, w; g, f, 0, 0, l]

private lemma det_sparse (a b e x h c y z w g f l : R) :
    (sparse a b e x h c y z w g f l).det =
      (x ^ 2 - y * z) * (x * (a * l - e * g) + c * (b * g - a * f)) +
        y * w * h * (b * g - a * f) := by
  let M := sparse a b e x h c y z w g f l
  have h₂ : M.submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove =
      reduced a b e x 0 c x w g f l := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h₃ : M.submatrix (2 : Fin 5).succAbove (3 : Fin 5).succAbove =
      reduced a b e x h c z w g f l := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  change M.det = _
  rw [det_succ_row M 2, Fin.sum_univ_five]
  change (-1 : R) ^ 2 * 0 * _ + (-1) ^ 3 * 0 * _ + (-1) ^ 4 * x * _ +
    (-1) ^ 5 * y * _ + (-1) ^ 6 * 0 * _ = _
  rw [h₂, h₃, det_reduced, det_reduced]
  ring

end Determinant

/- Before collecting powers of `X`, the two sparse row expansions give a quadratic
factor times a cubic, together with a single linear correction. -/
private lemma family_charpoly_factored (u : Fin 11 → ℝ) :
    let t := u 10 - u 0
    let d := u 5 * u 6
    let v := u 8 * u 2 - u 0 * u 10 + u 9 * u 4
    let j := u 1 * u 8 - u 0 * u 9
    let k := u 3 * u 5 * u 7
    (cfvQuinticMatrix u).charpoly = (X ^ 2 - C d) * (X ^ 3 + C t * X ^ 2 + C v * X + C (u 4 * j)) +
      C k * (C (u 9) * X + C j) := by
  let p (i : Fin 11) : ℝ[X] := C (u i)
  have hm : (cfvQuinticMatrix u).charmatrix = sparse (X - p 0) (-p 1) (-p 2) X (-p 3) (-p 4)
      (-p 5) (-p 6) (-p 7) (p 8) (p 9) (X + p 10) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [charmatrix_apply, diagonal_apply, cfvQuinticMatrix, sparse, p]
  dsimp only
  rw [charpoly, hm, det_sparse]
  simp only [p, map_sub, map_mul, map_add]
  ring

/- The coefficients of the characteristic polynomial of the eleven-parameter family. -/
private theorem family_charpoly (u : Fin 11 → ℝ) :
    (cfvQuinticMatrix u).charpoly =
      quintic (coeffs u 0) (coeffs u 1) (coeffs u 2) (coeffs u 3) (coeffs u 4) := by
  rw [family_charpoly_factored]
  simp [quintic, coeffs, map_sub, map_mul, map_add]
  ring

/- A common threshold makes both monic quadratics and the second linear factor positive. -/
private theorem exists_large (a b u v : ℝ) :
    ∃ d : ℝ, 0 < d ∧ 0 < b + d * (a + d) ∧ 0 < u + d ∧ 0 < v + d * (u + d) := by
  obtain ⟨d, hd⟩ := exists_gt (max (max 0 (-b)) (max (1 - a) (max (-v) (1 - u))))
  simp only [max_lt_iff] at hd
  obtain ⟨⟨hd, hb⟩, ha, hv, hu⟩ := hd
  have quad (x y : ℝ) (hx : 1 - x < d) (hy : -y < d) : 0 < y + d * (x + d) := by
    have h := mul_lt_mul_of_pos_left (show 1 < x + d by linarith) hd
    linarith
  exact ⟨d, hd, quad a b ha hb, by linarith, quad u v hu hv⟩

/- Choose positive `d` and `c` satisfying the quintic coefficient constraint. -/
private theorem exists_positive_d_c (r₁ r₂ r₃ r₄ r₅ : ℝ) (H : r₁ ≠ 0 ∨ r₃ ≠ 0 ∨ r₅ = 0) :
    ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ 0 < r₄ + d * (r₂ + d) ∧
      c * (r₅ + d * (r₃ + d * r₁)) = r₃ + d * r₁ := by
  by_cases h₁ : r₁ = 0
  · subst r₁
    simp only [mul_zero, add_zero]
    have h₅ : r₅ / r₃ * r₃ = r₅ := by
      by_cases h₃ : r₃ = 0
      · have hz : r₅ = 0 := by simpa [h₃] using H
        simp [hz]
      · exact div_mul_cancel₀ _ h₃
    obtain ⟨d, hd, hf, hs, -⟩ := exists_large r₂ r₄ (r₅ / r₃) 0
    refine ⟨d, (r₅ / r₃ + d)⁻¹, hd, inv_pos.mpr hs, hf, ?_⟩
    rw [show r₅ + d * r₃ = (r₅ / r₃ + d) * r₃ by rw [add_mul, h₅],
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  · -- Divide both the numerator and denominator of `c` by `r₁` before comparing signs.
    obtain ⟨d, hd, hf, hs, ht⟩ := exists_large r₂ r₄ (r₃ / r₁) (r₅ / r₁)
    let s := r₃ / r₁ + d
    let t := r₅ / r₁ + d * s
    have hs' : s * r₁ = r₃ + d * r₁ := by
      simp only [s, add_mul, div_mul_cancel₀ _ h₁]
    have ht' : t * r₁ = r₅ + d * (r₃ + d * r₁) := by
      simp only [t, add_mul, div_mul_cancel₀ _ h₁, mul_assoc, hs']
    refine ⟨d, s / t, hd, div_pos hs ht, hf, ?_⟩
    rw [← ht', ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt ht), hs']

/- A compatible positive choice of `d` and `c` realizes all five coefficients,
with the four superdiagonal entries equal to one. -/
private theorem witness_of_choice (r₁ r₂ r₃ r₄ r₅ d c : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hf : 0 < r₄ + d * (r₂ + d)) (hs : c * (r₅ + d * (r₃ + d * r₁)) = r₃ + d * r₁) :
    ∃ u : Fin 11 → ℝ, (∀ i, 0 < u i) ∧ coeffs u = ![r₁, r₂, r₃, r₄, r₅] := by
  let s := r₃ + d * r₁
  let t := r₅ + d * s
  let f := r₄ + d * (r₂ + d)
  have hf' : 0 < f := hf
  have hct : c * t = s := hs
  -- Requiring `g > 1` lets the linear bound on `a` suffice for the numerator of `b`.
  obtain ⟨a, h⟩ := exists_gt (max (max 0 (1 - r₁)) (max (-t / f) (f * c - (r₂ + d))))
  simp only [max_lt_iff] at h
  obtain ⟨⟨ha, hag⟩, hae, han⟩ := h
  let g := a + r₁
  have hg₁ : 1 < g := by dsimp [g]; linarith only [hag]
  have hg : 0 < g := lt_trans zero_lt_one hg₁
  let e := t + a * f
  have he : 0 < e := by
    dsimp [e]
    linarith only [(div_lt_iff₀ hf').mp hae]
  let b := (r₂ + d + a * g - f * c) / e
  have hn : 0 < r₂ + d + a * g - f * c := by
    linarith only [han, mul_lt_mul_of_pos_left hg₁ ha]
  have hb : 0 < b := div_pos hn he
  refine ⟨![a, 1, b, 1, c, 1, d, 1, e, f, g], ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf'
                           | exact hg | exact zero_lt_one
  · have hga : g - a = r₁ := by dsimp [g]; ring
    have hv : e * b - a * g + f * c = r₂ + d := by
      have hbe : b * e = r₂ + d + a * g - f * c := div_mul_cancel₀ _ he.ne'
      linarith only [hbe]
    have hj : e - a * f = t := by dsimp [e]; ring
    have h₃ : s - d * r₁ = r₃ := by dsimp [s]; ring
    have h₄ : f - d * (r₂ + d) = r₄ := by dsimp [f]; ring
    have h₅ : (1 - d * c) * t = r₅ := calc
      (1 - d * c) * t = t - d * (c * t) := by ring
      _ = r₅ := by rw [hct]; dsimp [t]; ring
    change ![g - a, (e * b - a * g + f * c) - 1 * d,
      c * (1 * e - a * f) - 1 * d * (g - a),
      1 * 1 * 1 * f - 1 * d * (e * b - a * g + f * c),
      (1 * 1 * 1 - 1 * d * c) * (1 * e - a * f)] = _
    simp only [one_mul, hga, hv, hj, add_sub_cancel_right, hct, h₃, h₄, h₅]

-- Reading the three odd-numbered coefficient slots suffices for the obstruction.
private lemma odd_coefficients {a b c d e A B C' D E : ℝ}
    (h : quintic a b c d e = quintic A B C' D E) : a = A ∧ c = C' ∧ e = E := by
  have hh (k : ℕ) := congrArg (fun p : ℝ[X] ↦ p.coeff k) h
  refine ⟨?_, ?_, ?_⟩
  · simpa [quintic, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] using hh 4
  · simpa [quintic, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] using hh 2
  · simpa [quintic, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C] using hh 0

private lemma obstruction (u : Fin 11 → ℝ) (hu : ∀ i, 0 < u i) (r₁ r₂ r₃ r₄ r₅ : ℝ)
    (h : quintic (coeffs u 0) (coeffs u 1) (coeffs u 2) (coeffs u 3) (coeffs u 4) =
      quintic r₁ r₂ r₃ r₄ r₅) : r₁ ≠ 0 ∨ r₃ ≠ 0 ∨ r₅ = 0 := by
  classical
  by_cases h₁ : r₁ = 0
  · by_cases h₃ : r₃ = 0
    · right; right
      obtain ⟨hT, hJ, hE⟩ := odd_coefficients h
      change u 10 - u 0 = r₁ at hT
      rw [h₁] at hT
      change u 4 * (u 1 * u 8 - u 0 * u 9) - u 5 * u 6 * (u 10 - u 0) = r₃ at hJ
      rw [hT, mul_zero, sub_zero, h₃] at hJ
      have hj := (mul_eq_zero.mp hJ).resolve_left (hu 4).ne'
      rw [← hE]
      change (u 3 * u 5 * u 7 - u 5 * u 6 * u 4) * (u 1 * u 8 - u 0 * u 9) = 0
      rw [hj, mul_zero]
    · exact Or.inr (Or.inl h₃)
  · exact Or.inl h₁

end CFVQuintic

open CFVQuintic in
/-- **Monic quintics realized by the Cavers–Fischer–Vander Meulen sign pattern.**
Let $p=X^5+r_1X^4+r_2X^3+r_3X^2+r_4X+r_5$ over the reals. A matrix with the prescribed
strict signs has characteristic polynomial $p$ if and only if $r_1\ne0$, $r_3\ne0$, or $r_5=0$.
There is no restriction on $r_2$ or $r_4$.

Source: M. Cavers, J. Fischer and K. N. Vander Meulen, *Spectral Properties of Sign Patterns*,
Electronic Journal of Linear Algebra 36 (2020), 183–197,
[Proposition 3.1, p. 186](https://journals.uwyo.edu/index.php/ela/article/download/5057/5039).
The sparse determinant expansion and positive-parameter formulas used below are derived here. -/
public theorem Matrix.exists_charpoly_cfvQuinticMatrix_iff (r₁ r₂ r₃ r₄ r₅ : ℝ) :
    (∃ u : Fin 11 → ℝ, (∀ i, 0 < u i) ∧ (cfvQuinticMatrix u).charpoly =
      X ^ 5 + C r₁ * X ^ 4 + C r₂ * X ^ 3 + C r₃ * X ^ 2 + C r₄ * X + C r₅) ↔
      r₁ ≠ 0 ∨ r₃ ≠ 0 ∨ r₅ = 0 := by
  constructor
  · rintro ⟨u, hu, he⟩
    exact obstruction u hu r₁ r₂ r₃ r₄ r₅ ((family_charpoly u).symm.trans he)
  · intro h
    obtain ⟨d, c, hd, hc, hf, hs⟩ := exists_positive_d_c r₁ r₂ r₃ r₄ r₅ h
    obtain ⟨u, hu, he⟩ := witness_of_choice r₁ r₂ r₃ r₄ r₅ d c hd hc hf hs
    refine ⟨u, hu, ?_⟩
    rw [family_charpoly, he]
    rfl
