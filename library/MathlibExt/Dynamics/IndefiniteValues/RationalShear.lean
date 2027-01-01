/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.NullLimit
public import MathlibExt.Dynamics.IndefiniteValues.RationalCoefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An integral shear at a null limit

With first column `(1,0,0)`, varying the first integer argument produces
arithmetic progressions. Omission of a fixed interval gives a rational
relation between the last coordinates of the other two columns. Make one
zero by a basis change. In the resulting triangular frame a quadratic
progression has rational nonconstant coefficients, giving integral changes
for a whole discrete subgroup of the standard shear.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

private theorem slope_relation {f : M3} {τ : ℝ} (hτ : τ ≠ 0) (ho : Omits τ (gram f))
    (hf : f.col 0 = ![1, 0, 0]) :
    ∃ i j k l : ℤ, i * l - j * k = 1 ∧ f 2 1 * i + f 2 2 * j = 0 := by
  by_cases h : f 2 2 = 0
  · exact ⟨0, -1, 1, 0, by norm_num, by simp [h]⟩
  have h0 : f 0 0 = 1 := congrFun hf 0
  have h1 : f 1 0 = 0 := congrFun hf 1
  have h2 : f 2 0 = 0 := congrFun hf 2
  have hs : 2 * τ * f 2 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hτ) h
  have hh (r n : ℤ) : 2 * τ * f 2 2 * (r + n * (f 2 1 / f 2 2)) ∉ Set.Ioo (0 : ℝ) 1 := by
    intro he
    have he' : 2 * τ * (f 2 1 * n + f 2 2 * r) ∈ Set.Ioo (0 : ℝ) 1 := by
      convert he using 1
      field_simp
      ring
    obtain ⟨m, hm⟩ := step_hits_unit he' (τ * quadForm (gram f) (realCol ![0,n,r]))
    apply ho ![m,n,r]
    convert hm using 1
    simp [gram, quadForm_congr, standard_value, Matrix.mulVec, dotProduct, realCol,
      Fin.sum_univ_three, h0, h1, h2]
    ring
  obtain ⟨d, p, hd, hp⟩ := rational_step hs hh
  obtain ⟨a, i, j, k, l, he, hj, hk⟩ := factor_pair d (-p)
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul (he ▸ hd : a * i ≠ 0)
  have hj' : -(p : ℝ) = a * (j : ℝ) := by exact_mod_cast hj
  rw [he, Int.cast_mul, ← mul_div_assoc] at hp
  have he' := (div_eq_iff h).mp hp
  refine ⟨i, j, k, l, hk, mul_left_cancel₀ ha ?_⟩
  linear_combination he' - f 2 2 * hj'

private theorem upper_limit {f : M3} {τ : ℝ} (hτ : τ ≠ 0) (hd : f.det ≠ 0)
    (hf : f.col 0 = ![1, 0, 0]) (ha : Approached τ f) :
    ∃ g : M3, g.det ≠ 0 ∧ g.col 0 = ![1, 0, 0] ∧ g 2 1 = 0 ∧ Approached τ g := by
  obtain ⟨i, j, k, l, h, he⟩ := slope_relation hτ ha.omits hf
  let γ := liftPlane i j k l 0 0
  have hγ : Change γ := change_liftPlane h _ _
  have hcol (x : M3) : (x * γ).col 0 = x.col 0 := by
    funext r
    simp [γ, liftPlane, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨f * γ, by rw [Matrix.det_mul, hγ.det, mul_one]; exact hd, (hcol _).trans hf,
    by simpa [γ, liftPlane, Matrix.mul_apply, Fin.sum_univ_three] using he, ?_⟩
  obtain ⟨x, hx, hx'⟩ := ha
  refine ⟨fun n => x n * γ, hx.mul_const γ, fun n => ?_⟩
  obtain ⟨hd', hn, ho⟩ := hx' n
  refine ⟨by simpa [Matrix.det_mul, hγ.det] using hd', ?_, ?_⟩
  · rwa [gram_first, hcol, ← gram_first]
  · rw [gram, pull_mul]
    exact ho.change hγ

private theorem upper_coeffs {g : M3} {τ : ℝ} (hτ : τ ≠ 0)
    (hc : g.col 0 = ![1, 0, 0]) (h21 : g 2 1 = 0) (ho : Omits τ (gram g))
    (hz : g 2 2 ≠ 0) :
    ∃ d p q : ℤ, d ≠ 0 ∧ d * (-(g 1 1) ^ 2 / (2 * g 2 2)) = (p : ℝ) ∧
      d * (g 0 1 - g 1 1 * g 1 2 / g 2 2) = (q : ℝ) := by
  have h0 : g 0 0 = 1 := congrFun hc 0
  have h1 : g 1 0 = 0 := congrFun hc 1
  have h2 : g 2 0 = 0 := congrFun hc 2
  refine rational_quadratic (s := τ * (2 * g 2 2)) (c := g 0 2 - g 1 2 ^ 2 / (2 * g 2 2))
    (mul_ne_zero hτ (mul_ne_zero two_ne_zero hz)) ?_
  intro r n
  convert ho ![r,n,1] using 2
  simp [gram, quadForm_congr, standard_value, Matrix.mulVec, dotProduct, realCol,
    Fin.sum_univ_three, h0, h1, h2, h21]
  field_simp
  ring

private theorem integral_shear {g : M3} (hc : g.col 0 = ![1, 0, 0]) (h21 : g 2 1 = 0)
    (hz : g 2 2 ≠ 0) {d p q : ℤ}
    (hp : d * (-(g 1 1) ^ 2 / (2 * g 2 2)) = (p : ℝ))
    (hq : d * (g 0 1 - g 1 1 * g 1 2 / g 2 2) = (q : ℝ)) (n : ℤ) :
    ∃ γ : M3, Change γ ∧ shear (n * ((d : ℝ) * g 1 1 / g 2 2)) * g = g * γ := by
  have h0 : g 0 0 = 1 := congrFun hc 0
  have h1 : g 1 0 = 0 := congrFun hc 1
  have h2 : g 2 0 = 0 := congrFun hc 2
  refine ⟨_, change_liftPlane (i := 1) (j := 0) (k := d * n) (l := 1) (by simp)
    (-2 * p * n) (-(p * d * n ^ 2 + q * n)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, liftPlane, Matrix.mul_apply, Fin.sum_univ_three,
      h0, h1, h2, h21, ← hp, ← hq] <;>
    field_simp <;> ring

/-- From an invertible approached frame with first column `(1,0,0)` and
nonzero omission scale `τ`, one obtains another such frame on which all
integer multiples of some nonzero shear parameter act by integral changes
of frame. -/
theorem discrete_shear {f : M3} {τ : ℝ} (hτ : τ ≠ 0) (hd : f.det ≠ 0)
    (hf : f.col 0 = ![1, 0, 0]) (ha : Approached τ f) :
    ∃ g : M3, g.det ≠ 0 ∧ g.col 0 = ![1, 0, 0] ∧ Approached τ g ∧
      ∃ u : ℝ, u ≠ 0 ∧ ∀ n : ℤ, ∃ γ : M3, Change γ ∧ shear (n * u) * g = g * γ := by
  obtain ⟨g, hg, hc, h21, h⟩ := upper_limit hτ hd hf ha
  have h0 : g 0 0 = 1 := congrFun hc 0
  have h1 : g 1 0 = 0 := congrFun hc 1
  have h2 : g 2 0 = 0 := congrFun hc 2
  have hh : g 1 1 ≠ 0 ∧ g 2 2 ≠ 0 := by
    simpa [Matrix.det_fin_three, h0, h1, h2, h21] using hg
  obtain ⟨d, p, q, hd, hp, hq⟩ := upper_coeffs hτ hc h21 h.omits hh.2
  exact ⟨g, hg, hc, h, _, div_ne_zero (mul_ne_zero (by exact_mod_cast hd) hh.1) hh.2,
    integral_shear hc h21 hh.2 hp hq⟩

end MathlibExt.Dynamics.IndefiniteValues
