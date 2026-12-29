/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Singular limit of the Hopf and homoclinic curves of FitzHugh–Nagumo travelling pulses

Guckenheimer and Kuehn study travelling waves `u(x + sτ)` of the FitzHugh–Nagumo equation
`u_τ = δ u_xx + f_a(u) - w + p`, `w_τ = ε (u - γ w)` with `a = 1/10`, `δ = 5`, `γ = 1`.
In the slow time they solve the three-dimensional fast–slow system (6)

  `ε x₁' = x₂`, `ε x₂' = (s x₂ - f(x₁) + y - p) / 5`, `y' = (x₁ - y) / s`,

with `f(x₁) = x₁ (x₁ - 1) (1/10 - x₁)` (`field`). Its critical curve is
`C₀ = {x₂ = 0, y = c(x₁)}`, `c(x₁) = f(x₁) + p`, with fold points
`x₁,± = (11 ± √91) / 30`.

This file states and proves the singular-limit propositions of the source about

* the U-shaped curve of Hopf bifurcations (`hopfCurve`): in the limit `ε → 0` it has the
  vertical asymptotes `p = p±` and the horizontal asymptote `s = 0` over `[p₋, p₊]`, where the
  equilibrium passes through the fold points (`hopfCurve_singular_limit`, Proposition 5);
* the double heteroclinic connections of the fast subsystem for `s = 0`
  (`hasDoubleHeteroclinic_iff`, Proposition 1) and the singular double heteroclinic
  connection of the full system at `p = p*` (`hasSingularDoubleHeteroclinic_iff`,
  Proposition 6);
* the end points `(p₋, s*)` and `(p*, 0)` of the singular homoclinic curve for positive wave
  speed (`singularHomoclinic_ends`, Proposition 7).

The numerical constants of the source come out in closed form:
`p± = 2057/6750 ± 359 √91 / 13500`, `p̄* = -209/3375`, `p* = (11 - √273)/30 - 209/3375` and
`s* = √910 / 20`. The source's value `s* ≈ 1.50815` comes from a numerical shooting method;
the exact value is `√910 / 20 = 1.50831…`.

## Implementation notes

* The fronts and backs of the fast subsystem are explicit: along them
  `x₂ = ±(x₁ - a)(b - x₁)/√10`, and `x₁` is a rescaled logistic function (`Real.sigmoid`). The
  energy `x₂²/2 - Φ(x₁)/5` changes at the rate `s x₂²/5` along solutions (`hasDerivAt_energy`),
  which gives the converses of Propositions 1 and 6 and the bound `p > p*` in Proposition 7.
* The equation `x₁* + p̄* = p` that the source solves for `p*` says `f(x₁*) = 209/3375`, with
  three solutions: `x₁* = (11 - √273)/30` (`p = p*`), `x₁* = 11/30` (`p = 2057/6750`) and
  `x₁* = (11 + √273)/30` (`p = pStar'`). At `p = 2057/6750` the equilibrium is the middle
  equilibrium of the fast subsystem, and the double connection joins the other two without
  passing through it; so `HasSingularDoubleHeteroclinic` holds exactly at `p*` and `pStar'`.
* In a singular homoclinic orbit the slow segments run the right way whenever the fast pieces
  exist: on `C_r` below the fold `ẏ = (x₁ - y)/s > 0`, and on `C_l` above the equilibrium
  `ẏ < 0` (`slow_flow_directions`).

## References

* J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
  singular limit*, Discrete Contin. Dyn. Syst. Ser. S 2 (2009), 851–872,
  <https://doi.org/10.3934/dcdss.2009.2.851>; preprint arXiv:1201.5901,
  <https://doi.org/10.48550/arXiv.1201.5901>, Sections 1.2, 2 and 3.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit

open Filter Topology

/-! ## The cubic, its fold points and the equilibrium -/

/-- The cubic `f(x₁) = x₁ (x₁ - 1) (1/10 - x₁)` of the travelling-wave system (`a = 1/10`).

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 1.2, Eq. (6). -/
def f (x : ℝ) : ℝ := x * (x - 1) * (1 / 10 - x)

/-- The derivative `f'(x₁) = -3 x₁² + 11 x₁ / 5 - 1/10` of `f`.

Source: introduced here, for the fold points of J. Guckenheimer and C. Kuehn, *Homoclinic orbits of
the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2. -/
def df (x : ℝ) : ℝ := -3 * x ^ 2 + 11 / 5 * x - 1 / 10

/-- The critical curve `C₀ = {x₂ = 0, y = c(x₁)}` is the graph of `c(x₁) = f(x₁) + p`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2. -/
def c (p x : ℝ) : ℝ := f x + p

/-- The left fold point `x₁,₋ = (11 - √91) / 30` of the critical curve.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2. -/
def xFoldMinus : ℝ := (11 - √91) / 30

/-- The right fold point `x₁,₊ = (11 + √91) / 30` of the critical curve.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2. -/
def xFoldPlus : ℝ := (11 + √91) / 30

/-- `g(x) = x - f(x)`.

Source: introduced here, for the equilibrium condition `x₁ = c(x₁)` of J. Guckenheimer and C. Kuehn,
*Homoclinic orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009),
arXiv:1201.5901, Section 2. -/
def g (x : ℝ) : ℝ := x - f x

/-- The parameter `p₋ = x₁,₋ - f(x₁,₋)`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Sections 2.1 and 2.3 (`p₋ ≈ 0.0511`, and
`p₋ = p_{H,-}(0)` from Eq. (19)) and Proposition 5 (`p₋ ≈ 0.0510636`). -/
def pMinus : ℝ := g xFoldMinus

/-- The parameter `p₊ = x₁,₊ - f(x₁,₊)`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Sections 2.1 and 2.3 (`p₊ ≈ 0.5584`, and
`p₊ = p_{H,+}(0)` from Eq. (19)) and Proposition 5 (`p₊ ≈ 0.558418`). -/
def pPlus : ℝ := g xFoldPlus

theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (df x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x * (x - 1)) (1 * (x - 1) + x * 1) x :=
    (hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 1)
  have h2 := h1.mul ((hasDerivAt_const x (1 / 10 : ℝ)).sub (hasDerivAt_id' x))
  unfold f
  convert h2 using 1
  simp only [df, Pi.sub_apply]
  ring

private lemma sqrt91_sq : √91 ^ 2 = 91 := Real.sq_sqrt (by norm_num)

lemma df_eq (x : ℝ) : df x = -3 * (x - xFoldMinus) * (x - xFoldPlus) := by
  simp only [df, xFoldMinus, xFoldPlus]
  linear_combination (-1 / 300 : ℝ) * sqrt91_sq

/-- The fold points of the critical curve: `c'(x₁) = 0` exactly at `x₁ = (11 ± √91) / 30`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2. -/
theorem deriv_c_eq_zero_iff (p x : ℝ) :
    deriv (c p) x = 0 ↔ x = xFoldMinus ∨ x = xFoldPlus := by
  have h : deriv (c p) x = df x := ((hasDerivAt_f x).add_const p).deriv
  rw [h, df_eq]
  constructor
  · intro h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact Or.inl (sub_eq_zero.1 h2)
    · exact Or.inr (sub_eq_zero.1 h1)
  · rintro (rfl | rfl) <;> ring

lemma sqrt91_lt : √91 < 9.53939202 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma lt_sqrt91 : 9.53939201 < √91 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma xFoldMinus_lt_xFoldPlus : xFoldMinus < xFoldPlus := by
  simp only [xFoldMinus, xFoldPlus]; linarith [lt_sqrt91]

lemma df_pos_iff (x : ℝ) : 0 < df x ↔ xFoldMinus < x ∧ x < xFoldPlus := by
  rw [df_eq]
  constructor
  · intro h
    by_contra hx
    rcases not_and_or.1 hx with hx | hx
    · push Not at hx
      nlinarith [xFoldMinus_lt_xFoldPlus]
    · push Not at hx
      nlinarith [xFoldMinus_lt_xFoldPlus]
  · rintro ⟨h1, h2⟩
    nlinarith

lemma g_sub_g (x y : ℝ) :
    g y - g x = (y - x) * (x ^ 2 + x * y + y ^ 2 - 11 / 10 * (x + y) + 11 / 10) := by
  simp only [g, f]; ring

lemma g_strictMono : StrictMono g := by
  intro x y hxy
  have h := g_sub_g x y
  have hq : 0 < x ^ 2 + x * y + y ^ 2 - 11 / 10 * (x + y) + 11 / 10 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 11 / 15)]
  nlinarith

lemma continuous_g : Continuous g := by
  unfold g f; fun_prop

lemma g_surjective : Function.Surjective g := by
  intro p
  have hlo : g (-|p| - 1) ≤ p := by
    have hx : (-|p| - 1 : ℝ) ≤ 0 := by linarith [abs_nonneg p]
    have : g (-|p| - 1) - (-|p| - 1) ≤ 0 := by
      have e : ∀ x : ℝ, g x - x = x * (x - 1 / 10) * (x - 1) := fun x => by simp only [g, f]; ring
      rw [e]
      have h1 : (-|p| - 1 : ℝ) - 1 / 10 < 0 := by linarith
      have h2 : (-|p| - 1 : ℝ) - 1 < 0 := by linarith
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
    linarith [neg_abs_le p]
  have hhi : p ≤ g (|p| + 1) := by
    have : 0 ≤ g (|p| + 1) - (|p| + 1) := by
      have e : ∀ x : ℝ, g x - x = x * (x - 1 / 10) * (x - 1) := fun x => by simp only [g, f]; ring
      rw [e]
      have h0 : (0 : ℝ) ≤ |p| := abs_nonneg p
      have h1 : 0 ≤ (|p| + 1 : ℝ) - 1 / 10 := by linarith
      have h2 : 0 ≤ (|p| + 1 : ℝ) - 1 := by linarith
      positivity
    linarith [le_abs_self p]
  have hab : (-|p| - 1 : ℝ) ≤ |p| + 1 := by linarith [abs_nonneg p]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab continuous_g.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx⟩

/-- `g` as an order isomorphism of `ℝ`.

Source: introduced here, for the unique equilibrium of J. Guckenheimer and C. Kuehn, *Homoclinic
orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901,
Section 2. -/
def gIso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective g g_strictMono g_surjective

/-- The unique solution `x₁*` of `x - f(x) = p`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2, the unique equilibrium
`q = (x₁*, 0, x₁*)`. -/
def eqX (p : ℝ) : ℝ := gIso.symm p

@[simp] lemma g_eqX (p : ℝ) : g (eqX p) = p := gIso.apply_symm_apply p

@[simp] lemma eqX_g (x : ℝ) : eqX (g x) = x := gIso.symm_apply_apply x

lemma continuous_eqX : Continuous eqX := gIso.symm.continuous

lemma eqX_strictMono : StrictMono eqX := gIso.symm.strictMono

lemma pMinus_eq : pMinus = 2057 / 6750 - 359 * √91 / 13500 := by
  simp only [pMinus, g, f, xFoldMinus]
  have h3 : √91 ^ 3 = 91 * √91 := by rw [pow_succ, sqrt91_sq]
  linear_combination (-1 / 27000 : ℝ) * h3

lemma pPlus_eq : pPlus = 2057 / 6750 + 359 * √91 / 13500 := by
  simp only [pPlus, g, f, xFoldPlus]
  have h3 : √91 ^ 3 = 91 * √91 := by rw [pow_succ, sqrt91_sq]
  linear_combination (1 / 27000 : ℝ) * h3

lemma eqX_pMinus : eqX pMinus = xFoldMinus := eqX_g _

lemma eqX_pPlus : eqX pPlus = xFoldPlus := eqX_g _

lemma lt_eqX_iff (p : ℝ) : xFoldMinus < eqX p ↔ pMinus < p := by
  rw [← eqX_pMinus, eqX_strictMono.lt_iff_lt]

lemma eqX_lt_iff (p : ℝ) : eqX p < xFoldPlus ↔ p < pPlus := by
  rw [← eqX_pPlus, eqX_strictMono.lt_iff_lt]

lemma df_eq' (x : ℝ) : df x = 91 / 300 - 3 * (x - 11 / 30) ^ 2 := by
  unfold df; ring

lemma df_le (x : ℝ) : df x ≤ 91 / 300 := by
  rw [df_eq']; nlinarith [sq_nonneg (x - 11 / 30)]

lemma abs_g_sub_g_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |g x - g y| ≤ 5 * |x - y| := by
  rw [g_sub_g y x, abs_mul]
  have hq0 : 0 < y ^ 2 + y * x + x ^ 2 - 11 / 10 * (y + x) + 11 / 10 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y - 11 / 15)]
  have hq1 : y ^ 2 + y * x + x ^ 2 - 11 / 10 * (y + x) + 11 / 10 ≤ 5 := by nlinarith
  rw [abs_of_pos hq0]
  nlinarith [abs_nonneg (x - y)]

/-! ## The travelling-wave system and the U-shaped curve of Hopf bifurcations -/

/-- The travelling-wave system (6) of the source in the slow time: `ε x₁' = x₂`,
`ε x₂' = (s x₂ - f(x₁) + y - p) / 5`, `y' = (x₁ - y) / s`, for the state `z = ![x₁, x₂, y]`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 1.2, Eq. (6). -/
def field (ε s p : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 1 / ε, (s * z 1 - f (z 0) + z 2 - p) / (5 * ε), (z 0 - z 2) / s]

/-- For `ε ≠ 0` and `s ≠ 0`, the unique equilibrium of (6) is `q = (x₁*, 0, x₁*)`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2. -/
theorem field_eq_zero_iff {ε s : ℝ} (hε : ε ≠ 0) (hs : s ≠ 0) (p : ℝ) (z : Fin 3 → ℝ) :
    field ε s p z = 0 ↔ z = ![eqX p, 0, eqX p] := by
  constructor
  · intro h
    have h0 : z 1 / ε = 0 := by simpa [field] using congrFun h 0
    have h1 : (s * z 1 - f (z 0) + z 2 - p) / (5 * ε) = 0 := by
      simpa [field] using congrFun h 1
    have h2 : (z 0 - z 2) / s = 0 := by simpa [field] using congrFun h 2
    have hz1 : z 1 = 0 := (div_eq_zero_iff.1 h0).resolve_right hε
    have hz2 : z 2 = z 0 := (sub_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right hs)).symm
    have h1' := (div_eq_zero_iff.1 h1).resolve_right (by positivity)
    have hg : g (z 0) = p := by
      rw [hz1, hz2] at h1'; simp only [g]; linarith
    have hz0 : z 0 = eqX p := by rw [← hg, eqX_g]
    ext i; fin_cases i <;> simp [hz0, hz1, hz2]
  · rintro rfl
    have hg := g_eqX p
    simp only [g] at hg
    have e : field ε s p ![eqX p, 0, eqX p] 1 = (s * 0 - f (eqX p) + eqX p - p) / (5 * ε) := rfl
    have h1 : s * 0 - f (eqX p) + eqX p - p = 0 := by linarith
    ext i; fin_cases i
    · simp [field]
    · rw [Pi.zero_apply]; exact (e.trans (by rw [h1, zero_div]))
    · simp [field]

/-- The matrix `[[0, 1/ε, 0], [-f'(x)/(5ε), s/(5ε), 1/(5ε)], [1/s, 0, -1/s]]`.

Source: introduced here, for the linearization of (6) at its equilibrium in J. Guckenheimer and C.
Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009),
arXiv:1201.5901, Section 3.1. -/
def jacobian (ε s x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1 / ε, 0; -df x / (5 * ε), s / (5 * ε), 1 / (5 * ε); 1 / s, 0, -1 / s]

/-- `jacobian ε s (z 0)` is the derivative of `field ε s p` at `z`.

Source: derived here, for the linearization of (6) in J. Guckenheimer and C. Kuehn, *Homoclinic
orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901,
Section 3.1. -/
theorem hasFDerivAt_field (ε s p : ℝ) (z : Fin 3 → ℝ) :
    HasFDerivAt (field ε s p)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian ε s (z 0)))) z := by
  rw [hasFDerivAt_pi']
  intro i
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 0 z
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 1 z
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 z
  have hf := (hasDerivAt_f (z 0)).comp_hasFDerivAt z h0
  fin_cases i
  · convert h1.mul_const (1 / ε) using 1
    · funext w; simp [field, div_eq_mul_inv]
    · ext v; simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
  · convert ((((h1.const_mul s).sub hf).add h2).sub_const p).mul_const (1 / (5 * ε)) using 1
    · funext w; simp [field, div_eq_mul_inv]
    · ext v; simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · convert (h0.sub h2).mul_const (1 / s) using 1
    · funext w; simp [field, div_eq_mul_inv]
    · ext v; simp [jacobian, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring

/-- A real `3 × 3` matrix has a pair of purely imaginary eigenvalues `±iω` with `ω > 0`.

Source: introduced here, for the Hopf condition of J. Guckenheimer and C. Kuehn, *Homoclinic orbits
of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.1.
-/
def HasImaginaryEigenvalues (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ ω : ℝ, 0 < ω ∧ (Matrix.scalar (Fin 3) ((ω : ℂ) * Complex.I) - A.map Complex.ofReal).det = 0

/-- The U-shaped curve of Hopf bifurcations of (6) for a given `ε`: the pairs `(p, s)`, `s > 0`, at
which the linearization of (6) at its equilibrium has a pair of purely imaginary eigenvalues.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 1.2 (Fig. 1) and Section 3.1. -/
def hopfCurve (ε : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ ∃ z, field ε q.2 q.1 z = 0 ∧ HasImaginaryEigenvalues (jacobian ε q.2 (z 0))}

lemma det_jacobian {ε s : ℝ} (hε : ε ≠ 0) (hs : s ≠ 0) (x : ℝ) (w : ℂ) :
    (Matrix.scalar (Fin 3) w - (jacobian ε s x).map Complex.ofReal).det =
      w ^ 3 + ((1 / s - s / (5 * ε) : ℝ) : ℂ) * w ^ 2 +
        (((df x - ε) / (5 * ε ^ 2) : ℝ) : ℂ) * w + (((df x - 1) / (5 * ε ^ 2 * s) : ℝ) : ℂ) := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [Matrix.det_fin_three]
  simp [jacobian, Matrix.scalar_apply]
  field_simp
  ring

/-- For `ε > 0`, `(p, s)` lies on the U-shaped curve iff `s > 0`, `f'(x₁*) > ε` and
`s² (f'(x₁*) - ε) = 5 ε (1 - ε)`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.1, Eq. (21). The source derives (21)
from the necessary condition `c₀ = c₁ c₂` on the characteristic polynomial, and its printed `p(x₁*)`
ends in `+ 1.1` where it should be `+ 1.1 x₁*`; the equivalence, with `f'(x₁*) > ε`, is derived
here. -/
theorem mem_hopfCurve_iff {ε : ℝ} (hε : 0 < ε) (p s : ℝ) :
    (p, s) ∈ hopfCurve ε ↔
      0 < s ∧ ε < df (eqX p) ∧ s ^ 2 * (df (eqX p) - ε) = 5 * ε * (1 - ε) := by
  set d := df (eqX p) with hd
  have key : ∀ (hs : s ≠ 0) (ω : ℝ),
      (Matrix.scalar (Fin 3) ((ω : ℂ) * Complex.I) -
          (jacobian ε s (eqX p)).map Complex.ofReal).det =
        (((d - 1) / (5 * ε ^ 2 * s) - (1 / s - s / (5 * ε)) * ω ^ 2 : ℝ) : ℂ) +
          ((((d - ε) / (5 * ε ^ 2)) * ω - ω ^ 3 : ℝ) : ℂ) * Complex.I := by
    intro hs ω
    rw [det_jacobian hε.ne' hs]
    push_cast
    linear_combination
      ((ω : ℂ) ^ 3 * Complex.I + (1 / (s : ℂ) - (s : ℂ) / (5 * (ε : ℂ))) * (ω : ℂ) ^ 2) *
        Complex.I_sq
  constructor
  · rintro ⟨hs, z, hz, ω, hω, hdet⟩
    simp only at hs hz hdet
    rw [field_eq_zero_iff hε.ne' hs.ne'] at hz
    subst hz
    simp only [Matrix.cons_val_zero] at hdet
    rw [key hs.ne'] at hdet
    have hre := congrArg Complex.re hdet
    have him := congrArg Complex.im hdet
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add] at hre him
    have hω2 : ω ^ 2 = (d - ε) / (5 * ε ^ 2) := by
      have : ω * ((d - ε) / (5 * ε ^ 2) - ω ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hω.ne'
      · linarith
    have hpos : 0 < (d - ε) / (5 * ε ^ 2) := by rw [← hω2]; positivity
    have hdε : ε < d := by
      have : 0 < d - ε := by
        by_contra h; push Not at h
        have : (d - ε) / (5 * ε ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
        linarith
      linarith
    refine ⟨hs, hdε, ?_⟩
    rw [hω2] at hre
    field_simp at hre
    linear_combination hre
  · rintro ⟨hs, hdε, heq⟩
    refine ⟨hs, ![eqX p, 0, eqX p], (field_eq_zero_iff hε.ne' hs.ne' p _).2 rfl, ?_⟩
    refine ⟨√((d - ε) / (5 * ε ^ 2)), Real.sqrt_pos.2 (by
      have : 0 < d - ε := by linarith
      positivity), ?_⟩
    simp only [Matrix.cons_val_zero]
    rw [key hs.ne']
    have hω2 : √((d - ε) / (5 * ε ^ 2)) ^ 2 = (d - ε) / (5 * ε ^ 2) :=
      Real.sq_sqrt (by have : 0 < d - ε := by linarith
                       positivity)
    have h3 : √((d - ε) / (5 * ε ^ 2)) ^ 3 =
        √((d - ε) / (5 * ε ^ 2)) * ((d - ε) / (5 * ε ^ 2)) := by
      rw [pow_succ, hω2, mul_comm]
    rw [hω2, h3]
    have hre : (d - 1) / (5 * ε ^ 2 * s) - (1 / s - s / (5 * ε)) * ((d - ε) / (5 * ε ^ 2)) = 0 := by
      field_simp
      linear_combination heq
    have him : (d - ε) / (5 * ε ^ 2) * √((d - ε) / (5 * ε ^ 2)) -
        √((d - ε) / (5 * ε ^ 2)) * ((d - ε) / (5 * ε ^ 2)) = 0 := by ring
    rw [hre, him]
    simp

lemma df_of_mem_hopfCurve {ε s p : ℝ} (hε : 0 < ε) (h : (p, s) ∈ hopfCurve ε) :
    df (eqX p) = ε + 5 * ε * (1 - ε) / s ^ 2 := by
  obtain ⟨hs, -, heq⟩ := (mem_hopfCurve_iff hε p s).1 h
  field_simp
  linear_combination heq

lemma mem_hopfCurve_of_df {ε s x : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hs : 0 < s)
    (hx : df x = ε + 5 * ε * (1 - ε) / s ^ 2) : (g x, s) ∈ hopfCurve ε := by
  rw [mem_hopfCurve_iff hε, eqX_g, hx]
  have h1 : 0 < 1 - ε := by linarith
  refine ⟨hs, by have : 0 < 5 * ε * (1 - ε) / s ^ 2 := by positivity
                 linarith, ?_⟩
  field_simp
  ring

lemma mem_Ioo_of_mem_hopfCurve {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ} (hq : q ∈ hopfCurve ε) :
    pMinus < q.1 ∧ q.1 < pPlus := by
  obtain ⟨-, hd, -⟩ := (mem_hopfCurve_iff hε q.1 q.2).1 hq
  obtain ⟨h1, h2⟩ := (df_pos_iff _).1 (hε.trans hd)
  exact ⟨(lt_eqX_iff _).1 h1, (eqX_lt_iff _).1 h2⟩

lemma hopfCurve_horizontal {p : ℝ} (h1 : pMinus < p) (h2 : p < pPlus) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ s, (p, s) ∈ hopfCurve ε) ∧ ∀ s, (p, s) ∈ hopfCurve ε → s < η := by
  set d := df (eqX p) with hd_def
  have hd : 0 < d := (df_pos_iff _).2 ⟨(lt_eqX_iff p).2 h1, (eqX_lt_iff p).2 h2⟩
  have hd1 : d ≤ 91 / 300 := df_le _
  have hc : 0 < min (d / 2) (η ^ 2 * d / 20) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hc] with ε ⟨hε0, hε⟩
  have hεd : ε < d / 2 := lt_of_lt_of_le hε (min_le_left _ _)
  have hεη : ε < η ^ 2 * d / 20 := lt_of_lt_of_le hε (min_le_right _ _)
  have h1ε : 0 < 1 - ε := by linarith
  have hdε : 0 < d - ε := by linarith
  refine ⟨⟨√(5 * ε * (1 - ε) / (d - ε)), ?_⟩, ?_⟩
  · rw [mem_hopfCurve_iff hε0, ← hd_def]
    refine ⟨Real.sqrt_pos.2 (by positivity), by linarith, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · intro s hs
    obtain ⟨-, -, heq⟩ := (mem_hopfCurve_iff hε0 p s).1 hs
    have hle : s ^ 2 * (d / 2) ≤ s ^ 2 * (d - ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    have hsq : s ^ 2 < η ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hη.le hsq

lemma xFoldMinus_mem : 0 < xFoldMinus ∧ xFoldMinus < 1 / 20 := by
  simp only [xFoldMinus]; constructor <;> linarith [lt_sqrt91, sqrt91_lt]

lemma xFoldPlus_mem : 2 / 3 < xFoldPlus ∧ xFoldPlus < 7 / 10 := by
  simp only [xFoldPlus]; constructor <;> linarith [lt_sqrt91, sqrt91_lt]

lemma hopfCurve_vertical {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ p, |p - pMinus| < δ ∧ (p, s) ∈ hopfCurve ε) ∧
      (∃ p, |p - pPlus| < δ ∧ (p, s) ∈ hopfCurve ε) ∧
      ∀ p, (p, s) ∈ hopfCurve ε → |p - pMinus| < δ ∨ |p - pPlus| < δ := by
  set θ := min (1 / 50) (δ / 7) with hθ_def
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 50 := min_le_left _ _
  have hθ2 : θ ≤ δ / 7 := min_le_right _ _
  have hc : 0 < min (1 / 2) (θ / (1 + 5 / s ^ 2)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hc] with ε ⟨hε0, hε⟩
  have hε1 : ε < 1 / 2 := lt_of_lt_of_le hε (min_le_left _ _)
  have hεθ : ε < θ / (1 + 5 / s ^ 2) := lt_of_lt_of_le hε (min_le_right _ _)
  set t := ε + 5 * ε * (1 - ε) / s ^ 2 with ht
  have h1ε : 0 < 1 - ε := by linarith
  have ht0 : 0 < t := by positivity
  have htθ : t < θ := by
    have h5 : 5 * ε * (1 - ε) / s ^ 2 ≤ 5 / s ^ 2 * ε := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have := (lt_div_iff₀ (by positivity)).1 hεθ
    linarith
  set r := √((91 / 300 - t) / 3) with hr_def
  have hr2 : r ^ 2 = (91 / 300 - t) / 3 := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have ha2 : (√91 / 30) ^ 2 = 91 / 900 := by rw [div_pow, sqrt91_sq]; norm_num
  have ha : 3 / 10 ≤ √91 / 30 := by linarith [lt_sqrt91]
  have hrle : r ≤ √91 / 30 := by nlinarith
  have hclose : √91 / 30 - r ≤ 4 / 3 * t := by nlinarith
  have hdfL : df (11 / 30 - r) = t := by rw [df_eq']; nlinarith
  have hdfR : df (11 / 30 + r) = t := by rw [df_eq']; nlinarith
  have hm := xFoldMinus_mem
  have hp := xFoldPlus_mem
  have hL : |g (11 / 30 - r) - pMinus| < δ := by
    have hxm : xFoldMinus = 11 / 30 - √91 / 30 := by simp only [xFoldMinus]; ring
    calc |g (11 / 30 - r) - pMinus| ≤ 5 * |(11 / 30 - r) - xFoldMinus| :=
          abs_g_sub_g_le (by linarith) (by linarith) hm.1.le (by linarith)
      _ < δ := by
          rw [abs_of_nonneg (by linarith)]
          linarith
  have hR : |g (11 / 30 + r) - pPlus| < δ := by
    have hxp : xFoldPlus = 11 / 30 + √91 / 30 := by simp only [xFoldPlus]; ring
    calc |g (11 / 30 + r) - pPlus| ≤ 5 * |(11 / 30 + r) - xFoldPlus| :=
          abs_g_sub_g_le (by linarith) (by linarith) (by linarith) (hp.2.le.trans (by norm_num))
      _ < δ := by
          rw [abs_of_nonpos (by linarith)]
          linarith
  refine ⟨⟨_, hL, mem_hopfCurve_of_df hε0 (by linarith) hs hdfL⟩,
    ⟨_, hR, mem_hopfCurve_of_df hε0 (by linarith) hs hdfR⟩, ?_⟩
  intro p hps
  have hdf := df_of_mem_hopfCurve hε0 hps
  rw [← ht, df_eq'] at hdf
  have hsq : (eqX p - 11 / 30) ^ 2 = r ^ 2 := by rw [hr2]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · right
    have : eqX p = 11 / 30 + r := by linarith
    rw [← g_eqX p, this]; exact hR
  · left
    have : eqX p = 11 / 30 - r := by linarith
    rw [← g_eqX p, this]; exact hL

/-- **Proposition 5 of the source (U-shaped Hopf curves in the singular limit).** In the singular
limit `ε → 0` the U-shaped curves of Hopf bifurcations have the vertical asymptotes `p = p₋` and
`p = p₊` and the horizontal asymptote `{(p, s) : p ∈ [p₋, p₊], s = 0}`; at `p±` the equilibrium
passes through the fold points.

In order: the equilibrium `x₁*` is the fold point `x₁,±` at `p = p±`; for every `ε > 0` the curve
lies over `p₋ < p < p₊`; over each `p ∈ (p₋, p₊)` its height tends to `0` as `ε → 0` (the horizontal
asymptote); and at each height `s > 0` its points tend to `p₋` and `p₊` as `ε → 0`, with a point
near each (the vertical asymptotes).

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.1, Proposition 5. The clause that the
curve lies over `p₋ < p < p₊` for every `ε > 0` is derived here. -/
theorem hopfCurve_singular_limit :
    (eqX pMinus = xFoldMinus ∧ eqX pPlus = xFoldPlus) ∧
    (∀ ε > 0, ∀ q ∈ hopfCurve ε, pMinus < q.1 ∧ q.1 < pPlus) ∧
    (∀ p, pMinus < p → p < pPlus → ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∃ s, (p, s) ∈ hopfCurve ε) ∧ ∀ s, (p, s) ∈ hopfCurve ε → s < η) ∧
    (∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∃ p, |p - pMinus| < δ ∧ (p, s) ∈ hopfCurve ε) ∧
        (∃ p, |p - pPlus| < δ ∧ (p, s) ∈ hopfCurve ε) ∧
        ∀ p, (p, s) ∈ hopfCurve ε → |p - pMinus| < δ ∨ |p - pPlus| < δ) :=
  ⟨⟨eqX_pMinus, eqX_pPlus⟩, fun _ hε _ hq => mem_Ioo_of_mem_hopfCurve hε hq,
    fun _ h1 h2 _ hη => hopfCurve_horizontal h1 h2 hη,
    fun _ hs _ hδ => hopfCurve_vertical hs hδ⟩

/-- `x₁,₊ ≈ 0.6846`, `x₁,₋ ≈ 0.0487`, `p₋ ≈ 0.0510636` and `p₊ ≈ 0.558418`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2 and Proposition 5. -/
theorem fold_numerics :
    |xFoldPlus - 0.6846| < 1e-4 ∧ |xFoldMinus - 0.0487| < 1e-4 ∧
      |pMinus - 0.0510636| < 1e-7 ∧ |pPlus - 0.558418| < 1e-6 := by
  have h1 := lt_sqrt91
  have h2 := sqrt91_lt
  simp only [xFoldPlus, xFoldMinus, pMinus_eq, pPlus_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-! ## The fast subsystem and its heteroclinic connections -/

/-- The fast subsystem (10) of the source in a plane `y = const`: `x₁' = x₂`,
`x₂' = (s x₂ - f(x₁) + y - p) / 5`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.2, Eq. (10). -/
def fastField (s p y : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.2, (s * z.2 - f z.1 + y - p) / 5)

/-- A heteroclinic orbit of the fast subsystem from `a` to `b`: a solution on all of `ℝ` that tends
to `a` as `t → -∞` and to `b` as `t → ∞`.

Source: introduced here, for the heteroclinic connections of J. Guckenheimer and C. Kuehn,
*Homoclinic orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009),
arXiv:1201.5901, Section 2.2. -/
def IsHeteroclinic (s p y : ℝ) (a b : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∀ t, HasDerivAt γ (fastField s p y (γ t)) t) ∧ Tendsto γ atBot (𝓝 a) ∧
    Tendsto γ atTop (𝓝 b)

/-- The fast subsystem in the plane `y` has a double heteroclinic connection: two distinct
equilibria `a` and `b` joined by heteroclinic orbits from `a` to `b` and from `b` to `a`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.2, Proposition 1. -/
def HasDoubleHeteroclinic (s p y : ℝ) : Prop :=
  ∃ a b : ℝ × ℝ, a ≠ b ∧ fastField s p y a = 0 ∧ fastField s p y b = 0 ∧
    (∃ γ, IsHeteroclinic s p y a b γ) ∧ ∃ γ, IsHeteroclinic s p y b a γ

lemma fastField_eq_zero_iff (s p y : ℝ) (z : ℝ × ℝ) :
    fastField s p y z = 0 ↔ z.2 = 0 ∧ f z.1 = y - p := by
  simp only [fastField, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1]
    exact ⟨rfl, by rw [h2]; ring⟩

private lemma sqrt10_div_sq : (√10 / 10) ^ 2 = 1 / 10 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma neg_f_add_eq {p y a m b : ℝ} (h1 : a + m + b = 11 / 10)
    (h2 : a * m + a * b + m * b = 1 / 10) (h3 : y - p = -(a * m * b)) (X : ℝ) :
    -f X + y - p = (X - a) * (X - m) * (X - b) := by
  simp only [f]
  linear_combination X ^ 2 * h1 - X * h2 + h3

lemma exists_front {s p y a m b : ℝ} (hab : a < b) (h1 : a + m + b = 11 / 10)
    (h2 : a * m + a * b + m * b = 1 / 10) (h3 : y - p = -(a * m * b))
    (hs : s = √10 / 2 * (a + b - 2 * m)) :
    ∃ γ, IsHeteroclinic s p y (a, 0) (b, 0) γ := by
  set κ := √10 / 10 with hκ_def
  have hκ2 : κ ^ 2 = 1 / 10 := sqrt10_div_sq
  have hκ : 0 < κ := by positivity
  have hs' : s = 5 * κ * (a + b - 2 * m) := by rw [hs, hκ_def]; ring
  set r := κ * (b - a) with hr_def
  have hr : 0 < r := mul_pos hκ (by linarith)
  set σ : ℝ → ℝ := fun t => Real.sigmoid (r * t) with hσ_def
  refine ⟨fun t => (a + (b - a) * σ t, κ * (b - a) ^ 2 * (σ t * (1 - σ t))), ?_, ?_, ?_⟩
  · intro t
    have hσt : HasDerivAt σ (r * σ t * (1 - σ t)) t :=
      ((Real.hasDerivAt_sigmoid (r * t)).comp t ((hasDerivAt_id' t).const_mul r)).congr_deriv
        (by simp only [hσ_def]; ring)
    have hX : HasDerivAt (fun t => a + (b - a) * σ t) ((b - a) * (r * σ t * (1 - σ t))) t :=
      (hσt.const_mul (b - a)).const_add a
    have h1σ : HasDerivAt (fun t => 1 - σ t) (0 - r * σ t * (1 - σ t)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hσt
    have hY : HasDerivAt (fun t => κ * (b - a) ^ 2 * (σ t * (1 - σ t)))
        (κ * (b - a) ^ 2 * (r * σ t * (1 - σ t) * (1 - σ t) +
          σ t * (0 - r * σ t * (1 - σ t)))) t :=
      (hσt.mul h1σ).const_mul (κ * (b - a) ^ 2)
    refine HasDerivAt.congr_deriv (hX.prodMk hY) ?_
    have hc := neg_f_add_eq h1 h2 h3 (a + (b - a) * σ t)
    rw [Prod.ext_iff]
    simp only [fastField]
    constructor
    · rw [hr_def]; ring
    · rw [hs', hr_def]
      linear_combination (-1 / 5 : ℝ) * hc +
        (b - a) ^ 2 * σ t * (1 - σ t) * ((b - a) * (1 - 2 * σ t) - (a + b - 2 * m)) * hκ2
  · have hσ0 : Tendsto σ atBot (𝓝 0) :=
      Real.tendsto_sigmoid_atBot.comp (tendsto_id.const_mul_atBot hr)
    have := ((tendsto_const_nhds (x := a)).add (hσ0.const_mul (b - a))).prodMk_nhds
      ((hσ0.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσ0)).const_mul (κ * (b - a) ^ 2))
    simpa using this
  · have hσ1 : Tendsto σ atTop (𝓝 1) :=
      Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop hr)
    have := ((tendsto_const_nhds (x := a)).add (hσ1.const_mul (b - a))).prodMk_nhds
      ((hσ1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσ1)).const_mul (κ * (b - a) ^ 2))
    simpa using this

lemma exists_back {s p y a m b : ℝ} (hab : a < b) (h1 : a + m + b = 11 / 10)
    (h2 : a * m + a * b + m * b = 1 / 10) (h3 : y - p = -(a * m * b))
    (hs : s = √10 / 2 * (2 * m - a - b)) :
    ∃ γ, IsHeteroclinic s p y (b, 0) (a, 0) γ := by
  set κ := √10 / 10 with hκ_def
  have hκ2 : κ ^ 2 = 1 / 10 := sqrt10_div_sq
  have hκ : 0 < κ := by positivity
  have hs' : s = 5 * κ * (2 * m - a - b) := by rw [hs, hκ_def]; ring
  set r := κ * (b - a) with hr_def
  have hr : 0 < r := mul_pos hκ (by linarith)
  set σ : ℝ → ℝ := fun t => Real.sigmoid (r * t) with hσ_def
  refine ⟨fun t => (b - (b - a) * σ t, -(κ * (b - a) ^ 2 * (σ t * (1 - σ t)))), ?_, ?_, ?_⟩
  · intro t
    have hσt : HasDerivAt σ (r * σ t * (1 - σ t)) t :=
      ((Real.hasDerivAt_sigmoid (r * t)).comp t ((hasDerivAt_id' t).const_mul r)).congr_deriv
        (by simp only [hσ_def]; ring)
    have hX : HasDerivAt (fun t => b - (b - a) * σ t) (0 - (b - a) * (r * σ t * (1 - σ t))) t :=
      (hasDerivAt_const t b).sub (hσt.const_mul (b - a))
    have h1σ : HasDerivAt (fun t => 1 - σ t) (0 - r * σ t * (1 - σ t)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hσt
    have hY : HasDerivAt (fun t => -(κ * (b - a) ^ 2 * (σ t * (1 - σ t))))
        (-(κ * (b - a) ^ 2 * (r * σ t * (1 - σ t) * (1 - σ t) +
          σ t * (0 - r * σ t * (1 - σ t))))) t :=
      ((hσt.mul h1σ).const_mul (κ * (b - a) ^ 2)).neg
    refine HasDerivAt.congr_deriv (hX.prodMk hY) ?_
    have hc := neg_f_add_eq h1 h2 h3 (b - (b - a) * σ t)
    rw [Prod.ext_iff]
    simp only [fastField]
    constructor
    · rw [hr_def]; ring
    · rw [hs', hr_def]
      linear_combination (-1 / 5 : ℝ) * hc +
        -(b - a) ^ 2 * σ t * (1 - σ t) * ((b - a) * (1 - 2 * σ t) + (a + b - 2 * m)) * hκ2
  · have hσ0 : Tendsto σ atBot (𝓝 0) :=
      Real.tendsto_sigmoid_atBot.comp (tendsto_id.const_mul_atBot hr)
    have := ((tendsto_const_nhds (x := b)).sub (hσ0.const_mul (b - a))).prodMk_nhds
      ((hσ0.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσ0)).const_mul (κ * (b - a) ^ 2)).neg
    simpa using this
  · have hσ1 : Tendsto σ atTop (𝓝 1) :=
      Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop hr)
    have := ((tendsto_const_nhds (x := b)).sub (hσ1.const_mul (b - a))).prodMk_nhds
      ((hσ1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hσ1)).const_mul (κ * (b - a) ^ 2)).neg
    simpa using this

/-- The energy `E(x₁, x₂) = x₂² / 2 - Φ(x₁) / 5` of the fast subsystem, with
`Φ(x) = x⁴/4 - 11 x³/30 + x²/20 + (y - p) x`; it is the source's Hamiltonian (13) with `p̄ = p - y`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.2, Eq. (13). -/
def energy (p y : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 - (z.1 ^ 4 / 4 - 11 / 30 * z.1 ^ 3 + z.1 ^ 2 / 20 + (y - p) * z.1) / 5

lemma continuous_energy (p y : ℝ) : Continuous (energy p y) := by
  unfold energy; fun_prop

lemma hasDerivAt_energy {s p y : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (fastField s p y (γ t)) t) (t : ℝ) :
    HasDerivAt (fun t => energy p y (γ t)) (s * (γ t).2 ^ 2 / 5) t := by
  have h1 : HasDerivAt (fun t => (γ t).1) (γ t).2 t := by
    simpa [Function.comp_def, fastField] using hasFDerivAt_fst.comp_hasDerivAt t (hγ t)
  have h2 : HasDerivAt (fun t => (γ t).2) ((s * (γ t).2 - f (γ t).1 + y - p) / 5) t := by
    simpa [Function.comp_def, fastField] using hasFDerivAt_snd.comp_hasDerivAt t (hγ t)
  have h := ((h2.pow 2).div_const 2).sub
    ((((((h1.pow 4).div_const 4).sub ((h1.pow 3).const_mul (11 / 30))).add
      ((h1.pow 2).div_const 20)).add (h1.const_mul (y - p))).div_const 5)
  convert h using 1
  · funext t'
    simp only [energy, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
  · simp only [f]
    ring

lemma heteroclinic_energy {s p y : ℝ} (hs : 0 ≤ s) {a b : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsHeteroclinic s p y a b γ) :
    energy p y a ≤ energy p y b ∧
      (energy p y a = energy p y b → ∀ t, s * (γ t).2 ^ 2 = 0) := by
  obtain ⟨hγ, hbot, htop⟩ := h
  set E := fun t => energy p y (γ t) with hE_def
  have hE' := hasDerivAt_energy hγ
  have mono : Monotone E :=
    monotone_of_deriv_nonneg (fun t => (hE' t).differentiableAt)
      (fun t => by rw [(hE' t).deriv]; positivity)
  have hlb : Tendsto E atBot (𝓝 (energy p y a)) :=
    ((continuous_energy p y).tendsto a).comp hbot
  have hlt : Tendsto E atTop (𝓝 (energy p y b)) :=
    ((continuous_energy p y).tendsto b).comp htop
  have lower := mono.le_of_tendsto hlb
  have upper := mono.ge_of_tendsto hlt
  refine ⟨(lower 0).trans (upper 0), fun heq t => ?_⟩
  have hconst : E = fun _ => energy p y a := by
    funext t'; exact le_antisymm (heq ▸ upper t') (lower t')
  have h0 := hE' t
  rw [show (fun t => energy p y (γ t)) = E from rfl, hconst] at h0
  have := h0.unique (hasDerivAt_const t (energy p y a))
  linarith

lemma heteroclinic_energy_lt {s p y : ℝ} (hs : 0 < s) {a b : ℝ × ℝ} (hab : a ≠ b)
    {γ : ℝ → ℝ × ℝ} (h : IsHeteroclinic s p y a b γ) : energy p y a < energy p y b := by
  obtain ⟨hle, heq⟩ := heteroclinic_energy hs.le h
  refine lt_of_le_of_ne hle fun he => hab ?_
  have h2 : ∀ t, (γ t).2 = 0 := fun t => by
    have := heq he t
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs.ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
  obtain ⟨hγ, hbot, htop⟩ := h
  have h1 : ∀ t, HasDerivAt (fun t => (γ t).1) 0 t := fun t => by
    simpa [Function.comp_def, fastField, h2 t] using hasFDerivAt_fst.comp_hasDerivAt t (hγ t)
  have hc := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv)
  have hfst : ∀ t, (γ t).1 = (γ 0).1 := fun t => hc t 0
  have ha1 : a.1 = (γ 0).1 := tendsto_nhds_unique (hbot.fst_nhds)
    (by simp only [hfst]; exact tendsto_const_nhds)
  have hb1 : b.1 = (γ 0).1 := tendsto_nhds_unique (htop.fst_nhds)
    (by simp only [hfst]; exact tendsto_const_nhds)
  have ha2 : a.2 = 0 := tendsto_nhds_unique (hbot.snd_nhds)
    (by simp only [h2]; exact tendsto_const_nhds)
  have hb2 : b.2 = 0 := tendsto_nhds_unique (htop.snd_nhds)
    (by simp only [h2]; exact tendsto_const_nhds)
  exact Prod.ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)

lemma heteroclinic_energy_eq {p y : ℝ} {a b : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsHeteroclinic 0 p y a b γ) : energy p y a = energy p y b := by
  obtain ⟨hγ, hbot, htop⟩ := h
  have hE' := hasDerivAt_energy hγ
  have hc := is_const_of_deriv_eq_zero (fun t => (hE' t).differentiableAt)
    (fun t => by rw [(hE' t).deriv]; ring)
  have hlb : Tendsto (fun t => energy p y (γ t)) atBot (𝓝 (energy p y a)) :=
    ((continuous_energy p y).tendsto a).comp hbot
  have hlt : Tendsto (fun t => energy p y (γ t)) atTop (𝓝 (energy p y b)) :=
    ((continuous_energy p y).tendsto b).comp htop
  have e1 : energy p y a = energy p y (γ 0) :=
    tendsto_nhds_unique hlb (by simp only [fun t => hc t 0]; exact tendsto_const_nhds)
  have e2 : energy p y b = energy p y (γ 0) :=
    tendsto_nhds_unique hlt (by simp only [fun t => hc t 0]; exact tendsto_const_nhds)
  rw [e1, e2]

lemma energy_roots {u v K : ℝ} (hu : f u = K) (hv : f v = K) :
    (v ^ 4 / 4 - 11 / 30 * v ^ 3 + v ^ 2 / 20 + K * v) -
      (u ^ 4 / 4 - 11 / 30 * u ^ 3 + u ^ 2 / 20 + K * u) =
      -(((u + v) / 2 - (11 / 10 - u - v)) * (v - u) ^ 3 / 6) := by
  simp only [f] at hu hv
  linear_combination (-(v - u) / 2) * hu + (-(v - u) / 2) * hv

lemma sum_eq_of_energy_eq {u v K : ℝ} (huv : u ≠ v) (hu : f u = K) (hv : f v = K)
    (hE : u ^ 4 / 4 - 11 / 30 * u ^ 3 + u ^ 2 / 20 + K * u =
      v ^ 4 / 4 - 11 / 30 * v ^ 3 + v ^ 2 / 20 + K * v) :
    u + v = 11 / 15 ∧ K = 209 / 3375 := by
  have hid := energy_roots hu hv
  have hvu : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have h0 : ((u + v) / 2 - (11 / 10 - u - v)) * (v - u) ^ 3 = 0 := by linarith
  have hsum : u + v = 11 / 15 := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h) hvu
  have hP : (u - v) * (10 * u ^ 2 + 10 * u * v - 11 * u + 10 * v ^ 2 - 11 * v + 1) = 0 := by
    simp only [f] at hu hv
    linear_combination (-10 : ℝ) * hu + 10 * hv
  have hP1 : 10 * u ^ 2 + 10 * u * v - 11 * u + 10 * v ^ 2 - 11 * v + 1 = 0 :=
    (mul_eq_zero.1 hP).resolve_left (sub_ne_zero.2 huv)
  refine ⟨hsum, ?_⟩
  have hv' : v = 11 / 15 - u := by linarith
  subst hv'
  simp only [f] at hu
  linear_combination (-1 : ℝ) * hu + (11 / 300 - u / 10) * hP1

lemma energy_eq_iff_of_eq {p y : ℝ} (x : ℝ) :
    energy p y (x, 0) = -((x ^ 4 / 4 - 11 / 30 * x ^ 3 + x ^ 2 / 20 + (y - p) * x) / 5) := by
  simp only [energy]; ring

/-- `p̄* = -209/3375`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.2, Proposition 1, which gives
`p̄* ≈ -0.0619259`. The exact value is derived here. -/
def pBarStar : ℝ := -209 / 3375

private lemma sqrt273_sq : √273 ^ 2 = 273 := Real.sq_sqrt (by norm_num)

/-- The number `(11 - √273) / 30`.

Source: introduced here, for Propositions 1 and 6 of J. Guckenheimer and C. Kuehn, *Homoclinic
orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901. -/
def xHetLeft : ℝ := (11 - √273) / 30

/-- The number `(11 + √273) / 30`.

Source: introduced here, for Propositions 1 and 6 of J. Guckenheimer and C. Kuehn, *Homoclinic
orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901. -/
def xHetRight : ℝ := (11 + √273) / 30

lemma double_explicit {p y : ℝ} (hK : y - p = 209 / 3375) :
    xHetLeft < xHetRight ∧ fastField 0 p y (xHetLeft, 0) = 0 ∧
      fastField 0 p y (xHetRight, 0) = 0 ∧
      (∃ γ, IsHeteroclinic 0 p y (xHetLeft, 0) (xHetRight, 0) γ) ∧
      ∃ γ, IsHeteroclinic 0 p y (xHetRight, 0) (xHetLeft, 0) γ := by
  have hab : xHetLeft < xHetRight := by
    simp only [xHetLeft, xHetRight]
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 273 by norm_num)]
  have h1 : xHetLeft + 11 / 30 + xHetRight = 11 / 10 := by simp only [xHetLeft, xHetRight]; ring
  have h2 : xHetLeft * (11 / 30) + xHetLeft * xHetRight + 11 / 30 * xHetRight = 1 / 10 := by
    simp only [xHetLeft, xHetRight]; linear_combination (-1 / 900 : ℝ) * sqrt273_sq
  have h3 : y - p = -(xHetLeft * (11 / 30) * xHetRight) := by
    rw [hK]; simp only [xHetLeft, xHetRight]
    linear_combination (-11 / 27000 : ℝ) * sqrt273_sq
  refine ⟨hab, ?_, ?_, exists_front hab h1 h2 h3 (by simp only [xHetLeft, xHetRight]; ring),
    exists_back hab h1 h2 h3 (by simp only [xHetLeft, xHetRight]; ring)⟩
  · rw [fastField_eq_zero_iff]
    exact ⟨rfl, by have := neg_f_add_eq h1 h2 h3 xHetLeft; simp at this; linarith⟩
  · rw [fastField_eq_zero_iff]
    exact ⟨rfl, by have := neg_f_add_eq h1 h2 h3 xHetRight; simp at this; linarith⟩

/-- **Proposition 1 of the source.** For `s = 0` the fast subsystem in the plane `y = y₀` has a
double heteroclinic connection iff `p = p̄* + y₀`, with `p̄* = -209/3375`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 2.2, Proposition 1, which states the
existence for `p = p̄* + y₀` with `p̄* ≈ -0.0619259`. The converse and the exact value are derived
here. -/
theorem hasDoubleHeteroclinic_iff (p y : ℝ) :
    HasDoubleHeteroclinic 0 p y ↔ p = pBarStar + y := by
  constructor
  · rintro ⟨a, b, hab, ha, hb, ⟨γ, hγ⟩, -⟩
    obtain ⟨ha2, ha1⟩ := (fastField_eq_zero_iff 0 p y a).1 ha
    obtain ⟨hb2, hb1⟩ := (fastField_eq_zero_iff 0 p y b).1 hb
    have hne : a.1 ≠ b.1 := fun h => hab (Prod.ext h (ha2.trans hb2.symm))
    have hE := heteroclinic_energy_eq hγ
    have ea : a = (a.1, 0) := Prod.ext rfl ha2
    have eb : b = (b.1, 0) := Prod.ext rfl hb2
    rw [ea, eb, energy_eq_iff_of_eq, energy_eq_iff_of_eq] at hE
    have := (sum_eq_of_energy_eq hne ha1 hb1 (by linarith)).2
    simp only [pBarStar]; linarith
  · intro hp
    have hK : y - p = 209 / 3375 := by simp only [pBarStar] at hp; linarith
    obtain ⟨hab, ha, hb, h1, h2⟩ := double_explicit hK
    exact ⟨(xHetLeft, 0), (xHetRight, 0), fun h => hab.ne (congrArg Prod.fst h), ha, hb, h1, h2⟩

theorem pBarStar_numerics : |pBarStar - (-0.0619259)| < 1e-7 := by
  simp only [pBarStar]; rw [abs_lt]; constructor <;> norm_num

lemma f_xHetLeft : f xHetLeft = 209 / 3375 := by
  simp only [f, xHetLeft]
  have h3 : √273 ^ 3 = 273 * √273 := by rw [pow_succ, sqrt273_sq]
  linear_combination (1 / 27000 : ℝ) * h3

lemma f_xHetRight : f xHetRight = 209 / 3375 := by
  simp only [f, xHetRight]
  have h3 : √273 ^ 3 = 273 * √273 := by rw [pow_succ, sqrt273_sq]
  linear_combination (-1 / 27000 : ℝ) * h3

/-- `p* = g((11 - √273)/30) = (11 - √273)/30 - 209/3375`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2, Proposition 6, which gives
`p* ≈ -0.246016`. The exact value is derived here. -/
def pStar : ℝ := g xHetLeft

/-- `pStar' = g((11 + √273)/30) = (11 + √273)/30 - 209/3375`.

Source: introduced here, for the equation `x₁* + p̄* = p` of J. Guckenheimer and C. Kuehn,
*Homoclinic orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009),
arXiv:1201.5901, Section 3.2. -/
def pStar' : ℝ := g xHetRight

lemma pStar_eq : pStar = (11 - √273) / 30 - 209 / 3375 := by
  simp only [pStar, g]; rw [f_xHetLeft]; simp only [xHetLeft]

lemma pStar'_eq : pStar' = (11 + √273) / 30 - 209 / 3375 := by
  simp only [pStar', g]; rw [f_xHetRight]; simp only [xHetRight]

/-- The full system (6) has a singular double heteroclinic connection for `s = 0`: in the plane
`y = x₁*` of the equilibrium `q = (x₁*, 0, x₁*)`, the fast subsystem with `s = 0` has a double
heteroclinic connection between `(x₁*, 0)` and another equilibrium `b`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2, Proposition 6 and Fig. 8. -/
def HasSingularDoubleHeteroclinic (p : ℝ) : Prop :=
  ∃ b : ℝ × ℝ, (eqX p, 0) ≠ b ∧ fastField 0 p (eqX p) b = 0 ∧
    (∃ γ, IsHeteroclinic 0 p (eqX p) (eqX p, 0) b γ) ∧
    ∃ γ, IsHeteroclinic 0 p (eqX p) b (eqX p, 0) γ

/-- **Proposition 6 of the source.** The full system has a singular double heteroclinic connection
for `s = 0` exactly at `p = p* ≈ -0.246016` and at `p = pStar' ≈ 0.855498`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2, Proposition 6, which states the
connection at `p* ≈ -0.246016`. The converse, the exact values and the second value `pStar'` are
derived here. -/
theorem hasSingularDoubleHeteroclinic_iff (p : ℝ) :
    HasSingularDoubleHeteroclinic p ↔ p = pStar ∨ p = pStar' := by
  constructor
  · rintro ⟨b, hne, hb, ⟨γ, hγ⟩, -⟩
    obtain ⟨hb2, hb1⟩ := (fastField_eq_zero_iff 0 p (eqX p) b).1 hb
    set u := eqX p with hu_def
    have hfu : f u = u - p := by have := g_eqX p; simp only [g] at this; linarith
    have hne1 : u ≠ b.1 := fun h => hne (Prod.ext h hb2.symm)
    have hE := heteroclinic_energy_eq hγ
    have eb : b = (b.1, 0) := Prod.ext rfl hb2
    rw [eb, energy_eq_iff_of_eq, energy_eq_iff_of_eq] at hE
    obtain ⟨hsum, hK⟩ := sum_eq_of_energy_eq hne1 hfu hb1 (by linarith)
    have hu0 : 30 * u - 11 ≠ 0 := by
      intro h
      apply hne1
      linarith
    have hq : (30 * u - 11) * ((30 * u - 11) ^ 2 - 273) = 0 := by
      have : f u = 209 / 3375 := by rw [hfu, hK]
      simp only [f] at this
      linear_combination (-27000 : ℝ) * this
    have hsq : (30 * u - 11) ^ 2 = √273 ^ 2 := by
      rw [sqrt273_sq]; linarith [(mul_eq_zero.1 hq).resolve_left hu0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · right
      have : u = xHetRight := by simp only [xHetRight]; linarith
      rw [← g_eqX p, ← hu_def, this]; rfl
    · left
      have : u = xHetLeft := by simp only [xHetLeft]; linarith
      rw [← g_eqX p, ← hu_def, this]; rfl
  · rintro (rfl | rfl)
    · have hx : eqX pStar = xHetLeft := eqX_g _
      have hK : xHetLeft - pStar = 209 / 3375 := by
        simp only [pStar, g]; rw [f_xHetLeft]; ring
      obtain ⟨hab, -, hb, h1, h2⟩ := double_explicit hK
      rw [HasSingularDoubleHeteroclinic, hx]
      exact ⟨(xHetRight, 0), fun h => hab.ne (congrArg Prod.fst h), hb, h1, h2⟩
    · have hx : eqX pStar' = xHetRight := eqX_g _
      have hK : xHetRight - pStar' = 209 / 3375 := by
        simp only [pStar', g]; rw [f_xHetRight]; ring
      obtain ⟨hab, ha, -, h1, h2⟩ := double_explicit hK
      rw [HasSingularDoubleHeteroclinic, hx]
      exact ⟨(xHetLeft, 0), fun h => hab.ne' (congrArg Prod.fst h), ha, h2, h1⟩

lemma sqrt273_lt : √273 < 16.52271165 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma lt_sqrt273 : 16.52271163 < √273 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem pStar_numerics : |pStar - (-0.246016)| < 1e-6 := by
  rw [pStar_eq, abs_lt]; constructor <;> linarith [sqrt273_lt, lt_sqrt273]

/-! ## The singular homoclinic curve -/

/-- A singular homoclinic orbit for wave speed `s > 0`, as the source builds it: the equilibrium
`q = (x₁*, 0, x₁*)` lies on the left branch `C_l` (`x₁* < x₁,₋`); a front of the fast subsystem in
the plane `y = x₁*` runs from `(x₁*, 0)` to an equilibrium `b` on the right branch `C_r`
(`b > x₁,₊`); and a back of the fast subsystem in a plane `y = y₁` with `x₁* < y₁ < c(x₁,₊)` runs
from an equilibrium on `C_r` to one on `C_l`. The definition records only the fast pieces; the slow
segments along `C_r` and `C_l` that join them are not part of it.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2. -/
def HasSingularHomoclinic (p s : ℝ) : Prop :=
  0 < s ∧ eqX p < xFoldMinus ∧
    (∃ b, xFoldPlus < b ∧ fastField s p (eqX p) (b, 0) = 0 ∧
      ∃ γ, IsHeteroclinic s p (eqX p) (eqX p, 0) (b, 0) γ) ∧
    ∃ y₁ a₁ b₁, eqX p < y₁ ∧ y₁ < c p xFoldPlus ∧ a₁ < xFoldMinus ∧ xFoldPlus < b₁ ∧
      fastField s p y₁ (a₁, 0) = 0 ∧ fastField s p y₁ (b₁, 0) = 0 ∧
      ∃ γ, IsHeteroclinic s p y₁ (b₁, 0) (a₁, 0) γ

/-- `disc u = 81/100 + 11 u / 5 - 3 u²`.

Source: introduced here, for the front speeds of J. Guckenheimer and C. Kuehn, *Homoclinic orbits of
the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2. -/
def disc (u : ℝ) : ℝ := 81 / 100 + 11 / 5 * u - 3 * u ^ 2

/-- `frontSpeedOf u = (√10 / 4)(3u - 11/10 + 3 √(disc u))`.

Source: introduced here, for the curve of fronts in J. Guckenheimer and C. Kuehn, *Homoclinic orbits
of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2,
Fig. 9. -/
def frontSpeedOf (u : ℝ) : ℝ := √10 / 4 * (3 * u - 11 / 10 + 3 * √(disc u))

/-- `frontSpeed p = frontSpeedOf x₁*`, for the equilibrium `x₁*` at the parameter `p`.

Source: introduced here, for the singular homoclinic curve of J. Guckenheimer and C. Kuehn,
*Homoclinic orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009),
arXiv:1201.5901, Section 3.2, Fig. 9. -/
def frontSpeed (p : ℝ) : ℝ := frontSpeedOf (eqX p)

/-- `s* = √910 / 20`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2, Proposition 7, which gives
`s* ≈ 1.50815` from a numerical method. The exact value is derived here. -/
def sStar : ℝ := √910 / 20

lemma fold_relation_minus : 30 * xFoldMinus ^ 2 - 22 * xFoldMinus + 1 = 0 := by
  have := df_eq xFoldMinus
  simp only [sub_self, mul_zero, zero_mul] at this
  simp only [df] at this
  linarith

lemma fold_relation_plus : 30 * xFoldPlus ^ 2 - 22 * xFoldPlus + 1 = 0 := by
  have := df_eq xFoldPlus
  simp only [sub_self, mul_zero] at this
  simp only [df] at this
  linarith

lemma xFold_sum : xFoldMinus + xFoldPlus = 11 / 15 := by
  simp only [xFoldMinus, xFoldPlus]; ring

lemma f_sub_f (x y : ℝ) :
    f y - f x = (y - x) * ((df x + df y) / 2 + (x - y) ^ 2 / 2) := by
  simp only [f, df]; ring

lemma xHet_mul (u : ℝ) :
    (u - xHetLeft) * (u - xHetRight) = u ^ 2 - 11 / 15 * u - 38 / 225 := by
  simp only [xHetLeft, xHetRight]; linear_combination (-1 / 900 : ℝ) * sqrt273_sq

/-- The slow flow `ẏ = (x₁ - y)/s` climbs the right branch below the fold for `p < p₋`, and it
descends the left branch above the equilibrium.

Source: derived here, for the slow segments of the singular homoclinic orbits of J. Guckenheimer and
C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the singular limit*, DCDS-S 2 (2009),
arXiv:1201.5901, Section 3.2. -/
theorem slow_flow_directions {p x : ℝ} :
    (p < pMinus → xFoldPlus < x → c p x < x) ∧
      (x < xFoldMinus → eqX p < c p x → x < c p x) := by
  constructor
  · intro hp hx
    have hm := xFoldMinus_mem
    have hpl := xFoldPlus_mem
    have hpm : pMinus < 1 / 10 := by
      rw [pMinus_eq]; linarith [lt_sqrt91]
    have hfx : f x ≤ f xFoldPlus := by
      have := f_sub_f xFoldPlus x
      have hmid : df ((xFoldPlus + x) / 2) ≤ 0 := by
        rw [df_eq]
        have : xFoldPlus ≤ (xFoldPlus + x) / 2 := by linarith
        nlinarith [xFoldMinus_lt_xFoldPlus]
      have hid : (df xFoldPlus + df x) / 2 + (xFoldPlus - x) ^ 2 / 2 =
          df ((xFoldPlus + x) / 2) - (xFoldPlus - x) ^ 2 / 4 := by simp only [df]; ring
      rw [hid] at this
      have h0 : 0 ≤ x - xFoldPlus := by linarith
      nlinarith [sq_nonneg (xFoldPlus - x)]
    have hfp : f xFoldPlus < 1 / 5 := by
      simp only [f]
      have h1 : 0 < 1 - xFoldPlus := by linarith
      have h2 : 0 < xFoldPlus - 1 / 10 := by linarith
      have : xFoldPlus * (1 - xFoldPlus) < 7 / 10 * (1 / 3) := by nlinarith
      nlinarith
    simp only [c]; linarith
  · intro hx hq
    have hu : eqX p - f (eqX p) = p := g_eqX p
    by_contra hxc
    push Not at hxc
    -- `c` is decreasing on the left branch, so `x < eqX p`
    have hxu : x < eqX p := by
      by_contra hxu
      push Not at hxu
      have hle : eqX p ≤ x := hxu
      have := f_sub_f (eqX p) x
      have hmid : df ((eqX p + x) / 2) ≤ 0 := by
        rw [df_eq]
        have : (eqX p + x) / 2 ≤ xFoldMinus := by linarith
        nlinarith [xFoldMinus_lt_xFoldPlus]
      have hid : (df (eqX p) + df x) / 2 + (eqX p - x) ^ 2 / 2 =
          df ((eqX p + x) / 2) - (eqX p - x) ^ 2 / 4 := by simp only [df]; ring
      rw [hid] at this
      have : f x - f (eqX p) ≤ 0 := by
        rw [this]; nlinarith [sq_nonneg (eqX p - x)]
      simp only [c] at hq; linarith
    simp only [c] at hq hxc
    linarith

lemma hasSingularHomoclinic_bounds {p s : ℝ} (h : HasSingularHomoclinic p s) :
    pStar < p ∧ p < pMinus := by
  obtain ⟨hs, hu, ⟨b, hb, hbeq, γ, hγ⟩, -⟩ := h
  set u := eqX p with hu_def
  have hm := xFoldMinus_mem
  have hpl := xFoldPlus_mem
  refine ⟨?_, eqX_strictMono.lt_iff_lt.1 (hu.trans_eq eqX_pMinus.symm)⟩
  obtain ⟨-, hb1⟩ := (fastField_eq_zero_iff s p u (b, 0)).1 hbeq
  have hfu : f u = u - p := by have := g_eqX p; simp only [g] at this; linarith
  have hub : u < b := by linarith
  have hne : ((u, 0) : ℝ × ℝ) ≠ (b, 0) := fun h => hub.ne (congrArg Prod.fst h)
  have hE := heteroclinic_energy_lt hs hne hγ
  rw [energy_eq_iff_of_eq, energy_eq_iff_of_eq] at hE
  have hid := energy_roots hfu hb1
  have hpos : 0 < ((u + b) / 2 - (11 / 10 - u - b)) * (b - u) ^ 3 := by linarith
  have hc : 0 < (u + b) / 2 - (11 / 10 - u - b) :=
    pos_of_mul_pos_left hpos (by positivity)
  have hP : (u - b) * (10 * u ^ 2 + 10 * u * b - 11 * u + 10 * b ^ 2 - 11 * b + 1) = 0 := by
    have h1 := hfu
    have h2 := hb1
    simp only [f] at h1 h2
    linear_combination (-10 : ℝ) * h1 + 10 * h2
  have hP1 := (mul_eq_zero.1 hP).resolve_left (sub_ne_zero.2 hub.ne)
  have hq : u ^ 2 - 11 / 15 * u - 38 / 225 < 0 := by
    have hkey : u ^ 2 - 11 / 15 * u - 38 / 225 =
        (11 / 30 - b) * (u + b - 11 / 15) +
          (10 * u ^ 2 + 10 * u * b - 11 * u + 10 * b ^ 2 - 11 * b + 1) / 10 := by ring
    rw [hkey, hP1]
    have : 0 < u + b - 11 / 15 := by linarith
    have : 11 / 30 - b < 0 := by linarith
    nlinarith
  rw [← xHet_mul] at hq
  have hR : u < xHetRight := by
    simp only [xHetRight]; linarith [lt_sqrt273]
  have hL : xHetLeft < u := by
    by_contra hL; push Not at hL
    nlinarith
  rw [← g_eqX p]
  exact g_strictMono hL

lemma exists_back_level {p s m : ℝ} (hm1 : xFoldMinus < m) (hm2 : m < 11 / 30)
    (hs : s = √10 / 2 * (11 / 10 - 3 * m)) :
    ∃ y₁ a₁ b₁, f m + p < y₁ ∧ y₁ < c p xFoldPlus ∧ a₁ < xFoldMinus ∧ xFoldPlus < b₁ ∧
      fastField s p y₁ (a₁, 0) = 0 ∧ fastField s p y₁ (b₁, 0) = 0 ∧
      ∃ γ, IsHeteroclinic s p y₁ (b₁, 0) (a₁, 0) γ := by
  have hm := xFoldMinus_mem
  have hpl := xFoldPlus_mem
  have hsum := xFold_sum
  have hfr := fold_relation_minus
  have hfr' := fold_relation_plus
  set m₁ := 11 / 15 - m with hm₁_def
  have hm₁lo : 11 / 30 < m₁ := by simp only [m₁]; linarith
  have hm₁hi : m₁ < xFoldPlus := by simp only [m₁]; linarith
  have hr1 : 0 < 11 / 10 - m₁ - 2 * xFoldMinus := by linarith
  have hD1 : (11 / 10 - m₁ - 2 * xFoldMinus) ^ 2 < disc m₁ := by
    have hid : disc m₁ - (11 / 10 - m₁ - 2 * xFoldMinus) ^ 2 =
        4 * ((m₁ - xFoldMinus) * ((11 / 10 - 2 * xFoldMinus) - m₁)) := by
      simp only [disc]; linear_combination (-2 / 5 : ℝ) * hfr
    have hA : 0 < m₁ - xFoldMinus := by linarith
    have hB : 0 < (11 / 10 - 2 * xFoldMinus) - m₁ := by linarith
    have := mul_pos hA hB
    linarith
  have hD2 : (2 * xFoldPlus - 11 / 10 + m₁) ^ 2 < disc m₁ := by
    have hid : disc m₁ - (2 * xFoldPlus - 11 / 10 + m₁) ^ 2 =
        4 * ((xFoldPlus - m₁) * (m₁ - (11 / 10 - 2 * xFoldPlus))) := by
      simp only [disc]; linear_combination (-2 / 5 : ℝ) * hfr'
    have hA : 0 < xFoldPlus - m₁ := by linarith
    have hB : 0 < m₁ - (11 / 10 - 2 * xFoldPlus) := by linarith
    have := mul_pos hA hB
    linarith
  set w₁ := √(disc m₁) with hw₁_def
  have hw₁2 : w₁ ^ 2 = disc m₁ := Real.sq_sqrt ((sq_nonneg _).trans hD1.le)
  have hw₁0 : 0 ≤ w₁ := Real.sqrt_nonneg _
  have hw₁a : 11 / 10 - m₁ - 2 * xFoldMinus < w₁ :=
    lt_of_pow_lt_pow_left₀ 2 hw₁0 (by rw [hw₁2]; exact hD1)
  have hw₁b : 2 * xFoldPlus - 11 / 10 + m₁ < w₁ :=
    lt_of_pow_lt_pow_left₀ 2 hw₁0 (by rw [hw₁2]; exact hD2)
  set a₁ := (11 / 10 - m₁ - w₁) / 2 with ha₁_def
  set b₁ := (11 / 10 - m₁ + w₁) / 2 with hb₁_def
  set y₁ := f m₁ + p with hy₁_def
  have g1 : a₁ + m₁ + b₁ = 11 / 10 := by simp only [a₁, b₁]; ring
  have g2 : a₁ * m₁ + a₁ * b₁ + m₁ * b₁ = 1 / 10 := by
    simp only [a₁, b₁]; simp only [disc] at hw₁2; linear_combination (-1 / 4 : ℝ) * hw₁2
  have g3 : y₁ - p = -(a₁ * m₁ * b₁) := by
    simp only [y₁, a₁, b₁, f]; simp only [disc] at hw₁2
    linear_combination (-m₁ / 4 : ℝ) * hw₁2
  have hab₁ : a₁ < b₁ := by simp only [a₁, b₁]; linarith
  have hdfm : 0 < df m := (df_pos_iff m).2 ⟨hm1, by linarith⟩
  have hdfm₁ : 0 < df m₁ := (df_pos_iff m₁).2 ⟨by linarith, hm₁hi⟩
  refine ⟨y₁, a₁, b₁, ?_, ?_, ?_, ?_, ?_, ?_, exists_back hab₁ g1 g2 g3 ?_⟩
  · have := f_sub_f m m₁
    have hpos : 0 < (m₁ - m) * ((df m + df m₁) / 2 + (m - m₁) ^ 2 / 2) := by
      have : 0 < m₁ - m := by linarith
      positivity
    simp only [y₁]; linarith
  · have := f_sub_f m₁ xFoldPlus
    have hd : df xFoldPlus = 0 := by rw [df_eq]; ring
    have hpos : 0 < (xFoldPlus - m₁) *
        ((df m₁ + df xFoldPlus) / 2 + (m₁ - xFoldPlus) ^ 2 / 2) := by
      rw [hd]
      have : 0 < xFoldPlus - m₁ := by linarith
      positivity
    simp only [y₁, c]; linarith
  · simp only [a₁]; linarith
  · simp only [b₁]; linarith
  · rw [fastField_eq_zero_iff]
    exact ⟨rfl, by have := neg_f_add_eq g1 g2 g3 a₁; simp at this; linarith⟩
  · rw [fastField_eq_zero_iff]
    exact ⟨rfl, by have := neg_f_add_eq g1 g2 g3 b₁; simp at this; linarith⟩
  · rw [hs]; simp only [a₁, b₁, m₁]; ring

lemma hasSingularHomoclinic_frontSpeed {p : ℝ} (h1 : pStar < p) (h2 : p < pMinus) :
    HasSingularHomoclinic p (frontSpeed p) := by
  set u := eqX p with hu_def
  have hL : xHetLeft < u := by rw [← eqX_g xHetLeft]; exact eqX_strictMono h1
  have hu : u < xFoldMinus := by rw [← eqX_pMinus]; exact eqX_strictMono h2
  have hm := xFoldMinus_mem
  have hLlow : -0.18410 < xHetLeft := by simp only [xHetLeft]; linarith [sqrt273_lt]
  have hfu : f u = u - p := by have := g_eqX p; simp only [g] at this; linarith
  set w := √(disc u) with hw_def
  have hD : 3 / 10 < disc u := by
    have hA : 0 < u + 0.1845 := by linarith
    have hB : 0 < 1 / 20 - u := by linarith
    have := mul_pos hA hB
    simp only [disc]; nlinarith
  have hw2 : w ^ 2 = disc u := Real.sq_sqrt (by linarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw54 : 54 / 100 < w :=
    lt_of_pow_lt_pow_left₀ 2 hw0 (by rw [hw2]; norm_num; linarith)
  set m := (11 / 10 - u - w) / 2 with hm_def
  set b := (11 / 10 - u + w) / 2 with hb_def
  have e1 : u + m + b = 11 / 10 := by simp only [m, b]; ring
  have e2 : u * m + u * b + m * b = 1 / 10 := by
    simp only [m, b]; simp only [disc] at hw2; linear_combination (-1 / 4 : ℝ) * hw2
  have e3 : u - p = -(u * m * b) := by
    rw [← hfu]; simp only [m, b, f]; simp only [disc] at hw2
    linear_combination (-u / 4 : ℝ) * hw2
  have hq : (11 / 30 - u) ^ 2 < disc u := by
    have hR : u < xHetRight := by simp only [xHetRight]; linarith [lt_sqrt273]
    have hA : 0 < u - xHetLeft := by linarith
    have hB : 0 < xHetRight - u := by linarith
    have hmul := mul_pos hA hB
    have hx := xHet_mul u
    simp only [disc]; nlinarith
  have hw11 : 11 / 30 - u < w := lt_of_pow_lt_pow_left₀ 2 hw0 (by rw [hw2]; exact hq)
  have hspeed : frontSpeed p = √10 / 2 * (u + b - 2 * m) := by
    simp only [frontSpeed, frontSpeedOf, ← hu_def, ← hw_def, m, b]; ring
  have hs : 0 < frontSpeed p := by
    rw [hspeed]
    have : 0 < u + b - 2 * m := by simp only [m, b]; linarith
    positivity
  have hub : u < b := by simp only [b]; linarith
  have hbplus : xFoldPlus < b := by
    simp only [b, xFoldPlus]; linarith [sqrt91_lt]
  have hmlt : m < 11 / 30 := by simp only [m]; linarith
  have hmgt : xFoldMinus < m := by
    have hfr := fold_relation_minus
    have hrhs : 0 < 11 / 10 - u - 2 * xFoldMinus := by linarith
    have hsq : disc u < (11 / 10 - u - 2 * xFoldMinus) ^ 2 := by
      have hid : (11 / 10 - u - 2 * xFoldMinus) ^ 2 - disc u =
          4 * ((xFoldMinus - u) * ((11 / 10 - 2 * xFoldMinus) - u)) := by
        simp only [disc]; linear_combination (2 / 5 : ℝ) * hfr
      have hA : 0 < xFoldMinus - u := by linarith
      have hB : 0 < (11 / 10 - 2 * xFoldMinus) - u := by linarith
      have := mul_pos hA hB
      linarith
    have : w < 11 / 10 - u - 2 * xFoldMinus :=
      lt_of_pow_lt_pow_left₀ 2 hrhs.le (by rw [hw2]; exact hsq)
    simp only [m]; linarith
  have hfm : f m = u - p := by
    have := neg_f_add_eq e1 e2 e3 m; simp at this; linarith
  have hfb : f b = u - p := by
    have := neg_f_add_eq e1 e2 e3 b; simp at this; linarith
  obtain ⟨y₁, a₁, b₁, hy₁, hy₁', ha₁, hb₁, hfa, hfb₁, hback⟩ :=
    exists_back_level (p := p) (s := frontSpeed p) hmgt hmlt
      (by rw [hspeed]; simp only [m, b]; ring)
  refine ⟨hs, hu, ⟨b, hbplus, ?_, exists_front hub e1 e2 e3 hspeed⟩,
    y₁, a₁, b₁, by linarith, hy₁', ha₁, hb₁, hfa, hfb₁, hback⟩
  rw [fastField_eq_zero_iff]; exact ⟨rfl, hfb⟩

lemma continuous_frontSpeedOf : Continuous frontSpeedOf := by
  unfold frontSpeedOf disc; fun_prop

lemma frontSpeedOf_xFoldMinus : frontSpeedOf xFoldMinus = sStar := by
  have hfr := fold_relation_minus
  have hd : disc xFoldMinus = 91 / 100 := by simp only [disc]; linarith
  have hs : √(91 / 100 : ℝ) = √91 / 10 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 100)]
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h910 : √910 = √10 * √91 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  simp only [frontSpeedOf]
  rw [hd, hs]
  simp only [sStar, h910, xFoldMinus]
  ring

lemma frontSpeedOf_xHetLeft : frontSpeedOf xHetLeft = 0 := by
  have hq := xHet_mul xHetLeft
  simp only [sub_self, zero_mul] at hq
  have hd : disc xHetLeft = 91 / 300 := by simp only [disc]; linarith
  have hs : √(91 / 300 : ℝ) = √273 / 30 := by
    rw [show (91 / 300 : ℝ) = 273 / 30 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  simp only [frontSpeedOf]
  rw [hd, hs]
  simp only [xHetLeft]
  ring

/-- **Proposition 7 of the source.** The singular homoclinic curve for positive wave speed ends at
`p = p₋`, `s = s*` on the right and at `p = p*`, `s = 0` on the left.

In order: every singular homoclinic orbit has `p* < p < p₋`; for each such `p` there is one with the
explicit speed `frontSpeed p`; and `frontSpeed p` tends to `s* = √910 / 20` as `p → p₋` from below
and to `0` as `p → p*` from above.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2, Proposition 7, which computes the
curve and its end points numerically. The explicit speed and its limits are derived here. -/
theorem singularHomoclinic_ends :
    (∀ p s, HasSingularHomoclinic p s → pStar < p ∧ p < pMinus) ∧
    (∀ p, pStar < p → p < pMinus → HasSingularHomoclinic p (frontSpeed p)) ∧
    Tendsto frontSpeed (𝓝[<] pMinus) (𝓝 sStar) ∧
    Tendsto frontSpeed (𝓝[>] pStar) (𝓝 0) := by
  have hc : Continuous frontSpeed := continuous_frontSpeedOf.comp continuous_eqX
  refine ⟨fun _ _ h => hasSingularHomoclinic_bounds h,
    fun _ h1 h2 => hasSingularHomoclinic_frontSpeed h1 h2, ?_, ?_⟩
  · have : frontSpeed pMinus = sStar := by
      simp only [frontSpeed, eqX_pMinus, frontSpeedOf_xFoldMinus]
    rw [← this]
    exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  · have : frontSpeed pStar = 0 := by
      simp only [frontSpeed, pStar, eqX_g, frontSpeedOf_xHetLeft]
    rw [← this]
    exact (hc.tendsto _).mono_left nhdsWithin_le_nhds

/-- `|s* - 1.50831| < 10⁻⁵` and `|s* - 1.50815| < 2 · 10⁻⁴`.

Source: J. Guckenheimer and C. Kuehn, *Homoclinic orbits of the FitzHugh-Nagumo equation: the
singular limit*, DCDS-S 2 (2009), arXiv:1201.5901, Section 3.2, Proposition 7 (`s* ≈ 1.50815`). -/
theorem sStar_numerics : |sStar - 1.50831| < 1e-5 ∧ |sStar - 1.50815| < 2e-4 := by
  have h1 : √910 < 30.1662063 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : 30.1662062 < √910 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  simp only [sStar]
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

end Domains.Biology.Neuroscience.FitzHughNagumoSingularLimit
