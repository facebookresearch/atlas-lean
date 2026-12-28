/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.HarmonicDecay
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Height factors of bounded separated harmonic modes in a half-strip

On the half-strip `0 < x < L`, `y > 0` of the plane `EuclideanSpace ℝ (Fin 2)`, a bounded harmonic
function of the separated form `u (x, y) = X x * Y y`, whose transverse factor `X` solves
`-X'' = λ X` with `λ ≥ 0` and does not vanish at some `x₀`, has height factor
`Y y = A * exp (-(√λ * y))`; for `λ = 0` this is a constant.

Harmonicity is main's `MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn`: twice
continuously differentiable with vanishing sum of the pure second derivatives along the
coordinate directions. Restricting `u` to the vertical line `x = x₀` gives `Y'' = λ Y`.
The two second derivatives are computed with main's
`MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.iteratedFDeriv_two_apply_eq_deriv_deriv`.
The equation is solved among bounded functions on `(0, ∞)` by
`exists_eq_mul_exp_neg_sqrt_mul_of_bounded`, through the first integrals
`(φ' ± √λ φ) e^{∓√λ y}`, which are constant by Mathlib's `IsOpen.is_const_of_deriv_eq_zero`.
Main's `MathlibExt.Biology.Biophysics.MembraneCable.IsSteadyState.eq_exp_of_bounded` and
`Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance.eq_diffusePotential_of_bounded` are
related, narrower results: bounded solutions of the same kind of equation on `[0, ∞)` in two
models, with a positive constant. The private lemmas `linear_ode` and
`exp_growing_coeff_eq_zero` of `PhyslibExt/CondensedMatter/ExponentialMagneticScreening.lean`
carry out the same step for a positive constant but cannot be imported, and Mathlib's
`ContDiffAt.deriv_fderiv_add_smul` is the order-`n` form of the second-derivative identity.
-/

open Set Filter Topology Real

@[expose] public section

namespace MathlibExt.Analysis.PDE.HalfStripHeightFactor

/-- **Bounded solutions of $\varphi'' = \lambda \varphi$ on the positive half-line.** Let
$\lambda \ge 0$ and $M$ be real numbers, and let $\varphi$ be a real function that is twice
continuously differentiable on $(0, \infty)$, with $\varphi''(y) = \lambda \varphi(y)$ and
$|\varphi(y)| \le M$ for every $y > 0$, where $\varphi''$ is the derivative of the derivative of
$\varphi$. Then there is a real number $A$ with $\varphi(y) = A e^{-\sqrt{\lambda}\, y}$ for every
$y > 0$; for $\lambda = 0$ this says that $\varphi$ is constant on $(0, \infty)$.

Source: derived here. -/
theorem exists_eq_mul_exp_neg_sqrt_mul_of_bounded {lam M : ℝ} (hlam : 0 ≤ lam) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0)) (hode : ∀ y, 0 < y → deriv (deriv φ) y = lam * φ y)
    (hbdd : ∀ y, 0 < y → |φ y| ≤ M) :
    ∃ A, ∀ y, 0 < y → φ y = A * exp (-(√lam * y)) := by
  set μ := √lam with hμdef
  have hμ : 0 ≤ μ := Real.sqrt_nonneg _
  have hμμ : μ * μ = lam := Real.mul_self_sqrt hlam
  have hd1 : DifferentiableOn ℝ φ (Ioi 0) := hφ.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (deriv φ) (Ioi 0) :=
    (hφ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hφ' : ∀ y, 0 < y → HasDerivAt φ (deriv φ y) y := fun y hy =>
    ((hd1 y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
  have hφ'' : ∀ y, 0 < y → HasDerivAt (deriv φ) (lam * φ y) y := fun y hy => by
    rw [← hode y hy]
    exact ((hd2 y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
  -- First integrals: `(φ' + s φ) e^{-s y}` is constant for `s = ±μ`.
  have hconst : ∀ s : ℝ, s * s = lam → ∀ y, 0 < y →
      (deriv φ y + s * φ y) * exp (-(s * y)) = (deriv φ 1 + s * φ 1) * exp (-(s * 1)) := by
    intro s hs y hy
    have hh : ∀ t, 0 < t → HasDerivAt (fun t => (deriv φ t + s * φ t) * exp (-(s * t))) 0 t := by
      intro t ht
      have h := ((hφ'' t ht).add ((hφ' t ht).const_mul s)).mul
        (((hasDerivAt_id t).const_mul s).neg.exp)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)).congr_deriv ?_
      simp only [Pi.add_apply, Pi.neg_apply, id, mul_one]
      rw [← hs]
      ring
    exact IsOpen.is_const_of_deriv_eq_zero (isOpen_Ioi (a := (0 : ℝ)))
      (isPreconnected_Ioi (a := (0 : ℝ)))
      (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hh t ht).deriv) hy (Set.mem_Ioi.mpr one_pos)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd 1 one_pos)
  rcases hμ.eq_or_lt with hμ0 | hμpos
  · -- `λ = 0`: `φ'` is constant, so `φ` is affine; boundedness forces it to be constant.
    have hlam0 : lam = 0 := by rw [← hμμ, ← hμ0, mul_zero]
    set C := deriv φ 1 with hC
    have hφ'C : ∀ y, 0 < y → deriv φ y = C := fun y hy => by
      have := hconst 0 (by rw [mul_zero, hlam0]) y hy
      simpa using this
    have haff : ∀ y, 0 < y → φ y - C * y = φ 1 - C * 1 := by
      intro y hy
      have hh : ∀ t, 0 < t → HasDerivAt (fun t => φ t - C * t) 0 t := by
        intro t ht
        have h := (hφ' t ht).sub ((hasDerivAt_id t).const_mul C)
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)).congr_deriv ?_
        rw [hφ'C t ht]
        simp
      exact IsOpen.is_const_of_deriv_eq_zero (isOpen_Ioi (a := (0 : ℝ)))
        (isPreconnected_Ioi (a := (0 : ℝ)))
        (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hh t ht).deriv) hy (Set.mem_Ioi.mpr one_pos)
    have hC0 : C = 0 := by
      by_contra hCne
      have hCpos : 0 < |C| := abs_pos.mpr hCne
      set y := (2 * M + |φ 1| + |C| + 1) / |C| + 1 with hy
      have hy0 : 0 < y := by positivity
      have h1 := haff y hy0
      have h2 := hbdd y hy0
      have h3 : |C| * y = |C * y| := by rw [abs_mul, abs_of_pos hy0]
      have h4 : |C * y| ≤ |φ y| + |φ 1| + |C| := by
        have : C * y = φ y - (φ 1 - C * 1) := by linarith
        rw [this]
        calc |φ y - (φ 1 - C * 1)| ≤ |φ y| + |φ 1 - C * 1| := abs_sub _ _
          _ ≤ |φ y| + (|φ 1| + |C|) := by
              gcongr
              calc |φ 1 - C * 1| ≤ |φ 1| + |C * 1| := abs_sub _ _
                _ = |φ 1| + |C| := by rw [mul_one]
          _ = |φ y| + |φ 1| + |C| := by ring
      have h5 : |C| * y = 2 * M + |φ 1| + |C| + 1 + |C| := by
        rw [hy, mul_add, mul_div_cancel₀ _ hCpos.ne', mul_one]
      linarith
    refine ⟨φ 1, fun y hy => ?_⟩
    have := haff y hy
    rw [hC0, zero_mul, zero_mul, sub_zero, sub_zero] at this
    rw [this, ← hμ0, zero_mul, neg_zero, exp_zero, mul_one]
  · -- `λ > 0`: `φ = (C e^{μy} - D e^{-μy}) / (2μ)`; boundedness forces `C = 0`.
    set C := (deriv φ 1 + μ * φ 1) * exp (-(μ * 1)) with hC
    set Dc := (deriv φ 1 + -μ * φ 1) * exp (-(-μ * 1)) with hD
    have hp : ∀ y, 0 < y → deriv φ y + μ * φ y = C * exp (μ * y) := fun y hy => by
      have := hconst μ hμμ y hy
      rw [← hC] at this
      rw [← this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have hq : ∀ y, 0 < y → deriv φ y + -μ * φ y = Dc * exp (-(μ * y)) := fun y hy => by
      have := hconst (-μ) (by rw [neg_mul_neg, hμμ]) y hy
      rw [← hD] at this
      rw [← this, mul_assoc, ← exp_add, show -(-μ * y) + -(μ * y) = (0 : ℝ) by ring, exp_zero,
        mul_one]
    have hφeq : ∀ y, 0 < y → 2 * μ * φ y = C * exp (μ * y) - Dc * exp (-(μ * y)) := fun y hy => by
      have := hp y hy; have := hq y hy; linarith
    clear_value C Dc
    have hC0 : C = 0 := by
      by_contra hCne
      have hCpos : 0 < |C| := abs_pos.mpr hCne
      set y := (2 * μ * M + |Dc| + 1) / (|C| * μ) + 1 with hy
      have hy0 : 0 < y := by positivity
      have h2 := hbdd y hy0
      have hexp1 : exp (-(μ * y)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      have hexp2 : 1 + μ * y ≤ exp (μ * y) := by linarith [add_one_le_exp (μ * y)]
      have heq : C * exp (μ * y) = 2 * μ * φ y + Dc * exp (-(μ * y)) := by
        linarith [hφeq y hy0]
      have ha : |2 * μ * φ y| ≤ 2 * μ * M := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * μ)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hb : |Dc * exp (-(μ * y))| ≤ |Dc| := by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) hexp1
      have h3 : |C| * exp (μ * y) ≤ 2 * μ * M + |Dc| :=
        calc |C| * exp (μ * y) = |C * exp (μ * y)| := by
              rw [abs_mul C (exp (μ * y)), abs_of_pos (exp_pos (μ * y))]
          _ = |2 * μ * φ y + Dc * exp (-(μ * y))| := by rw [heq]
          _ ≤ |2 * μ * φ y| + |Dc * exp (-(μ * y))| := abs_add_le _ _
          _ ≤ 2 * μ * M + |Dc| := add_le_add ha hb
      have h4 : |C| * (1 + μ * y) ≤ |C| * exp (μ * y) :=
        mul_le_mul_of_nonneg_left hexp2 (abs_nonneg _)
      have h5 : |C| * (μ * y) = 2 * μ * M + |Dc| + 1 + |C| * μ := by
        rw [hy]
        field_simp
      have h6 : |C| * (1 + μ * y) = |C| + |C| * (μ * y) := by ring
      have h7 : 0 < |C| * μ := mul_pos hCpos hμpos
      linarith
    refine ⟨-Dc / (2 * μ), fun y hy => ?_⟩
    have h := hφeq y hy
    rw [hC0, zero_mul, zero_sub] at h
    field_simp
    linarith

/-- **Height factors for bounded separated half-strip modes.** Let $\lambda \ge 0$, $L$ and $M$ be
real numbers. Let $X$ be a real function that is differentiable on $(0, L)$ and whose derivative
$X'$ has derivative $-\lambda X(x)$ at every $x \in (0, L)$, so that $-X'' = \lambda X$ there, and
suppose that $X(x_0) \ne 0$ for some $x_0 \in (0, L)$. Let $u$ be a real function on the plane
that is harmonic on the half-strip $D = \{(x, y) : 0 < x < L,\ y > 0\}$: twice continuously
differentiable on $D$ with $u_{xx} + u_{yy} = 0$ there. Suppose that $u(x, y) = X(x) Y(y)$ and
$|u(x, y)| \le M$ for every $(x, y) \in D$. Then for every $y > 0$:

1. if $\lambda > 0$, then $Y(y) = A e^{-\sqrt{\lambda}\, y}$ for a real number $A$ not depending on
   $y$;
2. if $\lambda = 0$, then $Y(y) = A$ for a real number $A$ not depending on $y$.

The page also imposes the side conditions $(\alpha_0 u_x - \alpha u)(0, y) = 0$ and
$(\beta_0 u_x + \beta u)(L, y) = 0$, with nonzero real coefficient pairs, on $u$ and the matching
endpoint conditions on $X$ and $X'$. They are not needed and are dropped here, so the theorem is
more general; the existence of $x_0$ gives $L > 0$. At a zero eigenvalue the height factor is
constant whatever the eigenfunction $X$ is (it need not be constant).

Source: [V. Ivrii, *Partial Differential Equations* (Section 6.2.3, (6.2.18)–(6.2.23),
pp. 215–216, and Remark 6.2.2(a), p. 216; the separated side conditions use the convention of
(6.2.2), p. 213)][ivrii2021pde] (not read; unverified). -/
theorem height_factor_of_bounded_separated_mode {L lam M : ℝ} (hlam : 0 ≤ lam)
    {X Y : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hXd : DifferentiableOn ℝ X (Ioo 0 L))
    (hX'' : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv X) (-(lam * X x)) x)
    (hX0 : ∃ x₀ ∈ Ioo 0 L, X x₀ ≠ 0)
    (hu : MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn
      {p | 0 < p 0 ∧ p 0 < L ∧ 0 < p 1} u)
    (hsep : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → p 0 < L → 0 < p 1 →
      u p = X (p 0) * Y (p 1))
    (hbdd : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → p 0 < L → 0 < p 1 → |u p| ≤ M) :
    (0 < lam → ∃ A, ∀ y, 0 < y → Y y = A * exp (-(√lam * y))) ∧
      (lam = 0 → ∃ A, ∀ y, 0 < y → Y y = A) := by
  obtain ⟨x₀, ⟨hx0, hxL⟩, hX0⟩ := hX0
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := by fun_prop
  have hDo : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < L ∧ 0 < p 1} :=
    (isOpen_lt continuous_const hc0).and
      ((isOpen_lt hc0 continuous_const).and (isOpen_lt continuous_const hc1))
  set e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he0
  set e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he1
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => x₀ • e0 + s • e1 with hℓ
  have hℓ0 : ∀ s, ℓ s 0 = x₀ := by intro s; simp [ℓ, e0, e1]
  have hℓ1 : ∀ s, ℓ s 1 = s := by intro s; simp [ℓ, e0, e1]
  have hℓadd : ∀ s t, ℓ s + t • e1 = ℓ (s + t) := by
    intro s t; simp only [ℓ, add_smul]; abel
  have hℓD : ∀ s, 0 < s → ℓ s ∈ {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < L ∧ 0 < p 1} :=
    fun s hs => ⟨by rw [hℓ0]; exact hx0, by rw [hℓ0]; exact hxL, by rw [hℓ1]; exact hs⟩
  set φ : ℝ → ℝ := fun s => u (ℓ s) with hφ
  have hφC : ContDiffOn ℝ 2 φ (Ioi 0) :=
    hu.1.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
      (fun s hs => hℓD s hs)
  have hφXY : ∀ s, 0 < s → φ s = X x₀ * Y s := fun s hs => by
    simp only [φ]
    rw [hsep _ (by rw [hℓ0]; exact hx0) (by rw [hℓ0]; exact hxL) (by rw [hℓ1]; exact hs), hℓ0,
      hℓ1]
  have hd1 : DifferentiableOn ℝ φ (Ioi 0) := hφC.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (deriv φ) (Ioi 0) :=
    (hφC.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hode : ∀ y, 0 < y → deriv (deriv φ) y = lam * φ y := by
    intro y hy
    have hpD := hℓD y hy
    have hCA : ContDiffAt ℝ 2 u (ℓ y) := (hu.1 _ hpD).contDiffAt (hDo.mem_nhds hpD)
    have hT1 : iteratedFDeriv ℝ 2 u (ℓ y) ![e1, e1] = deriv (deriv φ) y := by
      rw [LaplaceMaximumPrinciple.iteratedFDeriv_two_apply_eq_deriv_deriv hCA]
      have hev : (deriv fun t : ℝ => u (ℓ y + t • e1)) =ᶠ[𝓝 0] fun t => deriv φ (y + t) := by
        have hI : Ioi (-y) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by linarith)
        filter_upwards [hI] with t ht
        have ht' : 0 < y + t := by have := ht.out; linarith
        have h := ((hd1 _ ht').differentiableAt (isOpen_Ioi.mem_nhds ht')).hasDerivAt
        refine ((h.comp_const_add y t).congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_)).deriv
        simp only [φ]
        rw [hℓadd]
      rw [hev.deriv_eq]
      have h : HasDerivAt (deriv φ) (deriv (deriv φ) y) (y + 0) := by
        rw [add_zero]
        exact ((hd2 _ hy).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
      exact (h.comp_const_add y 0).deriv
    have hT0 : iteratedFDeriv ℝ 2 u (ℓ y) ![e0, e0] = -(lam * X x₀) * Y y := by
      rw [LaplaceMaximumPrinciple.iteratedFDeriv_two_apply_eq_deriv_deriv hCA]
      have hev : (deriv fun t : ℝ => u (ℓ y + t • e0)) =ᶠ[𝓝 0]
          fun t => deriv X (x₀ + t) * Y y := by
        have hI : Ioo (-x₀) (L - x₀) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hI] with t ht
        have ht' : x₀ + t ∈ Ioo 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hXt := ((hXd _ ht').differentiableAt (isOpen_Ioo.mem_nhds ht')).hasDerivAt
        refine (((hXt.comp_const_add x₀ t).mul_const (Y y)).congr_of_eventuallyEq ?_).deriv
        have hev2 : Ioo (-x₀) (L - x₀) ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
        filter_upwards [hev2] with s hs
        have hs0 : (ℓ y + s • e0) 0 = x₀ + s := by simp [ℓ, e0, e1]
        have hs1 : (ℓ y + s • e0) 1 = y := by simp [ℓ, e0, e1]
        rw [hsep _ (by rw [hs0]; linarith [hs.1]) (by rw [hs0]; linarith [hs.2])
          (by rw [hs1]; exact hy), hs0, hs1]
      rw [hev.deriv_eq]
      have h : HasDerivAt (deriv X) (-(lam * X x₀)) (x₀ + 0) := by
        rw [add_zero]
        exact hX'' x₀ ⟨hx0, hxL⟩
      exact ((h.comp_const_add x₀ 0).mul_const (Y y)).deriv
    have hsum := hu.2 _ hpD
    rw [Fin.sum_univ_two] at hsum
    change iteratedFDeriv ℝ 2 u (ℓ y) ![e0, e0] + iteratedFDeriv ℝ 2 u (ℓ y) ![e1, e1] = 0
      at hsum
    rw [hT0, hT1] at hsum
    rw [hφXY y hy]
    linarith
  have hbddφ : ∀ y, 0 < y → |φ y| ≤ M := fun y hy =>
    hbdd _ (by rw [hℓ0]; exact hx0) (by rw [hℓ0]; exact hxL) (by rw [hℓ1]; exact hy)
  obtain ⟨A, hA⟩ := exists_eq_mul_exp_neg_sqrt_mul_of_bounded hlam hφC hode hbddφ
  have hY : ∀ y, 0 < y → Y y = A / X x₀ * exp (-(√lam * y)) := fun y hy => by
    have h := hA y hy
    rw [hφXY y hy] at h
    field_simp
    linarith
  refine ⟨fun _ => ⟨A / X x₀, hY⟩, fun h0 => ⟨A / X x₀, fun y hy => ?_⟩⟩
  rw [hY y hy, h0, Real.sqrt_zero, zero_mul, neg_zero, exp_zero, mul_one]

end MathlibExt.Analysis.PDE.HalfStripHeightFactor
