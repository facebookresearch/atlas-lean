/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import MathlibExt.NumberTheory.LSeries.ZeroCounts
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Reflection of zeros of primitive Dirichlet L-functions

For a primitive complex Dirichlet character $\chi$ modulo $q > 1$, the zeros of $L(s, \chi)$ in
the open critical strip are symmetric under $\rho \mapsto 1 - \overline\rho$, with multiplicity.
-/

public section

open Complex ComplexConjugate Filter Topology ComplexZeroCounts

namespace DirichletCharacter

variable {N : ℕ}

/-- Conjugating the argument and the value of a function analytic at `z` gives a function
analytic at `conj z`. -/
private lemma analyticAt_conj_comp_conj {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w ↦ conj (g (conj w))) (conj z) := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa using Complex.continuous_conj.tendsto (conj z)
  have hev : ∀ᶠ w in 𝓝 (conj z), DifferentiableAt ℂ (fun w ↦ conj (g (conj w))) w := by
    filter_upwards [hc.eventually hg.eventually_analyticAt] with w hw
    simpa [Function.comp_def] using hw.differentiableAt.conj_conj
  exact DifferentiableOn.analyticAt (s := {w | DifferentiableAt ℂ (fun w ↦ conj (g (conj w))) w})
    (fun w hw ↦ hw.differentiableWithinAt) hev

/-- Conjugating the argument and the value of a function analytic at `z` keeps its analytic
order. -/
private lemma analyticOrderAt_conj_comp_conj {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    analyticOrderAt (fun w ↦ conj (f (conj w))) (conj z) = analyticOrderAt f z := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa using Complex.continuous_conj.tendsto (conj z)
  by_cases htop : analyticOrderAt f z = ⊤
  · rw [htop, analyticOrderAt_eq_top]
    filter_upwards [hc.eventually (analyticOrderAt_eq_top.1 htop)] with w hw
    simp [hw]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hn]
    obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 hn.symm
    refine (analyticAt_conj_comp_conj hf).analyticOrderAt_eq_natCast.2
      ⟨fun w ↦ conj (g (conj w)), analyticAt_conj_comp_conj hg, by simpa using hg0, ?_⟩
    filter_upwards [hc.eventually hfg] with w hw
    rw [hw, smul_eq_mul, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj]

/-- Conjugating the coefficients of an L-series conjugates its values at conjugate points. -/
private lemma LSeries_conj (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n ↦ conj (f n)) s = conj (LSeries f (conj s)) := by
  rw [LSeries, LSeries, conj_tsum]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hcpow : (n : ℂ) ^ conj s = conj ((n : ℂ) ^ s) := by
      rw [cpow_conj _ _ (by simp [natCast_arg, Real.pi_ne_zero.symm]), conj_natCast]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, hcpow, conj_conj]

/-- For a nontrivial Dirichlet character, `L(s, χ⁻¹) = conj (L(conj s, χ))` for every `s`. -/
private lemma LFunction_inv_eq_conj [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (s : ℂ) : LFunction χ⁻¹ s = conj (LFunction χ (conj s)) := by
  have hF : AnalyticOnNhd ℂ (LFunction χ⁻¹) Set.univ := fun w _ ↦
    (differentiable_LFunction (inv_ne_one.mpr hχ)).analyticAt w
  have hG : AnalyticOnNhd ℂ (fun w ↦ conj (LFunction χ (conj w))) Set.univ := fun w _ ↦ by
    simpa using analyticAt_conj_comp_conj ((differentiable_LFunction hχ).analyticAt (conj w))
  have hagree : ∀ w : ℂ, 1 < w.re → LFunction χ⁻¹ w = conj (LFunction χ (conj w)) := by
    intro w hw
    rw [LFunction_eq_LSeries _ hw, LFunction_eq_LSeries _ (by simpa using hw), ← LSeries_conj]
    congr 1
    funext n
    exact (MulChar.star_apply' χ n).symm
  have hnear : ∀ᶠ w in 𝓝 (2 : ℂ), LFunction χ⁻¹ w = conj (LFunction χ (conj w)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw using hagree w hw
  exact hF.eqOn_of_preconnected_of_frequently_eq hG isPreconnected_univ (Set.mem_univ 2)
    (hnear.filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ s)

/-- A Dirichlet character and its inverse have the same Gamma factor. -/
private lemma gammaFactor_inv (χ : DirichletCharacter ℂ N) (s : ℂ) :
    gammaFactor χ⁻¹ s = gammaFactor χ s := by
  have heven : χ⁻¹.Even ↔ χ.Even := by
    rcases χ.even_or_odd with h | h
    · refine iff_of_true ?_ h
      change χ⁻¹ (-1) = 1
      rw [← MulChar.star_apply', show χ (-1) = 1 from h, star_one]
    · refine iff_of_false ?_ ?_
      · change ¬ χ⁻¹ (-1) = 1
        rw [← MulChar.star_apply', show χ (-1) = -1 from h, star_neg, star_one]
        norm_num
      · change ¬ χ (-1) = 1
        rw [show χ (-1) = -1 from h]
        norm_num
  by_cases h : χ.Even
  · rw [h.gammaFactor_def, (heven.2 h).gammaFactor_def]
  · simp only [gammaFactor, h, mt heven.1 h, ite_false]

/-- The Gamma factor commutes with complex conjugation. -/
private lemma gammaFactor_conj (χ : DirichletCharacter ℂ N) (s : ℂ) :
    gammaFactor χ (conj s) = conj (gammaFactor χ s) := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def, h.gammaFactor_def, Gammaℝ_conj]
  · rw [h.gammaFactor_def, h.gammaFactor_def, ← Gammaℝ_conj, map_add, map_one]

/-- The Gamma factor does not vanish on the right half-plane. -/
private lemma gammaFactor_ne_zero_of_re_pos (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

/-- The reciprocal of the Gamma factor is entire. -/
private lemma differentiable_gammaFactor_inv (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (fun s ↦ (gammaFactor χ s)⁻¹) := by
  rcases χ.even_or_odd with h | h
  · simpa only [h.gammaFactor_def] using differentiable_Gammaℝ_inv
  · have := differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (1 : ℂ))
    simpa only [h.gammaFactor_def, Function.comp_def, id] using this

/-- On the right half-plane, a nontrivial Dirichlet L-function to a modulus `N ≠ 1` has the
analytic order of its completed L-function. -/
private lemma analyticOrderAt_LFunction [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hN : N ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    analyticOrderAt (LFunction χ) s = analyticOrderAt (completedLFunction χ) s := by
  have hfun : LFunction χ = completedLFunction χ * fun w ↦ (gammaFactor χ w)⁻¹ := by
    funext w
    rw [LFunction_eq_completed_div_gammaFactor χ w (Or.inr hN), div_eq_mul_inv, Pi.mul_apply]
  have hγ : AnalyticAt ℂ (fun w ↦ (gammaFactor χ w)⁻¹) s :=
    (differentiable_gammaFactor_inv χ).analyticAt s
  rw [hfun, analyticOrderAt_mul ((differentiable_completedLFunction hχ).analyticAt s) hγ,
    (analyticOrderAt_eq_zero (f := fun w ↦ (gammaFactor χ w)⁻¹) (z₀ := s)).2
      (Or.inr (inv_ne_zero (gammaFactor_ne_zero_of_re_pos χ hs))), add_zero]

/-- **Reflection of primitive Dirichlet zeros with multiplicity.** Let $q > 1$ be an integer and
$\chi$ a primitive complex Dirichlet character modulo $q$. If $L(\rho, \chi) = 0$ and
$0 < \operatorname{Re}\rho < 1$, then $1 - \overline\rho$ is also a zero in this strip for the
same character, and

$$\operatorname{ord}_{1-\overline\rho} L(\cdot, \chi) = \operatorname{ord}_{\rho} L(\cdot, \chi),$$

the orders being analytic orders of vanishing (`analyticOrderAt`). In coordinates the reflection
is $\beta + i\gamma \mapsto (1 - \beta) + i\gamma$ for $\beta, \gamma \in \mathbb{R}$, and the
points with $\beta = 1/2$ are fixed.

Sources:
- [A. R. Booker, *Artin's conjecture, Turing's method and the Riemann hypothesis* ((1.2)–(1.3) and
  the pairing of zeros in the proof of Theorem 4.5 between (4.46) and (4.47))][booker2006turing]
  (not read; unverified)
- [M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, *Counting Zeros of Dirichlet
  L-Functions* ((1.2) and the multiset conjugation following it, and §2, (2.1) for the functional
  equation with $\overline\chi$)][bennett2021counting] (not read; unverified)
- Anthropic, *Zeta23*, `SeamL.lean`, `L_mult_reflect` and `L_reflect_zero` (not read;
  unverified) -/
theorem IsPrimitive.LFunction_one_sub_conj {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ : ρ ∈ openCriticalStrip)
    (hρ0 : LFunction χ ρ = 0) :
    1 - conj ρ ∈ openCriticalStrip ∧ LFunction χ (1 - conj ρ) = 0 ∧
      analyticOrderAt (LFunction χ) (1 - conj ρ) = analyticOrderAt (LFunction χ) ρ := by
  have hN : q ≠ 1 := hq.ne'
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    exact hN (by rw [IsPrimitive, conductor_one] at hχ; exact hχ.symm)
  obtain ⟨hre0, hre1⟩ := hρ
  have hmem : 1 - conj ρ ∈ openCriticalStrip := by
    refine ⟨?_, ?_⟩ <;> simp <;> linarith
  -- Away from the poles of the Gamma factor, `Λ(χ⁻¹)` is `Λ(χ)` conjugated on both sides.
  have hsym : ∀ w : ℂ, 0 < w.re →
      completedLFunction χ⁻¹ w = conj (completedLFunction χ (conj w)) := by
    intro w hw
    have hγw := gammaFactor_ne_zero_of_re_pos χ hw
    have hγw' := gammaFactor_ne_zero_of_re_pos χ (show 0 < (conj w).re by simpa using hw)
    have e1 : completedLFunction χ⁻¹ w = LFunction χ⁻¹ w * gammaFactor χ w := by
      rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ w (Or.inr hN), gammaFactor_inv,
        div_mul_cancel₀ _ hγw]
    have e2 : completedLFunction χ (conj w) = LFunction χ (conj w) * gammaFactor χ (conj w) := by
      rw [LFunction_eq_completed_div_gammaFactor χ (conj w) (Or.inr hN), div_mul_cancel₀ _ hγw']
    rw [e1, e2, map_mul, LFunction_inv_eq_conj hχ1, gammaFactor_conj, conj_conj]
  have hord : analyticOrderAt (LFunction χ) (1 - conj ρ) = analyticOrderAt (LFunction χ) ρ := by
    rw [analyticOrderAt_LFunction hχ1 hN hmem.1, analyticOrderAt_LFunction hχ1 hN hre0]
    -- Move to `conj ρ` along `w ↦ 1 - w` and apply the functional equation.
    have hcomp : analyticOrderAt (completedLFunction χ ∘ fun w ↦ 1 - w) (conj ρ) =
        analyticOrderAt (completedLFunction χ) (1 - conj ρ) :=
      analyticOrderAt_comp_of_deriv_ne_zero (g := fun w : ℂ ↦ 1 - w)
        (analyticAt_const.sub analyticAt_id) (by simp)
    rw [← hcomp]
    have hFE : completedLFunction χ ∘ (fun w ↦ 1 - w) =
        (fun w : ℂ ↦ (q : ℂ) ^ (w - 1 / 2) * rootNumber χ) * completedLFunction χ⁻¹ := by
      funext w
      exact hχ.completedLFunction_one_sub w
    have hE : AnalyticAt ℂ (fun w : ℂ ↦ (q : ℂ) ^ (w - 1 / 2) * rootNumber χ) (conj ρ) := by
      refine Differentiable.analyticAt (fun w ↦ ?_) _
      exact ((differentiableAt_id.sub_const _).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))).mul_const _
    have hE0 : (q : ℂ) ^ (conj ρ - 1 / 2) * rootNumber χ ≠ 0 :=
      mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
        (rootNumber_ne_zero hχ)
    rw [hFE, analyticOrderAt_mul hE ((differentiable_completedLFunction
      (inv_ne_one.mpr hχ1)).analyticAt _),
      (analyticOrderAt_eq_zero (f := fun w : ℂ ↦ (q : ℂ) ^ (w - 1 / 2) * rootNumber χ)
        (z₀ := conj ρ)).2 (Or.inr hE0), zero_add]
    -- Conjugate back to `ρ`.
    have hev : completedLFunction χ⁻¹ =ᶠ[𝓝 (conj ρ)]
        fun w ↦ conj (completedLFunction χ (conj w)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (0 : ℝ) < (conj ρ).re by simpa using hre0)] with w hw using hsym w hw
    rw [analyticOrderAt_congr hev,
      analyticOrderAt_conj_comp_conj ((differentiable_completedLFunction hχ1).analyticAt ρ)]
  refine ⟨hmem, ?_, hord⟩
  have hL : AnalyticAt ℂ (LFunction χ) ρ := (differentiable_LFunction hχ1).analyticAt ρ
  have hord0 : analyticOrderAt (LFunction χ) ρ ≠ 0 := by
    rw [ne_eq, analyticOrderAt_eq_zero]
    simp [hL, hρ0]
  by_contra hne
  exact hord0 (hord ▸ analyticOrderAt_eq_zero.2 (Or.inr hne))

end DirichletCharacter
