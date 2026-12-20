/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber41
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The cusp branch of Guillera's curve

At the cusp `u, v → ∞` with `v ≍ u⁴¹`: put `u = 1/s`, `v = 1/(s⁴¹ b)`. Then
`s¹⁷²² b⁴² P(1/s, 1/(s⁴¹ b)) = g(s¹², b)` for an integer polynomial `g` with
`g(0, b) = 1 - b` (the two lowest monomials of `P` along this edge are `v⁴²` and `-u v⁴¹`), so
the analytic implicit function theorem gives an analytic `b` with `b 0 = 1`.

## Proof outline

Every monomial `c uⁱ vʲ` of `P` satisfies `i + 41 j ≤ 1722` and `j ≤ 42` (checked by `decide`).
Hence `G(s, b) = s¹⁷²² b⁴² P(1/s, 1/(s⁴¹ b))` is a polynomial in `(s, b)`, and so is
`H(s, b) = s¹⁶⁸¹ b⁴¹ P_v(1/s, 1/(s⁴¹ b))`. On `s = 0` only the monomials with exponent sum
`i + 41 j` at the bound survive: `G(0, b) = 1 - b` and `H(0, b) = 42 - 41 b`. The complex-analytic
implicit function theorem (Mathlib's `C^ω` implicit function theorem over `ℂ`) solves
`G(s, b(s)) = 0` with `b(0) = 1`, and `H(s, b(s)) ≠ 0` near `0` by continuity, since
`H(0, 1) = 1`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex

noncomputable section

open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103 Filter Topology
open scoped ContDiff

/-! ### Polynomial lists under the cusp substitution -/

-- The cusp substitution on monomials: `c uⁱ vʲ ↦ c s^(E - i - N j) b^(F - j)`.
private def cuspMap (E N F : ℕ) (L : List PolyCert.Mono) : List PolyCert.Mono :=
  L.map fun m => (m.1, E - m.2.1 - N * m.2.2, F - m.2.2)

-- The exponent bounds that make the cusp substitution a polynomial.
private def cuspOK (E N F : ℕ) (L : List PolyCert.Mono) : Bool :=
  L.all fun m => decide (m.2.1 + N * m.2.2 ≤ E) && decide (m.2.2 ≤ F)

-- The monomials free of the first variable.
private def zeroRow (L : List PolyCert.Mono) : List PolyCert.Mono :=
  L.filter fun m => m.2.1 == 0

private theorem evalM_cuspMap (E N F : ℕ) (L : List PolyCert.Mono) (hL : cuspOK E N F L = true)
    {s b : ℂ} (hs : s ≠ 0) (hb : b ≠ 0) :
    PolyCert.evalM (cuspMap E N F L) s b =
      s ^ E * b ^ F * PolyCert.evalM L s⁻¹ (s ^ N * b)⁻¹ := by
  induction L with
  | nil => simp [cuspMap, PolyCert.evalM]
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    simp only [cuspOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨hE, hF⟩, hL⟩ := hL
    have hcons : cuspMap E N F ((c, i, j) :: L) =
        (c, E - i - N * j, F - j) :: cuspMap E N F L := rfl
    rw [hcons, PolyCert.evalM_cons, PolyCert.evalM_cons, ih hL, mul_add]
    congr 1
    have h1 : s ^ E = s ^ (E - i - N * j) * s ^ i * (s ^ N) ^ j := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have h2 : b ^ F = b ^ (F - j) * b ^ j := by
      rw [← pow_add]; congr 1; omega
    simp only
    rw [h1, h2, inv_pow, inv_pow, mul_pow]
    field_simp

private theorem evalM_zero_left (L : List PolyCert.Mono) (b : ℂ) :
    PolyCert.evalM L 0 b = PolyCert.evalM (zeroRow L) 0 b := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    obtain ⟨c, i, j⟩ := m
    by_cases hi : i = 0
    · subst hi
      have : zeroRow ((c, 0, j) :: L) = (c, 0, j) :: zeroRow L := by simp [zeroRow]
      rw [this, PolyCert.evalM_cons, PolyCert.evalM_cons, ih]
    · have : zeroRow ((c, i, j) :: L) = zeroRow L := by simp [zeroRow, hi]
      rw [this, PolyCert.evalM_cons, ih, zero_pow hi]
      ring

private theorem contDiff_evalM_complex (L : List PolyCert.Mono) {n : WithTop ℕ∞} :
    ContDiff ℂ n (fun p : ℂ × ℂ => PolyCert.evalM L p.1 p.2) := by
  induction L with
  | nil => simpa [PolyCert.evalM] using (contDiff_const : ContDiff ℂ n fun _ : ℂ × ℂ => (0 : ℂ))
  | cons m L ih =>
    simp only [PolyCert.evalM, List.map_cons, List.sum_cons] at ih ⊢
    exact ((contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)).add ih

/-! ### The two cusp polynomials -/

-- `G(s, b) = s¹⁷²² b⁴² P(1/s, 1/(s⁴¹ b))`.
private def Gmonos : List PolyCert.Mono := cuspMap 1722 41 42 Pmonos

-- `H(s, b) = s¹⁶⁸¹ b⁴¹ P_v(1/s, 1/(s⁴¹ b))`.
private def Hmonos : List PolyCert.Mono := cuspMap 1681 41 41 (PolyCert.dV Pmonos)

private theorem cuspOK_P : cuspOK 1722 41 42 Pmonos = true := by decide +kernel

private theorem cuspOK_Pv : cuspOK 1681 41 41 (PolyCert.dV Pmonos) = true := by decide +kernel

private theorem zeroRow_G : zeroRow Gmonos = [(-1, 0, 1), (1, 0, 0)] := by decide +kernel

private theorem zeroRow_H : zeroRow Hmonos = [(-41, 0, 1), (42, 0, 0)] := by decide +kernel

private theorem G_eq {s b : ℂ} (hs : s ≠ 0) (hb : b ≠ 0) :
    PolyCert.evalM Gmonos s b = s ^ 1722 * b ^ 42 * P41 s⁻¹ (s ^ 41 * b)⁻¹ :=
  evalM_cuspMap 1722 41 42 Pmonos cuspOK_P hs hb

private theorem H_eq {s b : ℂ} (hs : s ≠ 0) (hb : b ≠ 0) :
    PolyCert.evalM Hmonos s b = s ^ 1681 * b ^ 41 * P41v s⁻¹ (s ^ 41 * b)⁻¹ :=
  evalM_cuspMap 1681 41 41 (PolyCert.dV Pmonos) cuspOK_Pv hs hb

private theorem G_zero (b : ℂ) : PolyCert.evalM Gmonos 0 b = 1 - b := by
  rw [evalM_zero_left, zeroRow_G]
  simp [PolyCert.evalM]
  ring

private theorem H_zero (b : ℂ) : PolyCert.evalM Hmonos 0 b = 42 - 41 * b := by
  rw [evalM_zero_left, zeroRow_H]
  simp [PolyCert.evalM]
  ring

/-! ### Complex-analytic implicit function theorem in two complex variables -/

private theorem exists_analytic_implicit_complex (F : ℂ × ℂ → ℂ) {t₀ y₀ c : ℂ}
    (hF : AnalyticAt ℂ F (t₀, y₀)) (h0 : F (t₀, y₀) = 0)
    (hd : HasDerivAt (fun y => F (t₀, y)) c y₀) (hc : c ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ t₀ ∧ φ t₀ = y₀ ∧ ∀ᶠ t in 𝓝 t₀, F (t, φ t) = 0 := by
  have cdf : ContDiffAt ℂ ω F (t₀, y₀) := hF.contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hfd : HasFDerivAt F (fderiv ℂ F (t₀, y₀)) (t₀, y₀) := hF.differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun y : ℂ => ((t₀, y) : ℂ × ℂ)) ((0 : ℂ), (1 : ℂ)) y₀ :=
    (hasDerivAt_const y₀ t₀).prodMk (hasDerivAt_id y₀)
  have hcomp := hfd.comp_hasDerivAt y₀ hpath
  have hval : fderiv ℂ F (t₀, y₀) ((0 : ℂ), (1 : ℂ)) = c := hcomp.unique hd
  have if₂ : (fderiv ℂ F (t₀, y₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc), ?_⟩
    ext
    simp [hval]
  refine ⟨cdf.implicitFunction pn if₂, (cdf.contDiffAt_implicitFunction pn if₂).analyticAt,
    cdf.implicitFunction_apply_self pn if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction pn if₂] with t ht
  rw [ht, h0]

/-! ### The cusp branch -/

/-- **The cusp branch.** There are $r > 0$ and an analytic $b$ on the disc of radius $r$ with
$b(0) = 1$, $b \ne 0$, $P(1/s, 1/(s^{41} b(s))) = 0$ and $P_v(1/s, 1/(s^{41} b(s))) \ne 0$ for
$0 < |s| < r$. -/
theorem exists_cusp_branch :
    ∃ r > (0 : ℝ), ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b (Metric.ball 0 r) ∧ b 0 = 1 ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, b s ≠ 0) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → P41 s⁻¹ (s ^ 41 * b s)⁻¹ = 0) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → P41v s⁻¹ (s ^ 41 * b s)⁻¹ ≠ 0) := by
  set G : ℂ × ℂ → ℂ := fun p => PolyCert.evalM Gmonos p.1 p.2 with hGdef
  set H : ℂ × ℂ → ℂ := fun p => PolyCert.evalM Hmonos p.1 p.2 with hHdef
  have hGan : AnalyticAt ℂ G (0, 1) := (contDiff_evalM_complex Gmonos).contDiffAt.analyticAt
  have hG0 : G (0, 1) = 0 := by simp [hGdef, G_zero]
  have hGd : HasDerivAt (fun y => G (0, y)) (-1) 1 := by
    have hfun : (fun y => G (0, y)) = fun y => 1 - y := by
      funext y; simp [hGdef, G_zero]
    rw [hfun]
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub 1
  obtain ⟨φ, hφan, hφ0, hφeq⟩ :=
    exists_analytic_implicit_complex G hGan hG0 hGd (by norm_num)
  -- the three local conditions
  have hne : ∀ᶠ s in 𝓝 (0 : ℂ), φ s ≠ 0 :=
    hφan.continuousAt.eventually_ne (by rw [hφ0]; exact one_ne_zero)
  have hHcont : ContinuousAt (fun s => H (s, φ s)) 0 := by
    have hc : Continuous H := (contDiff_evalM_complex Hmonos (n := 0)).continuous
    exact hc.continuousAt.comp (continuousAt_id.prodMk hφan.continuousAt)
  have hH0 : H (0, φ 0) ≠ 0 := by
    rw [hφ0]; simp only [hHdef, H_zero]; norm_num
  have hHne : ∀ᶠ s in 𝓝 (0 : ℂ), H (s, φ s) ≠ 0 := hHcont.eventually_ne hH0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hφeq.and hne).and hHne)
  obtain ⟨δ, hδ, hδan⟩ := hφan.exists_ball_analyticOnNhd
  refine ⟨min ε δ, lt_min hε hδ, φ, ?_, hφ0, ?_, ?_, ?_⟩
  · exact hδan.mono (Metric.ball_subset_ball (min_le_right _ _))
  · intro s hs
    exact (hball s (Metric.ball_subset_ball (min_le_left _ _) hs)).1.2
  · intro s hs hs0
    obtain ⟨⟨hG, hb⟩, -⟩ := hball s (Metric.ball_subset_ball (min_le_left _ _) hs)
    have hGs : s ^ 1722 * φ s ^ 42 * P41 s⁻¹ (s ^ 41 * φ s)⁻¹ = 0 := by
      rw [← G_eq hs0 hb]; exact hG
    rcases mul_eq_zero.mp hGs with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ hb))
    · exact h
  · intro s hs hs0 hP
    obtain ⟨⟨-, hb⟩, hH⟩ := hball s (Metric.ball_subset_ball (min_le_left _ _) hs)
    apply hH
    change PolyCert.evalM Hmonos s (φ s) = 0
    rw [H_eq hs0 hb, hP, mul_zero]

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
