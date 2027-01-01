/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PerronFormula
public import Mathlib.Analysis.Analytic.Order
public import MathlibExt.NumberTheory.LSeries.ZeroCounts
public import MathlibExt.NumberTheory.TotientEqSigmaInfinite.GoodHeight
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LocalZeros
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionLeft
import MathlibExt.Analysis.Complex.FiniteZerosInDiscOfHolomorphic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LogDerivLeft
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.RectangleResidues
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PolyaVinogradov

/-!
# Truncated explicit formula for `ψ(x, χ)`

`explicitFormula_bound`: for a nontrivial Dirichlet character `χ` modulo a prime `r` and reals
`2 ≤ U ≤ x`, `ψ(x, χ) + ∑_ρ m_ρ (x ^ ρ - 1) / ρ = O((x / U) (log (r x)) ^ 2)`, where `ρ` runs over
the zeros of `L(s, χ)` with `0 < re ρ < 1` and `|im ρ| ≤ U` and `m_ρ` is the multiplicity.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

open Internal (integral_inv_one_add_abs)

/-- For a Dirichlet character `χ` of nonzero modulus, the truncated sum
`∑_ρ m_ρ (x ^ ρ - 1) / ρ` over the zeros `ρ` of `L(s, χ)` with
`0 < re ρ < 1` and `|im ρ| ≤ T`, `m_ρ` the multiplicity. -/
noncomputable def zeroSum {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (x T : ℝ) : ℂ :=
  ∑ᶠ ρ ∈ {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0},
    ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) * (((x : ℂ) ^ ρ - 1) / ρ)

/-- For a Dirichlet character `χ` of nonzero modulus, the integrand
`-L'(s, χ) / L(s, χ) · (x ^ s - 1) / s` on the shifted contour. -/
private noncomputable def contourIntegrand {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (x : ℝ)
    (s : ℂ) : ℂ :=
  -deriv χ.LFunction s / χ.LFunction s * (((x : ℂ) ^ s - 1) / s)

/-- On the line `re s = c`, `c = 1 + 1 / log x`, the Perron integrand is `contourIntegrand`: for
every Dirichlet character `χ` of nonzero modulus, every real `x ≥ 2` and every real `T`,
`perronIntegral χ x T = (1 / 2π) ∫_{-T}^{T} contourIntegrand χ x (c + i t) dt`. -/
private theorem perronIntegral_eq_contour {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {x : ℝ}
    (hx : 2 ≤ x) (T : ℝ) :
    perronIntegral χ x T = (1 / (2 * Real.pi)) * ∫ t : ℝ in (-T)..T,
      contourIntegrand χ x (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I) := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hc1 : 1 < 1 + 1 / Real.log x := by have := one_div_pos.mpr hlx; linarith
  unfold perronIntegral
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hs : 1 < ((((1 + 1 / Real.log x : ℝ)) : ℂ) + t * Complex.I).re := by simpa using hc1
  simp only [contourIntegrand, vonMangoldtChar]
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  congr 2
  funext n
  simp [mul_comm]

/-- The zeros of `L(s, χ)` with `re s ≥ -1/2`, for a nontrivial `χ` modulo a prime `r`: they lie
in the strip `0 < re s < 1`, except `s = 0` for even `χ`. -/
private theorem LFunction_zero_of_neg_half_le {r : ℕ} [NeZero r] (hr : r.Prime)
    (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) {s : ℂ} (hs : χ.LFunction s = 0)
    (hre : -1 / 2 ≤ s.re) : (0 < s.re ∧ s.re < 1) ∨ (s = 0 ∧ χ.Even) := by
  rcases lt_or_ge 0 s.re with h | h
  · exact Or.inl ⟨h, lt_of_not_ge fun h1 => χ.LFunction_ne_zero_of_one_le_re (.inl hχ) h1 hs⟩
  have hp := isPrimitive_of_prime_of_ne_one hr hχ
  have hγ := ((DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos hp h).mp hs).1
  rcases χ.even_or_odd with he | ho
  · obtain ⟨n, rfl⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_even he).mp hγ
    have hn : n = 0 := by
      by_contra hn
      simp [Complex.mul_re] at hre
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn]
    exact Or.inr ⟨by simp [hn], he⟩
  · obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd ho).mp hγ
    have hreal := congrArg Complex.re hn
    simp [Complex.mul_re] at hreal
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For an even nontrivial `χ` modulo a prime `r`, `L(s, χ)` has a simple zero at `s = 0`. -/
private theorem analyticOrderAt_LFunction_zero {r : ℕ} [NeZero r] (hr : r.Prime)
    (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) (he : χ.Even) :
    analyticOrderAt χ.LFunction 0 = 1 := by
  have hp := isPrimitive_of_prime_of_ne_one hr hχ
  have h0 : χ.LFunction 0 = 0 := by
    rw [χ.LFunction_eq_completed_div_gammaFactor _ (.inr hr.ne_one), he.gammaFactor_def,
      Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩, div_zero]
  have hn : χ.completedLFunction 0 ≠ 0 := by
    intro hz
    apply χ⁻¹.completedLFunction_ne_zero_of_one_le_re (s := 1) (.inl (inv_ne_one.mpr hχ)) (by simp)
    simpa [hz] using hp.inv.completedLFunction_one_sub 0
  -- The quotient L(s, χ) / s tends to the completed value divided by the residue of Γℝ.
  have hd : HasDerivAt χ.LFunction (χ.completedLFunction 0 / 2) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hc := (DirichletCharacter.differentiable_completedLFunction hχ).continuous.continuousAt
      (x := 0)
    refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).div Complex.Gammaℝ_residue_zero
      two_ne_zero).congr' ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Pi.div_apply, slope_def_field, h0, sub_zero, sub_zero,
        χ.LFunction_eq_completed_div_gammaFactor z (.inr hr.ne_one), he.gammaFactor_def,
        div_div, mul_comm z]
  have ha := (DirichletCharacter.differentiable_LFunction hχ).analyticAt 0
  exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
    (hd.deriv.trans_ne (div_ne_zero hn two_ne_zero))

open scoped Classical in
/-- **The residue theorem for the contour integrand** on the rectangle
`[-1/2, c] × [-T, T]`, `c = 1 + 1 / log x`: for a prime `r`, a nontrivial character `χ` modulo
`r` and reals `x ≥ 2`, `T ≥ 2` such that `L(s, χ)` has no zero on the horizontal sides, the
boundary integral is `-2πi (zeroSum χ x T + [χ even] log x)`. -/
private theorem boundaryIntegral_contourIntegrand {r : ℕ} [NeZero r] (hr : r.Prime)
    (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) {x T : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hgood : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 1 + 1 / Real.log x →
      χ.LFunction (σ + T * Complex.I) ≠ 0 ∧ χ.LFunction (σ - T * Complex.I) ≠ 0) :
    (RectilinearRectangle.ofBounds (-1 / 2) (1 + 1 / Real.log x) (-T) T).boundaryIntegral
        (contourIntegrand χ x) =
      -(2 * Real.pi * Complex.I) * (zeroSum χ x T + (if χ.Even then (Real.log x : ℂ) else 0)) := by
  set c : ℝ := 1 + 1 / Real.log x with hc
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hc1 : 1 < c := by rw [hc]; have := one_div_pos.mpr hlx; linarith
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
  have hT0 : 0 < T := by linarith
  set f := χ.LFunction with hfdef
  have hf : Differentiable ℂ f := DirichletCharacter.differentiable_LFunction hχ
  have hf0 : ∃ s, f s ≠ 0 :=
    ⟨2, DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)⟩
  set g : ℂ → ℂ := fun s => (x : ℂ) ^ s with hgdef
  have hg : Differentiable ℂ g := fun s => (differentiableAt_id.const_cpow (Or.inl hx0))
  set K : ℂ → ℂ := dslope g 0 with hK
  have hKd : Differentiable ℂ K := fun s =>
    ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
      hg.differentiableOn s (Set.mem_univ s)).differentiableAt Filter.univ_mem
  have hKs : ∀ s : ℂ, s ≠ 0 → K s = ((x : ℂ) ^ s - 1) / s := by
    intro s hs
    rw [hK, dslope_of_ne _ hs, slope_def_field, hgdef]
    simp
  have hK0 : K 0 = (Real.log x : ℂ) := by
    rw [hK, dslope_same]
    have h : HasDerivAt g ((x : ℂ) ^ (0 : ℂ) * Complex.log x * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_cpow (c := (x : ℂ)) (Or.inl hx0)
    rw [h.deriv]
    simp [Complex.ofReal_log (by linarith : (0 : ℝ) ≤ x)]
  -- the zeros near the rectangle
  obtain ⟨Z, H, U, hU, hball, hH, hH0, hZf, hZU, hdec⟩ :=
    exists_logDeriv_eq_sum_add hf hf0 0 (c + T + 1)
  have hcar : (RectilinearRectangle.ofBounds (-1 / 2) c (-T) T).carrier ⊆
      Metric.closedBall 0 (c + T + 1) := by
    intro z hz
    simp only [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm,
      RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
      RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    have hre := hz.1; have him := hz.2
    rw [Set.mem_uIcc] at hre him
    have : |z.re| ≤ c := by
      rcases hre with h | h <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2]
    have : |z.im| ≤ T := by
      rcases him with h | h <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2]
    linarith
  have hsub := hcar.trans hball
  -- the points of `Z` are outside the closed rectangle or inside the open one
  have hZ : ∀ ρ ∈ Z, ρ ∉ (RectilinearRectangle.ofBounds (-1 / 2) c (-T) T).carrier ∨
      (-1 / 2 < ρ.re ∧ ρ.re < c ∧ -T < ρ.im ∧ ρ.im < T) := by
    intro ρ hρ
    by_cases hin : ρ ∈ (RectilinearRectangle.ofBounds (-1 / 2) c (-T) T).carrier
    · right
      have h0 := hZf ρ hρ
      simp only [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm,
        RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
        RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im] at hin
      rw [Set.mem_uIcc, Set.mem_uIcc] at hin
      have hre : -1 / 2 ≤ ρ.re ∧ ρ.re ≤ c := by
        rcases hin.1 with h | h
        · exact h
        · exact absurd (h.1.trans h.2) (by linarith)
      have him : -T ≤ ρ.im ∧ ρ.im ≤ T := by
        rcases hin.2 with h | h
        · exact h
        · exact absurd (h.1.trans h.2) (by linarith)
      have hstrip := LFunction_zero_of_neg_half_le hr χ hχ h0 hre.1
      have hre' : -1 / 2 < ρ.re ∧ ρ.re < 1 := by
        rcases hstrip with h | ⟨h, -⟩
        · exact ⟨by linarith [h.1], h.2⟩
        · rw [h]; norm_num
      have hne : ρ.im ≠ T ∧ ρ.im ≠ -T := by
        constructor
        · intro h
          have := (hgood ρ.re hre.1 hre.2).1
          apply this
          have : (ρ.re : ℂ) + T * Complex.I = ρ := by
            rw [← h]; exact Complex.re_add_im ρ
          rw [this]; exact h0
        · intro h
          have := (hgood ρ.re hre.1 hre.2).2
          apply this
          have : (ρ.re : ℂ) - T * Complex.I = ρ := by
            have e : (T : ℂ) = -(ρ.im : ℂ) := by rw [h]; push_cast; ring
            rw [e]; rw [show (ρ.re : ℂ) - -(ρ.im : ℂ) * Complex.I = ρ.re + ρ.im * Complex.I by ring]
            exact Complex.re_add_im ρ
          rw [this]; exact h0
      exact ⟨hre'.1, by linarith [hre'.2], lt_of_le_of_ne him.1 (Ne.symm hne.2),
        lt_of_le_of_ne him.2 hne.1⟩
    · exact Or.inl hin
  have hres := boundaryIntegral_neg_logDeriv_mul hKd hU hsub hH hH0 hZU hZ hdec
  -- the contour integrand agrees with `-f'/f · K` on the sides (they avoid `s = 0`)
  have hside : ∀ s : ℂ, s ≠ 0 → contourIntegrand χ x s = -deriv f s / f s * K s := by
    intro s hs
    rw [contourIntegrand, hKs s hs]
  have hne0a : ∀ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) → ((a : ℂ) + b * Complex.I) ≠ 0 := by
    intro a b hab h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    rcases hab with h | h <;> contradiction
  rw [boundaryIntegral_congr_sides (g := fun s => -deriv f s / f s * K s)
    (fun σ _ => ⟨hside _ (hne0a σ (-T) (Or.inr (by linarith))),
      hside _ (hne0a σ T (Or.inr (by linarith)))⟩)
    (fun t _ => ⟨hside _ (hne0a (-1 / 2) t (Or.inl (by norm_num))),
      hside _ (hne0a c t (Or.inl (by linarith)))⟩), hres]
  congr 1
  -- the residues: the zeros of `zeroSum`, and `s = 0` for even `χ`
  have hU' : ∀ s : ℂ, ‖s‖ ≤ c + T + 1 → s ∈ U := fun s hs => hball (by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hs)
  set F := Z.filter (fun ρ => -1 / 2 < ρ.re ∧ ρ.re < c ∧ -T < ρ.im ∧ ρ.im < T) with hF
  rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => ρ ≠ 0)]
  congr 1
  · -- the nontrivial zeros
    have hset : {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0} =
        ↑(F.filter (fun ρ => ρ ≠ 0)) := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, hF, Finset.mem_filter]
      constructor
      · rintro ⟨hre, hre1, him, h0⟩
        have hρU : ρ ∈ U := hU' ρ (by
          have := Complex.norm_le_abs_re_add_abs_im ρ
          rw [abs_of_pos hre] at this; linarith)
        have hne : ρ.im ≠ T ∧ ρ.im ≠ -T := by
          have hre' : -1 / 2 ≤ ρ.re := by linarith
          have hrec : ρ.re ≤ c := by linarith
          constructor
          · intro h
            apply (hgood ρ.re hre' hrec).1
            have : (ρ.re : ℂ) + T * Complex.I = ρ := by rw [← h]; exact Complex.re_add_im ρ
            rw [this]; exact h0
          · intro h
            apply (hgood ρ.re hre' hrec).2
            have : (ρ.re : ℂ) - T * Complex.I = ρ := by
              have e : (T : ℂ) = -(ρ.im : ℂ) := by rw [h]; push_cast; ring
              rw [e, show (ρ.re : ℂ) - -(ρ.im : ℂ) * Complex.I = ρ.re + ρ.im * Complex.I by ring]
              exact Complex.re_add_im ρ
            rw [this]; exact h0
        rw [abs_le] at him
        refine ⟨⟨hZU ρ hρU h0, by linarith, by linarith, lt_of_le_of_ne him.1 (Ne.symm hne.2),
          lt_of_le_of_ne him.2 hne.1⟩, fun h => by rw [h] at hre; simp at hre⟩
      · rintro ⟨⟨hρZ, hre, -, him1, him2⟩, hne⟩
        have h0 := hZf ρ hρZ
        rcases LFunction_zero_of_neg_half_le hr χ hχ h0 hre.le with h | ⟨h, -⟩
        · exact ⟨h.1, h.2, abs_le.mpr ⟨him1.le, him2.le⟩, h0⟩
        · exact absurd h hne
    rw [zeroSum, hset, finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Finset.mem_filter] at hρ
    rw [hKs ρ hρ.2]
  · -- the trivial zero `s = 0` of an even character
    have h0F : (0 : ℂ) ∈ F ↔ χ.Even := by
      have h0U : (0 : ℂ) ∈ U := hU' 0 (by simp; linarith)
      rw [hF, Finset.mem_filter]
      simp only [Complex.zero_re, Complex.zero_im]
      constructor
      · rintro ⟨hZ0, -⟩
        rcases LFunction_zero_of_neg_half_le hr χ hχ (hZf 0 hZ0) (by norm_num) with h | ⟨-, h⟩
        · simp at h
        · exact h
      · intro he
        have hord := analyticOrderAt_LFunction_zero hr χ hχ he
        have hz : f 0 = 0 := by
          by_contra hne
          have := (analyticOrderAt_eq_zero (f := f) (z₀ := 0)).mpr (Or.inr hne)
          rw [hfdef, hord] at this
          exact one_ne_zero this
        exact ⟨hZU 0 h0U hz, by norm_num, by linarith, by linarith, by linarith⟩
    have hfilt : F.filter (fun ρ => ¬ ρ ≠ 0) = if χ.Even then {0} else ∅ := by
      ext ρ
      simp only [Finset.mem_filter, not_not]
      split_ifs with he
      · simp only [Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; rw [h]; exact ⟨h0F.mpr he, rfl⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro hρ h
        rw [h] at hρ
        exact he (h0F.mp hρ)
    rw [hfilt]
    split_ifs with he
    · rw [Finset.sum_singleton, hK0, analyticOrderAt_LFunction_zero hr χ hχ he]
      simp
    · simp

open scoped Classical in
/-- **Residues on the rectangle** `[-1/2, c] × [-T, T]`, `c = 1 + 1 / log x`: for a nontrivial
character `χ` modulo a prime `r`, and reals `x ≥ 2` and `T ≥ 2` such that `L(s, χ)` has no zero on
the horizontal sides,
`perronIntegral + zeroSum + [χ even] log x = (1 / 2πi) (top - bottom + left i)`,
where `top` and `bottom` integrate `contourIntegrand` from `-1/2` to `c` in the real coordinate
at heights `T` and `-T`, and `left` from `-T` to `T` in the imaginary coordinate at `re s = -1/2`.
-/
private theorem perronIntegral_add_zeroSum {r : ℕ} [NeZero r] (hr : r.Prime)
    (χ : DirichletCharacter ℂ r) (hχ : χ ≠ 1) {x T : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hgood : ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 1 + 1 / Real.log x →
      χ.LFunction (σ + T * Complex.I) ≠ 0 ∧ χ.LFunction (σ - T * Complex.I) ≠ 0) :
    perronIntegral χ x T + zeroSum χ x T + (if χ.Even then (Real.log x : ℂ) else 0) =
      (1 / (2 * Real.pi * Complex.I)) *
        ((∫ σ : ℝ in (-1 / 2 : ℝ)..(1 + 1 / Real.log x),
            contourIntegrand χ x (σ + T * Complex.I)) -
          (∫ σ : ℝ in (-1 / 2 : ℝ)..(1 + 1 / Real.log x),
            contourIntegrand χ x (σ - T * Complex.I)) +
          (∫ t : ℝ in (-T)..T, contourIntegrand χ x ((-1 / 2 : ℝ) + t * Complex.I)) *
            Complex.I) := by
  have hB := boundaryIntegral_contourIntegrand hr χ hχ hx hT hgood
  rw [RectilinearRectangle.boundaryIntegral] at hB
  simp only [RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im] at hB
  have hbot : ∀ σ : ℝ, (σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I = σ - T * Complex.I := by
    intro σ; push_cast; ring
  simp_rw [hbot] at hB
  rw [perronIntegral_eq_contour χ hx T]
  set E : ℂ := if χ.Even then (Real.log x : ℂ) else 0
  set top := ∫ σ : ℝ in (-1 / 2 : ℝ)..(1 + 1 / Real.log x), contourIntegrand χ x (σ + T * Complex.I)
  set bot := ∫ σ : ℝ in (-1 / 2 : ℝ)..(1 + 1 / Real.log x), contourIntegrand χ x (σ - T * Complex.I)
  set lft := ∫ t : ℝ in (-T)..T, contourIntegrand χ x ((-1 / 2 : ℝ) + t * Complex.I)
  set rgt := ∫ t : ℝ in (-T)..T,
    contourIntegrand χ x (((1 + 1 / Real.log x : ℝ) : ℂ) + t * Complex.I)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [smul_eq_mul] at hB
  have hZE : zeroSum χ x T + E =
      -(bot - top + Complex.I * rgt - Complex.I * lft) / (2 * Real.pi * Complex.I) := by
    rw [hB]; field_simp
  rw [add_assoc, hZE]
  field_simp
  ring

/-- **The line `re s = -1 / 2`.** There is `C > 0` such that for every prime `r`, every
nontrivial character `χ` modulo `r` and every real `t`, `L(-1/2 + i t, χ) ≠ 0` and
`|L'/L(-1/2 + i t, χ)| ≤ C log (r (|t| + 2))`. -/
private theorem logDeriv_LFunction_left : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r], r.Prime →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ t : ℝ,
      χ.LFunction ((-1 / 2 : ℝ) + t * Complex.I) ≠ 0 ∧
      ‖deriv χ.LFunction ((-1 / 2 : ℝ) + t * Complex.I) /
          χ.LFunction ((-1 / 2 : ℝ) + t * Complex.I)‖ ≤ C * Real.log (r * (|t| + 2)) := by
  obtain ⟨C₁, hC₁, hψ⟩ := norm_digamma_le
  obtain ⟨D₂, hD₂, hLD⟩ := logDeriv_LFunction_le
  set C₂ : ℝ := D₂ / (1 / 2) with hC₂def
  have hC₂ : 0 < C₂ := by positivity
  have hL : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), s.re = 3 / 2 →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C₂ :=
    fun {N} _ χ s hs => hLD N χ s (1 / 2) (by norm_num) (by norm_num) (by rw [hs]; norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.two_le_pi])
  set A := (Real.log (2 * Real.pi) + Real.pi / 2 + C₂) / Real.log 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + C₁ + A, by positivity, fun r _ hr χ hχ t => ?_⟩
  set s : ℂ := (3 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I with hs
  have hsre : s.re = 3 / 2 := by simp [hs]
  have hsim : |s.im| = |t| := by simp [hs, abs_neg]
  have hw : ((-1 / 2 : ℝ) : ℂ) + t * Complex.I = 1 - s := by rw [hs]; push_cast; ring
  obtain ⟨hne, hbound⟩ := logDeriv_LFunction_one_sub_le hr hχ hsre
  rw [hw]
  refine ⟨hne, hbound.trans ?_⟩
  have h1 := hψ s (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
  rw [hsim] at h1
  have h2 := (hL χ⁻¹ s hsre).2
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hlr : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr2
  have hlt : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hprod : Real.log (r * (|t| + 2)) = Real.log r + Real.log (|t| + 2) :=
    Real.log_mul (by positivity) (by positivity)
  have hconst : Real.log (2 * Real.pi) + Real.pi / 2 + C₂ ≤ A * Real.log (r * (|t| + 2)) := by
    have hc : Real.log (2 * Real.pi) + Real.pi / 2 + C₂ = A * Real.log 2 := by
      rw [hA]; field_simp
    rw [hc, hprod]
    nlinarith
  rw [hprod] at hconst ⊢
  nlinarith

/-- **Zeros in a unit window.** There is `C > 0` such that for every prime `r`, every nontrivial
character `χ` modulo `r` and every real `T ≥ 0`, the zeros of `L(s, χ)` with `0 < re s < 1` and
`T ≤ |im s| ≤ T + 1`, with multiplicity, number at most `C log (r (T + 2))`. -/
private theorem zeroCount_window_le : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r], r.Prime →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ T : ℝ, 0 ≤ T →
      (ComplexZeroCounts.countWithMultiplicity χ.LFunction
        {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ T ≤ |s.im| ∧ |s.im| ≤ T + 1 ∧ χ.LFunction s = 0} : ℝ) ≤
        C * Real.log (r * (T + 2)) := by
  obtain ⟨C₀, hC₀, K, hL⟩ := norm_LFunction_le_left
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set A := (K : ℝ) + (|Real.log (4 * C₀)| + K * Real.log 4) / Real.log 4 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 / Real.log 2 * A + 1, by positivity, fun r _ hr χ hχ T hT => ?_⟩
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hLan : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  set M := 4 * C₀ * ((r : ℝ) * (T + 7)) ^ K with hM
  -- Jensen's bound on the disc of radius `9 / 2` around `2 + i y`, `|y| = T + 1 / 2`
  have hcentre : ∀ y : ℝ, χ.LFunction ((2 : ℂ) + y * Complex.I) ≠ 0 := by
    intro y h
    have hq := quarter_le_norm_LFunction χ (s := (2 : ℂ) + y * Complex.I) (by simp)
    rw [h, norm_zero] at hq
    norm_num at hq
  have key : ∀ y : ℝ, |y| = T + 1 / 2 →
      (ComplexZeroCounts.countWithMultiplicity χ.LFunction
        {ρ | ρ ∈ Metric.closedBall ((2 : ℂ) + y * Complex.I) (9 / 2 / 2) ∧
          χ.LFunction ρ = 0} : ℝ) ≤ Real.log M / Real.log 2 := by
    intro y hy
    have hs₀re : ((2 : ℂ) + y * Complex.I).re = 2 := by simp
    have hs₀im : ((2 : ℂ) + y * Complex.I).im = y := by simp
    have hq := quarter_le_norm_LFunction χ hs₀re
    refine zeroCount_closedBall_le χ.LFunction _ (9 / 2) M (by norm_num)
      (hLan.mono (Set.subset_univ _)) (hcentre y) fun s hs => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have hre : -5 / 2 ≤ s.re := by
      have h1 := Complex.abs_re_le_norm (s - ((2 : ℂ) + y * Complex.I))
      rw [Complex.sub_re, hs₀re] at h1
      have h2 := (abs_le.mp (h1.trans hs)).1
      linarith
    have him : |s.im| + 2 ≤ T + 7 := by
      have h1 := Complex.abs_im_le_norm (s - ((2 : ℂ) + y * Complex.I))
      rw [Complex.sub_im, hs₀im] at h1
      have h2 := abs_sub_abs_le_abs_sub s.im y
      linarith
    have hX : 0 ≤ C₀ * ((r : ℝ) * (T + 7)) ^ K := by positivity
    calc ‖χ.LFunction s‖ ≤ C₀ * ((r : ℝ) * (|s.im| + 2)) ^ K := hL r hr χ hχ s hre
      _ ≤ C₀ * ((r : ℝ) * (T + 7)) ^ K := by gcongr
      _ = 4 * (C₀ * ((r : ℝ) * (T + 7)) ^ K) * (1 / 4) := by ring
      _ ≤ 4 * (C₀ * ((r : ℝ) * (T + 7)) ^ K) * ‖χ.LFunction ((2 : ℂ) + y * Complex.I)‖ := by
          gcongr
      _ = M * ‖χ.LFunction ((2 : ℂ) + y * Complex.I)‖ := by rw [hM]; ring
  -- the window lies in the two half discs
  set yp : ℝ := T + 1 / 2 with hyp
  set ym : ℝ := -(T + 1 / 2) with hym
  set B₁ := {ρ | ρ ∈ Metric.closedBall ((2 : ℂ) + yp * Complex.I) (9 / 2 / 2) ∧
    χ.LFunction ρ = 0}
  set B₂ := {ρ | ρ ∈ Metric.closedBall ((2 : ℂ) + ym * Complex.I) (9 / 2 / 2) ∧
    χ.LFunction ρ = 0}
  have hfin₁ : B₁.Finite :=
    zeros_closedBall_finite (by norm_num) (hLan.mono (Set.subset_univ _)) (hcentre yp)
  have hfin₂ : B₂.Finite :=
    zeros_closedBall_finite (by norm_num) (hLan.mono (Set.subset_univ _)) (hcentre ym)
  have hsub : {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ T ≤ |s.im| ∧ |s.im| ≤ T + 1 ∧
      χ.LFunction s = 0} ⊆ B₁ ∪ B₂ := by
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hdist : ∀ y : ℝ, |s.im - y| ≤ 1 / 2 →
        s ∈ Metric.closedBall ((2 : ℂ) + y * Complex.I) (9 / 2 / 2) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖s - ((2 : ℂ) + y * Complex.I)‖ ^ 2 ≤ (9 / 2 / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        have hy2 := abs_le.mp hy
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hsq
    rcases le_or_gt 0 s.im with him | him
    · left
      refine ⟨hdist yp ?_, h5⟩
      rw [abs_of_nonneg him] at h3 h4
      rw [abs_le]
      constructor <;> linarith [hyp]
    · right
      refine ⟨hdist ym ?_, h5⟩
      rw [abs_of_neg him] at h3 h4
      rw [abs_le]
      constructor <;> linarith [hym]
  have hcount := (countWithMultiplicity_le_of_subset (f := χ.LFunction) hsub
    (hfin₁.union hfin₂)).trans (countWithMultiplicity_union_le (f := χ.LFunction) hfin₁ hfin₂)
  have h1 : (ComplexZeroCounts.countWithMultiplicity χ.LFunction B₁ : ℝ) ≤
      Real.log M / Real.log 2 := key yp (by rw [hyp]; exact abs_of_pos (by linarith))
  have h2 : (ComplexZeroCounts.countWithMultiplicity χ.LFunction B₂ : ℝ) ≤
      Real.log M / Real.log 2 := key ym (by rw [hym, abs_neg]; exact abs_of_pos (by linarith))
  have hc : (ComplexZeroCounts.countWithMultiplicity χ.LFunction
      {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ T ≤ |s.im| ∧ |s.im| ≤ T + 1 ∧ χ.LFunction s = 0} : ℝ) ≤
      2 * (Real.log M / Real.log 2) := by
    have hcast : (ComplexZeroCounts.countWithMultiplicity χ.LFunction
        {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ T ≤ |s.im| ∧ |s.im| ≤ T + 1 ∧ χ.LFunction s = 0} : ℝ) ≤
        (ComplexZeroCounts.countWithMultiplicity χ.LFunction B₁ : ℝ) +
          (ComplexZeroCounts.countWithMultiplicity χ.LFunction B₂ : ℝ) := by
      exact_mod_cast hcount
    linarith
  -- `log M ≤ A log (r (T + 2))`
  set L₀ := Real.log (r * (T + 2)) with hL₀
  have hrT : (4 : ℝ) ≤ r * (T + 2) := by nlinarith
  have hL₀4 : Real.log 4 ≤ L₀ := Real.log_le_log (by norm_num) hrT
  have hX : 0 < ((r : ℝ) * (T + 7)) ^ K := by positivity
  have hlogM : Real.log M ≤ A * L₀ := by
    rw [hM, Real.log_mul (by positivity) hX.ne', Real.log_pow]
    have h3 : Real.log ((r : ℝ) * (T + 7)) ≤ Real.log 4 + L₀ := by
      rw [hL₀, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have h4 : Real.log (4 * C₀) ≤ |Real.log (4 * C₀)| := le_abs_self _
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h5 : |Real.log (4 * C₀)| + K * Real.log 4 ≤
        (|Real.log (4 * C₀)| + K * Real.log 4) / Real.log 4 * L₀ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog4]
      exact mul_le_mul_of_nonneg_left hL₀4 (by positivity)
    rw [hA]
    nlinarith [mul_le_mul_of_nonneg_left h3 hK]
  have hL₀0 : 0 ≤ L₀ := hlog4.le.trans hL₀4
  calc _ ≤ 2 * (Real.log M / Real.log 2) := hc
    _ ≤ 2 * (A * L₀ / Real.log 2) := by gcongr
    _ = 2 / Real.log 2 * A * L₀ := by ring
    _ ≤ (2 / Real.log 2 * A + 1) * L₀ := by nlinarith

/-- The horizontal sides: there is `C > 0` such that for every Dirichlet character `χ` modulo
`r ≠ 0` and all reals `2 ≤ x`, `2 ≤ T` and `B` with `|L'/L(σ ± i T, χ)| ≤ B` for
`-1/2 ≤ σ ≤ 3`, both horizontal integrals of `contourIntegrand` have norm at most `C B x / T`. -/
private theorem horizontal_side_le : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (x T B : ℝ), 2 ≤ x → 2 ≤ T →
    (∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 3 →
      ‖deriv χ.LFunction (σ + T * Complex.I) / χ.LFunction (σ + T * Complex.I)‖ ≤ B ∧
      ‖deriv χ.LFunction (σ - T * Complex.I) / χ.LFunction (σ - T * Complex.I)‖ ≤ B) →
    ‖∫ σ : ℝ in (-1 / 2 : ℝ)..(1 + 1 / Real.log x), contourIntegrand χ x (σ + T * Complex.I)‖ ≤
        C * B * (x / T) ∧
      ‖∫ σ : ℝ in (-1 / 2 : ℝ)..(1 + 1 / Real.log x), contourIntegrand χ x (σ - T * Complex.I)‖ ≤
        C * B * (x / T) := by
  refine ⟨14, by norm_num, fun r _ χ x T B hx hT hB => ?_⟩
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log x := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
    linarith [Real.log_le_log (by norm_num) hx]
  set c : ℝ := 1 + 1 / Real.log x with hc
  have hc3 : c ≤ 3 := by
    have : 1 / Real.log x ≤ 2 := by rw [div_le_iff₀ hlx]; linarith
    linarith
  have hc0 : 0 < c := by have := one_div_pos.mpr hlx; linarith
  have hxc : x ^ c ≤ 3 * x := by
    rw [hc, Real.rpow_add hx0, Real.rpow_one]
    have : x ^ (1 / Real.log x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; field_simp
    rw [this]
    nlinarith [Real.exp_one_lt_three]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num) (by norm_num)).1
  have hpt : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 → ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c,
      ‖contourIntegrand χ x (σ + ε * T * Complex.I)‖ ≤ B * (4 * x / T) := by
    intro ε hε σ hσ
    rw [Set.mem_uIoc] at hσ
    have hσ1 : -1 / 2 ≤ σ ∧ σ ≤ c := by
      rcases hσ with h | h
      · exact ⟨h.1.le, h.2⟩
      · exact absurd (lt_of_lt_of_le h.1 h.2) (by linarith)
    have hσ3 : σ ≤ 3 := hσ1.2.trans hc3
    have hLd : ‖deriv χ.LFunction (σ + ε * T * Complex.I) /
        χ.LFunction (σ + ε * T * Complex.I)‖ ≤ B := by
      rcases hε with rfl | rfl
      · simpa using (hB σ hσ1.1 hσ3).1
      · have := (hB σ hσ1.1 hσ3).2
        simpa [sub_eq_add_neg] using this
    have him : |(↑σ + ↑ε * ↑T * Complex.I : ℂ).im| = T := by
      rcases hε with rfl | rfl <;> simp [abs_of_pos hT0]
    have hsn : T ≤ ‖(↑σ + ↑ε * ↑T * Complex.I : ℂ)‖ := by
      have := Complex.abs_im_le_norm (↑σ + ↑ε * ↑T * Complex.I : ℂ)
      rw [him] at this
      exact this
    have hre : (↑σ + ↑ε * ↑T * Complex.I : ℂ).re = σ := by
      rcases hε with rfl | rfl <;> simp
    have hK : ‖((x : ℂ) ^ (↑σ + ↑ε * ↑T * Complex.I : ℂ) - 1) / (↑σ + ↑ε * ↑T * Complex.I)‖ ≤
        4 * x / T := by
      rw [norm_div]
      have hnum : ‖(x : ℂ) ^ (↑σ + ↑ε * ↑T * Complex.I : ℂ) - 1‖ ≤ 4 * x := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre, norm_one]
        have : x ^ σ ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1.2
        linarith
      exact div_le_div₀ (by positivity) hnum hT0 hsn
    unfold contourIntegrand
    rw [norm_mul, neg_div, norm_neg]
    exact mul_le_mul hLd hK (norm_nonneg _) hB0
  have hlen : |c - (-1 / 2)| ≤ 7 / 2 := by rw [abs_of_pos (by linarith)]; linarith
  have hfin : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ‖∫ σ : ℝ in (-1 / 2 : ℝ)..c, contourIntegrand χ x (σ + ε * T * Complex.I)‖ ≤
        14 * B * (x / T) := by
    intro ε hε
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (hpt ε hε)).trans ?_
    have h4 : 0 ≤ B * (4 * x / T) := by positivity
    calc B * (4 * x / T) * |c - (-1 / 2)| ≤ B * (4 * x / T) * (7 / 2) :=
          mul_le_mul_of_nonneg_left hlen h4
      _ = 14 * B * (x / T) := by ring
  constructor
  · have := hfin 1 (Or.inl rfl)
    simpa using this
  · have := hfin (-1) (Or.inr rfl)
    simpa [sub_eq_add_neg] using this

/-- The left side: there is `C > 0` such that for every Dirichlet character `χ` modulo `r ≥ 2`
and all reals `2 ≤ x`, `2 ≤ T` and `B` with `|L'/L(-1/2 + i t, χ)| ≤ B log (r (|t| + 2))` for all
real `t`, `‖∫_{-T}^{T} contourIntegrand χ x (-1/2 + i t) dt‖ ≤ C B (log (r (T + 2))) ^ 2`. -/
private theorem left_side_le : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (x T B : ℝ), 2 ≤ r → 2 ≤ x → 2 ≤ T →
    (∀ t : ℝ, ‖deriv χ.LFunction ((-1 / 2 : ℝ) + t * Complex.I) /
        χ.LFunction ((-1 / 2 : ℝ) + t * Complex.I)‖ ≤ B * Real.log (r * (|t| + 2))) →
    ‖∫ t : ℝ in (-T)..T, contourIntegrand χ x ((-1 / 2 : ℝ) + t * Complex.I)‖ ≤
      C * B * Real.log (r * (T + 2)) ^ 2 := by
  refine ⟨16, by norm_num, fun r _ χ x T B hr hx hT hB => ?_⟩
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set L₀ := Real.log (r * (T + 2)) with hL₀
  have hL0 : 0 ≤ L₀ := Real.log_nonneg (by nlinarith)
  have hB0 : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hB 0)
    have hl : 0 < Real.log (r * (|(0 : ℝ)| + 2)) := Real.log_pos (by rw [abs_zero]; nlinarith)
    exact nonneg_of_mul_nonneg_left h hl
  set g : ℝ → ℝ := fun t => 1 / (1 + |t|) with hgdef
  have hgc : Continuous g := by
    rw [hgdef]
    exact continuous_const.div (continuous_const.add continuous_abs) (fun t => by positivity)
  have hpt : ∀ t ∈ Set.Ioc (-T) T,
      ‖contourIntegrand χ x ((-1 / 2 : ℝ) + t * Complex.I)‖ ≤ 8 * B * L₀ * g t := by
    intro t ht
    have hat : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hlog : Real.log (r * (|t| + 2)) ≤ L₀ :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hLd := (hB t).trans (mul_le_mul_of_nonneg_left hlog hB0)
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * Complex.I with hs
    have hre : s.re = -1 / 2 := by simp [hs]
    have him : s.im = t := by simp [hs]
    have hsn : (1 + |t|) / 4 ≤ ‖s‖ := by
      have h1 := Complex.abs_re_le_norm s
      have h2 := Complex.abs_im_le_norm s
      rw [hre] at h1; rw [him] at h2
      norm_num at h1
      linarith
    have hsp : 0 < (1 + |t|) / 4 := by positivity
    have hK : ‖((x : ℂ) ^ s - 1) / s‖ ≤ 8 * g t := by
      rw [norm_div]
      have hnum : ‖(x : ℂ) ^ s - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre, norm_one]
        have : x ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          (by norm_num)
        linarith
      calc ‖(x : ℂ) ^ s - 1‖ / ‖s‖ ≤ 2 / ((1 + |t|) / 4) :=
            div_le_div₀ (by norm_num) hnum hsp hsn
        _ = 8 * g t := by rw [hgdef]; field_simp; ring
    unfold contourIntegrand
    rw [norm_mul, neg_div, norm_neg]
    calc ‖deriv χ.LFunction s / χ.LFunction s‖ * ‖((x : ℂ) ^ s - 1) / s‖ ≤ (B * L₀) * (8 * g t) :=
          mul_le_mul hLd hK (norm_nonneg _) (by positivity)
      _ = 8 * B * L₀ * g t := by ring
  have hint : ∫ t in (-T)..T, g t = 2 * Real.log (1 + T) := by
    simpa only [hgdef, one_div] using integral_inv_one_add_abs hT0.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (by linarith : -T ≤ T) (MeasureTheory.ae_of_all _ hpt)
    ((continuous_const.mul hgc).intervalIntegrable (-T) T)
  rw [intervalIntegral.integral_const_mul, hint] at hle
  have hlT : Real.log (1 + T) ≤ L₀ := Real.log_le_log (by linarith) (by nlinarith)
  have hlT0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  calc ‖∫ t : ℝ in (-T)..T, contourIntegrand χ x ((-1 / 2 : ℝ) + t * Complex.I)‖
      ≤ 8 * B * L₀ * (2 * Real.log (1 + T)) := hle
    _ ≤ 8 * B * L₀ * (2 * L₀) := by gcongr
    _ = 16 * B * L₀ ^ 2 := by ring

/-- If `P + Q + E = (1 / 2πi) (top - bot + lft i)` with `‖E‖ ≤ L ≤ D`, `‖top‖, ‖bot‖ ≤ a ≤ b D` and
`‖lft‖ ≤ c ≤ M D`, then `‖P + Q‖ ≤ (1 + 2 b + M) D`. -/
private theorem contour_assemble {P Q : ℂ} {a b c L M D : ℝ}
    (h1 : a ≤ b * D) (h2 : c ≤ M * D) (h3 : L ≤ D)
    (E : ℂ) (hE : ‖E‖ ≤ L) (top bot lft : ℂ) (htop : ‖top‖ ≤ a) (hbot : ‖bot‖ ≤ a)
    (hlft : ‖lft‖ ≤ c)
    (heq : P + Q + E = (1 / (2 * Real.pi * Complex.I)) * (top - bot + lft * Complex.I)) :
    ‖P + Q‖ ≤ (1 + 2 * b + M) * D := by
  have hnI : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have hpi : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
  have h' : P + Q = (1 / (2 * Real.pi * Complex.I)) * (top - bot + lft * Complex.I) - E := by
    rw [← heq]; ring
  rw [h']
  have hsum : ‖top - bot + lft * Complex.I‖ ≤ ‖top‖ + ‖bot‖ + ‖lft‖ := by
    calc ‖top - bot + lft * Complex.I‖ ≤ ‖top - bot‖ + ‖lft * Complex.I‖ := norm_add_le _ _
      _ ≤ ‖top‖ + ‖bot‖ + ‖lft‖ := by
        rw [norm_mul, Complex.norm_I, mul_one]; linarith [norm_sub_le top bot]
  have hA : ‖(1 / (2 * Real.pi * Complex.I)) * (top - bot + lft * Complex.I)‖ ≤
      ‖top‖ + ‖bot‖ + ‖lft‖ := by
    rw [norm_mul, hnI]
    calc 1 / (2 * Real.pi) * ‖top - bot + lft * Complex.I‖ ≤ 1 * (‖top‖ + ‖bot‖ + ‖lft‖) :=
          mul_le_mul hpi hsum (norm_nonneg _) (by positivity)
      _ = _ := one_mul _
  have := norm_sub_le ((1 / (2 * Real.pi * Complex.I)) * (top - bot + lft * Complex.I)) E
  linarith

/-- **Shift of the contour.** There is `C > 0` such that for every prime `r`, every nontrivial
character `χ` modulo `r` and all reals `2 ≤ U ≤ x`, some height `T ∈ [U, U + 1]` has
`‖perronIntegral χ x T + zeroSum χ x T‖ ≤ C (x / U) (log (r x)) ^ 2`. -/
private theorem contour_shift_bound : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r], r.Prime →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ x U : ℝ, 2 ≤ U → U ≤ x →
      ∃ T : ℝ, U ≤ T ∧ T ≤ U + 1 ∧
        ‖perronIntegral χ x T + zeroSum χ x T‖ ≤ C * (x / U) * Real.log (r * x) ^ 2 := by
  obtain ⟨C₁, hC₁, hgood⟩ := exists_good_height
  obtain ⟨C₂, hC₂, hleft⟩ := logDeriv_LFunction_left
  obtain ⟨Ch, hCh, hhor⟩ := horizontal_side_le
  obtain ⟨Cl, hCl, hlft⟩ := left_side_le
  refine ⟨1 + 2 * Ch * C₁ + 4 * Cl * C₂, by positivity, ?_⟩
  intro r _ hr χ hχ x U hU hUx
  obtain ⟨T, hUT, hTU, hT⟩ := hgood r hr χ hχ U hU
  refine ⟨T, hUT, hTU, ?_⟩
  have hx2 : 2 ≤ x := hU.trans hUx
  have hT2 : 2 ≤ T := hU.trans hUT
  have hc3 : 1 + 1 / Real.log x ≤ 3 := by
    have hl : 1 / 2 ≤ Real.log x := by
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at this ⊢; linarith
      linarith [Real.log_le_log (by norm_num) hx2]
    have : 1 / Real.log x ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hid := perronIntegral_add_zeroSum hr χ hχ hx2 hT2 (fun σ h1 h2 =>
    ⟨(hT σ h1 (h2.trans hc3)).1, (hT σ h1 (h2.trans hc3)).2.1⟩)
  have hh := hhor r χ x T (C₁ * Real.log (r * U) ^ 2) hx2 hT2
    (fun σ h1 h2 => ⟨(hT σ h1 h2).2.2.1, (hT σ h1 h2).2.2.2⟩)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hl := hlft r χ x T C₂ hr.two_le hx2 hT2 (fun t => (hleft r hr χ hχ t).2)
  have hU0 : 0 < U := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlrx1 : 1 ≤ Real.log (r * x) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
    have h4 : Real.log 4 ≤ Real.log (r * x) :=
      Real.log_le_log (by norm_num) (by nlinarith [hr2, hx2])
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hxlr : Real.log x ≤ Real.log (r * x) := Real.log_le_log hx0 (by nlinarith)
  have hUlr : Real.log (r * U) ≤ Real.log (r * x) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlU0 : 0 ≤ Real.log (r * U) := Real.log_nonneg (by nlinarith)
  have hT2lr : Real.log (r * (T + 2)) ≤ 2 * Real.log (r * x) := by
    have h : Real.log ((r * x) ^ 2) = 2 * Real.log (r * x) := by
      rw [Real.log_pow]; norm_num
    rw [← h]
    have hrx : 4 ≤ (r : ℝ) * x := by nlinarith
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlT0 : 0 ≤ Real.log (r * (T + 2)) := Real.log_nonneg (by nlinarith)
  have hxU1 : 1 ≤ x / U := by rw [le_div_iff₀ hU0]; linarith
  have hxT : x / T ≤ x / U := div_le_div_of_nonneg_left hx0.le hU0 hUT
  have hU2 : Ch * (C₁ * Real.log (r * U) ^ 2) * (x / T) ≤
      Ch * C₁ * ((x / U) * Real.log (r * x) ^ 2) := by
    have : Ch * (C₁ * Real.log (r * U) ^ 2) * (x / T) ≤
        Ch * (C₁ * Real.log (r * x) ^ 2) * (x / U) := by gcongr
    linarith
  have hL2 : Cl * C₂ * Real.log (r * (T + 2)) ^ 2 ≤
      4 * Cl * C₂ * ((x / U) * Real.log (r * x) ^ 2) := by
    have h1 : Real.log (r * (T + 2)) ^ 2 ≤ (2 * Real.log (r * x)) ^ 2 := by gcongr
    have h2 : (2 * Real.log (r * x)) ^ 2 ≤ 4 * ((x / U) * Real.log (r * x) ^ 2) := by
      have : Real.log (r * x) ^ 2 ≤ (x / U) * Real.log (r * x) ^ 2 :=
        le_mul_of_one_le_left (by positivity) hxU1
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_pos hCl hC₂).le
    linarith
  have hlg : Real.log x ≤ (x / U) * Real.log (r * x) ^ 2 := by
    have h1 : Real.log x ≤ Real.log (r * x) ^ 2 := by nlinarith
    exact h1.trans (le_mul_of_one_le_left (by positivity) hxU1)
  refine (contour_assemble hU2 hL2 hlg _ (by split_ifs <;> simp [abs_of_nonneg hlx, hlx])
    _ _ _ hh.1 hh.2 hl hid).trans (le_of_eq ?_)
  ring

open MathlibExt.Analysis.Complex.FiniteZerosInDiscOfHolomorphicWanted in
/-- **Zeros in a window.** There is `C > 0` such that for every prime `r`, every nontrivial
character `χ` modulo `r` and all reals `2 ≤ U ≤ x` and `U ≤ T ≤ U + 1`,
`‖zeroSum χ x T - zeroSum χ x U‖ ≤ C (x / U) log (r x)`. -/
private theorem zeroSum_window : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r], r.Prime →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ x U T : ℝ, 2 ≤ U → U ≤ x → U ≤ T → T ≤ U + 1 →
      ‖zeroSum χ x T - zeroSum χ x U‖ ≤ C * (x / U) * Real.log (r * x) := by
  obtain ⟨C₁, hC₁, hcount⟩ := zeroCount_window_le
  refine ⟨4 * C₁, by positivity, ?_⟩
  intro r _ hr χ hχ x U T hU hUx hUT hTU
  have hx2 : 2 ≤ x := hU.trans hUx
  have hU0 : 0 < U := by linarith
  have hx0 : 0 < x := by linarith
  -- the zeros up to height `U + 1` form a finite set
  have hfinB : ∀ V : ℝ, 0 ≤ V → {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ V ∧
      χ.LFunction s = 0}.Finite := by
    intro V hV
    have hball := finite_zeros_in_ball_of_not_identically_zero
      χ.LFunction 0 (V + 3)
      ⟨Set.univ, isOpen_univ, Set.subset_univ _,
        (DirichletCharacter.differentiable_LFunction hχ).differentiableOn⟩
      (fun h => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
        (s := 2) (by norm_num) (h 2 (by rw [Metric.mem_ball, dist_zero_right]; norm_num; linarith)))
    refine hball.subset fun s hs => ⟨?_, hs.2.2.2⟩
    rw [Metric.mem_ball, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs.1] at this
    linarith [hs.2.1, hs.2.2.1]
  set ZT := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0} with hZT
  set ZU := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ U ∧ χ.LFunction s = 0} with hZU
  set Wd := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ U ≤ |s.im| ∧ |s.im| ≤ U + 1 ∧ χ.LFunction s = 0}
    with hWd
  have hTfin : ZT.Finite := hfinB T (by linarith)
  have hsub : ZU ⊆ ZT := fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1.trans hUT, hs.2.2.2⟩
  have hDW : ZT \ ZU ⊆ Wd := by
    intro s ⟨hs, hns⟩
    refine ⟨hs.1, hs.2.1, ?_, hs.2.2.1.trans hTU, hs.2.2.2⟩
    by_contra h
    exact hns ⟨hs.1, hs.2.1, (not_le.mp h).le, hs.2.2.2⟩
  have hWfin : Wd.Finite := (hfinB (U + 1) (by linarith)).subset fun s hs =>
    ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  set m : ℂ → ℕ := fun ρ => (analyticOrderAt χ.LFunction ρ).toNat with hm
  set K : ℂ → ℂ := fun ρ => ((x : ℂ) ^ ρ - 1) / ρ with hK
  have hsplit : zeroSum χ x T = zeroSum χ x U + ∑ᶠ ρ ∈ ZT \ ZU, (m ρ : ℂ) * K ρ := by
    have hU' : ZT = ZU ∪ (ZT \ ZU) := (Set.union_sdiff_cancel hsub).symm
    change ∑ᶠ ρ ∈ ZT, (m ρ : ℂ) * K ρ = ∑ᶠ ρ ∈ ZU, (m ρ : ℂ) * K ρ + _
    conv_lhs => rw [hU']
    exact finsum_mem_union Set.disjoint_sdiff_right (hTfin.subset hsub)
      (hTfin.subset Set.sdiff_subset)
  have hKb : ∀ ρ ∈ Wd, ‖K ρ‖ ≤ 2 * x / U := by
    intro ρ hρ
    have hρU : U ≤ ‖ρ‖ := hρ.2.2.1.trans (Complex.abs_im_le_norm ρ)
    have hρ0 : 0 < ‖ρ‖ := by linarith
    have hxρ : ‖(x : ℂ) ^ ρ‖ ≤ x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      calc x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hρ.2.1.le
        _ = x := Real.rpow_one x
    rw [hK, norm_div]
    calc ‖(x : ℂ) ^ ρ - 1‖ / ‖ρ‖ ≤ (x + 1) / U := by
          apply div_le_div₀ (by linarith) _ hU0 hρU
          exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      _ ≤ 2 * x / U := div_le_div_of_nonneg_right (by linarith) hU0.le
  have hDfin : (ZT \ ZU).Finite := hTfin.subset Set.sdiff_subset
  have hbound : ‖∑ᶠ ρ ∈ ZT \ ZU, (m ρ : ℂ) * K ρ‖ ≤
      2 * x / U * (ComplexZeroCounts.countWithMultiplicity χ.LFunction Wd : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hDfin]
    refine (norm_sum_le _ _).trans ?_
    have hc : (ComplexZeroCounts.countWithMultiplicity χ.LFunction Wd : ℝ) =
        ∑ ρ ∈ hWfin.toFinset, (m ρ : ℝ) := by
      rw [ComplexZeroCounts.countWithMultiplicity, finsum_mem_eq_finite_toFinset_sum _ hWfin]
      push_cast; rfl
    rw [hc, Finset.mul_sum]
    calc ∑ ρ ∈ hDfin.toFinset, ‖(m ρ : ℂ) * K ρ‖ ≤ ∑ ρ ∈ hDfin.toFinset, 2 * x / U * (m ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [Set.Finite.mem_toFinset] at hρ
          rw [norm_mul, Complex.norm_natCast, mul_comm]
          exact mul_le_mul_of_nonneg_right (hKb ρ (hDW hρ)) (Nat.cast_nonneg _)
      _ ≤ ∑ ρ ∈ hWfin.toFinset, 2 * x / U * (m ρ : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro ρ hρ
          rw [Set.Finite.mem_toFinset] at hρ ⊢
          exact hDW hρ
  have hcW := hcount r hr χ hχ U (by linarith)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hlog : Real.log (r * (U + 2)) ≤ 2 * Real.log (r * x) := by
    have h : Real.log ((r * x) ^ 2) = 2 * Real.log (r * x) := by
      rw [Real.log_pow]; norm_num
    rw [← h]
    have hrx : 4 ≤ (r : ℝ) * x := by nlinarith
    exact Real.log_le_log (by positivity) (by nlinarith)
  rw [hsplit, add_sub_cancel_left]
  calc ‖∑ᶠ ρ ∈ ZT \ ZU, (m ρ : ℂ) * K ρ‖ ≤
        2 * x / U * (ComplexZeroCounts.countWithMultiplicity χ.LFunction Wd : ℝ) := hbound
    _ ≤ 2 * x / U * (C₁ * Real.log (r * (U + 2))) :=
        mul_le_mul_of_nonneg_left hcW (by positivity)
    _ ≤ 2 * x / U * (C₁ * (2 * Real.log (r * x))) := by gcongr
    _ = 4 * C₁ * (x / U) * Real.log (r * x) := by ring

/-- **Truncated explicit formula.** There is `C > 0` such that for every prime `r`, every
nontrivial Dirichlet character `χ` modulo `r` and all reals `2 ≤ U ≤ x`,
`‖ψ(x, χ) + ∑_ρ m_ρ (x ^ ρ - 1) / ρ‖ ≤ C (x / U) (log (r x)) ^ 2`, where `ρ` runs over the zeros of
`L(s, χ)` with `0 < re ρ < 1` and `|im ρ| ≤ U` and `m_ρ` is the multiplicity. -/
theorem explicitFormula_bound : ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r], r.Prime →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ x U : ℝ, 2 ≤ U → U ≤ x →
      ‖∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n +
        zeroSum χ x U‖ ≤ C * (x / U) * Real.log (r * x) ^ 2 := by
  obtain ⟨C₁, hC₁, hA⟩ := perron_psiChar
  obtain ⟨C₂, hC₂, hB⟩ := contour_shift_bound
  obtain ⟨C₃, hC₃, hW⟩ := zeroSum_window
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro r _ hr χ hχ x U hU hUx
  obtain ⟨T, hUT, hTU, hBT⟩ := hB r hr χ hχ x U hU hUx
  have hx2 : 2 ≤ x := hU.trans hUx
  have hAT := hA r χ x T hx2 (hU.trans hUT) (by linarith)
  have hWT := hW r hr χ hχ x U T hU hUx hUT hTU
  set P := ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  have key : P + zeroSum χ x U = (P - perronIntegral χ x T) +
      (perronIntegral χ x T + zeroSum χ x T) - (zeroSum χ x T - zeroSum χ x U) := by ring
  rw [key]
  have hU0 : 0 < U := by linarith
  have hx0 : 0 < x := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlxr : Real.log x ≤ Real.log (r * x) :=
    Real.log_le_log hx0 (by nlinarith)
  have hlrx1 : 1 ≤ Real.log (r * x) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
    have h4 : Real.log 4 ≤ Real.log (r * x) :=
      Real.log_le_log (by norm_num) (by nlinarith [hr2, hx2])
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hxT : x / T ≤ x / U := div_le_div_of_nonneg_left hx0.le hU0 hUT
  have hxU : 0 ≤ x / U := by positivity
  have h1 : C₁ * (x / T) * Real.log x ^ 2 ≤ C₁ * (x / U) * Real.log (r * x) ^ 2 := by
    gcongr
  have h3 : C₃ * (x / U) * Real.log (r * x) ≤ C₃ * (x / U) * Real.log (r * x) ^ 2 := by
    gcongr
    nlinarith
  calc ‖P - perronIntegral χ x T + (perronIntegral χ x T + zeroSum χ x T) -
        (zeroSum χ x T - zeroSum χ x U)‖
      ≤ ‖P - perronIntegral χ x T‖ + ‖perronIntegral χ x T + zeroSum χ x T‖ +
          ‖zeroSum χ x T - zeroSum χ x U‖ :=
        (norm_sub_le _ _).trans (by
          linarith [norm_add_le (P - perronIntegral χ x T) (perronIntegral χ x T + zeroSum χ x T)])
    _ ≤ C₁ * (x / U) * Real.log (r * x) ^ 2 + C₂ * (x / U) * Real.log (r * x) ^ 2 +
          C₃ * (x / U) * Real.log (r * x) ^ 2 := by linarith
    _ = (C₁ + C₂ + C₃) * (x / U) * Real.log (r * x) ^ 2 := by ring

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
