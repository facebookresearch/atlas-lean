/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.OscillatorResponse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Practical resonance of the forced mass–spring–damper

For a mass $m$, positive viscous damping $c$, positive stiffness $k$ and a driving force amplitude
$F_0$, the steady response of $m x'' + c x' + k x = F_0 \cos(\omega t)$ is the particular
response `PhyslibExt.Mechanics.OscillatorResponse.particularResponse`. Its displacement amplitude
$C(\omega)$ is the largest absolute displacement over all times (`steadyAmplitude`); it equals
$|F_0| / \sqrt{D}$ with the steady-state denominator $D = (k - m \omega^2)^2 + (c \omega)^2$
(`steadyAmplitude_eq`). A practical resonance frequency is a driving angular frequency
$\omega_r > 0$ at which $C$ is largest among all $\omega \ge 0$ (`IsPracticalResonanceFrequency`),
and $C(\omega_r)$ is the practical resonance amplitude (`practicalResonanceAmplitude`). Positive
$c$ and $k$ keep $D$ positive at every $\omega$, where the particular response is the steady
response.
-/

public section

namespace PhyslibExt.Mechanics.PracticalResonance

open PhyslibExt.Mechanics.OscillatorResponse

/-- **Steady displacement amplitude.** For real numbers $m$, $F_0$ and $\omega$ and positive real
numbers $c$ and $k$, the displacement amplitude $C(\omega)$ of the steady response of
$m x'' + c x' + k x = F_0 \cos(\omega t)$ is the largest absolute displacement from equilibrium
during that response, $C(\omega) = \sup_{t \in \mathbb{R}} |x_p(t)|$, where $x_p$ is the particular
steady-state response (particularResponse); for $m > 0$ this is the equation of the forced
mass–spring–damper (massSpringDamper). It does not require $m > 0$ or $F_0 > 0$.

Source: as defined on the repository page
[Practical resonance frequency and amplitude](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Physics/classical-mechanics/particles-and-oscillations/practical-resonance/practical-resonance-frequency-and-amplitude.md),
which gives no full reference for the works it credits and credits Jiří Lebl, *Notes on Diffy Qs:
Differential Equations for Engineers*, edition 6, version 6.11 (§2.6.2, equation (2.8), p. 113,
and the steady periodic solution, p. 114) (not read; unverified). -/
noncomputable def steadyAmplitude (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ ω : ℝ) : ℝ :=
  ⨆ t : ℝ, |particularResponse m c k F₀ ω t|

/-- **Practical resonance frequency.** For real numbers $m$ and $F_0$ and positive real numbers $c$
and $k$, let $C(\omega)$ be the displacement amplitude of the steady response of
$m x'' + c x' + k x = F_0 \cos(\omega t)$. A driving angular frequency $\omega_r$ is a practical
resonance frequency if $\omega_r > 0$ and $C(\omega_r) \ge C(\omega)$ for every $\omega \ge 0$. A
maximum only at $\omega = 0$ does not count as practical resonance. It does not require $m > 0$
or $F_0 > 0$.

Source: as defined on the repository page
[Practical resonance frequency and amplitude](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Physics/classical-mechanics/particles-and-oscillations/practical-resonance/practical-resonance-frequency-and-amplitude.md),
which gives no full reference for the works it credits and credits Jiří Lebl, *Notes on Diffy Qs:
Differential Equations for Engineers*, edition 6, version 6.11 (§2.6.2, p. 115, and the exclusion
of a zero-frequency maximum, p. 116) (not read; unverified). -/
def IsPracticalResonanceFrequency (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ ωr : ℝ) : Prop :=
  0 < ωr ∧ ∀ ω, 0 ≤ ω → steadyAmplitude m c k F₀ ω ≤ steadyAmplitude m c k F₀ ωr

/-- **Practical resonance amplitude.** For real numbers $m$, $F_0$ and $\omega_r$ and positive real
numbers $c$ and $k$, the practical resonance amplitude is the value $C(\omega_r)$ of the
displacement amplitude $C$ of the steady response of $m x'' + c x' + k x = F_0 \cos(\omega t)$. It
does not require $m > 0$ or $F_0 > 0$, and $\omega_r$ need not be a practical resonance frequency.

Source: as defined on the repository page
[Practical resonance frequency and amplitude](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Physics/classical-mechanics/particles-and-oscillations/practical-resonance/practical-resonance-frequency-and-amplitude.md),
which gives no full reference for the works it credits and credits Jiří Lebl, *Notes on Diffy Qs:
Differential Equations for Engineers*, edition 6, version 6.11 (§2.6.2, p. 115) (not read;
unverified). -/
noncomputable def practicalResonanceAmplitude (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ ωr : ℝ) : ℝ :=
  steadyAmplitude m c k F₀ ωr

theorem steadyAmplitude_def (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ ω : ℝ) :
    steadyAmplitude m c k F₀ ω = ⨆ t : ℝ, |particularResponse m c k F₀ ω t| := by
  rw [steadyAmplitude]

theorem isPracticalResonanceFrequency_iff {m : ℝ} {c k : {x : ℝ // 0 < x}} {F₀ ωr : ℝ} :
    IsPracticalResonanceFrequency m c k F₀ ωr ↔
      0 < ωr ∧ ∀ ω, 0 ≤ ω → steadyAmplitude m c k F₀ ω ≤ steadyAmplitude m c k F₀ ωr := Iff.rfl

theorem practicalResonanceAmplitude_def (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ ωr : ℝ) :
    practicalResonanceAmplitude m c k F₀ ωr = steadyAmplitude m c k F₀ ωr := by
  rw [practicalResonanceAmplitude]

-- The supremum over time of `|A cos (ω t) + B sin (ω t)|` is `√(A ^ 2 + B ^ 2)` for `ω ≠ 0`,
-- attained where `(cos (ω t), sin (ω t))` points along `(A, B)`.
private theorem iSup_abs_mul_cos_add_mul_sin {A B ω : ℝ} (hω : ω ≠ 0) :
    ⨆ t : ℝ, |A * Real.cos (ω * t) + B * Real.sin (ω * t)| = √(A ^ 2 + B ^ 2) := by
  have hle : ∀ t : ℝ, |A * Real.cos (ω * t) + B * Real.sin (ω * t)| ≤ √(A ^ 2 + B ^ 2) := by
    intro t
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (A * Real.sin (ω * t) - B * Real.cos (ω * t)),
      Real.sin_sq_add_cos_sq (ω * t)]
  refine le_antisymm (ciSup_le hle) ?_
  by_cases h0 : A ^ 2 + B ^ 2 = 0
  · rw [h0, Real.sqrt_zero]
    exact Real.iSup_nonneg fun t => abs_nonneg _
  · set z : ℂ := ⟨A, B⟩ with hzdef
    have hz : z ≠ 0 := by
      intro h
      apply h0
      have hA : A = 0 := congrArg Complex.re h
      have hB : B = 0 := congrArg Complex.im h
      rw [hA, hB]
      norm_num
    have hnorm : ‖z‖ = √(A ^ 2 + B ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]
      ring_nf
    have hpos : 0 < √(A ^ 2 + B ^ 2) := by
      rw [← hnorm]
      exact norm_pos_iff.mpr hz
    refine le_ciSup_of_le ⟨√(A ^ 2 + B ^ 2), Set.forall_mem_range.2 hle⟩ (Complex.arg z / ω) ?_
    have hωt : ω * (Complex.arg z / ω) = Complex.arg z := by field_simp
    rw [hωt, Complex.cos_arg hz, Complex.sin_arg, hnorm]
    have hval : A * (A / √(A ^ 2 + B ^ 2)) + B * (B / √(A ^ 2 + B ^ 2)) = √(A ^ 2 + B ^ 2) := by
      have hsq : √(A ^ 2 + B ^ 2) ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
      field_simp
      linarith
    rw [hzdef, hval, abs_of_pos hpos]

theorem steadyAmplitude_eq (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ ω : ℝ) :
    steadyAmplitude m c k F₀ ω = |F₀| / √(steadyStateDenominator m c k ω) := by
  have hc : 0 < (c : ℝ) := c.2
  have hk : 0 < (k : ℝ) := k.2
  have hD : 0 < steadyStateDenominator m c k ω := by
    unfold steadyStateDenominator
    rcases eq_or_ne ω 0 with rfl | hω
    · simpa using pow_pos hk 2
    · have : 0 < ((c : ℝ) * ω) ^ 2 := by positivity
      positivity
  rw [steadyAmplitude_def]
  rcases eq_or_ne ω 0 with rfl | hω
  · have h : ∀ t, particularResponse m c k F₀ 0 t = F₀ / k := by
      intro t
      simp only [particularResponse, steadyStateCos, steadyStateSin, steadyStateDenominator,
        zero_mul, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]
      field_simp
      ring
    simp only [h, ciSup_const, abs_div, abs_of_pos hk, steadyStateDenominator]
    rw [show ((k : ℝ) - m * 0 ^ 2) ^ 2 + ((c : ℝ) * 0) ^ 2 = (k : ℝ) ^ 2 by ring,
      Real.sqrt_sq hk.le]
  · simp only [particularResponse]
    rw [iSup_abs_mul_cos_add_mul_sin hω]
    have hsum : steadyStateCos m c k F₀ ω ^ 2 + steadyStateSin m c k F₀ ω ^ 2 =
        F₀ ^ 2 / steadyStateDenominator m c k ω := by
      simp only [steadyStateCos, steadyStateSin]
      field_simp
      unfold steadyStateDenominator
      ring
    rw [hsum, Real.sqrt_div' _ hD.le, Real.sqrt_sq_eq_abs]

end PhyslibExt.Mechanics.PracticalResonance
