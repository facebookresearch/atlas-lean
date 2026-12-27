/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.UnderdampedStepResponse
public import PhyslibExt.Mechanics.OscillatorResponse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential envelope of an underdamped free displacement

## 1. Overview

For an underdamped mass–spring–damper, a displacement of the form
$e^{-pt}(A \cos(\omega_1 t) + B \sin(\omega_1 t))$ stays between the envelope curves
$\pm \sqrt{A^2 + B^2}\, e^{-pt}$ and tends to zero.

The statement uses `PhyslibExt.Mechanics.OscillatorResponse.massSpringDamper`
for the underdamped regime, `PhyslibExt.Mechanics.OscillatorResponse.atlasDamping`
for $p$, and `ControlTheory.UnderdampedStep.frequency` for $\omega_1$.

## 2. Main results

- `WantedExt.Physics.underdamped_displacement_envelope`: phase-amplitude form, exponential
  envelope bound, decay to zero, phase invariance of the envelope, and non-periodicity of
  nonzero trajectories.

## 3. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*][lebl2026diffyqs]
-/

@[expose] public section

open Filter PhyslibExt.Mechanics.OscillatorResponse

namespace WantedExt.Physics

/-! ## 1. Harmonic combination helper -/

private lemma exists_phase_cos_sub (A B : ℝ) :
    ∃ γ : ℝ, ∀ θ : ℝ,
      A * Real.cos θ + B * Real.sin θ = Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (θ - γ) := by
  set C : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hsq : C ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hC : C = 0
  · refine ⟨0, fun θ => ?_⟩
    have hAB : A ^ 2 + B ^ 2 = 0 := by nlinarith
    have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    simp [hC, hA, hB]
  · have hCpos : 0 < C := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hC)
    have hunit : (A / C) ^ 2 + (B / C) ^ 2 = 1 := by
      field_simp
      linarith
    have hA_le : |A / C| ≤ 1 := by
      have : (A / C) ^ 2 ≤ 1 := by linarith [sq_nonneg (B / C)]
      nlinarith [sq_abs (A / C), abs_nonneg (A / C)]
    have hA_mem : -1 ≤ A / C ∧ A / C ≤ 1 := abs_le.mp hA_le
    set γ₀ : ℝ := Real.arccos (A / C)
    have hcos0 : Real.cos γ₀ = A / C := Real.cos_arccos hA_mem.1 hA_mem.2
    have hsin0 : Real.sin γ₀ = |B / C| := by
      rw [Real.sin_arccos]
      have h1 : 1 - (A / C) ^ 2 = (B / C) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    refine ⟨if 0 ≤ B then γ₀ else -γ₀, fun θ => ?_⟩
    split_ifs with hB
    · have hsin : Real.sin γ₀ = B / C := by
        rw [hsin0, abs_of_nonneg (div_nonneg hB hCpos.le)]
      rw [Real.cos_sub, hcos0, hsin]
      field_simp
    · push Not at hB
      have hcos : Real.cos (-γ₀) = A / C := by rw [Real.cos_neg, hcos0]
      have hsin : Real.sin (-γ₀) = B / C := by
        rw [Real.sin_neg, hsin0, abs_of_neg (div_neg_of_neg_of_pos hB hCpos)]
        ring
      rw [Real.cos_sub, hcos, hsin]
      field_simp

/-! ## 2. Envelope theorem -/

set_option linter.unusedVariables false in
/-- **Exponential envelope of an underdamped free displacement.** Let $m$, $c$ and $k$ be the
mass, the damping coefficient and the stiffness of a mass–spring–damper, all positive, and let
the oscillator be underdamped: $c^2 < 4mk$. Put $p = c/(2m)$, $\omega_0 = \sqrt{k/m}$ and
$\omega_1 = \omega_0 \sqrt{1 - (p/\omega_0)^2}$, the damped angular frequency with
$\omega_0$ as natural angular frequency and $p/\omega_0$ as damping ratio; since $k/m > 0$, this
is $\omega_1 = \sqrt{k/m - p^2}$. For real constants $A$ and $B$, let

$$
x(t) = \bigl(A \cos(\omega_1 t) + B \sin(\omega_1 t)\bigr) e^{-pt} \qquad (t \in \mathbb{R})
$$

be the displacement, and let $C = \sqrt{A^2 + B^2}$. Then:

1. for some phase $\gamma \in \mathbb{R}$, $x(t) = C e^{-pt} \cos(\omega_1 t - \gamma)$ for
   every $t$;
2. $|x(t)| \le C e^{-pt}$ for every $t \ge 0$, so $x$ lies between the envelope curves
   $-C e^{-pt}$ and $C e^{-pt}$;
3. $\lim_{t \to \infty} x(t) = 0$;
4. for every phase $\gamma'$ and every $t \ge 0$,
   $|C e^{-pt} \cos(\omega_1 t - \gamma')| \le C e^{-pt}$: a change of the phase alone leaves
   the envelope curves unchanged;
5. if $x(t + T) = x(t)$ for some $T > 0$ and every $t$, then $x(t) = 0$ for every $t$: a nonzero
   displacement of this form is not periodic, and $\omega_1$ is only the angular frequency of
   the cosine factor.

The hypotheses `hk` and `hunder` are retained verbatim from the original statement; the proof
only uses `0 < m` and `0 < c` (so `p > 0`).

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§2.4.3,
underdamping, Figure 2.4 and the footnote on the angular pseudo-frequency, pp. 101–102; §2.4.2,
p. 98, for the phase form)][lebl2026diffyqs], stated there for the solutions of
$x'' + 2px' + \omega_0^2 x = 0$ in the regime $c^2 < 4km$. -/
@[nolint unusedArguments]
theorem underdamped_displacement_envelope {m c k : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hk : 0 < k) (hunder : (massSpringDamper m c k hm hc.le hk).IsUnderdamped) (A B : ℝ) :
    let p : ℝ := atlasDamping m c
    let ω₀ : ℝ := Real.sqrt (k / m)
    let ω₁ : ℝ := ControlTheory.UnderdampedStep.frequency ω₀ (p / ω₀)
    let C : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
    let x : ℝ → ℝ := fun t =>
      Real.exp (-(p * t)) * (A * Real.cos (ω₁ * t) + B * Real.sin (ω₁ * t))
    (∃ γ : ℝ, ∀ t : ℝ, x t = C * Real.exp (-(p * t)) * Real.cos (ω₁ * t - γ)) ∧
    (∀ t : ℝ, 0 ≤ t → |x t| ≤ C * Real.exp (-(p * t))) ∧
    Filter.Tendsto x Filter.atTop (nhds 0) ∧
    (∀ γ' t : ℝ, 0 ≤ t →
      |C * Real.exp (-(p * t)) * Real.cos (ω₁ * t - γ')| ≤ C * Real.exp (-(p * t))) ∧
    (∀ T : ℝ, 0 < T → (∀ t : ℝ, x (t + T) = x t) → ∀ t : ℝ, x t = 0) := by
  dsimp only
  set p : ℝ := atlasDamping m c
  set ω₀ : ℝ := Real.sqrt (k / m)
  set ω₁ : ℝ := ControlTheory.UnderdampedStep.frequency ω₀ (p / ω₀)
  set C : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  set x : ℝ → ℝ := fun t =>
    Real.exp (-(p * t)) * (A * Real.cos (ω₁ * t) + B * Real.sin (ω₁ * t))
  have hp : 0 < p := by
    simp only [p, atlasDamping]
    positivity
  have hphase : ∃ γ : ℝ, ∀ t : ℝ,
      x t = C * Real.exp (-(p * t)) * Real.cos (ω₁ * t - γ) := by
    obtain ⟨γ, hγ⟩ := exists_phase_cos_sub A B
    refine ⟨γ, fun t => ?_⟩
    simp only [x, hγ (ω₁ * t)]
    ring
  have hbound_phase : ∀ γ' t : ℝ,
      |C * Real.exp (-(p * t)) * Real.cos (ω₁ * t - γ')| ≤ C * Real.exp (-(p * t)) := by
    intro γ' t
    have hnn : 0 ≤ C * Real.exp (-(p * t)) := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    calc C * Real.exp (-(p * t)) * |Real.cos (ω₁ * t - γ')|
        ≤ C * Real.exp (-(p * t)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hnn
      _ = C * Real.exp (-(p * t)) := mul_one _
  have hbound : ∀ t : ℝ, |x t| ≤ C * Real.exp (-(p * t)) := by
    obtain ⟨γ, hγ⟩ := hphase
    intro t
    rw [hγ t]
    exact hbound_phase γ t
  have htend : Tendsto x atTop (nhds 0) := by
    have hpt : Tendsto (fun t : ℝ => p * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hp tendsto_id
    have hneg : Tendsto (fun t : ℝ => -(p * t)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hpt
    have hexp : Tendsto (fun t : ℝ => C * Real.exp (-(p * t))) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C
    exact squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using hbound t) hexp
  refine ⟨hphase, fun t _ => hbound t, htend, fun γ' t _ => hbound_phase γ' t, ?_⟩
  intro T hT hper t
  have hiter : ∀ n : ℕ, x (t + (n : ℝ) * T) = x t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : t + ((n + 1 : ℕ) : ℝ) * T = (t + (n : ℝ) * T) + T := by
        push_cast
        ring
      rw [heq]
      exact (hper (t + (n : ℝ) * T)).trans ih
  have hseq_top : Tendsto (fun n : ℕ => t + (n : ℝ) * T) atTop atTop := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) * T) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hT tendsto_natCast_atTop_atTop
    exact Filter.tendsto_atTop_add_const_left atTop t hn
  have hto0 : Tendsto (fun n : ℕ => x (t + (n : ℝ) * T)) atTop (nhds 0) :=
    htend.comp hseq_top
  have hconst : Tendsto (fun n : ℕ => x (t + (n : ℝ) * T)) atTop (nhds (x t)) :=
    tendsto_const_nhds.congr (fun n => (hiter n).symm)
  exact tendsto_nhds_unique hconst hto0

end WantedExt.Physics
