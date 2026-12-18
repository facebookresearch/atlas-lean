/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.Ecology.TwoPatchRandomInflation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Almost sure growth rate of the two-patch model with random switching times

In the two-patch model of `Domains.Biology.Ecology.TwoPatchPeriodicInflation`, with growth rates
`u(t) - ε` and `-u(t) - ε` and symmetric dispersal rate `m > 0`, let the signal `u = ±1` switch
after independent durations `S₀, S₁, …` with a common law `μ` on `[0, ∞)` with finite mean and
`μ {0} = 0`. Benaïm, Lobry, Sari and Strickler show that the log-ratio `V = (1/2) log (x₁ / x₂)` at
the starts of the phases with `u = 1` has exactly one stationary law `ν`, and that both densities
then grow almost surely at the rate `randomSwitchingRate ε m μ ν` of their equation (42), for
positive initial densities (their Proposition 2.12). This module proves that statement for
`0 < ε < 1`; the proof does not use the bounds on `ε`.

## Main definitions

* `durationSignal S t`: the signal switching after the real durations `S₀, S₁, …`.
* `IsStationaryLogRatioLaw m μ ν`: `ν` is a probability law of the log-ratio on
  `[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]` that one cycle of two phases, with durations of
  law `μ`, maps to itself.

## Main statements

* `tendsto_log_div_randomSwitchingRate`: for `0 < ε < 1`, `m > 0` and independent, identically
  distributed durations of a law on `[0, ∞)` with finite mean and no atom at `0`, the stationary
  law is unique and the growth rate of both densities is almost surely
  `randomSwitchingRate ε m μ ν`, for positive initial densities.

## Implementation notes

For `m > 0` one cycle `v ↦ φ⁻_{s'}(φ⁺_s(v))` maps `[-a, a]`, `a = (1/2) arsinh (1/m)`, to itself
and is Lipschitz with constant `e^{-2m(s + s')}`. The backward iterates of the cycles converge
almost surely, and the law of their limit is a stationary law. Comparing two stationary laws
through `N` cycles shows that they agree on bounded Lipschitz functions up to a multiple of
`E e^{-2m (S₀ + ⋯ + S₂ₙ₋₁)}`, which tends to `0`, so they are equal. For the strong law of the
phase integrals along a solution, the log-ratio after `k + N` cycles is replaced by the image of
`0` under the last `N` cycles. This changes each term by a multiple of a product of `N`
contraction factors. Both the new terms and these errors are functions of blocks of `2N + 2`
consecutive durations, to which the strong law of large numbers applies along each residue class
of the cycles. Between the switching times, `(1/2) log (x₁ x₂) + ε t` is nondecreasing and the
log-ratio stays bounded.

## References

* M. Benaïm, C. Lobry, T. Sari and E. Strickler, *Untangling the role of temporal and spatial
  variations in persistence of populations*, Theoretical Population Biology 154 (2023), 1–26,
  https://doi.org/10.1016/j.tpb.2023.07.003; numbering of arXiv:2111.12633v2: Section 2.4,
  Remark 1, Lemma 2.11, Proposition 2.12 and Appendices H and I.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (IsTwoPatchSolution)
open Domains.Biology.Ecology.TwoPatchRandomInflation (logRatioFlow randomSwitchingRate)

open scoped Classical in
/-- **Switching signal of the two-patch model with random switching times.** For real durations
`S₀, S₁, …`, with switching times `T₀ = 0` and `Tₙ = S₀ + ⋯ + Sₙ₋₁`, the signal at time `t` is
`1` if `T₂ⱼ ≤ t < T₂ⱼ₊₁` for some `j ≥ 0`, and `-1` otherwise.

Benaïm, Lobry, Sari and Strickler take independent, identically distributed durations
`S₁, S₂, …` of a law `μ` on `[0, ∞)` with finite mean and `μ {0} = 0`, `T₀ = 0` and
`Tₙ = S₁ + ⋯ + Sₙ`, and `u = 1` on `[T₂ₙ, T₂ₙ₊₁)` and `u = -1` on `[T₂ₙ₊₁, T₂ₙ₊₂)`; here the
durations are indexed from `0`.

Source: Benaïm, Lobry, Sari and Strickler (2023), Section 2.4.1. -/
noncomputable def durationSignal (S : ℕ → ℝ) (t : ℝ) : ℝ :=
  if ∃ j : ℕ, ∑ k ∈ Finset.range (2 * j), S k ≤ t ∧ t < ∑ k ∈ Finset.range (2 * j + 1), S k
  then 1 else -1

/-- **Stationary log-ratio law of the two-patch model with random switching times.** For a
real `m` and a measure `μ` on `ℝ`, let `a = (1/2) arsinh (1/m)`, with `1 / 0` read as `0`. A
measure `ν` on `ℝ` is stationary when it is a probability measure, gives measure `0` to the
complement of `[-a, a]`, and equals the image of `(ν ⊗ μ) ⊗ μ` under
`((v, s), s') ↦ φ⁻_{s'}(φ⁺_s(v))`, where `φ⁺ = logRatioFlow m 1` and `φ⁻ = logRatioFlow m (-1)`.

Benaïm, Lobry, Sari and Strickler consider, for `m > 0` and durations of a law `μ` on `[0, ∞)`
with finite mean and `μ {0} = 0`, the limit law `V∞⁻` of the log-ratio after an even number of
switches, which lies in `[V_m⁻, V_m⁺]` with `V_m^± = ±(1/2) arsinh (1/m)` (their Lemma 2.11 and
equation (20)).

Source: Benaïm, Lobry, Sari and Strickler (2023), Lemma 2.11 and Appendix H. -/
def IsStationaryLogRatioLaw (m : ℝ) (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ν (Icc (-(Real.arsinh (1 / m) / 2)) (Real.arsinh (1 / m) / 2))ᶜ = 0 ∧
    ν = ((ν.prod μ).prod μ).map fun p => logRatioFlow m (-1) p.2 (logRatioFlow m 1 p.1.2 p.1.1)

open Domains.Biology.Ecology.TwoPatchPeriodicInflation (phaseFlow hasDerivAt_phaseFlow
  smul_le_phaseFlow)

/-! ### The log-ratio along one phase -/

private lemma phase_pos {m u s : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (hs : 0 ≤ s) (v : ℝ) :
    0 < (phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).1 ∧
      0 < (phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).2 := by
  have hx : (0 : ℝ × ℝ) ≤ (Real.exp v, Real.exp (-v)) :=
    Prod.le_def.2 ⟨(Real.exp_pos v).le, (Real.exp_pos _).le⟩
  have h := Prod.le_def.1 (smul_le_phaseFlow (ε := 0) hm hu hs hx)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  exact ⟨lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h.1,
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h.2⟩

private lemma logRatioFlow_zero (m u v : ℝ) : logRatioFlow m u 0 v = v := by
  simp only [logRatioFlow, phaseFlow, mul_zero, Real.exp_zero, Real.cosh_zero, Real.sinh_zero,
    zero_div, zero_mul, add_zero, one_mul]
  rw [← Real.exp_sub, Real.log_exp]
  ring

private lemma hasDerivAt_logRatioFlow {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (v : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    HasDerivAt (fun s => logRatioFlow m u s v) (u - m * Real.sinh (2 * logRatioFlow m u s v))
      s := by
  set x₀ : ℝ × ℝ := (Real.exp v, Real.exp (-v)) with hx₀
  have hy := hasDerivAt_phaseFlow 0 m hu x₀ s
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := phaseFlow 0 m u s x₀)).comp_hasDerivAt s hy
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := phaseFlow 0 m u s x₀)).comp_hasDerivAt s hy
  obtain ⟨p1, p2⟩ := phase_pos hm hu hs v
  have hL := ((h1.div h2 p2.ne').log (div_pos p1 p2).ne').div_const 2
  change HasDerivAt (fun s => Real.log ((Prod.fst ∘ fun s => phaseFlow 0 m u s x₀) s /
    (Prod.snd ∘ fun s => phaseFlow 0 m u s x₀) s) / 2) _ s
  convert hL using 1
  simp only [Function.comp_apply, Pi.div_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  set y₁ := (phaseFlow 0 m u s x₀).1
  set y₂ := (phaseFlow 0 m u s x₀).2
  have hlog : 2 * logRatioFlow m u s v = Real.log (y₁ / y₂) := by
    simp only [logRatioFlow, y₁, y₂, hx₀]
    ring
  rw [hlog, Real.sinh_log (div_pos p1 p2)]
  field_simp
  ring

private lemma m_sinh_equilibrium {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) :
    m * Real.sinh (2 * (u * (Real.arsinh (1 / m) / 2))) = u := by
  have h2 : 2 * (u * (Real.arsinh (1 / m) / 2)) = u * Real.arsinh (1 / m) := by ring
  rw [h2]
  rcases sq_eq_one_iff.1 hu with rfl | rfl
  · rw [one_mul, Real.sinh_arsinh]
    field_simp
  · rw [neg_one_mul, Real.sinh_neg, Real.sinh_arsinh]
    field_simp

-- Two solutions of `V' = u - m sinh (2V)` approach each other at rate `2m`.
private lemma abs_sub_le_of_ode {m u : ℝ} (hm : 0 ≤ m) {f g : ℝ → ℝ}
    (hf : ∀ r, 0 ≤ r → HasDerivAt f (u - m * Real.sinh (2 * f r)) r)
    (hg : ∀ r, 0 ≤ r → HasDerivAt g (u - m * Real.sinh (2 * g r)) r) {r : ℝ} (hr : 0 ≤ r) :
    |f r - g r| ≤ Real.exp (-(2 * m * r)) * |f 0 - g 0| := by
  have hGd : ∀ r, 0 ≤ r → HasDerivAt (fun r => (f r - g r) ^ 2 * Real.exp (4 * m * r))
      (2 * (f r - g r) * ((u - m * Real.sinh (2 * f r)) - (u - m * Real.sinh (2 * g r))) *
          Real.exp (4 * m * r) + (f r - g r) ^ 2 * (Real.exp (4 * m * r) * (4 * m))) r := by
    intro r hr
    have h1 := ((hf r hr).sub (hg r hr)).pow 2
    have h2 := ((hasDerivAt_id' r).const_mul (4 * m)).exp
    convert h1.mul h2 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.sub_apply]
    ring
  have hanti : AntitoneOn (fun r => (f r - g r) ^ 2 * Real.exp (4 * m * r)) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun r hr => (hGd r hr).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun r hr => (hGd r (le_of_lt hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(hGd r (le_of_lt hr)).deriv]
      have hmono : 0 ≤ (f r - g r) *
          ((Real.sinh (2 * f r) - 2 * f r) - (Real.sinh (2 * g r) - 2 * g r)) := by
        rcases le_total (g r) (f r) with h | h
        · have := Real.sinh_sub_id_strictMono.monotone (show 2 * g r ≤ 2 * f r by linarith)
          exact mul_nonneg (by linarith) (by linarith)
        · have := Real.sinh_sub_id_strictMono.monotone (show 2 * f r ≤ 2 * g r by linarith)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have he := Real.exp_pos (4 * m * r)
      have hval : 2 * (f r - g r) * ((u - m * Real.sinh (2 * f r)) -
          (u - m * Real.sinh (2 * g r))) * Real.exp (4 * m * r) +
          (f r - g r) ^ 2 * (Real.exp (4 * m * r) * (4 * m)) =
          -(2 * (m * Real.exp (4 * m * r)) * ((f r - g r) *
            ((Real.sinh (2 * f r) - 2 * f r) - (Real.sinh (2 * g r) - 2 * g r)))) := by
        ring
      rw [hval]
      have := mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hm he.le)) hmono
      linarith
  have hle := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  have hsq : (f r - g r) ^ 2 ≤ (Real.exp (-(2 * m * r)) * |f 0 - g 0|) ^ 2 := by
    have he : Real.exp (-(2 * m * r)) ^ 2 * Real.exp (4 * m * r) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [mul_pow, sq_abs]
    calc (f r - g r) ^ 2
        = (f r - g r) ^ 2 * Real.exp (4 * m * r) * Real.exp (-(2 * m * r)) ^ 2 := by
          rw [mul_assoc, mul_comm (Real.exp (4 * m * r)), he, mul_one]
      _ ≤ (f 0 - g 0) ^ 2 * Real.exp (-(2 * m * r)) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq hsq (by positivity)

private lemma abs_logRatioFlow_sub_le {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (v w : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    |logRatioFlow m u r v - logRatioFlow m u r w| ≤ Real.exp (-(2 * m * r)) * |v - w| := by
  have h := abs_sub_le_of_ode (f := fun r => logRatioFlow m u r v)
    (g := fun r => logRatioFlow m u r w) hm (fun r hr => hasDerivAt_logRatioFlow hm hu v hr)
    (fun r hr => hasDerivAt_logRatioFlow hm hu w hr) hr
  simpa only [logRatioFlow_zero] using h

private lemma logRatioFlow_equilibrium {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) {r : ℝ}
    (hr : 0 ≤ r) :
    logRatioFlow m u r (u * (Real.arsinh (1 / m) / 2)) = u * (Real.arsinh (1 / m) / 2) := by
  set e := u * (Real.arsinh (1 / m) / 2)
  have h := abs_sub_le_of_ode (f := fun r => logRatioFlow m u r e) (g := fun _ => e) hm.le
    (fun r hr => hasDerivAt_logRatioFlow hm.le hu e hr)
    (fun r _ => by
      rw [m_sinh_equilibrium hm hu, sub_self]
      exact hasDerivAt_const r e) hr
  simp only [logRatioFlow_zero, sub_self, abs_zero, mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

private lemma logRatioFlow_mono {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r)
    {v w : ℝ} (hvw : v ≤ w) : logRatioFlow m u r v ≤ logRatioFlow m u r w := by
  obtain ⟨p1, p2⟩ := phase_pos hm hu hr v
  obtain ⟨q1, q2⟩ := phase_pos hm hu hr w
  unfold logRatioFlow
  refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos p1 p2) ?_) zero_le_two
  rw [div_le_div_iff₀ p2 q2]
  set c := Real.cosh (√(1 + m ^ 2) * r)
  set S := Real.sinh (√(1 + m ^ 2) * r)
  set t := S / √(1 + m ^ 2) with ht_def
  set E := Real.exp (-(m + 0) * r)
  have hω : 0 < √(1 + m ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ht : t ^ 2 * (1 + m ^ 2) = S ^ 2 := by
    rw [ht_def, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hcs : c ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have key : (phaseFlow 0 m u r (Real.exp w, Real.exp (-w))).1 *
        (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).2 -
      (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).1 *
        (phaseFlow 0 m u r (Real.exp w, Real.exp (-w))).2 =
      E ^ 2 * (Real.exp w * Real.exp (-v) - Real.exp v * Real.exp (-w)) := by
    simp only [phaseFlow]
    rw [← ht_def]
    linear_combination (E ^ 2 * (Real.exp w * Real.exp (-v) - Real.exp v * Real.exp (-w))) *
      hcs - (E ^ 2 * (Real.exp w * Real.exp (-v) - Real.exp v * Real.exp (-w))) * ht -
      (E ^ 2 * (Real.exp w * Real.exp (-v) - Real.exp v * Real.exp (-w))) * t ^ 2 * hu
  have hexp : Real.exp v * Real.exp (-w) ≤ Real.exp w * Real.exp (-v) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  nlinarith [sq_nonneg E]

-- Along a phase, the log-ratio stays between its initial value and the equilibrium.
private lemma abs_logRatioFlow_le {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) (v : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    |logRatioFlow m u r v| ≤ max |v| (Real.arsinh (1 / m) / 2) := by
  set a := Real.arsinh (1 / m) / 2
  have ha : 0 ≤ a := div_nonneg (Real.arsinh_nonneg_iff.2 (by positivity)) zero_le_two
  set e := u * a
  have he : |e| = a := by
    rcases sq_eq_one_iff.1 hu with rfl | rfl <;> simp [e, abs_of_nonneg ha]
  have heq : logRatioFlow m u r e = e := logRatioFlow_equilibrium hm hu hr
  have hc := abs_logRatioFlow_sub_le hm.le hu v e hr
  rw [heq] at hc
  have he1 : Real.exp (-(2 * m * r)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hc' : |logRatioFlow m u r v - e| ≤ |v - e| :=
    hc.trans (mul_le_of_le_one_left (abs_nonneg _) he1)
  have hea : -a ≤ e ∧ e ≤ a := abs_le.1 he.le
  have hva := le_max_left |v| a
  have hab := le_max_right |v| a
  have hv1 := le_abs_self v
  have hv2 := neg_abs_le v
  rw [abs_le] at hc' ⊢
  rcases le_total v e with h | h
  · have h1 := logRatioFlow_mono hm.le hu hr h
    rw [heq] at h1
    rw [abs_of_nonpos (by linarith : v - e ≤ 0)] at hc'
    constructor <;> linarith
  · have h1 := logRatioFlow_mono hm.le hu hr h
    rw [heq] at h1
    rw [abs_of_nonneg (by linarith : 0 ≤ v - e)] at hc'
    constructor <;> linarith

/-! ### Clamped phases, cycles and phase integrals -/

-- The log-ratio after a phase of duration `max s 0`.
private noncomputable def psi (m u s v : ℝ) : ℝ := logRatioFlow m u (max s 0) v

private lemma continuous_psi {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) :
    Continuous fun p : ℝ × ℝ => psi m u p.1 p.2 := by
  have hy : Continuous fun p : ℝ × ℝ =>
      phaseFlow 0 m u (max p.1 0) (Real.exp p.2, Real.exp (-p.2)) := by
    unfold phaseFlow
    fun_prop
  have hpos := fun p : ℝ × ℝ => phase_pos hm hu (le_max_right p.1 0) p.2
  unfold psi logRatioFlow
  exact ((hy.fst.div hy.snd fun p => (hpos p).2.ne').log
    fun p => (div_pos (hpos p).1 (hpos p).2).ne').div_const 2

private lemma abs_psi_le {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) (s v : ℝ) :
    |psi m u s v| ≤ max |v| (Real.arsinh (1 / m) / 2) :=
  abs_logRatioFlow_le hm hu v (le_max_right s 0)

private lemma abs_psi_sub_le {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (s v w : ℝ) :
    |psi m u s v - psi m u s w| ≤ Real.exp (-(2 * m * max s 0)) * |v - w| :=
  abs_logRatioFlow_sub_le hm hu v w (le_max_right s 0)

-- One cycle: a phase with `u = 1` of duration `s`, then a phase with `u = -1` of duration `s'`.
private noncomputable def cyc (m v s s' : ℝ) : ℝ := psi m (-1) s' (psi m 1 s v)

private lemma abs_cyc_le {m : ℝ} (hm : 0 < m) (v s s' : ℝ) :
    |cyc m v s s'| ≤ max |v| (Real.arsinh (1 / m) / 2) := by
  have h1 := abs_psi_le (u := 1) hm (by norm_num) s v
  have h2 := abs_psi_le (u := -1) hm (by norm_num) s' (psi m 1 s v)
  exact h2.trans (max_le h1 (le_max_right _ _))

private lemma abs_cyc_sub_le {m : ℝ} (hm : 0 ≤ m) (v w s s' : ℝ) :
    |cyc m v s s' - cyc m w s s'| ≤
      Real.exp (-(2 * m * (max s 0 + max s' 0))) * |v - w| := by
  have h1 := abs_psi_sub_le (u := 1) hm (by norm_num) s v w
  have h2 := abs_psi_sub_le (u := -1) hm (by norm_num) s' (psi m 1 s v) (psi m 1 s w)
  have he : Real.exp (-(2 * m * (max s 0 + max s' 0))) =
      Real.exp (-(2 * m * max s' 0)) * Real.exp (-(2 * m * max s 0)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

private lemma continuous_cyc {m : ℝ} (hm : 0 ≤ m) :
    Continuous fun q : ℝ × ℝ × ℝ => cyc m q.1 q.2.1 q.2.2 := by
  have h1 := continuous_psi (u := 1) hm (by norm_num)
  have h2 := continuous_psi (u := -1) hm (by norm_num)
  have h3 : Continuous fun q : ℝ × ℝ × ℝ => psi m 1 q.2.1 q.1 :=
    h1.comp (continuous_fst.comp continuous_snd |>.prodMk continuous_fst)
  exact h2.comp ((continuous_snd.comp continuous_snd).prodMk h3)

-- The phase integral of `m (cosh (2V) - 1)` over a phase of duration `max s 0`.
private noncomputable def gc (m u v s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..max s 0, m * (Real.cosh (2 * logRatioFlow m u (max r 0) v) - 1)

private lemma continuous_integrand {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (v : ℝ) :
    Continuous fun r => m * (Real.cosh (2 * logRatioFlow m u (max r 0) v) - 1) := by
  have h : Continuous fun r => psi m u r v :=
    (continuous_psi hm hu).comp (continuous_id.prodMk continuous_const)
  exact continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul h)).sub
    continuous_const)

private lemma continuous_gc {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) :
    Continuous fun p : ℝ × ℝ => gc m u p.1 p.2 := by
  have hf : Continuous (Function.uncurry fun (p : ℝ × ℝ) (r : ℝ) =>
      m * (Real.cosh (2 * logRatioFlow m u (max r 0) p.1) - 1)) := by
    have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => psi m u q.2 q.1.1 :=
      (continuous_psi hm hu).comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    exact continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.mul h2)).sub
      continuous_const)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
    (continuous_snd.max continuous_const)

private lemma gc_eq {m u : ℝ} (v : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    gc m u v s = ∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m u r v) - 1) := by
  unfold gc
  rw [max_eq_left hs]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs] at hr
  simp only [max_eq_left hr.1]

private lemma integrand_nonneg {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    0 ≤ m * (Real.cosh (2 * x) - 1) :=
  mul_nonneg hm (sub_nonneg.2 (Real.one_le_cosh _))

private lemma gc_nonneg {m u : ℝ} (hm : 0 ≤ m) (v s : ℝ) : 0 ≤ gc m u v s :=
  intervalIntegral.integral_nonneg (le_max_right s 0) fun _ _ => integrand_nonneg hm _

private lemma gc_mono {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (v : ℝ) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) : gc m u v r ≤ gc m u v s := by
  unfold gc
  rw [max_eq_left hr, max_eq_left (hr.trans hrs)]
  have hc := continuous_integrand hm hu v
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := r) (c := s)
    (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hrs fun _ _ => integrand_nonneg hm _)

private lemma gc_le {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) {v B : ℝ} (hv : |v| ≤ B)
    (haB : Real.arsinh (1 / m) / 2 ≤ B) (s : ℝ) :
    gc m u v s ≤ m * (Real.cosh (2 * B) - 1) * |s| := by
  have hc := continuous_integrand hm.le hu v
  have hle : gc m u v s ≤ ∫ _ in (0 : ℝ)..max s 0, m * (Real.cosh (2 * B) - 1) := by
    refine intervalIntegral.integral_mono_on (le_max_right s 0) (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun r _ => ?_
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) hm.le
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_two]
    have h1 := abs_logRatioFlow_le hm hu v (le_max_right r 0)
    have hB : 0 ≤ B := (abs_nonneg v).trans hv
    rw [abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (h1.trans (max_le hv haB)) zero_le_two
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  have hK : 0 ≤ m * (Real.cosh (2 * B) - 1) := integrand_nonneg hm.le B
  calc gc m u v s ≤ max s 0 * (m * (Real.cosh (2 * B) - 1)) := hle
    _ ≤ |s| * (m * (Real.cosh (2 * B) - 1)) :=
        mul_le_mul_of_nonneg_right (max_le (le_abs_self s) (abs_nonneg s)) hK
    _ = _ := by ring

-- For `|x|, |y| ≤ B`, `|cosh (2x) - cosh (2y)| ≤ 2 sinh (2B) |x - y|`.
private lemma abs_cosh_two_mul_sub_le {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |Real.cosh (2 * x) - Real.cosh (2 * y)| ≤ 2 * Real.sinh (2 * B) * |x - y| := by
  have hxs : x ∈ Icc (-B) B := abs_le.1 hx
  have hys : y ∈ Icc (-B) B := abs_le.1 hy
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Real.cosh (2 * z)) (f' := fun z => Real.sinh (2 * z) * 2)
    (s := Icc (-B) B) (C := 2 * Real.sinh (2 * B))
    (fun z _ => by
      simpa using (((hasDerivAt_id' z).const_mul 2).cosh).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_mul, Real.abs_sinh, abs_two, mul_comm]
      gcongr
      rw [abs_mul, abs_two]
      have : |z| ≤ B := abs_le.2 hz
      exact Real.sinh_le_sinh.2 (by linarith))
    (convex_Icc _ _) hys hxs
  simpa [Real.norm_eq_abs] using key

private lemma abs_gc_sub_le {m u : ℝ} (hm : 0 < m) (hu : u ^ 2 = 1) {v w B : ℝ} (hv : |v| ≤ B)
    (hw : |w| ≤ B) (haB : Real.arsinh (1 / m) / 2 ≤ B) (s : ℝ) :
    |gc m u v s - gc m u w s| ≤ Real.sinh (2 * B) * |v - w| := by
  set s' := max s 0 with hs'
  have hs0 : 0 ≤ s' := le_max_right s 0
  set K := m * (2 * Real.sinh (2 * B)) * |v - w| with hK
  have hB : 0 ≤ B := (abs_nonneg v).trans hv
  have hS : 0 ≤ Real.sinh (2 * B) := Real.sinh_nonneg_iff.2 (by positivity)
  have hsub : gc m u v s - gc m u w s = ∫ r in (0 : ℝ)..s',
      (m * (Real.cosh (2 * logRatioFlow m u (max r 0) v) - 1) -
        m * (Real.cosh (2 * logRatioFlow m u (max r 0) w) - 1)) :=
    (intervalIntegral.integral_sub ((continuous_integrand hm.le hu v).intervalIntegrable _ _)
      ((continuous_integrand hm.le hu w).intervalIntegrable _ _)).symm
  have hbound : ∀ r ∈ Ioc (0 : ℝ) s',
      ‖m * (Real.cosh (2 * logRatioFlow m u (max r 0) v) - 1) -
        m * (Real.cosh (2 * logRatioFlow m u (max r 0) w) - 1)‖ ≤
        K * Real.exp ((-(2 * m)) * r) := by
    intro r hr
    rw [max_eq_left hr.1.le]
    have h1 := abs_logRatioFlow_le hm hu v hr.1.le
    have h2 := abs_logRatioFlow_le hm hu w hr.1.le
    have hcosh := abs_cosh_two_mul_sub_le (h1.trans (max_le hv haB)) (h2.trans (max_le hw haB))
    have hcon := abs_logRatioFlow_sub_le hm.le hu v w hr.1.le
    rw [Real.norm_eq_abs]
    calc |m * (Real.cosh (2 * logRatioFlow m u r v) - 1) -
          m * (Real.cosh (2 * logRatioFlow m u r w) - 1)|
        = m * |Real.cosh (2 * logRatioFlow m u r v) - Real.cosh (2 * logRatioFlow m u r w)| := by
          rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
          ring_nf
      _ ≤ m * (2 * Real.sinh (2 * B) *
            |logRatioFlow m u r v - logRatioFlow m u r w|) :=
          mul_le_mul_of_nonneg_left hcosh hm.le
      _ ≤ m * (2 * Real.sinh (2 * B) * (Real.exp (-(2 * m * r)) * |v - w|)) := by
          gcongr
      _ = K * Real.exp ((-(2 * m)) * r) := by
          rw [hK]
          ring_nf
  have hexpint : IntervalIntegrable (fun r => K * Real.exp ((-(2 * m)) * r)) volume 0 s' :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hle := intervalIntegral.norm_integral_le_of_norm_le hs0
    (Eventually.of_forall fun r hr => hbound r hr) hexpint
  have hcalc : ∫ r in (0 : ℝ)..s', K * Real.exp ((-(2 * m)) * r) =
      K * ((1 - Real.exp (-(2 * m * s'))) / (2 * m)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun r => Real.exp r) (by linarith : -(2 * m) ≠ 0),
      integral_exp, smul_eq_mul]
    congr 1
    rw [mul_zero, Real.exp_zero]
    field_simp
    ring_nf
  rw [hsub, ← Real.norm_eq_abs]
  refine hle.trans ?_
  rw [hcalc]
  have he : 0 < Real.exp (-(2 * m * s')) := Real.exp_pos _
  have hK0 : 0 ≤ K := by positivity
  calc K * ((1 - Real.exp (-(2 * m * s'))) / (2 * m))
      ≤ K * (1 / (2 * m)) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = Real.sinh (2 * B) * |v - w| := by
        rw [hK]
        field_simp

-- The phase integrals of one cycle.
private noncomputable def cycG (m v s s' : ℝ) : ℝ := gc m 1 v s + gc m (-1) (psi m 1 s v) s'

private lemma cycG_nonneg {m : ℝ} (hm : 0 ≤ m) (v s s' : ℝ) : 0 ≤ cycG m v s s' :=
  add_nonneg (gc_nonneg hm _ _) (gc_nonneg hm _ _)

private lemma cycG_le {m : ℝ} (hm : 0 < m) {v B : ℝ} (hv : |v| ≤ B)
    (haB : Real.arsinh (1 / m) / 2 ≤ B) (s s' : ℝ) :
    cycG m v s s' ≤ m * (Real.cosh (2 * B) - 1) * (|s| + |s'|) := by
  have h1 := gc_le (u := 1) hm (by norm_num) hv haB s
  have h2 := gc_le (u := -1) hm (by norm_num)
    ((abs_psi_le (u := 1) hm (by norm_num) s v).trans (max_le hv haB)) haB s'
  unfold cycG
  linarith

private lemma abs_cycG_sub_le {m : ℝ} (hm : 0 < m) {v w B : ℝ} (hv : |v| ≤ B) (hw : |w| ≤ B)
    (haB : Real.arsinh (1 / m) / 2 ≤ B) (s s' : ℝ) :
    |cycG m v s s' - cycG m w s s'| ≤ 2 * Real.sinh (2 * B) * |v - w| := by
  have hB : 0 ≤ B := (abs_nonneg v).trans hv
  have hS : 0 ≤ Real.sinh (2 * B) := Real.sinh_nonneg_iff.2 (by positivity)
  have h1 := abs_gc_sub_le (u := 1) hm (by norm_num) hv hw haB s
  have hpv := (abs_psi_le (u := 1) hm (by norm_num) s v).trans (max_le hv haB)
  have hpw := (abs_psi_le (u := 1) hm (by norm_num) s w).trans (max_le hw haB)
  have h2 := abs_gc_sub_le (u := -1) hm (by norm_num) hpv hpw haB s'
  have h3 := abs_psi_sub_le (u := 1) hm.le (by norm_num) s v w
  have he : Real.exp (-(2 * m * max s 0)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [le_max_right s 0])
  have h4 : |psi m 1 s v - psi m 1 s w| ≤ |v - w| :=
    h3.trans (mul_le_of_le_one_left (abs_nonneg _) he)
  unfold cycG
  calc |gc m 1 v s + gc m (-1) (psi m 1 s v) s' - (gc m 1 w s + gc m (-1) (psi m 1 s w) s')|
      ≤ |gc m 1 v s - gc m 1 w s| + |gc m (-1) (psi m 1 s v) s' - gc m (-1) (psi m 1 s w) s'| := by
        rw [show gc m 1 v s + gc m (-1) (psi m 1 s v) s' - (gc m 1 w s + gc m (-1) (psi m 1 s w) s')
          = (gc m 1 v s - gc m 1 w s) + (gc m (-1) (psi m 1 s v) s' - gc m (-1) (psi m 1 s w) s')
          by ring]
        exact abs_add_le _ _
    _ ≤ Real.sinh (2 * B) * |v - w| + Real.sinh (2 * B) * |v - w| :=
        add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h4 hS))
    _ = _ := by ring

private lemma continuous_cycG {m : ℝ} (hm : 0 ≤ m) :
    Continuous fun q : ℝ × ℝ × ℝ => cycG m q.1 q.2.1 q.2.2 := by
  have h1 := continuous_gc (u := 1) hm (by norm_num)
  have h2 := continuous_gc (u := -1) hm (by norm_num)
  have hp : Continuous fun q : ℝ × ℝ × ℝ => psi m 1 q.2.1 q.1 :=
    (continuous_psi (u := 1) hm (by norm_num)).comp
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
  have hA : Continuous fun q : ℝ × ℝ × ℝ => gc m 1 q.1 q.2.1 :=
    h1.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hB : Continuous fun q : ℝ × ℝ × ℝ => gc m (-1) (psi m 1 q.2.1 q.1) q.2.2 :=
    h2.comp (f := fun q : ℝ × ℝ × ℝ => (psi m 1 q.2.1 q.1, q.2.2))
      (hp.prodMk (continuous_snd.comp continuous_snd))
  exact hA.add hB

/-! ### Iterated cycles -/

-- Forward iteration of the cycles with durations `x 0, x 1, …`, from `v`.
private noncomputable def fwd (m : ℝ) (x : ℕ → ℝ) (v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => cyc m (fwd m x v n) (x (2 * n)) (x (2 * n + 1))

-- Backward iteration: the first cycle is applied last.
private noncomputable def bwd (m : ℝ) (x : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, v => v
  | n + 1, v => bwd m x n (cyc m v (x (2 * n)) (x (2 * n + 1)))

-- The contraction factor of the first `n` cycles.
private noncomputable def contr (m : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(2 * m * ∑ i ∈ Finset.range (2 * n), max (x i) 0))

private lemma contr_succ (m : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    contr m x (n + 1) =
      contr m x n * Real.exp (-(2 * m * (max (x (2 * n)) 0 + max (x (2 * n + 1)) 0))) := by
  unfold contr
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
    ← Real.exp_add]
  ring_nf

private lemma contr_nonneg (m : ℝ) (x : ℕ → ℝ) (n : ℕ) : 0 ≤ contr m x n :=
  (Real.exp_pos _).le

private lemma contr_le_one {m : ℝ} (hm : 0 ≤ m) (x : ℕ → ℝ) (n : ℕ) : contr m x n ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (mul_nonneg zero_le_two hm)
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)))

private lemma measurable_contr (m : ℝ) (n : ℕ) : Measurable fun x : ℕ → ℝ => contr m x n := by
  unfold contr
  fun_prop

private lemma abs_fwd_le {m : ℝ} (hm : 0 < m) (x : ℕ → ℝ) (v : ℝ) (n : ℕ) :
    |fwd m x v n| ≤ max |v| (Real.arsinh (1 / m) / 2) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact (abs_cyc_le hm _ _ _).trans (max_le ih (le_max_right _ _))

private lemma abs_fwd_sub_le {m : ℝ} (hm : 0 ≤ m) (x : ℕ → ℝ) (v w : ℝ) (n : ℕ) :
    |fwd m x v n - fwd m x w n| ≤ contr m x n * |v - w| := by
  induction n with
  | zero => simp [fwd, contr]
  | succ n ih =>
    simp only [fwd]
    rw [contr_succ]
    calc _ ≤ Real.exp (-(2 * m * (max (x (2 * n)) 0 + max (x (2 * n + 1)) 0))) *
          |fwd m x v n - fwd m x w n| := abs_cyc_sub_le hm _ _ _ _
      _ ≤ Real.exp (-(2 * m * (max (x (2 * n)) 0 + max (x (2 * n + 1)) 0))) *
          (contr m x n * |v - w|) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by ring

private lemma fwd_add (m : ℝ) (x : ℕ → ℝ) (v : ℝ) (k n : ℕ) :
    fwd m x v (k + n) = fwd m (fun i => x (2 * k + i)) (fwd m x v k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc]
    simp only [fwd]
    rw [ih, show 2 * (k + n) = 2 * k + 2 * n by ring,
      show 2 * k + 2 * n + 1 = 2 * k + (2 * n + 1) by ring]

private lemma abs_bwd_le {m : ℝ} (hm : 0 < m) (x : ℕ → ℝ) (n : ℕ) (v : ℝ) :
    |bwd m x n v| ≤ max |v| (Real.arsinh (1 / m) / 2) := by
  induction n generalizing v with
  | zero => exact le_max_left _ _
  | succ n ih =>
    simp only [bwd]
    exact (ih _).trans (max_le (abs_cyc_le hm _ _ _) (le_max_right _ _))

private lemma abs_bwd_sub_le {m : ℝ} (hm : 0 ≤ m) (x : ℕ → ℝ) (n : ℕ) (v w : ℝ) :
    |bwd m x n v - bwd m x n w| ≤ contr m x n * |v - w| := by
  induction n generalizing v w with
  | zero => simp [bwd, contr]
  | succ n ih =>
    simp only [bwd]
    refine (ih _ _).trans ?_
    rw [contr_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_cyc_sub_le hm _ _ _ _) (contr_nonneg m x n)

private lemma bwd_succ (m : ℝ) (x : ℕ → ℝ) (n : ℕ) (v : ℝ) :
    bwd m x (n + 1) v = cyc m (bwd m (fun i => x (2 + i)) n v) (x 0) (x 1) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [bwd, ih]
    simp only [bwd]
    rw [show 2 + 2 * n = 2 * (n + 1) by ring, show 2 + (2 * n + 1) = 2 * (n + 1) + 1 by ring]

private lemma measurable_fwd {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ => fwd m p.1 p.2 n := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    exact (continuous_cyc hm).measurable.comp (ih.prodMk
      (((measurable_pi_apply (2 * n)).comp measurable_fst).prodMk
        ((measurable_pi_apply (2 * n + 1)).comp measurable_fst)))

private lemma measurable_bwd {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ => bwd m p.1 n p.2 := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have heq : (fun p : (ℕ → ℝ) × ℝ => bwd m p.1 (n + 1) p.2) =
        (fun p : (ℕ → ℝ) × ℝ => bwd m p.1 n p.2) ∘
          (fun p : (ℕ → ℝ) × ℝ => (p.1, cyc m p.2 (p.1 (2 * n)) (p.1 (2 * n + 1)))) := by
      funext p
      simp only [bwd, Function.comp_apply]
    have hc : Measurable fun p : (ℕ → ℝ) × ℝ => cyc m p.2 (p.1 (2 * n)) (p.1 (2 * n + 1)) :=
      (continuous_cyc hm).measurable.comp
        (f := fun p : (ℕ → ℝ) × ℝ => (p.2, p.1 (2 * n), p.1 (2 * n + 1)))
        (measurable_snd.prodMk (((measurable_pi_apply (2 * n)).comp measurable_fst).prodMk
          ((measurable_pi_apply (2 * n + 1)).comp measurable_fst)))
    rw [heq]
    exact ih.comp (measurable_fst.prodMk hc)

/-! ### Real sequences -/

private lemma tendsto_of_approx {a : ℕ → ℝ} {ℓ : ℝ}
    (h : ∀ δ > 0, ∃ (b c : ℕ → ℝ) (β γ : ℝ), Tendsto b atTop (𝓝 β) ∧ Tendsto c atTop (𝓝 γ) ∧
      |β - ℓ| + γ < δ ∧ ∀ᶠ n in atTop, |a n - b n| ≤ c n) : Tendsto a atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨b, c, β, γ, hb, hc, hlt, hev⟩ := h δ hδ
  have hη : 0 < (δ - (|β - ℓ| + γ)) / 2 := by linarith
  filter_upwards [Metric.tendsto_nhds.1 hb _ hη, Metric.tendsto_nhds.1 hc _ hη, hev]
    with n h1 h2 h3
  rw [Real.dist_eq] at h1 h2 ⊢
  have e1 := abs_sub_le (a n) (b n) ℓ
  have e2 := abs_sub_le (b n) β ℓ
  have e3 := le_abs_self (c n - γ)
  linarith

private lemma tendsto_sum_sub_div {y : ℕ → ℝ} {E : ℝ} (N : ℕ)
    (h : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, y k) / n) atTop (𝓝 E)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n - N), y k) / n) atTop (𝓝 E) := by
  have h1 := h.comp (tendsto_sub_atTop_nat N)
  have h2 : Tendsto (fun n : ℕ => ((n - N : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ) - N / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ))
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub hn.le]
    field_simp
  have := h1.mul h2
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop N] with n hn
  have hn0 : ((n - N : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - N := Nat.sub_pos_of_lt hn
    positivity
  simp only [Function.comp_apply]
  field_simp

private lemma tendsto_div_of_subseq {A : ℕ → ℝ} (hA : Monotone A) (hA0 : 0 ≤ A 0) {M : ℕ}
    (hM : 0 < M) {c : ℝ}
    (h : Tendsto (fun q : ℕ => A (M * q) / ((M * q : ℕ) : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => A n / n) atTop (𝓝 c) := by
  have hq : Tendsto (fun n : ℕ => n / M) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * M, fun n hn => (Nat.le_div_iff_mul_le hM).2 hn⟩
  have hlow : Tendsto (fun q : ℕ => A (M * q) / ((M * (q + 1) : ℕ) : ℝ)) atTop (𝓝 c) := by
    have h2 : Tendsto (fun q : ℕ => (q : ℝ) / (q + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have := h.mul h2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hup : Tendsto (fun q : ℕ => A (M * (q + 1)) / ((M * q : ℕ) : ℝ)) atTop (𝓝 c) := by
    have h1 := h.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun q : ℕ => (1 : ℝ) + 1 / q) atTop (𝓝 1) := by
      have h0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using h0.add tendsto_one_div_atTop_nhds_zero_nat
    have := h1.mul h2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    push_cast
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hq) (hup.comp hq) ?_ ?_
  · filter_upwards [eventually_ge_atTop M] with n hn
    simp only [Function.comp_apply]
    have h1 : M * (n / M) ≤ n := Nat.mul_div_le n M
    have h2 : n < M * (n / M + 1) := by
      rw [mul_add, mul_one]
      exact Nat.lt_mul_div_succ n hM
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le hM hn
      positivity
    have hA1 : 0 ≤ A (M * (n / M)) := hA0.trans (hA (Nat.zero_le _))
    calc A (M * (n / M)) / ((M * (n / M + 1) : ℕ) : ℝ) ≤ A (M * (n / M)) / n :=
          div_le_div_of_nonneg_left hA1 hn0 (by exact_mod_cast h2.le)
      _ ≤ A n / n := div_le_div_of_nonneg_right (hA h1) hn0.le
  · filter_upwards [eventually_ge_atTop M] with n hn
    simp only [Function.comp_apply]
    have h1 : M * (n / M) ≤ n := Nat.mul_div_le n M
    have h2 : n ≤ M * (n / M + 1) := by
      rw [mul_add, mul_one]
      exact (Nat.lt_mul_div_succ n hM).le
    have hq1 : 0 < n / M := Nat.div_pos hn hM
    have hMq : (0 : ℝ) < ((M * (n / M) : ℕ) : ℝ) := by
      have : 0 < M * (n / M) := Nat.mul_pos hM hq1
      exact_mod_cast this
    have hA1 : 0 ≤ A (M * (n / M + 1)) := hA0.trans (hA (Nat.zero_le _))
    calc A n / n ≤ A (M * (n / M + 1)) / n := div_le_div_of_nonneg_right (hA h2) (Nat.cast_nonneg _)
      _ ≤ A (M * (n / M + 1)) / ((M * (n / M) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hA1 hMq (by exact_mod_cast h1)

private lemma sum_range_mul_eq (f : ℕ → ℝ) (M q : ℕ) :
    ∑ k ∈ Finset.range (M * q), f k =
      ∑ r ∈ Finset.range M, ∑ i ∈ Finset.range q, f (r + M * i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show M * (q + 1) = M * q + M by ring, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [add_comm]

-- If the averages of `s` tend to `c > 0`, the partial sums tend to infinity.
private lemma tendsto_sum_atTop {s : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, s i) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, s i) atTop atTop := by
  have := h.pos_mul_atTop hc tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Independent identically distributed durations -/

section Durations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma map_shift_eq (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) (j : ℕ) :
    P.map (fun ω n => S (j + n) ω) = Measure.infinitePi (fun _ : ℕ => P.map (S 0)) := by
  have h := (hind.precomp (g := fun n => j + n) (add_right_injective j)).map_fun_eq_infinitePi_map
    (fun n => hS (j + n))
  rw [h]
  congr 1
  funext n
  exact (hident (j + n)).map_eq

omit [IsProbabilityMeasure P] in
private lemma identDistrib_shift (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) {β : Type*} [MeasurableSpace β]
    {Φ : (ℕ → ℝ) → β} (hΦ : Measurable Φ) (j : ℕ) :
    IdentDistrib (fun ω => Φ (fun n => S (j + n) ω)) (fun ω => Φ (fun n => S n ω)) P P := by
  have h1 : IdentDistrib (fun ω n => S (j + n) ω) (fun ω n => S n ω) P P :=
    { aemeasurable_fst := (measurable_pi_iff.2 fun n => hS (j + n)).aemeasurable
      aemeasurable_snd := (measurable_pi_iff.2 fun n => hS n).aemeasurable
      map_eq := by
        rw [map_shift_eq hS hind hident j]
        have h0 := map_shift_eq hS hind hident 0
        simp only [zero_add] at h0
        exact h0.symm }
  exact h1.comp hΦ

omit [IsProbabilityMeasure P] in
private lemma indepFun_block (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {Φ : (ℕ → ℝ) → β} {Ψ : (ℕ → ℝ) → γ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ) {L : ℕ}
    (hL : ∀ x y : ℕ → ℝ, (∀ n < L, x n = y n) → Φ x = Φ y) {j j' : ℕ} (hjj : j + L ≤ j') :
    IndepFun (fun ω => Φ (fun n => S (j + n) ω)) (fun ω => Ψ (fun n => S (j' + n) ω)) P := by
  have hdisj : Disjoint (Set.Ico j (j + L)) (Set.Ici j') := by
    rw [Set.disjoint_left]
    intro i hi hi'
    exact absurd (lt_of_lt_of_le hi.2 hjj) (not_lt.2 hi')
  have h := hind.indepFun_set (Set.Ico j (j + L)) (Set.Ici j') hdisj hS
  let Φ' : (Set.Ico j (j + L) → ℝ) → β := fun y =>
    Φ (fun n => if h : j + n ∈ Set.Ico j (j + L) then y ⟨j + n, h⟩ else 0)
  let Ψ' : (Set.Ici j' → ℝ) → γ := fun y => Ψ (fun n => y ⟨j' + n, Nat.le_add_right j' n⟩)
  have hΦ' : Measurable Φ' := hΦ.comp (measurable_pi_iff.2 fun n => by
    by_cases h : j + n ∈ Set.Ico j (j + L)
    · simp only [h, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [h, ↓reduceDIte]
      exact measurable_const)
  have hΨ' : Measurable Ψ' := hΨ.comp (measurable_pi_iff.2 fun n => measurable_pi_apply _)
  have h2 := h.comp hΦ' hΨ'
  have e1 : (fun ω => Φ (fun n => S (j + n) ω)) =
      Φ' ∘ fun ω (i : Set.Ico j (j + L)) => S i ω := by
    funext ω
    simp only [Function.comp_apply, Φ']
    apply hL
    intro n hn
    have hmem : j + n ∈ Set.Ico j (j + L) := ⟨Nat.le_add_right j n, by omega⟩
    simp [hmem]
  rw [e1]
  exact h2

private lemma map_pair_eq (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) (j : ℕ) :
    P.map (fun ω => (S j ω, S (j + 1) ω)) = (P.map (S 0)).prod (P.map (S 0)) := by
  have hi : IndepFun (S j) (S (j + 1)) P := hind.indepFun (by omega)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hS j).aemeasurable
    (hS (j + 1)).aemeasurable).1 hi, (hident j).map_eq, (hident (j + 1)).map_eq]

-- The expectation of a function of `X` and of an independent pair of durations.
private lemma integral_indep_pair (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) {X : Ω → ℝ} (hX : Measurable X) (j : ℕ)
    (hXi : IndepFun X (fun ω => (S j ω, S (j + 1) ω)) P) {k : ℝ → ℝ × ℝ → ℝ}
    (hk : StronglyMeasurable (Function.uncurry k))
    (hki : Integrable (Function.uncurry k)
      ((P.map X).prod ((P.map (S 0)).prod (P.map (S 0))))) :
    ∫ ω, k (X ω) (S j ω, S (j + 1) ω) ∂P =
      ∫ ω, (∫ y, k (X ω) y ∂((P.map (S 0)).prod (P.map (S 0)))) ∂P := by
  have hY : Measurable fun ω => (S j ω, S (j + 1) ω) := (hS j).prodMk (hS (j + 1))
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXi
  rw [map_pair_eq hS hind hident j] at hmap
  have h1 : ∫ ω, k (X ω) (S j ω, S (j + 1) ω) ∂P =
      ∫ p, Function.uncurry k p ∂(P.map fun ω => (X ω, (S j ω, S (j + 1) ω))) := by
    rw [integral_map (hX.prodMk hY).aemeasurable hk.aestronglyMeasurable]
    rfl
  rw [h1, hmap, integral_prod _ hki, integral_map hX.aemeasurable]
  · rfl
  · exact (hk.integral_prod_right (ν := (P.map (S 0)).prod (P.map (S 0)))).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
-- The strong law of large numbers for a function of `L` consecutive durations, along blocks
-- starting at the even durations.
private lemma ae_tendsto_block (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) {Φ : (ℕ → ℝ) → ℝ} (hΦ : Measurable Φ)
    (hΦ0 : ∀ x, 0 ≤ Φ x) {L : ℕ} (hL : ∀ x y : ℕ → ℝ, (∀ n < L, x n = y n) → Φ x = Φ y)
    (hint : Integrable (fun ω => Φ (fun n => S n ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, Φ (fun n => S (2 * k + n) ω)) / N)
      atTop (𝓝 (∫ ω, Φ (fun n => S n ω) ∂P)) := by
  set M := L + 1 with hM
  set E := ∫ ω, Φ (fun n => S n ω) ∂P
  have hres : ∀ r : ℕ, ∀ᵐ ω ∂P, Tendsto (fun q : ℕ =>
      (∑ i ∈ Finset.range q, Φ (fun n => S (2 * (r + M * i) + n) ω)) / q) atTop (𝓝 E) := by
    intro r
    have hid : ∀ i, IdentDistrib (fun ω => Φ (fun n => S (2 * (r + M * i) + n) ω))
        (fun ω => Φ (fun n => S n ω)) P P := fun i => identDistrib_shift hS hind hident hΦ _
    have hint0 : Integrable (fun ω => Φ (fun n => S (2 * (r + M * 0) + n) ω)) P :=
      (hid 0).integrable_iff.2 hint
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P)
        fun (i : ℕ) (ω : Ω) => Φ (fun n => S (2 * (r + M * i) + n) ω)) := by
      intro i i' hii
      rcases lt_or_gt_of_ne hii with h | h
      · exact indepFun_block hS hind hΦ hΦ hL (by nlinarith)
      · exact (indepFun_block hS hind hΦ hΦ hL (by nlinarith)).symm
    have h := strong_law_ae_real (fun (i : ℕ) (ω : Ω) => Φ (fun n => S (2 * (r + M * i) + n) ω))
      hint0 hindep fun i => (hid i).trans (hid 0).symm
    have hE : ∫ ω, Φ (fun n => S (2 * (r + M * 0) + n) ω) ∂P = E := (hid 0).integral_eq
    rw [hE] at h
    exact h
  filter_upwards [ae_all_iff.2 hres] with ω hω
  set f : ℕ → ℝ := fun k => Φ (fun n => S (2 * k + n) ω)
  have hmono : Monotone fun N : ℕ => ∑ k ∈ Finset.range N, f k :=
    monotone_nat_of_le_succ fun N => by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (hΦ0 _)
  refine tendsto_div_of_subseq hmono (by simp) (by omega : 0 < M) ?_
  have hsum : Tendsto (fun q : ℕ => ∑ r ∈ Finset.range M,
      (∑ i ∈ Finset.range q, f (r + M * i)) / q) atTop (𝓝 (∑ _r ∈ Finset.range M, E)) :=
    tendsto_finsetSum _ fun r _ => hω r
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have := hsum.div_const (M : ℝ)
  rw [mul_div_cancel_left₀ _ hM0] at this
  refine this.congr fun q => ?_
  rw [sum_range_mul_eq, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.cast_mul, div_div, mul_comm (q : ℝ)]

end Durations

/-! ### Contraction along a duration sequence -/

private lemma contr_congr (m : ℝ) {x y : ℕ → ℝ} (N : ℕ) (h : ∀ n < 2 * N, x n = y n) :
    contr m x N = contr m y N := by
  unfold contr
  rw [Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]]

private lemma fwd_congr (m : ℝ) {x y : ℕ → ℝ} (v : ℝ) (N : ℕ) (h : ∀ n < 2 * N, x n = y n) :
    fwd m x v N = fwd m y v N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [fwd]
    rw [ih fun n hn => h n (by omega), h (2 * N) (by omega), h (2 * N + 1) (by omega)]

private lemma bwd_congr (m : ℝ) {x y : ℕ → ℝ} (N : ℕ) (h : ∀ n < 2 * N, x n = y n) (v : ℝ) :
    bwd m x N v = bwd m y N v := by
  induction N generalizing v with
  | zero => rfl
  | succ N ih =>
    simp only [bwd]
    rw [h (2 * N) (by omega), h (2 * N + 1) (by omega), ih (fun n hn => h n (by omega))]

private lemma le_sum_max (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, x i ≤ ∑ i ∈ Finset.range n, max (x i) 0 :=
  Finset.sum_le_sum fun _ _ => le_max_left _ _

private lemma tendsto_contr {m c : ℝ} (hm : 0 < m) (hc : 0 < c) {x : ℕ → ℝ}
    (hx : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, x i) / n) atTop (𝓝 c)) :
    Tendsto (contr m x) atTop (𝓝 0) := by
  have h1 := (tendsto_sum_atTop hc hx).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h2 : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (2 * N), max (x i) 0) atTop atTop :=
    tendsto_atTop_mono (fun N => le_sum_max x (2 * N)) h1
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h2.const_mul_atTop (by positivity))

private lemma summable_contr {m c : ℝ} (hm : 0 < m) (hc : 0 < c) {x : ℕ → ℝ}
    (hx : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, x i) / n) atTop (𝓝 c)) :
    Summable (contr m x) := by
  have hr : Real.exp (-(2 * m * c)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr) ?_
  have hev := (hx.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).eventually
    (eventually_gt_nhds (half_lt_self hc))
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  simp only [Function.comp_apply, id] at hN
  rw [Real.norm_eq_abs, abs_of_nonneg (contr_nonneg _ _ _), ← Real.exp_nat_mul]
  unfold contr
  refine Real.exp_le_exp.2 ?_
  have h2N : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  rw [lt_div_iff₀ h2N] at hN
  have := le_sum_max x (2 * N)
  push_cast at hN
  nlinarith

/-! ### Stationary laws of the cycles -/

section Stationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℕ → Ω → ℝ}

-- One step of the chain of log-ratios at the starts of the cycles, applied to `h`.
private noncomputable def trans (m : ℝ) (μ : Measure ℝ) (h : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ y, h (cyc m v y.1 y.2) ∂(μ.prod μ)

private lemma stronglyMeasurable_cyc_comp {m : ℝ} (hm : 0 ≤ m) {h : ℝ → ℝ} (hh : Measurable h) :
    StronglyMeasurable (Function.uncurry fun (v : ℝ) (y : ℝ × ℝ) => h (cyc m v y.1 y.2)) :=
  (hh.comp (continuous_cyc hm).measurable).stronglyMeasurable

private lemma measurable_trans {m : ℝ} (hm : 0 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh : Measurable h) : Measurable (trans m μ h) :=
  (stronglyMeasurable_cyc_comp hm hh).integral_prod_right.measurable

private lemma abs_trans_le (m : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {h : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (v : ℝ) : |trans m μ h v| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ.prod μ)
    (f := fun y : ℝ × ℝ => h (cyc m v y.1 y.2)) (C := C)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

private lemma integral_map_cyc {m : ℝ} (hm : 0 ≤ m) (μ ρ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {h : ℝ → ℝ} {C : ℝ} (hh : Measurable h) (hC : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂(((ρ.prod μ).prod μ).map fun p => cyc m p.1.1 p.1.2 p.2) =
      ∫ v, trans m μ h v ∂ρ := by
  have hF : Measurable fun p : (ℝ × ℝ) × ℝ => cyc m p.1.1 p.1.2 p.2 :=
    (continuous_cyc hm).measurable.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
      (by fun_prop)
  rw [integral_map hF.aemeasurable hh.aestronglyMeasurable]
  have hint : Integrable (fun q : ℝ × ℝ × ℝ => h (cyc m q.1 q.2.1 q.2.2)) (ρ.prod (μ.prod μ)) :=
    Integrable.of_bound (stronglyMeasurable_cyc_comp hm hh).aestronglyMeasurable C
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC _)
  have := (measurePreserving_prodAssoc ρ μ μ).integral_comp'
    (fun q : ℝ × ℝ × ℝ => h (cyc m q.1 q.2.1 q.2.2))
  exact this.trans (integral_prod _ hint)

omit [IsProbabilityMeasure P] in
private lemma indepFun_fwd_pair (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P) {m : ℝ}
    (hm : 0 ≤ m) (v : ℝ) (N : ℕ) :
    IndepFun (fun ω => fwd m (fun n => S n ω) v N) (fun ω => (S (2 * N) ω, S (2 * N + 1) ω)) P := by
  have hΦ : Measurable fun x : ℕ → ℝ => fwd m x v N :=
    (measurable_fwd hm N).comp (f := fun x : ℕ → ℝ => (x, v))
      (measurable_id.prodMk measurable_const)
  have h := indepFun_block hS hind (Φ := fun x => fwd m x v N) (Ψ := fun x : ℕ → ℝ => (x 0, x 1))
    hΦ ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (L := 2 * N)
    (fun x y hxy => fwd_congr m v N hxy) (j := 0) (j' := 2 * N) (by omega)
  simpa only [zero_add, add_zero] using h

omit [IsProbabilityMeasure P] in
private lemma indepFun_bwd_pair (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P) {m : ℝ}
    (hm : 0 ≤ m) (N : ℕ) :
    IndepFun (fun ω => bwd m (fun n => S (2 + n) ω) N 0) (fun ω => (S 0 ω, S (0 + 1) ω)) P := by
  have hΨ : Measurable fun x : ℕ → ℝ => bwd m x N 0 :=
    (measurable_bwd hm N).comp (f := fun x : ℕ → ℝ => (x, 0))
      (measurable_id.prodMk measurable_const)
  have h := indepFun_block hS hind (Φ := fun x : ℕ → ℝ => (x 0, x 1))
    (Ψ := fun x => bwd m x N 0) ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hΨ
    (L := 2) (fun x y hxy => by rw [hxy 0 (by norm_num), hxy 1 (by norm_num)]) (j := 0) (j' := 2)
    (by omega)
  simpa only [zero_add] using h.symm

-- For a stationary law `ρ`, integrating `h` against `ρ` is integrating its average after `N`
-- cycles.
private lemma integral_eq_integral_fwd (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) {m : ℝ} (hm : 0 ≤ m) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ]
    (hρ : ρ = ((ρ.prod (P.map (S 0))).prod (P.map (S 0))).map fun p => cyc m p.1.1 p.1.2 p.2)
    (N : ℕ) : ∀ (h : ℝ → ℝ) (C : ℝ), Measurable h → (∀ x, |h x| ≤ C) →
      ∫ v, h v ∂ρ = ∫ v, (∫ ω, h (fwd m (fun n => S n ω) v N) ∂P) ∂ρ := by
  induction N with
  | zero =>
    intro h C _ _
    simp [fwd]
  | succ N ih =>
    intro h C hh hC
    have step : ∀ v, ∫ ω, h (fwd m (fun n => S n ω) v (N + 1)) ∂P =
        ∫ ω, trans m (P.map (S 0)) h (fwd m (fun n => S n ω) v N) ∂P := by
      intro v
      have hX : Measurable fun ω => fwd m (fun n => S n ω) v N :=
        (measurable_fwd hm N).comp (f := fun ω => ((fun n => S n ω), v))
          ((measurable_pi_iff.2 hS).prodMk measurable_const)
      have hk := stronglyMeasurable_cyc_comp hm hh
      have := integral_indep_pair hS hind hident hX (2 * N) (indepFun_fwd_pair hS hind hm v N) hk
        (Integrable.of_bound hk.aestronglyMeasurable C
          (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC _))
      simpa only [fwd, trans] using this
    simp_rw [step]
    rw [← ih (trans m (P.map (S 0)) h) C (measurable_trans hm _ hh) (abs_trans_le m _ hC)]
    conv_lhs => rw [hρ]
    exact integral_map_cyc hm _ _ hh hC

private lemma abs_integral_sub_le_of_ae {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] {f : α → ℝ} {c K : ℝ} (hf : AEStronglyMeasurable f ρ)
    (h : ∀ᵐ x ∂ρ, |f x - c| ≤ K) : |∫ x, f x ∂ρ - c| ≤ K := by
  have hg : Integrable (fun x => f x - c) ρ :=
    Integrable.of_bound (hf.sub aestronglyMeasurable_const) K
      (h.mono fun x hx => by rwa [Real.norm_eq_abs])
  have hfi : Integrable f ρ :=
    (hg.add (integrable_const c)).congr (Eventually.of_forall fun x => by simp)
  have heq : ∫ x, f x ∂ρ - c = ∫ x, (f x - c) ∂ρ := by
    rw [integral_sub hfi (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [heq, ← Real.norm_eq_abs]
  calc ‖∫ x, (f x - c) ∂ρ‖ ≤ K * ρ.real univ :=
        norm_integral_le_of_norm_le_const (h.mono fun x hx => by rwa [Real.norm_eq_abs])
    _ = K := by rw [probReal_univ, mul_one]

-- For a stationary law `ρ` on `[-a, a]` and a bounded Lipschitz `h`, the integral of `h` against
-- `ρ` is close to the average of `h` after `N` cycles from `0`.
private lemma abs_integral_sub_fwd_le (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) {m : ℝ} (hm : 0 < m) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ]
    (hρ : ρ = ((ρ.prod (P.map (S 0))).prod (P.map (S 0))).map fun p => cyc m p.1.1 p.1.2 p.2)
    (hρa : ∀ᵐ v ∂ρ, |v| ≤ Real.arsinh (1 / m) / 2) {h : ℝ → ℝ} {C K : ℝ} (hh : Measurable h)
    (hC : ∀ x, |h x| ≤ C) (hK0 : 0 ≤ K) (hK : ∀ x y, |h x - h y| ≤ K * |x - y|) (N : ℕ) :
    |∫ v, h v ∂ρ - ∫ ω, h (fwd m (fun n => S n ω) 0 N) ∂P| ≤
      K * (Real.arsinh (1 / m) / 2) * ∫ ω, contr m (fun n => S n ω) N ∂P := by
  set a := Real.arsinh (1 / m) / 2
  rw [integral_eq_integral_fwd hS hind hident hm.le hρ N h C hh hC]
  have hfm : Measurable fun p : ℝ × Ω => h (fwd m (fun n => S n p.2) p.1 N) :=
    hh.comp ((measurable_fwd hm.le N).comp (f := fun p : ℝ × Ω => ((fun n => S n p.2), p.1))
      ((measurable_pi_iff.2 fun n => (hS n).comp measurable_snd).prodMk measurable_fst))
  have hmeas : AEStronglyMeasurable (fun v => ∫ ω, h (fwd m (fun n => S n ω) v N) ∂P) ρ :=
    (StronglyMeasurable.integral_prod_right (f := fun v ω => h (fwd m (fun n => S n ω) v N))
      hfm.stronglyMeasurable).aestronglyMeasurable
  have hcm : Measurable fun ω => contr m (fun n => S n ω) N :=
    (measurable_contr m N).comp (measurable_pi_iff.2 hS)
  have hci : Integrable (fun ω => contr m (fun n => S n ω) N) P :=
    Integrable.of_bound hcm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (contr_nonneg _ _ _)]
      exact contr_le_one hm.le _ _)
  refine abs_integral_sub_le_of_ae hmeas (hρa.mono fun v hv => ?_)
  have hint : ∀ w, Integrable (fun ω => h (fwd m (fun n => S n ω) w N)) P := fun w =>
    Integrable.of_bound (hfm.comp (f := fun ω => (w, ω)) (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  rw [← integral_sub (hint v) (hint 0), ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hci.const_mul _) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  have h1 := abs_fwd_sub_le hm.le (fun n => S n ω) v 0 N
  rw [sub_zero] at h1
  calc |h (fwd m (fun n => S n ω) v N) - h (fwd m (fun n => S n ω) 0 N)|
      ≤ K * |fwd m (fun n => S n ω) v N - fwd m (fun n => S n ω) 0 N| := hK _ _
    _ ≤ K * (contr m (fun n => S n ω) N * a) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hv
          (contr_nonneg _ _ _))) hK0
    _ = K * a * contr m (fun n => S n ω) N := by ring

end Stationary

-- Two probability laws on `ℝ` that agree on bounded Lipschitz functions are equal.
private lemma ext_of_lipschitz {ρ ρ' : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ']
    (h : ∀ (f : ℝ → ℝ) (K : ℝ), 0 ≤ K → Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x y, |f x - f y| ≤ K * |x - y|) → ∫ x, f x ∂ρ = ∫ x, f x ∂ρ') : ρ = ρ' := by
  have hclosed : ∀ F : Set ℝ, IsClosed F → ρ F = ρ' F := by
    intro F hF
    have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
    have h1 := tendsto_integral_thickenedIndicator_of_isClosed ρ hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := tendsto_integral_thickenedIndicator_of_isClosed ρ' hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : ∀ n : ℕ, ∫ x, (thickenedIndicator (hδ n) F x : ℝ) ∂ρ =
        ∫ x, (thickenedIndicator (hδ n) F x : ℝ) ∂ρ' := by
      intro n
      refine h _ (((1 / ((n : ℝ) + 1)).toNNReal⁻¹ : NNReal) : ℝ) (NNReal.coe_nonneg _)
        (by fun_prop) (fun x => ?_) (fun x y => ?_)
      · rw [abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast thickenedIndicator_le_one (hδ n) F x
      · have := (lipschitzWith_thickenedIndicator (hδ n) F).dist_le_mul x y
        rwa [NNReal.dist_eq, Real.dist_eq] at this
    simp_rw [heq] at h1
    have := tendsto_nhds_unique h1 h2
    rw [measureReal_def, measureReal_def] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ F) (measure_ne_top ρ' F)).1 this
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hF => hclosed F hF)
    (hclosed _ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed]

-- With durations in `[0, ∞)`, the unclamped image measure of the definition is the clamped one.
private lemma map_logRatioFlow_eq_map_cyc (m : ℝ) {μ ρ : Measure ℝ}
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    ((ρ.prod μ).prod μ).map (fun p => logRatioFlow m (-1) p.2 (logRatioFlow m 1 p.1.2 p.1.1)) =
      ((ρ.prod μ).prod μ).map (fun p => cyc m p.1.1 p.1.2 p.2) := by
  apply Measure.map_congr
  have h1 : ∀ᵐ p ∂((ρ.prod μ).prod μ), 0 ≤ p.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hμ)
  have h2 : ∀ᵐ p ∂((ρ.prod μ).prod μ), 0 ≤ p.2 := Measure.quasiMeasurePreserving_snd.ae hμ
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [cyc, psi, max_eq_left hp1, max_eq_left hp2]

/-! ### Existence of the stationary law -/

private lemma continuous_trans {m : ℝ} (hm : 0 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : BoundedContinuousFunction ℝ ℝ) : Continuous (trans m μ f) := by
  refine continuous_of_dominated (bound := fun _ => ‖f‖) (fun v => ?_) (fun v => ae_of_all _
    fun y => f.norm_coe_le_norm _) (integrable_const _) (ae_of_all _ fun y => ?_)
  · exact (f.continuous.comp ((continuous_cyc hm).comp (f := fun y : ℝ × ℝ => (v, y))
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · exact f.continuous.comp ((continuous_cyc hm).comp (f := fun v : ℝ => (v, y))
      (continuous_id.prodMk continuous_const))

private lemma exists_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n))
    (hind : iIndepFun S P) (hident : ∀ n, IdentDistrib (S n) (S 0) P P) {m c : ℝ} (hm : 0 < m)
    (hc : 0 < c)
    (hT : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, S i ω) / n) atTop (𝓝 c)) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ν (Icc (-(Real.arsinh (1 / m) / 2)) (Real.arsinh (1 / m) / 2))ᶜ = 0 ∧
      ν = ((ν.prod (P.map (S 0))).prod (P.map (S 0))).map fun p => cyc m p.1.1 p.1.2 p.2 := by
  set a := Real.arsinh (1 / m) / 2 with ha_def
  have ha : 0 ≤ a := div_nonneg (Real.arsinh_nonneg_iff.2 (by positivity)) zero_le_two
  set μ := P.map (S 0)
  let Zn : ℕ → Ω → ℝ := fun N ω => bwd m (fun n => S n ω) N 0
  have hZn : ∀ N, Measurable (Zn N) := fun N =>
    (measurable_bwd hm.le N).comp (f := fun ω => ((fun n => S n ω), (0 : ℝ)))
      ((measurable_pi_iff.2 hS).prodMk measurable_const)
  have hbd : ∀ N ω, |Zn N ω| ≤ a := fun N ω => by
    have := abs_bwd_le hm (fun n => S n ω) N 0
    rwa [abs_zero, max_eq_right ha] at this
  have hconv : ∀ᵐ ω ∂P, ∃ z, Tendsto (fun N => Zn N ω) atTop (𝓝 z) := by
    filter_upwards [hT] with ω hω
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
      (fun N => a * contr m (fun n => S n ω) N) (fun N => ?_)
      ((summable_contr hm hc hω).mul_left a))
    rw [Real.dist_eq]
    change |bwd m (fun n => S n ω) N 0 - bwd m (fun n => S n ω) (N + 1) 0| ≤ _
    simp only [bwd]
    have hc0 := abs_cyc_le hm 0 (S (2 * N) ω) (S (2 * N + 1) ω)
    rw [abs_zero, max_eq_right ha] at hc0
    calc _ ≤ contr m (fun n => S n ω) N * |0 - cyc m 0 (S (2 * N) ω) (S (2 * N + 1) ω)| :=
          abs_bwd_sub_le hm.le _ N _ _
      _ ≤ contr m (fun n => S n ω) N * a := by
          rw [zero_sub, abs_neg]
          exact mul_le_mul_of_nonneg_left hc0 (contr_nonneg _ _ _)
      _ = a * contr m (fun n => S n ω) N := mul_comm _ _
  let Z : Ω → ℝ := fun ω => limUnder atTop (fun N => Zn N ω)
  have hZlim : ∀ᵐ ω ∂P, Tendsto (fun N => Zn N ω) atTop (𝓝 (Z ω)) :=
    hconv.mono fun ω ⟨z, hz⟩ => tendsto_nhds_limUnder ⟨z, hz⟩
  have hZ : AEMeasurable Z P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun N => (hZn N).aemeasurable) hZlim
  have hZa : ∀ᵐ ω ∂P, Z ω ∈ Icc (-a) a := hZlim.mono fun ω h =>
    isClosed_Icc.mem_of_tendsto h (Eventually.of_forall fun N => abs_le.1 (hbd N ω))
  refine ⟨P.map Z, inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Icc.compl]
    exact ae_iff.1 hZa
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hfC : ∀ x, |f x| ≤ ‖f‖ := fun x => by
      rw [← Real.norm_eq_abs]
      exact f.norm_coe_le_norm x
    have hfm : Measurable fun x => f x := f.continuous.measurable
    rw [integral_map_cyc hm.le μ (P.map Z) hfm hfC]
    have htc := continuous_trans hm.le μ f
    rw [integral_map hZ f.continuous.aestronglyMeasurable, integral_map hZ htc.aestronglyMeasurable]
    have hA : Tendsto (fun N => ∫ ω, f (Zn N ω) ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun N => (hfm.comp (hZn N)).aestronglyMeasurable) (integrable_const _)
        (fun N => ae_of_all _ fun ω => f.norm_coe_le_norm _)
        (hZlim.mono fun ω h => (f.continuous.tendsto _).comp h)
    have hB : Tendsto (fun N => ∫ ω, trans m μ f (Zn N ω) ∂P) atTop
        (𝓝 (∫ ω, trans m μ f (Z ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun N => (htc.measurable.comp (hZn N)).aestronglyMeasurable) (integrable_const _)
        (fun N => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          exact abs_trans_le m μ hfC _)
        (hZlim.mono fun ω h => (htc.tendsto _).comp h)
    have hstep : ∀ N, ∫ ω, f (Zn (N + 1) ω) ∂P = ∫ ω, trans m μ f (Zn N ω) ∂P := by
      intro N
      have hb : Measurable fun x : ℕ → ℝ => bwd m x N 0 :=
        (measurable_bwd hm.le N).comp (f := fun x : ℕ → ℝ => (x, 0))
          (measurable_id.prodMk measurable_const)
      have h1 := (identDistrib_shift hS hind hident
        ((measurable_trans hm.le μ hfm).comp hb) 2).integral_eq
      have hX : Measurable fun ω => bwd m (fun n => S (2 + n) ω) N 0 :=
        hb.comp (measurable_pi_iff.2 fun n => hS (2 + n))
      have hk := stronglyMeasurable_cyc_comp hm.le hfm
      have h2 := integral_indep_pair hS hind hident hX 0 (indepFun_bwd_pair hS hind hm.le N) hk
        (Integrable.of_bound hk.aestronglyMeasurable ‖f‖
          (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hfC _))
      simp only [zero_add] at h2
      change ∫ ω, f (bwd m (fun n => S n ω) (N + 1) 0) ∂P =
        ∫ ω, trans m μ f (bwd m (fun n => S n ω) N 0) ∂P
      rw [show ∫ ω, trans m μ f (bwd m (fun n => S n ω) N 0) ∂P =
        ∫ ω, trans m μ f (bwd m (fun n => S (2 + n) ω) N 0) ∂P from h1.symm]
      simp only [bwd_succ]
      exact h2
    have hA' : Tendsto (fun N => ∫ ω, trans m μ f (Zn N ω) ∂P) atTop
        (𝓝 (∫ ω, f (Z ω) ∂P)) :=
      (hA.comp (tendsto_add_atTop_nat 1)).congr fun N => hstep N
    exact tendsto_nhds_unique hA' hB

/-! ### Solutions for given durations -/

-- The vector field of one phase, with signal value `u`.
private def field (ε m u : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((u - ε) * x.1 + m * (x.2 - x.1), (-u - ε) * x.2 + m * (x.1 - x.2))

private lemma lipschitzWith_field (ε m u : ℝ) : ∃ K, LipschitzWith K (field ε m u) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((u - ε - m) • ContinuousLinearMap.fst ℝ ℝ ℝ + m • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (m • ContinuousLinearMap.fst ℝ ℝ ℝ + (-u - ε - m) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : field ε m u = L := by
    funext x
    ext <;> simp [field, L] <;> ring
  exact ⟨‖L‖₊, hL ▸ L.lipschitzWith⟩

private lemma phaseFlow_zero (ε m u : ℝ) (x : ℝ × ℝ) : phaseFlow ε m u 0 x = x := by
  simp [phaseFlow]

private lemma hasDerivAt_phaseFlow_shift (ε m : ℝ) {u : ℝ} (hu : u ^ 2 = 1) (a : ℝ)
    (y : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => phaseFlow ε m u (t - a) y) (field ε m u (phaseFlow ε m u (t - a) y)) t :=
  (hasDerivAt_phaseFlow ε m hu y (t - a)).comp_sub_const t a

private lemma eqOn_phaseFlow {ε m u a b : ℝ} (hu : u ^ 2 = 1) {x : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn x (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt x (field ε m u (x t)) (Ici t) t) :
    ∀ t ∈ Icc a b, x t = phaseFlow ε m u (t - a) (x a) := by
  obtain ⟨K, hK⟩ := lipschitzWith_field ε m u
  have hg := hasDerivAt_phaseFlow_shift ε m hu a (x a)
  intro t ht
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field ε m u) (s := fun _ => univ)
    (K := K) (fun _ _ => hK.lipschitzOnWith) hcont hderiv (fun _ _ => mem_univ _)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    (fun _ _ => mem_univ _) (by simp [phaseFlow_zero]) ht

private lemma sq_neg_one_pow (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma phaseFlow_pos {ε m u r : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (hr : 0 ≤ r)
    {y : ℝ × ℝ} (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    0 < (phaseFlow ε m u r y).1 ∧ 0 < (phaseFlow ε m u r y).2 := by
  have h := Prod.le_def.1 (smul_le_phaseFlow (ε := ε) hm hu hr
    (Prod.le_def.2 ⟨hy1.le, hy2.le⟩ : (0 : ℝ × ℝ) ≤ y))
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  exact ⟨lt_of_lt_of_le (mul_pos (Real.exp_pos _) hy1) h.1,
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hy2) h.2⟩

private lemma phaseFlow_exp (ε m u r U v : ℝ) :
    phaseFlow ε m u r (Real.exp (U + v), Real.exp (U - v)) =
      (Real.exp (U - ε * r) * (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).1,
        Real.exp (U - ε * r) * (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).2) := by
  have h1 : Real.exp (-(m + ε) * r) = Real.exp (-(m + 0) * r) * Real.exp (-(ε * r)) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (U + v) = Real.exp U * Real.exp v := Real.exp_add _ _
  have h3 : Real.exp (U - v) = Real.exp U * Real.exp (-v) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have h4 : Real.exp (U - ε * r) = Real.exp U * Real.exp (-(ε * r)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  simp only [phaseFlow, h1, h2, h3, h4, Prod.mk.injEq]
  constructor <;> ring

-- Along one phase, `(1/2) log (y₁ y₂)` grows by the phase integral.
private lemma log_mul_phaseFlow {m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) (v : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    Real.log ((phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).1 *
      (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).2) / 2 = gc m u v r := by
  set x₀ : ℝ × ℝ := (Real.exp v, Real.exp (-v)) with hx₀
  have hderiv : ∀ ρ ∈ uIcc 0 r, HasDerivAt
      (fun ρ => Real.log ((phaseFlow 0 m u ρ x₀).1 * (phaseFlow 0 m u ρ x₀).2) / 2)
      (m * (Real.cosh (2 * logRatioFlow m u (max ρ 0) v) - 1)) ρ := by
    intro ρ hρ
    rw [uIcc_of_le hr] at hρ
    have hy := hasDerivAt_phaseFlow 0 m hu x₀ ρ
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := phaseFlow 0 m u ρ x₀)).comp_hasDerivAt ρ hy
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := phaseFlow 0 m u ρ x₀)).comp_hasDerivAt ρ hy
    obtain ⟨p1, p2⟩ := phase_pos hm hu hρ.1 v
    have hL := ((h1.mul h2).log (mul_pos p1 p2).ne').div_const 2
    change HasDerivAt (fun ρ => Real.log ((Prod.fst ∘ fun ρ => phaseFlow 0 m u ρ x₀) ρ *
      (Prod.snd ∘ fun ρ => phaseFlow 0 m u ρ x₀) ρ) / 2) _ ρ
    convert hL using 1
    rw [max_eq_left hρ.1]
    simp only [Function.comp_apply, Pi.mul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    set y₁ := (phaseFlow 0 m u ρ x₀).1
    set y₂ := (phaseFlow 0 m u ρ x₀).2
    have hlog : 2 * logRatioFlow m u ρ v = Real.log (y₁ / y₂) := by
      simp only [logRatioFlow, y₁, y₂, hx₀]
      ring
    rw [hlog, Real.cosh_log (div_pos p1 p2)]
    field_simp
    ring
  have hint := (continuous_integrand hm hu v).intervalIntegrable (μ := volume) 0 r
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [gc, max_eq_left hr, h]
  simp [hx₀, phaseFlow_zero, ← Real.exp_add]

-- One phase moves the log-ratio by `psi` and `(1/2) log (y₁ y₂)` by `-ε r` plus the phase
-- integral.
private lemma phase_step {ε m u : ℝ} (hm : 0 ≤ m) (hu : u ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r)
    {y : ℝ × ℝ} (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    Real.log ((phaseFlow ε m u r y).1 / (phaseFlow ε m u r y).2) / 2 =
        psi m u r (Real.log (y.1 / y.2) / 2) ∧
      Real.log ((phaseFlow ε m u r y).1 * (phaseFlow ε m u r y).2) / 2 =
        Real.log (y.1 * y.2) / 2 - ε * r + gc m u (Real.log (y.1 / y.2) / 2) r := by
  have hy : y = (Real.exp (Real.log (y.1 * y.2) / 2 + Real.log (y.1 / y.2) / 2),
      Real.exp (Real.log (y.1 * y.2) / 2 - Real.log (y.1 / y.2) / 2)) := by
    have e1 : Real.log (y.1 * y.2) / 2 + Real.log (y.1 / y.2) / 2 = Real.log y.1 := by
      rw [Real.log_mul hy1.ne' hy2.ne', Real.log_div hy1.ne' hy2.ne']
      ring
    have e2 : Real.log (y.1 * y.2) / 2 - Real.log (y.1 / y.2) / 2 = Real.log y.2 := by
      rw [Real.log_mul hy1.ne' hy2.ne', Real.log_div hy1.ne' hy2.ne']
      ring
    rw [e1, e2, Real.exp_log hy1, Real.exp_log hy2]
  set U := Real.log (y.1 * y.2) / 2
  set v := Real.log (y.1 / y.2) / 2
  obtain ⟨p1, p2⟩ := phase_pos hm hu hr v
  have hE : 0 < Real.exp (U - ε * r) := Real.exp_pos _
  rw [hy, phaseFlow_exp]
  constructor
  · rw [mul_div_mul_left _ _ hE.ne', psi, max_eq_left hr]
    rfl
  · rw [show Real.exp (U - ε * r) * (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).1 *
        (Real.exp (U - ε * r) * (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).2) =
        Real.exp (U - ε * r) ^ 2 * ((phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).1 *
          (phaseFlow 0 m u r (Real.exp v, Real.exp (-v))).2) by ring,
      Real.log_mul (by positivity) (mul_pos p1 p2).ne', Real.log_pow, Real.log_exp,
      ← log_mul_phaseFlow hm hu v hr]
    push_cast
    ring

section Switching

variable {s : ℕ → ℝ}

private lemma strictMono_partialSum (hs : ∀ k, 0 < s k) :
    StrictMono fun k => ∑ i ∈ Finset.range k, s i :=
  strictMono_nat_of_lt_succ fun k => by
    rw [Finset.sum_range_succ]
    linarith [hs k]

private lemma durationSignal_eq (hs : ∀ k, 0 < s k) {k : ℕ} {t : ℝ}
    (h1 : ∑ i ∈ Finset.range k, s i ≤ t) (h2 : t < ∑ i ∈ Finset.range (k + 1), s i) :
    durationSignal s t = (-1) ^ k := by
  have hτ := strictMono_partialSum hs
  unfold durationSignal
  split_ifs with hex
  · obtain ⟨j, hj1, hj2⟩ := hex
    have e1 : 2 * j < k + 1 := hτ.lt_iff_lt.1 (lt_of_le_of_lt hj1 h2)
    have e2 : k < 2 * j + 1 := hτ.lt_iff_lt.1 (lt_of_le_of_lt h1 hj2)
    rw [show k = 2 * j by omega, pow_mul]
    norm_num
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact absurd ⟨j, h1, h2⟩ hex
    · rw [pow_succ, pow_mul]
      norm_num

private lemma idx_unique (hs : ∀ k, 0 < s k) {k j : ℕ} {t : ℝ}
    (hk1 : ∑ i ∈ Finset.range k, s i ≤ t) (hk2 : t < ∑ i ∈ Finset.range (k + 1), s i)
    (hj1 : ∑ i ∈ Finset.range j, s i ≤ t) (hj2 : t < ∑ i ∈ Finset.range (j + 1), s i) :
    k = j := by
  have hτ := strictMono_partialSum hs
  have e1 : k < j + 1 := hτ.lt_iff_lt.1 (lt_of_le_of_lt hk1 hj2)
  have e2 : j < k + 1 := hτ.lt_iff_lt.1 (lt_of_le_of_lt hj1 hk2)
  omega

private lemma exists_idx (hs : ∀ k, 0 < s k)
    (hinf : Tendsto (fun k => ∑ i ∈ Finset.range k, s i) atTop atTop) {K : ℕ} {t : ℝ}
    (ht : ∑ i ∈ Finset.range K, s i ≤ t) :
    ∃ k, K ≤ k ∧ ∑ i ∈ Finset.range k, s i ≤ t ∧ t < ∑ i ∈ Finset.range (k + 1), s i := by
  classical
  have hτ := strictMono_partialSum hs
  have hex : ∃ k, t < ∑ i ∈ Finset.range (k + 1), s i := by
    obtain ⟨k, hk⟩ := (hinf.eventually (eventually_gt_atTop t)).exists
    exact ⟨k, hk.trans (hτ (Nat.lt_succ_self k))⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := Nat.find_spec hex
    have h2 : ∑ i ∈ Finset.range (Nat.find hex + 1), s i ≤ ∑ i ∈ Finset.range K, s i :=
      hτ.monotone (by omega)
    linarith
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      have : ∑ i ∈ Finset.range 0, s i ≤ ∑ i ∈ Finset.range K, s i := hτ.monotone (Nat.zero_le K)
      linarith
    · have h := not_lt.1 (Nat.find_min hex (Nat.sub_lt hpos one_pos))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at h

-- The densities at the switching times of the solution from `x₀`.
private noncomputable def sw (ε m : ℝ) (s : ℕ → ℝ) (x₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x₀
  | k + 1 => phaseFlow ε m ((-1) ^ k) (s k) (sw ε m s x₀ k)

private lemma exists_solution {ε m : ℝ} (hs : ∀ k, 0 < s k)
    (hinf : Tendsto (fun k => ∑ i ∈ Finset.range k, s i) atTop atTop) (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, IsTwoPatchSolution (fun t => durationSignal s t - ε)
      (fun t => -durationSignal s t - ε) m x ∧ x 0 = x₀ := by
  set τ : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, s i with hτdef
  have hτ : StrictMono τ := strictMono_partialSum hs
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτn : ∀ k, 0 ≤ τ k := fun k => hτ0 ▸ hτ.monotone (Nat.zero_le k)
  have hsucc : ∀ k, τ (k + 1) = τ k + s k := fun k => Finset.sum_range_succ _ _
  have hidx : ∀ t, ∃ k, 0 ≤ t → τ k ≤ t ∧ t < τ (k + 1) := fun t => by
    by_cases ht : 0 ≤ t
    · obtain ⟨k, -, hk⟩ := exists_idx hs hinf (K := 0) (t := t) (by simpa using ht)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose kf hkf using hidx
  set x : ℝ → ℝ × ℝ := fun t =>
    phaseFlow ε m ((-1) ^ kf t) (t - τ (kf t)) (sw ε m s x₀ (kf t)) with hxdef
  have hx_eq : ∀ k t, τ k ≤ t → t ≤ τ (k + 1) →
      x t = phaseFlow ε m ((-1) ^ k) (t - τ k) (sw ε m s x₀ k) := by
    intro k t h1 h2
    obtain ⟨hk1, hk2⟩ := hkf t ((hτn k).trans h1)
    rcases h2.lt_or_eq with h2 | h2
    · have : kf t = k := idx_unique hs hk1 hk2 h1 h2
      simp only [x, this]
    · have : kf t = k + 1 := idx_unique hs hk1 hk2 (h2 ▸ le_refl _)
        (h2 ▸ hτ (Nat.lt_succ_self _))
      simp only [x, this, sw]
      rw [h2, sub_self, phaseFlow_zero, hsucc, add_sub_cancel_left]
  refine ⟨x, ⟨?_, fun t ht => ?_⟩, ?_⟩
  · have hpiece : ∀ k, ContinuousOn x (Icc (τ k) (τ (k + 1))) := fun k =>
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_phaseFlow_shift ε m
        (sq_neg_one_pow k) (τ k) (sw ε m s x₀ k) t).continuousAt).continuousOn.congr
        fun t ht => hx_eq k t ht.1 ht.2
    have hinit : ∀ n, ContinuousOn x (Icc 0 (τ n)) := by
      intro n
      induction n with
      | zero =>
        rw [hτ0, Icc_self]
        exact continuousOn_singleton _ _
      | succ n ih =>
        rw [← Icc_union_Icc_eq_Icc (hτn n) (hτ.monotone (Nat.le_succ n))]
        exact ih.union_of_isClosed (hpiece n) isClosed_Icc isClosed_Icc
    intro t ht
    obtain ⟨n, hn⟩ := (hinf.eventually (eventually_gt_atTop t)).exists
    have hmem : Icc 0 (τ n) ∈ 𝓝[Ici 0] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hn))
    exact ((hinit n) t ⟨ht, hn.le⟩).mono_of_mem_nhdsWithin hmem
  · obtain ⟨hk1, hk2⟩ := hkf t ht
    set k := kf t
    have hsig : durationSignal s t = (-1) ^ k := durationSignal_eq hs hk1 hk2
    have hd := (hasDerivAt_phaseFlow_shift ε m (sq_neg_one_pow k) (τ k) (sw ε m s x₀ k)
      t).hasDerivWithinAt (s := Ici t)
    have heq : x =ᶠ[𝓝[Ici t] t] fun r => phaseFlow ε m ((-1) ^ k) (r - τ k) (sw ε m s x₀ k) := by
      filter_upwards [Ico_mem_nhdsGE hk2] with r hr
      exact hx_eq k r (hk1.trans hr.1) hr.2.le
    have hval : x t = phaseFlow ε m ((-1) ^ k) (t - τ k) (sw ε m s x₀ k) := hx_eq k t hk1 hk2.le
    have h := hd.congr_of_eventuallyEq heq hval
    rw [← hval] at h
    simp only [hsig]
    exact h
  · rw [hx_eq 0 0 (by rw [hτ0]) (hτn 1)]
    simp [hτ0, sw, phaseFlow_zero]

-- Every solution from `x₀` follows the explicit flows between the switching times.
private lemma solution_eq {ε m : ℝ} (hs : ∀ k, 0 < s k) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsTwoPatchSolution (fun t => durationSignal s t - ε)
      (fun t => -durationSignal s t - ε) m x)
    (hx0 : x 0 = x₀) (k : ℕ) {t : ℝ} (h1 : ∑ i ∈ Finset.range k, s i ≤ t)
    (h2 : t ≤ ∑ i ∈ Finset.range (k + 1), s i) :
    x t = phaseFlow ε m ((-1) ^ k) (t - ∑ i ∈ Finset.range k, s i) (sw ε m s x₀ k) := by
  set τ : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, s i with hτdef
  have hτ : StrictMono τ := strictMono_partialSum hs
  have hτn : ∀ k, 0 ≤ τ k := fun k => by
    have := hτ.monotone (Nat.zero_le k)
    simpa [τ] using this
  have hpiece : ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      x t = phaseFlow ε m ((-1) ^ k) (t - τ k) (x (τ k)) := by
    intro k
    refine eqOn_phaseFlow (sq_neg_one_pow k) (hx.1.mono fun r hr => (hτn k).trans hr.1)
      fun r hr => ?_
    have hsig : durationSignal s r = (-1) ^ k := durationSignal_eq hs hr.1 hr.2
    have h := hx.2 r ((hτn k).trans hr.1)
    simp only [hsig] at h
    exact h
  have hsw : ∀ k, x (τ k) = sw ε m s x₀ k := by
    intro k
    induction k with
    | zero =>
      change x (∑ i ∈ Finset.range 0, s i) = x₀
      rw [Finset.sum_range_zero]
      exact hx0
    | succ k ih =>
      rw [hpiece k (τ (k + 1)) ⟨(hτ (Nat.lt_succ_self k)).le, le_rfl⟩, ih]
      simp only [sw, τ, Finset.sum_range_succ, add_sub_cancel_left]
  rw [hpiece k t ⟨h1, h2⟩, hsw k]

end Switching

/-! ### Growth of the solutions for given durations -/

private lemma tendsto_of_intervals {τ : ℕ → ℝ}
    (hidx : ∀ t K, τ K ≤ t → ∃ k, K ≤ k ∧ τ k ≤ t ∧ t < τ (k + 1))
    {g : ℝ → ℝ} {lo hi : ℕ → ℝ} {L : ℝ} (hlo : Tendsto lo atTop (𝓝 L))
    (hhi : Tendsto hi atTop (𝓝 L))
    (hb : ∀ k, 1 ≤ k → ∀ t, τ k ≤ t → t < τ (k + 1) → lo k ≤ g t ∧ g t ≤ hi k) :
    Tendsto g atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hlo.eventually (lt_mem_nhds hc))
    refine eventually_atTop.2 ⟨τ (max K 1), fun t ht => ?_⟩
    obtain ⟨k, hk, h1, h2⟩ := hidx t (max K 1) ht
    exact lt_of_lt_of_le (hK k (le_of_max_le_left hk)) (hb k (le_of_max_le_right hk) t h1 h2).1
  · intro c hc
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hhi.eventually (gt_mem_nhds hc))
    refine eventually_atTop.2 ⟨τ (max K 1), fun t ht => ?_⟩
    obtain ⟨k, hk, h1, h2⟩ := hidx t (max K 1) ht
    exact lt_of_le_of_lt (hb k (le_of_max_le_right hk) t h1 h2).2 (hK k (le_of_max_le_left hk))

-- For durations with averages tending to `c > 0` and cycle averages of the phase integrals
-- tending to `ℓ`, both densities of every solution grow at rate `ℓ / (2c) - ε`.
private lemma solution_growth {s : ℕ → ℝ} {ε m c ℓ : ℝ} (hm : 0 < m) (hs : ∀ k, 0 < s k)
    (hc : 0 < c) (hτ : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, s i) / n) atTop (𝓝 c))
    {x₀ : ℝ × ℝ} (hx₁ : 0 < x₀.1) (hx₂ : 0 < x₀.2)
    (hℓ : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
      cycG m (fwd m s (Real.log (x₀.1 / x₀.2) / 2) i) (s (2 * i)) (s (2 * i + 1))) / n) atTop
      (𝓝 ℓ))
    {x : ℝ → ℝ × ℝ} (hx : IsTwoPatchSolution (fun t => durationSignal s t - ε)
      (fun t => -durationSignal s t - ε) m x) (hx0 : x 0 = x₀) :
    Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (ℓ / (2 * c) - ε)) ∧
      Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (ℓ / (2 * c) - ε)) := by
  set τ : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, s i with hτdef
  have hτm : StrictMono τ := strictMono_partialSum hs
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτsucc : ∀ k, τ (k + 1) = τ k + s k := fun k => Finset.sum_range_succ _ _
  have hτpos : ∀ k, 1 ≤ k → 0 < τ k := fun k hk => hτ0 ▸ hτm (by omega)
  have hinf : Tendsto τ atTop atTop := tendsto_sum_atTop hc hτ
  set y := sw ε m s x₀ with hy
  have hpos : ∀ k, 0 < (y k).1 ∧ 0 < (y k).2 := by
    intro k
    induction k with
    | zero => exact ⟨hx₁, hx₂⟩
    | succ k ih => exact phaseFlow_pos hm.le (sq_neg_one_pow k) (hs k).le ih.1 ih.2
  set V : ℕ → ℝ := fun k => Real.log ((y k).1 / (y k).2) / 2 with hVdef
  set U : ℕ → ℝ := fun k => Real.log ((y k).1 * (y k).2) / 2 with hUdef
  have hstep : ∀ k, V (k + 1) = psi m ((-1) ^ k) (s k) (V k) ∧
      U (k + 1) = U k - ε * s k + gc m ((-1) ^ k) (V k) (s k) := fun k =>
    phase_step hm.le (sq_neg_one_pow k) (hs k).le (hpos k).1 (hpos k).2
  set a := Real.arsinh (1 / m) / 2
  set B := max |V 0| a
  have hVB : ∀ k, |V k| ≤ B := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [(hstep k).1]
      exact (abs_psi_le hm (sq_neg_one_pow k) _ _).trans (max_le ih (le_max_right _ _))
  have hev : ∀ j : ℕ, (-1 : ℝ) ^ (2 * j) = 1 := fun j => by rw [pow_mul]; norm_num
  have hod : ∀ j : ℕ, (-1 : ℝ) ^ (2 * j + 1) = -1 := fun j => by rw [pow_succ, hev]; norm_num
  have hfwd : ∀ j, V (2 * j) = fwd m s (V 0) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, (hstep _).1, (hstep _).1, ih, hev, hod]
      rfl
  set A : ℕ → ℝ := fun k => U k + ε * τ k - U 0 with hAdef
  have hAs : ∀ k, A (k + 1) = A k + gc m ((-1) ^ k) (V k) (s k) := by
    intro k
    simp only [A, (hstep k).2, hτsucc]
    ring
  have hA0 : A 0 = 0 := by simp [A, hτ0]
  have hAmono : Monotone A := monotone_nat_of_le_succ fun k => by
    rw [hAs]
    exact le_add_of_nonneg_right (gc_nonneg hm.le _ _)
  have hAnn : ∀ k, 0 ≤ A k := fun k => hA0 ▸ hAmono (Nat.zero_le k)
  have hA2 : ∀ j, A (2 * j) = ∑ i ∈ Finset.range j,
      cycG m (fwd m s (V 0) i) (s (2 * i)) (s (2 * i + 1)) := by
    intro j
    induction j with
    | zero => simpa using hA0
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, hAs, hAs, ih, Finset.sum_range_succ,
        (hstep (2 * j)).1, hfwd, hev, hod, add_assoc]
      rfl
  -- the averages of `A`
  have hAlim : Tendsto (fun k : ℕ => A k / k) atTop (𝓝 (ℓ / 2)) := by
    refine tendsto_div_of_subseq hAmono (by rw [hA0]) (by norm_num : 0 < 2) ?_
    refine (hℓ.div_const 2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hV0 : V 0 = Real.log (x₀.1 / x₀.2) / 2 := rfl
    rw [hA2, hV0]
    push_cast
    field_simp
  have hr : Tendsto (fun k : ℕ => (k : ℝ) / τ k) atTop (𝓝 c⁻¹) := by
    refine (hτ.inv₀ hc.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [inv_div]
  have hL : ℓ / 2 * 1 * c⁻¹ = ℓ / (2 * c) := by
    field_simp
  have hlo : Tendsto (fun k : ℕ => A k / τ (k + 1)) atTop (𝓝 (ℓ / (2 * c))) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) / (k + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have h2 := hr.comp (tendsto_add_atTop_nat 1)
    rw [← hL]
    refine ((hAlim.mul h1).mul h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hτ1 := (hτpos (k + 1) (by omega)).ne'
    simp only [Function.comp_apply]
    push_cast
    field_simp
  have hhi : Tendsto (fun k : ℕ => A (k + 1) / τ k) atTop (𝓝 (ℓ / (2 * c))) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / k) atTop (𝓝 1) := by
      have h0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using h0.add tendsto_one_div_atTop_nhds_zero_nat
    have h2 := hAlim.comp (tendsto_add_atTop_nat 1)
    rw [← hL]
    refine ((h2.mul h1).mul hr).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hτ1 := (hτpos k (by omega)).ne'
    simp only [Function.comp_apply]
    push_cast
    field_simp
  -- the two parts of the logarithms
  set F : ℝ → ℝ := fun t => (Real.log (x t).1 + Real.log (x t).2) / 2 + ε * t - U 0 with hFdef
  set G : ℝ → ℝ := fun t => (Real.log (x t).1 - Real.log (x t).2) / 2 with hGdef
  have hparts : ∀ k t, τ k ≤ t → t ≤ τ (k + 1) →
      F t = A k + gc m ((-1) ^ k) (V k) (t - τ k) ∧ G t = psi m ((-1) ^ k) (t - τ k) (V k) := by
    intro k t h1 h2
    have hxt := solution_eq hs hx hx0 k h1 h2
    obtain ⟨e1, e2⟩ := phase_step (ε := ε) hm.le (sq_neg_one_pow k) (sub_nonneg.2 h1)
      (hpos k).1 (hpos k).2
    obtain ⟨q1, q2⟩ := phaseFlow_pos (ε := ε) hm.le (sq_neg_one_pow k) (sub_nonneg.2 h1)
      (hpos k).1 (hpos k).2
    rw [Real.log_mul q1.ne' q2.ne'] at e2
    rw [Real.log_div q1.ne' q2.ne'] at e1
    simp only [F, G, A, hxt]
    constructor
    · rw [e2]
      ring
    · exact e1
  have hidx : ∀ t K, τ K ≤ t → ∃ k, K ≤ k ∧ τ k ≤ t ∧ t < τ (k + 1) :=
    fun t K ht => exists_idx hs hinf ht
  have hFlim : Tendsto (fun t => F t / t) atTop (𝓝 (ℓ / (2 * c))) := by
    refine tendsto_of_intervals hidx hlo hhi fun k hk t h1 h2 => ?_
    have ht : 0 < t := (hτpos k hk).trans_le h1
    obtain ⟨hF, -⟩ := hparts k t h1 h2.le
    have hg0 := gc_nonneg (u := (-1) ^ k) hm.le (V k) (t - τ k)
    have hg1 : gc m ((-1) ^ k) (V k) (t - τ k) ≤ gc m ((-1) ^ k) (V k) (s k) :=
      gc_mono hm.le (sq_neg_one_pow k) _ (sub_nonneg.2 h1) (by rw [hτsucc] at h2; linarith)
    have hFlo : A k ≤ F t := by rw [hF]; linarith
    have hFhi : F t ≤ A (k + 1) := by rw [hF, hAs]; linarith
    constructor
    · calc A k / τ (k + 1) ≤ A k / t := div_le_div_of_nonneg_left (hAnn k) ht h2.le
        _ ≤ F t / t := div_le_div_of_nonneg_right hFlo ht.le
    · calc F t / t ≤ A (k + 1) / t := div_le_div_of_nonneg_right hFhi ht.le
        _ ≤ A (k + 1) / τ k := div_le_div_of_nonneg_left (hAnn _) (hτpos k hk) h1
  have hGb : ∀ t, 0 ≤ t → |G t| ≤ B := by
    intro t ht
    obtain ⟨k, -, h1, h2⟩ := hidx t 0 (by rw [hτ0]; exact ht)
    rw [(hparts k t h1 h2.le).2]
    exact (abs_psi_le hm (sq_neg_one_pow k) _ _).trans (max_le (hVB k) (le_max_right _ _))
  have hsmall : ∀ σ : ℝ, σ ^ 2 = 1 →
      Tendsto (fun t => (U 0 + σ * G t) / t) atTop (𝓝 0) := by
    intro σ hσ
    have hσ1 : |σ| = 1 := by
      rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := |U 0| + B)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, id]
    refine div_le_div_of_nonneg_right ?_ ht.le
    calc |U 0 + σ * G t| ≤ |U 0| + |σ| * |G t| := by
          rw [← abs_mul]
          exact abs_add_le _ _
      _ ≤ |U 0| + B := by rw [hσ1, one_mul]; linarith [hGb t ht.le]
  have hfin : ∀ σ : ℝ, σ ^ 2 = 1 → Tendsto (fun t => (F t - ε * t + U 0 + σ * G t) / t) atTop
      (𝓝 (ℓ / (2 * c) - ε)) := by
    intro σ hσ
    have := (hFlim.sub_const ε).add (hsmall σ hσ)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
    ring
  constructor
  · refine (hfin 1 (by norm_num)).congr fun t => ?_
    simp only [F, G]
    ring_nf
  · refine (hfin (-1) (by norm_num)).congr fun t => ?_
    simp only [F, G]
    ring_nf

/-! ### The averaged phase integrals -/

section Averages

variable {m : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma integrable_gc (hm : 0 < m) {u : ℝ} (hu : u ^ 2 = 1)
    (hμi : Integrable (fun s => s) μ) {v B : ℝ} (hv : |v| ≤ B)
    (haB : Real.arsinh (1 / m) / 2 ≤ B) : Integrable (fun s => gc m u v s) μ := by
  refine Integrable.mono' (hμi.norm.const_mul (m * (Real.cosh (2 * B) - 1)))
    ((continuous_gc hm.le hu).comp (f := fun s : ℝ => (v, s))
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gc_nonneg hm.le _ _), Real.norm_eq_abs]
  exact gc_le hm hu hv haB s

private lemma integrable_cycG (hm : 0 < m) (hμi : Integrable (fun s => s) μ) {v B : ℝ}
    (hv : |v| ≤ B) (haB : Real.arsinh (1 / m) / 2 ≤ B) :
    Integrable (fun y : ℝ × ℝ => cycG m v y.1 y.2) (μ.prod μ) := by
  refine Integrable.mono' (((hμi.norm.comp_fst μ).add (hμi.norm.comp_snd μ)).const_mul
    (m * (Real.cosh (2 * B) - 1)))
    ((continuous_cycG hm.le).comp (f := fun y : ℝ × ℝ => (v, y))
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cycG_nonneg hm.le _ _ _)]
  simp only [Real.norm_eq_abs]
  exact cycG_le hm hv haB y.1 y.2

-- The average of the phase integrals of one cycle from `v`.
private noncomputable def gbar (m : ℝ) (μ : Measure ℝ) (v : ℝ) : ℝ :=
  ∫ y, cycG m v y.1 y.2 ∂(μ.prod μ)

private lemma measurable_gbar (hm : 0 < m) : Measurable (gbar m μ) :=
  (StronglyMeasurable.integral_prod_right (ν := μ.prod μ)
    (f := fun (v : ℝ) (y : ℝ × ℝ) => cycG m v y.1 y.2)
    (continuous_cycG hm.le).stronglyMeasurable).measurable

private lemma abs_gbar_le (hm : 0 < m) (hμi : Integrable (fun s => s) μ) {v : ℝ}
    (hv : |v| ≤ Real.arsinh (1 / m) / 2) :
    |gbar m μ v| ≤ m * (Real.cosh (2 * (Real.arsinh (1 / m) / 2)) - 1) *
      (2 * ∫ s, |s| ∂μ) := by
  set a := Real.arsinh (1 / m) / 2
  set K := m * (Real.cosh (2 * a) - 1)
  unfold gbar
  rw [abs_of_nonneg (integral_nonneg fun y => cycG_nonneg hm.le _ _ _)]
  have hg : Integrable (fun y : ℝ × ℝ => K * (|y.1| + |y.2|)) (μ.prod μ) :=
    ((hμi.abs.comp_fst μ).add (hμi.abs.comp_snd μ)).const_mul K
  calc ∫ y, cycG m v y.1 y.2 ∂(μ.prod μ) ≤ ∫ y, K * (|y.1| + |y.2|) ∂(μ.prod μ) :=
        integral_mono (integrable_cycG hm hμi hv le_rfl) hg fun y => cycG_le hm hv le_rfl _ _
    _ = K * (2 * ∫ s, |s| ∂μ) := by
        rw [integral_const_mul, integral_add (hμi.abs.comp_fst μ) (hμi.abs.comp_snd μ),
          integral_fun_fst (f := fun s => |s|), integral_fun_snd (f := fun s => |s|)]
        simp only [probReal_univ, one_smul]
        ring

private lemma abs_gbar_sub_le (hm : 0 < m) (hμi : Integrable (fun s => s) μ) {v w : ℝ}
    (hv : |v| ≤ Real.arsinh (1 / m) / 2) (hw : |w| ≤ Real.arsinh (1 / m) / 2) :
    |gbar m μ v - gbar m μ w| ≤ 2 * Real.sinh (2 * (Real.arsinh (1 / m) / 2)) * |v - w| := by
  unfold gbar
  rw [← integral_sub (integrable_cycG hm hμi hv le_rfl) (integrable_cycG hm hμi hw le_rfl),
    ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := μ.prod μ)
    (f := fun y : ℝ × ℝ => cycG m v y.1 y.2 - cycG m w y.1 y.2)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_cycG_sub_le hm hv hw le_rfl y.1 y.2)
  rwa [probReal_univ, mul_one] at this

-- The numerator of the rate functional is the average of `gbar` against the stationary law.
private lemma rate_numerator_eq (hm : 0 < m) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hμ0 : ∀ᵐ s ∂μ, 0 ≤ s) (hμi : Integrable (fun s => s) μ)
    (hνa : ∀ᵐ v ∂ν, |v| ≤ Real.arsinh (1 / m) / 2) :
    (∫ v, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m 1 r v) - 1)) ∂μ ∂ν) +
      (∫ w, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m (-1) r w) - 1)) ∂μ
        ∂((ν.prod μ).map fun p => logRatioFlow m 1 p.2 p.1)) = ∫ v, gbar m μ v ∂ν := by
  set a := Real.arsinh (1 / m) / 2
  have hinner : ∀ u w : ℝ, ∫ s, (∫ r in (0 : ℝ)..s,
      m * (Real.cosh (2 * logRatioFlow m u r w) - 1)) ∂μ = ∫ s, gc m u w s ∂μ :=
    fun u w => integral_congr_ae (hμ0.mono fun s hs => (gc_eq w hs).symm)
  simp_rw [hinner]
  have hH : Measurable fun w => ∫ s, gc m (-1) w s ∂μ :=
    (StronglyMeasurable.integral_prod_right (ν := μ) (f := fun w s => gc m (-1) w s)
      (continuous_gc (u := -1) hm.le (by norm_num)).stronglyMeasurable).measurable
  have hA1 : Measurable fun v => ∫ s, gc m 1 v s ∂μ :=
    (StronglyMeasurable.integral_prod_right (ν := μ) (f := fun v s => gc m 1 v s)
      (continuous_gc (u := 1) hm.le (by norm_num)).stronglyMeasurable).measurable
  have hψc : Continuous fun p : ℝ × ℝ => psi m 1 p.2 p.1 :=
    (continuous_psi (u := 1) hm.le (by norm_num)).comp (f := fun p : ℝ × ℝ => (p.2, p.1))
      (continuous_snd.prodMk continuous_fst)
  have hmap
 : (ν.prod μ).map (fun p => logRatioFlow m 1 p.2 p.1) =
      (ν.prod μ).map (fun p => psi m 1 p.2 p.1) := by
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hμ0] with p hp
    simp only [psi, max_eq_left hp]
  rw [hmap, integral_map hψc.measurable.aemeasurable hH.aestronglyMeasurable]
  set K := m * (Real.cosh (2 * a) - 1)
  set M1 := ∫ s, |s| ∂μ
  have hb : ∀ u : ℝ, u ^ 2 = 1 → ∀ w, |w| ≤ a → |∫ s, gc m u w s ∂μ| ≤ K * M1 := by
    intro u hu w hw
    rw [abs_of_nonneg (integral_nonneg fun s => gc_nonneg hm.le _ _), ← integral_const_mul]
    exact integral_mono (integrable_gc hm hu hμi hw le_rfl) (hμi.abs.const_mul K)
      fun s => gc_le hm hu hw le_rfl s
  have hprodae : ∀ᵐ p ∂(ν.prod μ), |p.1| ≤ a := Measure.quasiMeasurePreserving_fst.ae hνa
  have hint2 : Integrable (fun p : ℝ × ℝ => ∫ s, gc m (-1) (psi m 1 p.2 p.1) s ∂μ)
      (ν.prod μ) :=
    Integrable.of_bound (hH.comp hψc.measurable).aestronglyMeasurable (K * M1)
      (hprodae.mono fun p hp => by
        rw [Real.norm_eq_abs]
        exact hb (-1) (by norm_num) _
          ((abs_psi_le (u := 1) hm (by norm_num) _ _).trans (max_le hp le_rfl)))
  have hint1 : Integrable (fun v => ∫ s, gc m 1 v s ∂μ) ν :=
    Integrable.of_bound hA1.aestronglyMeasurable (K * M1) (hνa.mono fun v hv => by
      rw [Real.norm_eq_abs]
      exact hb 1 (by norm_num) v hv)
  rw [integral_prod _ hint2]
  rw [← integral_add hint1 hint2.integral_prod_left]
  refine integral_congr_ae (hνa.mono fun v hv => ?_)
  have hpv : ∀ s, |psi m 1 s v| ≤ a := fun s =>
    (abs_psi_le (u := 1) hm (by norm_num) _ _).trans (max_le hv le_rfl)
  have i1 : Integrable (fun y : ℝ × ℝ => gc m 1 v y.1) (μ.prod μ) :=
    (integrable_gc (u := 1) hm (by norm_num) hμi hv le_rfl).comp_fst μ
  have i2 : Integrable (fun y : ℝ × ℝ => gc m (-1) (psi m 1 y.1 v) y.2) (μ.prod μ) := by
    refine Integrable.mono' ((hμi.norm.comp_snd μ).const_mul K)
      ((continuous_gc (u := -1) hm.le (by norm_num)).comp
        (f := fun y : ℝ × ℝ => (psi m 1 y.1 v, y.2))
        (((continuous_psi (u := 1) hm.le (by norm_num)).comp (f := fun y : ℝ × ℝ => (y.1, v))
          (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gc_nonneg hm.le _ _), Real.norm_eq_abs]
    exact gc_le (u := -1) hm (by norm_num) (hpv y.1) le_rfl y.2
  unfold gbar cycG
  rw [integral_add i1 i2, integral_fun_fst (f := fun s => gc m 1 v s), integral_prod _ i2]
  simp only [probReal_univ, one_smul]

end Averages

/-! ### The strong law for the cycles -/

private lemma ae_tendsto_cycle_average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n))
    (hind : iIndepFun S P) (hident : ∀ n, IdentDistrib (S n) (S 0) P P)
    (hint : Integrable (S 0) P) {m : ℝ} (hm : 0 < m) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν = ((ν.prod (P.map (S 0))).prod (P.map (S 0))).map fun p => cyc m p.1.1 p.1.2 p.2)
    (hνa : ∀ᵐ v ∂ν, |v| ≤ Real.arsinh (1 / m) / 2)
    (he : Tendsto (fun N => ∫ ω, contr m (fun n => S n ω) N ∂P) atTop (𝓝 0)) (v₀ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
      cycG m (fwd m (fun k => S k ω) v₀ i) (S (2 * i) ω) (S (2 * i + 1) ω)) / n) atTop
      (𝓝 (∫ v, gbar m (P.map (S 0)) v ∂ν)) := by
  set μ := P.map (S 0) with hμdef
  set a := Real.arsinh (1 / m) / 2 with ha_def
  have ha : 0 ≤ a := div_nonneg (Real.arsinh_nonneg_iff.2 (by positivity)) zero_le_two
  have hμi : Integrable (fun s => s) μ :=
    (integrable_map_measure aestronglyMeasurable_id (hS 0).aemeasurable).2 hint
  have hSi : ∀ n, Integrable (S n) P := fun n => (hident n).integrable_iff.2 hint
  set K := m * (Real.cosh (2 * a) - 1) with hK
  have hK0 : 0 ≤ K := integrand_nonneg hm.le a
  set B := max |v₀| a with hB
  have haB : a ≤ B := le_max_right _ _
  set CB := 2 * Real.sinh (2 * B) with hCB
  have hCB0 : 0 ≤ CB := by
    have : 0 ≤ Real.sinh (2 * B) := Real.sinh_nonneg_iff.2 (by linarith)
    linarith
  set Ch := 2 * Real.sinh (2 * a) with hCh
  have hCh0 : 0 ≤ Ch := by
    have : 0 ≤ Real.sinh (2 * a) := Real.sinh_nonneg_iff.2 (by linarith)
    linarith
  set ℓ := ∫ v, gbar m μ v ∂ν
  -- the clamped average
  set cl : ℝ → ℝ := fun v => max (min v a) (-a) with hcl
  have hcl_abs : ∀ v, |cl v| ≤ a := fun v => abs_le.2 ⟨le_max_right _ _,
    max_le (min_le_right _ _) (by linarith)⟩
  have hcl_id : ∀ v, |v| ≤ a → cl v = v := fun v hv => by
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    simp only [cl, min_eq_left h2, max_eq_left h1]
  have hcl_lip : ∀ v w, |cl v - cl w| ≤ |v - w| := fun v w =>
    (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
      (by simp))
  set h : ℝ → ℝ := fun v => gbar m μ (cl v) with hh
  have hhm : Measurable h :=
    (measurable_gbar hm).comp ((measurable_id.min measurable_const).max measurable_const)
  have hhC : ∀ x, |h x| ≤ K * (2 * ∫ s, |s| ∂μ) := fun x => abs_gbar_le hm hμi (hcl_abs x)
  have hhK : ∀ x y, |h x - h y| ≤ Ch * |x - y| := fun x y =>
    (abs_gbar_sub_le hm hμi (hcl_abs x) (hcl_abs y)).trans
      (mul_le_mul_of_nonneg_left (hcl_lip x y) hCh0)
  have hℓh : ∫ v, h v ∂ν = ℓ := integral_congr_ae (hνa.mono fun v hv => by
    simp only [h, hcl_id v hv])
  -- the block functions
  set Φ : ℕ → (ℕ → ℝ) → ℝ := fun N x => cycG m (fwd m x 0 N) (x (2 * N)) (x (2 * N + 1))
    with hΦ
  have hfwd0 : ∀ N x, |fwd m x 0 N| ≤ a := fun N x => by
    have := abs_fwd_le hm x 0 N
    rwa [abs_zero, max_eq_right ha] at this
  have hΦm : ∀ N, Measurable (Φ N) := fun N =>
    (continuous_cycG hm.le).measurable.comp
      (f := fun x : ℕ → ℝ => (fwd m x 0 N, x (2 * N), x (2 * N + 1)))
      (((measurable_fwd hm.le N).comp (f := fun x : ℕ → ℝ => (x, (0 : ℝ)))
        (measurable_id.prodMk measurable_const)).prodMk
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  have hΦL : ∀ N (x y : ℕ → ℝ), (∀ n < 2 * N + 2, x n = y n) → Φ N x = Φ N y := by
    intro N x y hxy
    simp only [Φ]
    rw [fwd_congr m 0 N fun n hn => hxy n (by omega), hxy (2 * N) (by omega),
      hxy (2 * N + 1) (by omega)]
  have hΦint : ∀ N, Integrable (fun ω => Φ N (fun n => S n ω)) P := fun N =>
    Integrable.mono' (((hSi (2 * N)).norm.add (hSi (2 * N + 1)).norm).const_mul K)
      ((hΦm N).comp (measurable_pi_iff.2 hS)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cycG_nonneg hm.le _ _ _)]
        simp only [Real.norm_eq_abs]
        exact cycG_le hm (hfwd0 N _) le_rfl _ _)
  have hPint : ∀ N, Integrable (fun ω => contr m (fun n => S n ω) N) P := fun N =>
    Integrable.of_bound ((measurable_contr m N).comp (measurable_pi_iff.2 hS)).aestronglyMeasurable
      1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (contr_nonneg _ _ _)]
        exact contr_le_one hm.le _ _)
  have hlaw : ∀ᵐ ω ∂P, ∀ N,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, Φ N (fun i => S (2 * k + i) ω)) / n) atTop
        (𝓝 (∫ ω, Φ N (fun n => S n ω) ∂P)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, contr m (fun i => S (2 * k + i) ω) N) / n)
        atTop (𝓝 (∫ ω, contr m (fun n => S n ω) N ∂P)) :=
    ae_all_iff.2 fun N => (ae_tendsto_block hS hind hident (hΦm N)
      (fun x => cycG_nonneg hm.le _ _ _) (hΦL N) (hΦint N)).and
      (ae_tendsto_block hS hind hident (measurable_contr m N) (fun x => contr_nonneg m x N)
        (fun x y hxy => contr_congr m N hxy) (hPint N))
  -- the means of the block functions are close to `ℓ`
  have hEN : ∀ N, |∫ ω, Φ N (fun n => S n ω) ∂P - ℓ| ≤
      Ch * a * ∫ ω, contr m (fun n => S n ω) N ∂P := by
    intro N
    have hX : Measurable fun ω => fwd m (fun n => S n ω) 0 N :=
      (measurable_fwd hm.le N).comp (f := fun ω => ((fun n => S n ω), (0 : ℝ)))
        ((measurable_pi_iff.2 hS).prodMk measurable_const)
    have hk : StronglyMeasurable (Function.uncurry fun (x : ℝ) (y : ℝ × ℝ) => cycG m x y.1 y.2) :=
      (continuous_cycG hm.le).stronglyMeasurable
    have hae : ∀ᵐ p ∂((P.map fun ω => fwd m (fun n => S n ω) 0 N).prod (μ.prod μ)),
        |p.1| ≤ a :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_map_iff hX.aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).2
        (ae_of_all _ fun ω => hfwd0 N _))
    have hki : Integrable (Function.uncurry fun (x : ℝ) (y : ℝ × ℝ) => cycG m x y.1 y.2)
        ((P.map fun ω => fwd m (fun n => S n ω) 0 N).prod (μ.prod μ)) := by
      refine Integrable.mono' ((((hμi.norm.comp_fst μ).add (hμi.norm.comp_snd μ)).const_mul
        K).comp_snd _) hk.aestronglyMeasurable (hae.mono fun p hp => ?_)
      change ‖cycG m p.1 p.2.1 p.2.2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (cycG_nonneg hm.le _ _ _)]
      simp only [Real.norm_eq_abs]
      exact cycG_le hm hp le_rfl _ _
    have h1 := integral_indep_pair hS hind hident hX (2 * N)
      (indepFun_fwd_pair hS hind hm.le 0 N) hk hki
    have h2 : ∫ ω, Φ N (fun n => S n ω) ∂P = ∫ ω, h (fwd m (fun n => S n ω) 0 N) ∂P := by
      refine h1.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
      simp only [h, hcl_id _ (hfwd0 N _)]
      rfl
    rw [h2, ← hℓh, abs_sub_comm]
    exact abs_integral_sub_fwd_le hS hind hident hm hν hνa hhm hhC hCh0 hhK N
  -- the approximation
  filter_upwards [hlaw] with ω hω
  apply tendsto_of_approx
  intro δ hδ
  have hlim : Tendsto (fun N => (Ch * a + CB * B) * ∫ ω, contr m (fun n => S n ω) N ∂P) atTop
      (𝓝 0) := by
    simpa using he.const_mul (Ch * a + CB * B)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  set eN := ∫ ω, contr m (fun n => S n ω) N ∂P with heN
  set EN := ∫ ω, Φ N (fun n => S n ω) ∂P with hEN'
  set 𝒢 : ℕ → ℝ := fun i =>
    cycG m (fwd m (fun k => S k ω) v₀ i) (S (2 * i) ω) (S (2 * i + 1) ω) with h𝒢
  set Y : ℕ → ℝ := fun k => Φ N (fun i => S (2 * k + i) ω) with hY
  set Λ : ℕ → ℝ := fun k => contr m (fun i => S (2 * k + i) ω) N with hΛ
  have herr : ∀ k, |𝒢 (N + k) - Y k| ≤ CB * B * Λ k := by
    intro k
    set w := fwd m (fun i => S i ω) v₀ k
    have hw : |w| ≤ B := abs_fwd_le hm _ v₀ k
    have hadd : fwd m (fun i => S i ω) v₀ (N + k) =
        fwd m (fun i => S (2 * k + i) ω) w N := by
      rw [add_comm]
      exact fwd_add m _ v₀ k N
    have hp : |fwd m (fun i => S (2 * k + i) ω) w N| ≤ B :=
      (abs_fwd_le hm _ w N).trans (max_le hw haB)
    have hq : |fwd m (fun i => S (2 * k + i) ω) 0 N| ≤ B := (hfwd0 N _).trans haB
    have hd := abs_fwd_sub_le hm.le (fun i => S (2 * k + i) ω) w 0 N
    rw [sub_zero] at hd
    have e1 : 2 * (N + k) = 2 * k + 2 * N := by ring
    simp only [𝒢, Y, Φ, Λ, hadd, e1]
    calc _ ≤ CB * |fwd m (fun i => S (2 * k + i) ω) w N -
          fwd m (fun i => S (2 * k + i) ω) 0 N| := abs_cycG_sub_le hm hp hq haB _ _
      _ ≤ CB * (contr m (fun i => S (2 * k + i) ω) N * B) :=
          mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hw
            (contr_nonneg _ _ _))) hCB0
      _ = CB * B * contr m (fun i => S (2 * k + i) ω) N := by ring
  refine ⟨fun n => (∑ i ∈ Finset.range N, 𝒢 i + ∑ k ∈ Finset.range (n - N), Y k) / n,
    fun n => CB * B * ((∑ k ∈ Finset.range (n - N), Λ k) / n), EN, CB * B * eN, ?_, ?_, ?_, ?_⟩
  · have h1 := tendsto_sum_sub_div N (hω N).1
    have h2 : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range N, 𝒢 i) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have := h2.add h1
    rw [zero_add] at this
    exact this.congr fun n => (add_div _ _ _).symm
  · exact (tendsto_sum_sub_div N (hω N).2).const_mul (CB * B)
  · have h1 := hEN N
    have h2 : (Ch * a + CB * B) * eN = Ch * a * eN + CB * B * eN := by ring
    have h3 : (Ch * a + CB * B) * eN < δ := hN
    linarith
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsplit : ∑ i ∈ Finset.range n, 𝒢 i =
        ∑ i ∈ Finset.range N, 𝒢 i + ∑ k ∈ Finset.range (n - N), 𝒢 (N + k) := by
      rw [← Finset.sum_range_add, Nat.add_sub_cancel' hn]
    have key : (∑ i ∈ Finset.range n, 𝒢 i) / n -
        (∑ i ∈ Finset.range N, 𝒢 i + ∑ k ∈ Finset.range (n - N), Y k) / n =
        (∑ k ∈ Finset.range (n - N), (𝒢 (N + k) - Y k)) / n := by
      rw [hsplit, Finset.sum_sub_distrib]
      ring
    rw [key, abs_div, abs_of_nonneg hn0, ← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => herr k)) hn0

/-- **Almost sure growth rate of the two-patch model with random switching times.** Let
`0 < ε < 1` and `m > 0`, and let the durations `S₀, S₁, …` be independent, identically
distributed random variables on a probability space, with `S₀ ≥ 0` almost surely, finite mean
and `P(S₀ = 0) = 0`; let `μ` be the law of `S₀`. Then there is exactly one stationary log-ratio
law `ν` (`IsStationaryLogRatioLaw m μ ν`, which includes concentration on
`[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]`). Moreover, for every initial value with
`x₁(0) > 0` and `x₂(0) > 0`, almost surely the model with growth rates `u(t) - ε` and
`-u(t) - ε`, where `u` is the switching signal of the durations (`durationSignal`), has a
solution with that initial value, and every such solution has
`(1/t) log x₁(t) → randomSwitchingRate ε m μ ν` and `(1/t) log x₂(t) → randomSwitchingRate ε m μ ν`
as `t → ∞`.

We keep `0 < ε < 1` to match the stated problem. The proof needs neither bound:
subtracting `ε` from both growth rates leaves the log-ratio dynamics unchanged and subtracts
`ε` from the limiting growth rate.

Benaïm, Lobry, Sari and Strickler take durations `S₁, S₂, …` of a law `μ` on `[0, ∞)` with
finite mean and `μ {0} = 0`, and state the limit of `U(t) / t` with `U = (1/2) log (x₁ x₂)`
(their Proposition 2.12).

Source: Benaïm, Lobry, Sari and Strickler (2023), Remark 1, Lemma 2.11, Proposition 2.12 and
Appendices H and I. -/
public theorem tendsto_log_div_randomSwitchingRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε m : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m)
    {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) (hnonneg : ∀ᵐ ω ∂P, 0 ≤ S 0 ω)
    (hint : Integrable (S 0) P) (hzero : P {ω | S 0 ω = 0} = 0) :
    ∃ ν : Measure ℝ, IsStationaryLogRatioLaw m (P.map (S 0)) ν ∧
      (∀ ν' : Measure ℝ, IsStationaryLogRatioLaw m (P.map (S 0)) ν' → ν' = ν) ∧
      ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → ∀ᵐ ω ∂P,
        (∃ x : ℝ → ℝ × ℝ, IsTwoPatchSolution (fun t => durationSignal (fun n => S n ω) t - ε)
            (fun t => -durationSignal (fun n => S n ω) t - ε) m x ∧ x 0 = x₀) ∧
        ∀ x : ℝ → ℝ × ℝ,
          IsTwoPatchSolution (fun t => durationSignal (fun n => S n ω) t - ε)
              (fun t => -durationSignal (fun n => S n ω) t - ε) m x → x 0 = x₀ →
            Tendsto (fun t => Real.log (x t).1 / t) atTop
                (𝓝 (randomSwitchingRate ε m (P.map (S 0)) ν)) ∧
              Tendsto (fun t => Real.log (x t).2 / t) atTop
                (𝓝 (randomSwitchingRate ε m (P.map (S 0)) ν)) := by
  clear hε hε1
  set a := Real.arsinh (1 / m) / 2 with ha_def
  have hμ0 : ∀ᵐ s ∂(P.map (S 0)), 0 ≤ s :=
    (ae_map_iff (hS 0).aemeasurable (measurableSet_le measurable_const measurable_id)).2 hnonneg
  have hμi : Integrable (fun s => s) (P.map (S 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hS 0).aemeasurable).2 hint
  have hpos0 : ∀ᵐ ω ∂P, 0 < S 0 ω := by
    have hne : ∀ᵐ ω ∂P, S 0 ω ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using hzero
    filter_upwards [hnonneg, hne] with ω h1 h2
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hpos : ∀ᵐ ω ∂P, ∀ n, 0 < S n ω := ae_all_iff.2 fun n =>
    (hident n).symm.ae_snd (p := fun x => 0 < x) measurableSet_Ioi hpos0
  have hc : 0 < ∫ ω, S 0 ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
    have hsupp : Function.support (S 0) = {ω | S 0 ω = 0}ᶜ := by
      ext ω
      simp [Function.mem_support]
    rw [hsupp, prob_compl_eq_one_sub (measurableSet_eq_fun (hS 0) measurable_const), hzero]
    simp
  have hT : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, S i ω) / n) atTop
      (𝓝 (∫ ω, S 0 ω ∂P)) :=
    strong_law_ae_real S hint (fun i j hij => hind.indepFun hij) hident
  have he : Tendsto (fun N => ∫ ω, contr m (fun n => S n ω) N ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (F := fun N ω => contr m (fun n => S n ω) N) (f := fun _ => (0 : ℝ))
      (fun N => ((measurable_contr m N).comp (measurable_pi_iff.2 hS)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (contr_nonneg _ _ _)]
        exact contr_le_one hm.le _ _)
      (hT.mono fun ω hω => tendsto_contr hm hc hω)
    simpa using h
  obtain ⟨ν, hνp, hνI, hνeq⟩ := exists_stationary hS hind hident hm hc hT
  have hνa : ∀ᵐ v ∂ν, |v| ≤ a :=
    ((ae_iff (p := fun v => v ∈ Icc (-a) a)).2 hνI).mono fun v hv => abs_le.2 hv
  have huniq : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → (∀ᵐ v ∂ρ, |v| ≤ a) →
      ρ = ((ρ.prod (P.map (S 0))).prod (P.map (S 0))).map (fun p => cyc m p.1.1 p.1.2 p.2) →
      ρ = ν := by
    intro ρ hρp hρa hρeq
    apply ext_of_lipschitz
    intro f K hK0 hfm hf1 hfK
    have key : ∀ N, |∫ x, f x ∂ρ - ∫ x, f x ∂ν| ≤
        2 * (K * a * ∫ ω, contr m (fun n => S n ω) N ∂P) := by
      intro N
      have h1 := abs_integral_sub_fwd_le hS hind hident hm hρeq hρa hfm hf1 hK0 hfK N
      have h2 := abs_integral_sub_fwd_le hS hind hident hm hνeq hνa hfm hf1 hK0 hfK N
      have h3 := abs_sub_le (∫ x, f x ∂ρ) (∫ ω, f (fwd m (fun n => S n ω) 0 N) ∂P)
        (∫ x, f x ∂ν)
      rw [abs_sub_comm (∫ ω, f (fwd m (fun n => S n ω) 0 N) ∂P)] at h3
      rw [← ha_def] at h1 h2
      linarith
    have hlim : Tendsto (fun N => 2 * (K * a * ∫ ω, contr m (fun n => S n ω) N ∂P)) atTop
        (𝓝 0) := by
      simpa using (he.const_mul (K * a)).const_mul 2
    have h0 := abs_nonpos_iff.1 (ge_of_tendsto' hlim key)
    linarith
  refine ⟨ν, ⟨hνp, hνI, ?_⟩, ?_, ?_⟩
  · rw [map_logRatioFlow_eq_map_cyc m hμ0]
    exact hνeq
  · rintro ν' ⟨hp', hI', heq'⟩
    rw [map_logRatioFlow_eq_map_cyc m hμ0] at heq'
    exact huniq ν' hp'
      (((ae_iff (p := fun v => v ∈ Icc (-a) a)).2 hI').mono fun v hv => abs_le.2 hv) heq'
  · intro x₀ hx₁ hx₂
    have hrate : randomSwitchingRate ε m (P.map (S 0)) ν =
        (∫ v, gbar m (P.map (S 0)) v ∂ν) / (2 * ∫ ω, S 0 ω ∂P) - ε := by
      have hmean : ∫ s, s ∂(P.map (S 0)) = ∫ ω, S 0 ω ∂P :=
        integral_map (hS 0).aemeasurable aestronglyMeasurable_id
      unfold randomSwitchingRate
      rw [rate_numerator_eq hm hμ0 hμi hνa, hmean]
    filter_upwards [hpos, hT, ae_tendsto_cycle_average hS hind hident hint hm hνeq hνa he
      (Real.log (x₀.1 / x₀.2) / 2)] with ω h1 h2 h3
    refine ⟨exists_solution h1 (tendsto_sum_atTop hc h2) x₀, fun x hx hx0 => ?_⟩
    rw [hrate]
    exact solution_growth hm h1 hc h2 hx₁ hx₂ h3 hx hx0

end WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted
