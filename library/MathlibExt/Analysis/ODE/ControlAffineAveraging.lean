/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import MathlibExt.Analysis.ODE.GronwallIntegral
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Averaging estimate for periodically modulated control-affine systems

A control-affine system on a real normed space `E` is `ẋ = f₀(x) + ∑ᵢ βᵢ(t) fᵢ(x)`, with drift
`f₀`, input fields `fᵢ` and scalar modulations `βᵢ` (`field`). Solutions are taken in the sense
of Carathéodory: continuous on `[0, ∞)` and equal to `x₀ + ∫₀ᵗ (f₀(x) + ∑ᵢ βᵢ fᵢ(x))` for every
`t ≥ 0` (`IsSolution`). A family of modulations is admissible for bounds `lo`, `hi` when each
`βᵢ` is measurable with values in `[lo i, hi i]` (`IsAdmissible`). A set `K` is positively
invariant when every solution for every admissible family that starts in `K` stays in `K`
(`IsPositivelyInvariant`). The mean of `b` over a period `T` is `T⁻¹ ∫₀ᵀ b` (`periodMean`), which
is Mathlib's interval average `⨍ s in 0..T, b s` (`periodMean_eq_intervalAverage`).
The theorems assume `E` complete.

## Main results

* `periodMean_eq_intervalAverage`: `periodMean T b = ⨍ s in 0..T, b s` for every real `T`.
* `norm_integral_sub_periodMean_smul_le`: for `T > 0`, a measurable `T`-periodic `b` with values
  in `[lo, hi]` and a curve `φ` continuous on `[0, t]`, bounded by `Φ` and `Λ`-Lipschitz there,
  `‖∫₀ᵗ (b - periodMean T b) φ‖ ≤ (hi - lo) (Φ + Λ t) T`.
* `norm_sub_le_of_lipschitzOnWith`: the deviation between a solution for periodic admissible
  modulations and a solution for constant modulations in the same bounds, both staying in `K`,
  with constants built from Lipschitz constants and bounds of the fields on `K`.
* `exists_averaging_bound`: for `C¹` fields and a compact `K` that is positively invariant for
  every admissible family, there are functions `α₁, α₂, α₃`, strictly increasing and nonnegative
  on `[0, ∞)`, with `‖x(s) - x*(s)‖ ≤ α₁(t) IC + α₂(t) P + α₃(t) A` for `0 ≤ s ≤ t`, where `IC`
  is the distance of the initial states, `P` the largest period and `A` the largest distance
  between a period mean and its constant.
* `exists_norm_sub_le_mul_iSup_period`: with equal initial states and period means equal to the
  constants, the deviation is at most `α₂(t)` times the largest period.
* `tendstoUniformlyOn_of_tendsto_iSup_period`: as the largest period tends to zero, solutions
  with matching means and initial state converge uniformly on every `[0, τ]` to the solution for
  the constant modulations.

The deviation `x - x*` satisfies an integral inequality closed by Grönwall's inequality
(`le_mul_exp_of_le_add_integral`). The oscillating part of each modulation is estimated by
cutting `[0, t]` into whole periods, over each of which `b - periodMean T b` integrates to zero.

## References

* M. Bin, P. Y. K. Cheung, E. Crisostomi, P. Ferraro, H. Lhachemi, R. Murray-Smith, C. Myant,
  T. Parisini, R. Shorten, S. Stein and L. Stone, *Post-lockdown abatement of COVID-19 by fast
  periodic switching*, PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604:
  Eq. (1), Eq. (4) and Methods, "Mathematical results", Theorem 1, Eqs. (11)–(15), Comment A.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Analysis.ODE.ControlAffineAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- **Control-affine vector field.** For a drift `f₀`, input fields `f i` and modulations
`β i`, the field at time `t` and state `x` is `f₀ x + ∑ i, β i t • f i x`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Eq. (1). -/
def field (f₀ : E → E) (f : ι → E → E) (β : ι → ℝ → ℝ) (t : ℝ) (x : E) : E :=
  f₀ x + ∑ i, β i t • f i x

/-- **Carathéodory solution of a control-affine system.** `x` is continuous on `[0, ∞)` and
`x t = x₀ + ∫₀ᵗ field f₀ f β s (x s) ds` for every `t ≥ 0`. The integral is the Bochner
interval integral, which is `0` when the integrand is not integrable. Values of `x` and of the
modulations at negative times do not enter.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Eq. (1) and the solutions in Theorem 1 (Methods, "Mathematical results"). -/
structure IsSolution (f₀ : E → E) (f : ι → E → E) (β : ι → ℝ → ℝ) (x₀ : E) (x : ℝ → E) :
    Prop where
  /-- The trajectory is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn x (Ici 0)
  /-- Integral form of the equation at every time `t ≥ 0`. -/
  integral_eq : ∀ t, 0 ≤ t → x t = x₀ + ∫ s in (0 : ℝ)..t, field f₀ f β s (x s)

/-- **Admissible modulations.** Each `β i` is measurable and `β i t ∈ [lo i, hi i]` for every
real `t`: a representative, with values in the interval everywhere, of an element of
`L^∞(ℝ≥0; [lo i, hi i])`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Theorem 1 (the modulations `βᵢ ∈ L^∞(ℝ≥0; [βᵢ⁻, βᵢ⁺])`). -/
def IsAdmissible (lo hi : ι → ℝ) (β : ι → ℝ → ℝ) : Prop :=
  ∀ i, Measurable (β i) ∧ ∀ t, β i t ∈ Icc (lo i) (hi i)

/-- **Positive invariance under every admissible modulation.** For every family `β` that is
admissible for the bounds `lo`, `hi`, every `x₀ ∈ K` and every solution `x` of the system with
modulations `β` from `x₀`, `x t ∈ K` for all `t ≥ 0`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Theorem 1 (the compact positively invariant set `K`). -/
def IsPositivelyInvariant (f₀ : E → E) (f : ι → E → E) (lo hi : ι → ℝ) (K : Set E) : Prop :=
  ∀ β, IsAdmissible lo hi β → ∀ x₀ ∈ K, ∀ x, IsSolution f₀ f β x₀ x → ∀ t, 0 ≤ t → x t ∈ K

/-- **Mean over one period.** `periodMean T b = T⁻¹ * ∫₀ᵀ b`, Mathlib's interval average
`⨍ s in 0..T, b s` (`periodMean_eq_intervalAverage`). For `T = 0` Lean's convention `0⁻¹ = 0`
gives `0`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Theorem 1 (the averages `(1/Tᵢ) ∫₀^{Tᵢ} βᵢ` in `A`). -/
noncomputable def periodMean (T : ℝ) (b : ℝ → ℝ) : ℝ := T⁻¹ * ∫ s in (0 : ℝ)..T, b s

/-- **The period mean is the interval average over the period.** For every real `T`,
`periodMean T b` is Mathlib's interval average `⨍ s in 0..T, b s = (T - 0)⁻¹ • ∫₀ᵀ b`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Theorem 1 (the averages `(1/Tᵢ) ∫₀^{Tᵢ} βᵢ` in `A`). -/
theorem periodMean_eq_intervalAverage (T : ℝ) (b : ℝ → ℝ) :
    periodMean T b = ⨍ s in (0 : ℝ)..T, b s := by
  rw [interval_average_eq, sub_zero, smul_eq_mul, periodMean]

private theorem intervalIntegrable_of_mem_Icc {b : ℝ → ℝ} {lo hi : ℝ} (hb : Measurable b)
    (hmem : ∀ s, b s ∈ Icc lo hi) (a c : ℝ) : IntervalIntegrable b volume a c := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := max |lo| |hi|) measure_Ioc_lt_top.ne
    hb.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hmem t).1 (hmem t).2

omit [NormedSpace ℝ E] in
private theorem intervalIntegrable_sum' {f : ι → ℝ → E} {a c : ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume a c) :
    IntervalIntegrable (fun u => ∑ i, f i u) volume a c := by
  have := IntervalIntegrable.sum (μ := volume) Finset.univ fun i _ => h i
  rwa [Finset.sum_fn] at this

/-- **The period mean of a bounded modulation lies in its range.** For `T > 0` and a
measurable `b` with `b s ∈ [lo, hi]` for every `s`, `periodMean T b ∈ [lo, hi]`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Results, section "(ii) Theoretical underpinnings of FPSP" (the average mode lies in
`[βᵢ⁻, βᵢ⁺]`). -/
theorem periodMean_mem_Icc {T lo hi : ℝ} {b : ℝ → ℝ} (hT : 0 < T) (hb : Measurable b)
    (hmem : ∀ s, b s ∈ Icc lo hi) : periodMean T b ∈ Icc lo hi := by
  have hint := intervalIntegrable_of_mem_Icc hb hmem 0 T
  have h1 : ∫ _ in (0 : ℝ)..T, lo ≤ ∫ s in (0 : ℝ)..T, b s :=
    intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hint fun s _ => (hmem s).1
  have h2 : ∫ s in (0 : ℝ)..T, b s ≤ ∫ _ in (0 : ℝ)..T, hi :=
    intervalIntegral.integral_mono_on hT.le hint intervalIntegrable_const fun s _ => (hmem s).2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 h2
  exact ⟨(le_inv_mul_iff₀ hT).2 h1, (inv_mul_le_iff₀ hT).2 h2⟩

/-- **Oscillation estimate for a periodic modulation.** Let `T > 0`, let `b` be measurable and
`T`-periodic with `b s ∈ [lo, hi]` for every `s`, and let `t ≥ 0`. If `φ : ℝ → E` is continuous
on `[0, t]` with `‖φ s‖ ≤ Φ` and `‖φ s - φ r‖ ≤ Λ |s - r|` for all `s, r ∈ [0, t]`, then
`‖∫₀ᵗ (b s - periodMean T b) • φ s ds‖ ≤ (hi - lo) * (Φ + Λ * t) * T`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, proof of Theorem 1 (the oscillating term and Eq. (15)). -/
theorem norm_integral_sub_periodMean_smul_le [CompleteSpace E] {b : ℝ → ℝ} {T lo hi : ℝ}
    (hT : 0 < T) (hb : Measurable b) (hper : Function.Periodic b T)
    (hmem : ∀ s, b s ∈ Icc lo hi) {φ : ℝ → E} {Φ Λ t : ℝ} (ht : 0 ≤ t)
    (hφ : ContinuousOn φ (Icc 0 t)) (hΦ : ∀ s ∈ Icc 0 t, ‖φ s‖ ≤ Φ)
    (hΛ : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, ‖φ s - φ r‖ ≤ Λ * |s - r|) :
    ‖∫ s in (0 : ℝ)..t, (b s - periodMean T b) • φ s‖ ≤ (hi - lo) * (Φ + Λ * t) * T := by
  set m := periodMean T b with hm_def
  have hm := periodMean_mem_Icc hT hb hmem
  have hD : 0 ≤ hi - lo := sub_nonneg.2 ((hmem 0).1.trans (hmem 0).2)
  have hh : ∀ s, |b s - m| ≤ hi - lo := fun s =>
    abs_sub_le_iff.2 ⟨by linarith [(hmem s).2, hm.1], by linarith [(hmem s).1, hm.2]⟩
  have hhi : ∀ a c, IntervalIntegrable (fun s => b s - m) volume a c := fun a c =>
    (intervalIntegrable_of_mem_Icc hb hmem a c).sub intervalIntegrable_const
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ 0 ⟨le_rfl, ht⟩)
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    simp only [intervalIntegral.integral_same, norm_zero, mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg hD hΦ0) hT.le
  have hΛ0 : 0 ≤ Λ := by
    have h1 := (norm_nonneg _).trans (hΛ t ⟨ht, le_rfl⟩ 0 ⟨le_rfl, ht⟩)
    rw [sub_zero, abs_of_pos htpos] at h1
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) htpos]
  set n : ℕ := ⌊t / T⌋₊ with hn
  have hnT : (n : ℝ) * T ≤ t := by
    have := Nat.floor_le (div_nonneg ht hT.le)
    rwa [le_div_iff₀ hT] at this
  have htn : t < ((n : ℝ) + 1) * T := by
    have := Nat.lt_floor_add_one (t / T)
    rwa [div_lt_iff₀ hT] at this
  have hint : ∀ a c, 0 ≤ a → a ≤ c → c ≤ t →
      IntervalIntegrable (fun s => (b s - m) • φ s) volume a c := fun a c ha hac hc =>
    (hhi a c).smul_continuousOn (hφ.mono (by rw [uIcc_of_le hac]; exact Icc_subset_Icc ha hc))
  have hnT0 : 0 ≤ (n : ℝ) * T := by positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 _ le_rfl hnT0 hnT)
    (hint _ t hnT0 hnT le_rfl)]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun s => (b s - m) • φ s) (a := fun k : ℕ => (k : ℝ) * T) (n := n) (fun k hk => by
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      refine hint _ _ (by positivity) ?_ ?_
      · push_cast; nlinarith
      · push_cast; nlinarith)
  simp only [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum]
  have hblock : ∀ k ∈ Finset.range n,
      ‖∫ s in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), (b s - m) • φ s‖ ≤
        (hi - lo) * Λ * T * T := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k * T := by positivity
    have hend : ((k + 1 : ℕ) : ℝ) * T = k * T + T := by push_cast; ring
    have hkt : (k : ℝ) * T + T ≤ t := by nlinarith
    rw [hend]
    have hsplit : ∀ s, (b s - m) • φ s =
        (b s - m) • (φ s - φ (k * T)) + (b s - m) • φ (k * T) := fun s => by
      rw [← smul_add, sub_add_cancel]
    simp_rw [hsplit]
    have hsub : uIcc ((k : ℝ) * T) (k * T + T) ⊆ Icc 0 t := by
      rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc hk0 hkt
    have hi1 : IntervalIntegrable (fun s => (b s - m) • (φ s - φ (k * T))) volume (k * T)
        (k * T + T) :=
      (hhi _ _).smul_continuousOn ((hφ.mono hsub).sub continuousOn_const)
    have hi2 : IntervalIntegrable (fun s => (b s - m) • φ (k * T)) volume (k * T) (k * T + T) :=
      (hhi _ _).smul_continuousOn continuousOn_const
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul_const]
    have hzero : ∫ s in ((k : ℝ) * T)..(k * T + T), (b s - m) = 0 := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_of_mem_Icc hb hmem _ _)
        intervalIntegrable_const, hper.intervalIntegral_add_eq (k * T) 0,
        intervalIntegral.integral_const, zero_add, smul_eq_mul, add_sub_cancel_left, hm_def,
        periodMean, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul, sub_self]
    rw [hzero, zero_smul, add_zero]
    calc ‖∫ s in ((k : ℝ) * T)..(k * T + T), (b s - m) • (φ s - φ (k * T))‖
        ≤ (hi - lo) * (Λ * T) * |k * T + T - k * T| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
            rw [uIoc_of_le (by linarith)] at hs
            rw [norm_smul, Real.norm_eq_abs]
            have h3 : |s - k * T| ≤ T := by
              rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
            exact mul_le_mul (hh s) ((hΛ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (k * T)
              ⟨hk0, by linarith⟩).trans (mul_le_mul_of_nonneg_left h3 hΛ0)) (norm_nonneg _) hD
      _ = (hi - lo) * Λ * T * T := by rw [add_sub_cancel_left, abs_of_pos hT]; ring
  have hrem : ‖∫ s in ((n : ℝ) * T)..t, (b s - m) • φ s‖ ≤ (hi - lo) * Φ * T := by
    calc _ ≤ (hi - lo) * Φ * |t - n * T| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
            rw [uIoc_of_le hnT] at hs
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hh s) (hΦ s ⟨by linarith [hs.1], hs.2⟩) (norm_nonneg _) hD
      _ ≤ (hi - lo) * Φ * T := by
        rw [abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hD hΦ0)
  have hkey := mul_le_mul_of_nonneg_left hnT (mul_nonneg (mul_nonneg hD hΛ0) hT.le)
  calc _ ≤ ‖∑ k ∈ Finset.range n,
        ∫ s in ((k : ℝ) * T)..(((k + 1 : ℕ) : ℝ) * T), (b s - m) • φ s‖ +
        ‖∫ s in ((n : ℝ) * T)..t, (b s - m) • φ s‖ := norm_add_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, (hi - lo) * Λ * T * T + (hi - lo) * Φ * T :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hblock)) hrem
    _ = (hi - lo) * Λ * T * (n * T) + (hi - lo) * Φ * T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (hi - lo) * Λ * T * t + (hi - lo) * Φ * T := by linarith
    _ = (hi - lo) * (Φ + Λ * t) * T := by ring

/-- **Averaging estimate with explicit constants.** Let `f₀` and each `f i` be Lipschitz on
`K` with constants `L₀`, `L i` and bounded in norm on `K` by `F₀`, `F i`. Let each `β i` be
`T i`-periodic with `T i > 0`, the family `β` admissible for `lo`, `hi`, and
`βstar i ∈ [lo i, hi i]`. Let `x` solve the system with modulations `β` from `x₀` and `y` solve
it with the constant modulations `βstar` from `y₀`, both with values in `K` at all times
`t ≥ 0`. Then for `0 ≤ s ≤ τ`,
`‖x s - y s‖ ≤ exp (M₀ τ) (‖x₀ - y₀‖ + ∑ i, ((hi i - lo i) (F i + L i V τ) T i + Aᵢ F i τ))`,
where `B i = max |lo i| |hi i|`, `M₀ = L₀ + ∑ i, B i L i`, `V = F₀ + ∑ j, B j F j` and
`Aᵢ = |periodMean (T i) (β i) - βstar i|`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, proof of Theorem 1, Eqs. (13)–(15) (the constants `M₀`, `M₁`, `M₂` and Grönwall's
inequality). -/
theorem norm_sub_le_of_lipschitzOnWith [CompleteSpace E] {f₀ : E → E} {f : ι → E → E}
    {K : Set E} {L₀ : NNReal} {L : ι → NNReal} {F₀ : ℝ} {F : ι → ℝ}
    (hL₀ : LipschitzOnWith L₀ f₀ K) (hL : ∀ i, LipschitzOnWith (L i) (f i) K)
    (hF₀ : ∀ z ∈ K, ‖f₀ z‖ ≤ F₀) (hF : ∀ i, ∀ z ∈ K, ‖f i z‖ ≤ F i)
    {lo hi T : ι → ℝ} {β : ι → ℝ → ℝ} {βstar : ι → ℝ} (hT : ∀ i, 0 < T i)
    (hβ : IsAdmissible lo hi β) (hper : ∀ i, Function.Periodic (β i) (T i))
    (hβstar : ∀ i, βstar i ∈ Icc (lo i) (hi i)) {x₀ y₀ : E} {x y : ℝ → E}
    (hx : IsSolution f₀ f β x₀ x) (hy : IsSolution f₀ f (fun i _ => βstar i) y₀ y)
    (hxK : ∀ t, 0 ≤ t → x t ∈ K) (hyK : ∀ t, 0 ≤ t → y t ∈ K) {τ : ℝ} :
    ∀ s ∈ Icc 0 τ, ‖x s - y s‖ ≤ Real.exp ((L₀ + ∑ i, max |lo i| |hi i| * L i) * τ) *
      (‖x₀ - y₀‖ + ∑ i, ((hi i - lo i) *
        (F i + L i * (F₀ + ∑ j, max |lo j| |hi j| * F j) * τ) * T i +
        |periodMean (T i) (β i) - βstar i| * F i * τ)) := by
  intro s hs
  have hτ : 0 ≤ τ := hs.1.trans hs.2
  set B : ι → ℝ := fun i => max |lo i| |hi i| with hB
  set V : ℝ := F₀ + ∑ j, B j * F j with hV
  set M₀ : ℝ := L₀ + ∑ i, B i * L i with hM₀
  set m : ι → ℝ := fun i => periodMean (T i) (β i) with hm
  set c : ℝ := ‖x₀ - y₀‖ + ∑ i, ((hi i - lo i) * (F i + L i * V * τ) * T i +
    |m i - βstar i| * F i * τ) with hc
  have hB0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (le_max_left _ _)
  have hβB : ∀ i t, |β i t| ≤ B i := fun i t =>
    abs_le_max_abs_abs ((hβ i).2 t).1 ((hβ i).2 t).2
  have hβsB : ∀ i, |βstar i| ≤ B i := fun i => abs_le_max_abs_abs (hβstar i).1 (hβstar i).2
  have hlohi : ∀ i, lo i ≤ hi i := fun i => (hβstar i).1.trans (hβstar i).2
  have hF0nn : 0 ≤ F₀ := (norm_nonneg _).trans (hF₀ _ (hxK 0 le_rfl))
  have hFnn : ∀ i, 0 ≤ F i := fun i => (norm_nonneg _).trans (hF i _ (hxK 0 le_rfl))
  have hV0 : 0 ≤ V := add_nonneg hF0nn (Finset.sum_nonneg fun j _ => mul_nonneg (hB0 j) (hFnn j))
  have hM0 : 0 ≤ M₀ :=
    add_nonneg (NNReal.coe_nonneg L₀)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hB0 i) (NNReal.coe_nonneg (L i)))
  have hxc : ∀ t, ContinuousOn x (Icc 0 t) := fun t => hx.continuousOn.mono Icc_subset_Ici_self
  have hyc : ∀ t, ContinuousOn y (Icc 0 t) := fun t => hy.continuousOn.mono Icc_subset_Ici_self
  have hcx : ∀ (g : E → E) (Lg : NNReal), LipschitzOnWith Lg g K → ∀ t,
      ContinuousOn (fun u => g (x u)) (Icc 0 t) := fun g Lg hg t =>
    hg.continuousOn.comp (hxc t) fun u hu => hxK u hu.1
  have hcy : ∀ (g : E → E) (Lg : NNReal), LipschitzOnWith Lg g K → ∀ t,
      ContinuousOn (fun u => g (y u)) (Icc 0 t) := fun g Lg hg t =>
    hg.continuousOn.comp (hyc t) fun u hu => hyK u hu.1
  have hII : ∀ {g : ℝ → E} {t : ℝ}, 0 ≤ t → ContinuousOn g (Icc 0 t) →
      IntervalIntegrable g volume 0 t := fun ht hg =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hg)
  have hosci : ∀ i (g : ℝ → E) (c' t : ℝ), 0 ≤ t → ContinuousOn g (Icc 0 t) →
      IntervalIntegrable (fun u => (β i u - c') • g u) volume 0 t := fun i g c' t ht hg =>
    ((intervalIntegrable_of_mem_Icc (hβ i).1 (hβ i).2 0 t).sub
      intervalIntegrable_const).smul_continuousOn (by rw [uIcc_of_le ht]; exact hg)
  have hfx_int : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => field f₀ f β u (x u)) volume 0 t := by
    intro t ht
    have h2 : IntervalIntegrable (fun u => ∑ i, β i u • f i (x u)) volume 0 t :=
      intervalIntegrable_sum' fun i =>
        (intervalIntegrable_of_mem_Icc (hβ i).1 (hβ i).2 0 t).smul_continuousOn
          (by rw [uIcc_of_le ht]; exact hcx _ _ (hL i) t)
    exact (hII ht (hcx _ _ hL₀ t)).add h2
  have hfy_int : ∀ t, 0 ≤ t →
      IntervalIntegrable (fun u => field f₀ f (fun i _ => βstar i) u (y u)) volume 0 t := by
    intro t ht
    have h2 : IntervalIntegrable (fun u => ∑ i, βstar i • f i (y u)) volume 0 t :=
      intervalIntegrable_sum' fun i => hII ht ((hcy _ _ (hL i) t).const_smul (βstar i))
    exact (hII ht (hcy _ _ hL₀ t)).add h2
  have hnormfield : ∀ u, 0 ≤ u → ‖field f₀ f β u (x u)‖ ≤ V := by
    intro u hu
    have hxu := hxK u hu
    calc ‖f₀ (x u) + ∑ i, β i u • f i (x u)‖
        ≤ ‖f₀ (x u)‖ + ∑ i, ‖β i u • f i (x u)‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ F₀ + ∑ i, B i * F i := add_le_add (hF₀ _ hxu) (Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hβB i u) (hF i _ hxu) (norm_nonneg _) (hB0 i))
  have hspeed : ∀ t, 0 ≤ t → ∀ u ∈ Icc 0 t, ∀ r ∈ Icc 0 t, ‖x u - x r‖ ≤ V * |u - r| := by
    intro t ht u hu r hr
    rw [hx.integral_eq u hu.1, hx.integral_eq r hr.1, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hfx_int u hu.1) (hfx_int r hr.1)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => hnormfield v ?_
    rcases Set.mem_uIoc.1 hv with h | h <;> linarith [hr.1, hu.1, h.1]
  have hclaim : ∀ t ∈ Icc 0 τ, ‖x t - y t‖ ≤ c + M₀ * ∫ u in (0 : ℝ)..t, ‖x u - y u‖ := by
    intro t ht
    obtain ⟨ht0, htτ⟩ := ht
    set A : ℝ → E := fun u => (f₀ (x u) - f₀ (y u)) + ∑ i, βstar i • (f i (x u) - f i (y u))
      with hA
    have hdecomp : ∀ u, field f₀ f β u (x u) - field f₀ f (fun i _ => βstar i) u (y u) =
        A u + ∑ i, (β i u - m i) • f i (x u) + ∑ i, (m i - βstar i) • f i (x u) := by
      intro u
      simp only [field, hA, smul_sub, sub_smul, Finset.sum_sub_distrib]
      abel
    have hAc : ContinuousOn A (Icc 0 t) :=
      ((hcx _ _ hL₀ t).sub (hcy _ _ hL₀ t)).add (continuousOn_finsetSum _ fun i _ =>
        ((hcx _ _ (hL i) t).sub (hcy _ _ (hL i) t)).const_smul (βstar i))
    have hAint := hII ht0 hAc
    have hOint : ∀ i, IntervalIntegrable (fun u => (β i u - m i) • f i (x u)) volume 0 t :=
      fun i => hosci i _ (m i) t ht0 (hcx _ _ (hL i) t)
    have hφint : ∀ i, IntervalIntegrable (fun u => f i (x u)) volume 0 t :=
      fun i => hII ht0 (hcx _ _ (hL i) t)
    have hΔc : ContinuousOn (fun u => ‖x u - y u‖) (Icc 0 t) := ((hxc t).sub (hyc t)).norm
    have hΔint : IntervalIntegrable (fun u => ‖x u - y u‖) volume 0 t :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht0]; exact hΔc)
    have heq : x t - y t = (x₀ - y₀) + ((∫ u in (0 : ℝ)..t, A u) +
        ∑ i, (∫ u in (0 : ℝ)..t, (β i u - m i) • f i (x u)) +
        ∑ i, (m i - βstar i) • ∫ u in (0 : ℝ)..t, f i (x u)) := by
      rw [hx.integral_eq t ht0, hy.integral_eq t ht0, add_sub_add_comm,
        ← intervalIntegral.integral_sub (hfx_int t ht0) (hfy_int t ht0)]
      simp_rw [hdecomp]
      have hSi : ∀ i, IntervalIntegrable (fun u => (m i - βstar i) • f i (x u)) volume 0 t :=
        fun i => hII ht0 ((hcx _ _ (hL i) t).const_smul (m i - βstar i))
      rw [intervalIntegral.integral_add (hAint.add (intervalIntegrable_sum' hOint))
          (intervalIntegrable_sum' hSi),
        intervalIntegral.integral_add hAint (intervalIntegrable_sum' hOint),
        intervalIntegral.integral_finsetSum fun i _ => hOint i,
        intervalIntegral.integral_finsetSum fun i _ => hSi i]
      simp only [intervalIntegral.integral_smul]
    have hAb : ∀ u ∈ Icc 0 t, ‖A u‖ ≤ M₀ * ‖x u - y u‖ := by
      intro u hu
      have hxu := hxK u hu.1
      have hyu := hyK u hu.1
      calc ‖A u‖ ≤ ‖f₀ (x u) - f₀ (y u)‖ + ∑ i, ‖βstar i • (f i (x u) - f i (y u))‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
        _ ≤ L₀ * ‖x u - y u‖ + ∑ i, B i * (L i * ‖x u - y u‖) :=
            add_le_add (hL₀.norm_sub_le hxu hyu) (Finset.sum_le_sum fun i _ => by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hβsB i) ((hL i).norm_sub_le hxu hyu) (norm_nonneg _) (hB0 i))
        _ = M₀ * ‖x u - y u‖ := by
            rw [hM₀, add_mul, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring
    have hIA : ‖∫ u in (0 : ℝ)..t, A u‖ ≤ M₀ * ∫ u in (0 : ℝ)..t, ‖x u - y u‖ :=
      calc _ ≤ ∫ u in (0 : ℝ)..t, ‖A u‖ := intervalIntegral.norm_integral_le_integral_norm ht0
        _ ≤ ∫ u in (0 : ℝ)..t, M₀ * ‖x u - y u‖ :=
            intervalIntegral.integral_mono_on ht0 hAint.norm (hΔint.const_mul M₀) hAb
        _ = M₀ * ∫ u in (0 : ℝ)..t, ‖x u - y u‖ := intervalIntegral.integral_const_mul _ _
    have hosc : ∀ i, ‖∫ u in (0 : ℝ)..t, (β i u - m i) • f i (x u)‖ ≤
        (hi i - lo i) * (F i + L i * V * τ) * T i := by
      intro i
      refine (norm_integral_sub_periodMean_smul_le (Λ := L i * V) (hT i) (hβ i).1 (hper i)
        (hβ i).2 ht0 (hcx _ _ (hL i) t) (fun u hu => hF i _ (hxK u hu.1))
        (fun u hu r hr => ?_)).trans ?_
      · calc ‖f i (x u) - f i (x r)‖ ≤ L i * ‖x u - x r‖ :=
              (hL i).norm_sub_le (hxK u hu.1) (hxK r hr.1)
          _ ≤ L i * (V * |u - r|) :=
              mul_le_mul_of_nonneg_left (hspeed t ht0 u hu r hr) (NNReal.coe_nonneg (L i))
          _ = L i * V * |u - r| := by ring
      · have h1 := mul_le_mul_of_nonneg_left htτ (mul_nonneg (NNReal.coe_nonneg (L i)) hV0)
        have h2 : F i + L i * V * t ≤ F i + L i * V * τ := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
          (sub_nonneg.2 (hlohi i))) (hT i).le
    have hmean : ∀ i, ‖(m i - βstar i) • ∫ u in (0 : ℝ)..t, f i (x u)‖ ≤
        |m i - βstar i| * F i * τ := by
      intro i
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc _ ≤ F i * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
              rcases Set.mem_uIoc.1 hu with h | h
              · exact hF i _ (hxK u (by linarith [h.1]))
              · linarith [h.1, h.2]
        _ ≤ F i * τ := by
            rw [sub_zero, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left htτ (hFnn i)
    rw [heq]
    calc _ ≤ ‖x₀ - y₀‖ + (‖∫ u in (0 : ℝ)..t, A u‖ +
          ∑ i, ‖∫ u in (0 : ℝ)..t, (β i u - m i) • f i (x u)‖ +
          ∑ i, ‖(m i - βstar i) • ∫ u in (0 : ℝ)..t, f i (x u)‖) := by
          refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
          exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add_right (norm_sum_le _ _) _)) (norm_sum_le _ _))
      _ ≤ ‖x₀ - y₀‖ + ((M₀ * ∫ u in (0 : ℝ)..t, ‖x u - y u‖) +
          ∑ i, (hi i - lo i) * (F i + L i * V * τ) * T i +
          ∑ i, |m i - βstar i| * F i * τ) :=
          add_le_add le_rfl (add_le_add (add_le_add hIA (Finset.sum_le_sum fun i _ => hosc i))
            (Finset.sum_le_sum fun i _ => hmean i))
      _ = c + M₀ * ∫ u in (0 : ℝ)..t, ‖x u - y u‖ := by
          rw [hc, Finset.sum_add_distrib]; abel
  have hc0 : 0 ≤ c := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => add_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.2 (hlohi i)) (add_nonneg (hFnn i)
      (mul_nonneg (mul_nonneg (NNReal.coe_nonneg (L i)) hV0) hτ))) (hT i).le)
    (mul_nonneg (mul_nonneg (abs_nonneg _) (hFnn i)) hτ))
  have hΔc : ContinuousOn (fun u => ‖x u - y u‖) (Icc 0 τ) := ((hxc τ).sub (hyc τ)).norm
  have hg := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := fun u => ‖x u - y u‖)
    hM0 hΔc.integrableOn_Icc (fun _ _ => norm_nonneg _) hclaim s hs
  calc ‖x s - y s‖ ≤ c * Real.exp (M₀ * s) := hg
    _ ≤ c * Real.exp (M₀ * τ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hM0)) hc0
    _ = Real.exp (M₀ * τ) * c := mul_comm _ _

private theorem strictMonoOn_exp_mul_affine {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 ≤ b) :
    StrictMonoOn (fun t => Real.exp (k * t) * (a + b * t)) (Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  exact mul_lt_mul (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hst hk))
    (by nlinarith) (by positivity) (Real.exp_pos _).le

private theorem strictMonoOn_exp_mul_linear {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    StrictMonoOn (fun t => Real.exp (k * t) * (a * t)) (Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  exact mul_lt_mul' (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst.le hk.le))
    (mul_lt_mul_of_pos_left hst ha) (by positivity) (Real.exp_pos _)

/-- **Averaging estimate for periodically switched modulations.** Let `f₀` and every `f i` be
`C¹`, and let `K ⊆ E` be compact and positively invariant for every family of modulations that
is admissible for `lo`, `hi`. Then there are `α₁ α₂ α₃ : ℝ → ℝ`, each strictly increasing and
nonnegative on `[0, ∞)`, with the following property. For all `x₀, y₀ ∈ K`, periods `T i > 0`,
an admissible family `β` with each `β i` `T i`-periodic, constants `βstar i ∈ [lo i, hi i]`,
every solution `x` with modulations `β` from `x₀`, every solution `y` with the constant
modulations `βstar` from `y₀`, every `t ≥ 0` and every `s ∈ [0, t]`,
`‖x s - y s‖ ≤ α₁ t * IC + α₂ t * P + α₃ t * A`, where `IC = ‖x₀ - y₀‖`, `P = ⨆ i, T i` and
`A = ⨆ i, |periodMean (T i) (β i) - βstar i|` (both suprema are `0` for an empty index type).
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Theorem 1 and Eq. (11). -/
theorem exists_averaging_bound [CompleteSpace E] {f₀ : E → E} {f : ι → E → E}
    {lo hi : ι → ℝ} {K : Set E} (hf₀ : ContDiff ℝ 1 f₀) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hK : IsCompact K) (hinv : IsPositivelyInvariant f₀ f lo hi K) :
    ∃ α₁ α₂ α₃ : ℝ → ℝ, (StrictMonoOn α₁ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₁ t) ∧
      (StrictMonoOn α₂ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₂ t) ∧
      (StrictMonoOn α₃ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₃ t) ∧
      ∀ x₀ ∈ K, ∀ y₀ ∈ K, ∀ (T : ι → ℝ) (β : ι → ℝ → ℝ) (βstar : ι → ℝ),
        (∀ i, 0 < T i) → IsAdmissible lo hi β → (∀ i, Function.Periodic (β i) (T i)) →
        (∀ i, βstar i ∈ Icc (lo i) (hi i)) → ∀ x y, IsSolution f₀ f β x₀ x →
        IsSolution f₀ f (fun i _ => βstar i) y₀ y → ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 t,
        ‖x s - y s‖ ≤ α₁ t * ‖x₀ - y₀‖ + α₂ t * (⨆ i, T i) +
          α₃ t * ⨆ i, |periodMean (T i) (β i) - βstar i| := by
  obtain ⟨L₀, hL₀⟩ := hf₀.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  choose L hL using fun i =>
    (hf i).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  obtain ⟨F₀, hF₀⟩ := hK.exists_bound_of_continuousOn hf₀.continuous.continuousOn
  choose F hF using fun i => hK.exists_bound_of_continuousOn (hf i).continuous.continuousOn
  set F₀' := max F₀ 0
  set F' : ι → ℝ := fun i => max (F i) 0
  set D : ι → ℝ := fun i => max (hi i - lo i) 0
  set B : ι → ℝ := fun i => max |lo i| |hi i|
  set V : ℝ := F₀' + ∑ j, B j * F' j
  set M₀ : ℝ := L₀ + ∑ i, B i * L i
  set C₁ : ℝ := ∑ i, D i * F' i + 1
  set C₂ : ℝ := ∑ i, D i * L i * V
  set C₃ : ℝ := ∑ i, F' i + 1
  have hB0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (le_max_left _ _)
  have hF'0 : ∀ i, 0 ≤ F' i := fun i => le_max_right _ _
  have hD0 : ∀ i, 0 ≤ D i := fun i => le_max_right _ _
  have hV0 : 0 ≤ V := add_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hB0 j) (hF'0 j))
  have hM0 : 0 ≤ M₀ := add_nonneg (NNReal.coe_nonneg L₀)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hB0 i) (NNReal.coe_nonneg (L i)))
  have hC₁ : 0 < C₁ := by
    have : 0 ≤ ∑ i, D i * F' i := Finset.sum_nonneg fun i _ => mul_nonneg (hD0 i) (hF'0 i)
    linarith
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hD0 i) (NNReal.coe_nonneg (L i))) hV0
  have hC₃ : 0 < C₃ := by
    have : 0 ≤ ∑ i, F' i := Finset.sum_nonneg fun i _ => hF'0 i
    linarith
  have hk : 0 < M₀ + 1 := by linarith
  refine ⟨fun t => Real.exp ((M₀ + 1) * t), fun t => Real.exp ((M₀ + 1) * t) * (C₁ + C₂ * t),
    fun t => Real.exp ((M₀ + 1) * t) * (C₃ * t), ⟨fun s _ t _ hst =>
      Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hst hk), fun t _ => (Real.exp_pos _).le⟩,
    ⟨strictMonoOn_exp_mul_affine hk hC₁ hC₂, fun t ht => by positivity⟩,
    ⟨strictMonoOn_exp_mul_linear hk hC₃, fun t ht => by positivity⟩, ?_⟩
  intro x₀ hx₀ y₀ hy₀ T β βstar hT hβ hper hβstar x y hx hy t ht s hs
  have hxK : ∀ u, 0 ≤ u → x u ∈ K := hinv β hβ x₀ hx₀ x hx
  have hyK : ∀ u, 0 ≤ u → y u ∈ K := hinv (fun i _ => βstar i)
    (fun i => ⟨measurable_const, fun _ => hβstar i⟩) y₀ hy₀ y hy
  have hmain := norm_sub_le_of_lipschitzOnWith (F₀ := F₀') (F := F') hL₀ hL
    (fun z hz => (hF₀ z hz).trans (le_max_left _ _)) (fun i z hz => (hF i z hz).trans
      (le_max_left _ _)) hT hβ hper hβstar hx hy hxK hyK s hs
  set P := ⨆ i, T i
  set A := ⨆ i, |periodMean (T i) (β i) - βstar i|
  have hTP : ∀ i, T i ≤ P := fun i => le_ciSup (Set.finite_range _).bddAbove i
  have hAi : ∀ i, |periodMean (T i) (β i) - βstar i| ≤ A := fun i =>
    le_ciSup (f := fun i => |periodMean (T i) (β i) - βstar i|) (Set.finite_range _).bddAbove i
  have hP0 : 0 ≤ P := Real.iSup_nonneg fun i => (hT i).le
  have hA0 : 0 ≤ A := Real.iSup_nonneg fun i => abs_nonneg _
  have hlohi : ∀ i, hi i - lo i ≤ D i := fun i => le_max_left _ _
  have hsum : ∑ i, ((hi i - lo i) * (F' i + L i * V * t) * T i +
      |periodMean (T i) (β i) - βstar i| * F' i * t) ≤ P * (C₁ + C₂ * t) + A * (C₃ * t) := by
    have hterm : ∀ i, (hi i - lo i) * (F' i + L i * V * t) * T i +
        |periodMean (T i) (β i) - βstar i| * F' i * t ≤
        P * (D i * F' i + D i * L i * V * t) + A * (F' i * t) := by
      intro i
      have hX : 0 ≤ F' i + L i * V * t :=
        add_nonneg (hF'0 i) (mul_nonneg (mul_nonneg (NNReal.coe_nonneg (L i)) hV0) ht)
      have h1 : (hi i - lo i) * (F' i + L i * V * t) * T i ≤ D i * (F' i + L i * V * t) * P :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hlohi i) hX) (hTP i) (hT i).le
          (mul_nonneg (hD0 i) hX)
      have h2 : |periodMean (T i) (β i) - βstar i| * F' i * t ≤ A * (F' i * t) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hAi i) (mul_nonneg (hF'0 i) ht)
      nlinarith
    calc _ ≤ ∑ i, (P * (D i * F' i + D i * L i * V * t) + A * (F' i * t)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = P * ((C₁ - 1) + C₂ * t) + A * ((C₃ - 1) * t) := by
          simp only [C₁, C₂, C₃, add_sub_cancel_right, Finset.sum_mul, ← Finset.sum_add_distrib,
            Finset.mul_sum]
      _ ≤ P * (C₁ + C₂ * t) + A * (C₃ * t) := by nlinarith
  have hc0 : 0 ≤ ‖x₀ - y₀‖ + ∑ i, ((hi i - lo i) * (F' i + L i * V * t) * T i +
      |periodMean (T i) (β i) - βstar i| * F' i * t) :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => add_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.2 ((hβstar i).1.trans (hβstar i).2))
        (add_nonneg (hF'0 i) (mul_nonneg (mul_nonneg (NNReal.coe_nonneg (L i)) hV0) ht)))
        (hT i).le) (mul_nonneg (mul_nonneg (abs_nonneg _) (hF'0 i)) ht))
  calc ‖x s - y s‖ ≤ Real.exp (M₀ * t) * (‖x₀ - y₀‖ + ∑ i, ((hi i - lo i) *
        (F' i + L i * V * t) * T i + |periodMean (T i) (β i) - βstar i| * F' i * t)) := hmain
    _ ≤ Real.exp ((M₀ + 1) * t) * (‖x₀ - y₀‖ + (P * (C₁ + C₂ * t) + A * (C₃ * t))) :=
        mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) (add_le_add le_rfl hsum) hc0
          (Real.exp_pos _).le
    _ = Real.exp ((M₀ + 1) * t) * ‖x₀ - y₀‖ + Real.exp ((M₀ + 1) * t) * (C₁ + C₂ * t) * P +
          Real.exp ((M₀ + 1) * t) * (C₃ * t) * A := by ring

/-- **Matched means and initial states give a deviation linear in the period.** Let `f₀` and
every `f i` be `C¹`, and let `K` be compact and positively invariant for every family of
modulations admissible for `lo`, `hi`. Then there is `α₂ : ℝ → ℝ`, strictly increasing and
nonnegative on `[0, ∞)`, such that for every `x₀ ∈ K`, periods `T i > 0`, an admissible family
`β` with each `β i` `T i`-periodic and `periodMean (T i) (β i) = βstar i`, every solution `x`
with modulations `β` from `x₀` and every solution `y` with the constant modulations `βstar` from
the same `x₀`, `‖x s - y s‖ ≤ α₂ t * ⨆ i, T i` for all `t ≥ 0` and `s ∈ [0, t]`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Comment A1, and Results, Eq. (5) with equal initial states. -/
theorem exists_norm_sub_le_mul_iSup_period [CompleteSpace E] {f₀ : E → E} {f : ι → E → E}
    {lo hi : ι → ℝ} {K : Set E} (hf₀ : ContDiff ℝ 1 f₀) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hK : IsCompact K) (hinv : IsPositivelyInvariant f₀ f lo hi K) :
    ∃ α₂ : ℝ → ℝ, (StrictMonoOn α₂ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₂ t) ∧
      ∀ x₀ ∈ K, ∀ (T : ι → ℝ) (β : ι → ℝ → ℝ) (βstar : ι → ℝ),
        (∀ i, 0 < T i) → IsAdmissible lo hi β → (∀ i, Function.Periodic (β i) (T i)) →
        (∀ i, periodMean (T i) (β i) = βstar i) → ∀ x y, IsSolution f₀ f β x₀ x →
        IsSolution f₀ f (fun i _ => βstar i) x₀ y → ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 t,
        ‖x s - y s‖ ≤ α₂ t * ⨆ i, T i := by
  obtain ⟨α₁, α₂, α₃, -, hα₂, -, h⟩ := exists_averaging_bound hf₀ hf hK hinv
  refine ⟨α₂, hα₂, fun x₀ hx₀ T β βstar hT hβ hper hmean x y hx hy t ht s hs => ?_⟩
  have hβstar : ∀ i, βstar i ∈ Icc (lo i) (hi i) := fun i =>
    hmean i ▸ periodMean_mem_Icc (hT i) (hβ i).1 (hβ i).2
  have := h x₀ hx₀ x₀ hx₀ T β βstar hT hβ hper hβstar x y hx hy t ht s hs
  simpa [hmean] using this

/-- **Uniform convergence to the averaged system as the periods shrink.** Let `f₀` and every
`f i` be `C¹`, let `K` be compact and positively invariant for every family of modulations
admissible for `lo`, `hi`, and let `x₀ ∈ K`. For `k` in a type with a filter `l`, let
`T k i > 0`, let each family `β k` be admissible with `β k i` `T k i`-periodic and
`periodMean (T k i) (β k i) = βstar i`, and let `⨆ i, T k i` tend to `0` along `l`. If each
`x k` solves the system with modulations `β k` from `x₀` and `y` solves it with the constant
modulations `βstar` from `x₀`, then `x k` converges to `y` uniformly on `[0, τ]` along `l`,
for every `τ`.
Source: Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604,
Methods, "Mathematical results", Comment A2 and Eq. (12). -/
theorem tendstoUniformlyOn_of_tendsto_iSup_period [CompleteSpace E] {f₀ : E → E}
    {f : ι → E → E} {lo hi : ι → ℝ} {K : Set E} (hf₀ : ContDiff ℝ 1 f₀)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hK : IsCompact K)
    (hinv : IsPositivelyInvariant f₀ f lo hi K) {κ : Type*} {l : Filter κ}
    {T : κ → ι → ℝ} {β : κ → ι → ℝ → ℝ} {βstar : ι → ℝ} (hT : ∀ k i, 0 < T k i)
    (hβ : ∀ k, IsAdmissible lo hi (β k)) (hper : ∀ k i, Function.Periodic (β k i) (T k i))
    (hmean : ∀ k i, periodMean (T k i) (β k i) = βstar i)
    (hP : Tendsto (fun k => ⨆ i, T k i) l (𝓝 0)) {x₀ : E} (hx₀ : x₀ ∈ K)
    {x : κ → ℝ → E} {y : ℝ → E} (hx : ∀ k, IsSolution f₀ f (β k) x₀ (x k))
    (hy : IsSolution f₀ f (fun i _ => βstar i) x₀ y) (τ : ℝ) :
    TendstoUniformlyOn x y l (Icc 0 τ) := by
  obtain ⟨α₂, ⟨-, hα₂0⟩, h⟩ := exists_norm_sub_le_mul_iSup_period hf₀ hf hK hinv
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases lt_or_ge τ 0 with hτ | hτ
  · exact Eventually.of_forall fun k s hs => absurd (hs.1.trans hs.2) (not_le.2 hτ)
  have ha := hα₂0 τ hτ
  have hδ : 0 < ε / (α₂ τ + 1) := div_pos hε (by linarith)
  filter_upwards [hP.eventually (Iio_mem_nhds hδ)] with k hk s hs
  have hP0 : 0 ≤ ⨆ i, T k i := Real.iSup_nonneg fun i => (hT k i).le
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖x k s - y s‖ ≤ α₂ τ * ⨆ i, T k i :=
        h x₀ hx₀ (T k) (β k) βstar (hT k) (hβ k) (hper k) (hmean k) (x k) y (hx k) hy τ hτ s hs
    _ ≤ α₂ τ * (ε / (α₂ τ + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hk) ha
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

end MathlibExt.Analysis.ODE.ControlAffineAveraging
