/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Periodic active screening

A community in which the expected prevalence of an infection regrows logistically between screening
rounds held every `τ` time units, and each round removes the fraction `p s` of the infected
(participation times test sensitivity). When the screening interval is at most
`-log (1 - p s) / κ`, the average prevalence between consecutive rounds tends to zero.

## Reference

* H. de Vries, A. P. M. Wagelmans, E. Hasker, C. Lumbala, P. Lutumba, S. J. de Vlas, J. van de
  Klundert, *Forecasting human African trypanosomiasis prevalences from population screening data
  using continuous time models*, PLoS Computational Biology (2016).
-/

@[expose] public section

open Real Filter Set
open scoped Topology
open MathlibExt.Biology.Dynamics.Logistic

namespace Domains.Biology.Epidemiology.PeriodicActiveScreening

-- Periodic active screening with growth rate `κ`, carrying capacity `K`, screening interval `τ`,
-- participation `p` and sensitivity `s`, and an expected prevalence `f`: the hypotheses of the main
-- theorem, in the same order.
private structure Screening (κ K τ p s : ℝ) (f : ℝ → ℝ) : Prop where
  κ_pos : 0 < κ
  K_pos : 0 < K
  τ_pos : 0 < τ
  p_pos : 0 < p
  s_pos : 0 < s
  p_mul_s_lt_one : p * s < 1
  initial_pos : 0 < f 0
  logistic_between : ∀ n : ℕ, ∀ t ∈ Ioo (n * τ) ((n + 1) * τ),
    HasDerivAt f (κ * f t * (1 - f t / K)) t
  right_continuous : ∀ n : ℕ, ContinuousWithinAt f (Ici (n * τ)) (n * τ)
  screening : ∀ n : ℕ,
    Tendsto (fun t => (1 - p * s) * f t) (𝓝[<] ((n + 1) * τ)) (𝓝 (f ((n + 1) * τ)))

variable {κ K τ p s : ℝ} {f : ℝ → ℝ}

-- The logistic solution in terms of the odds `K / x - 1`.
private theorem logistic_eq_div {r K x t : ℝ} (hx : x ≠ 0) :
    logistic r K x t = K / (1 + (K / x - 1) * exp (-(r * t))) := by
  have he := exp_pos (r * t)
  have h : K + x * (exp (r * t) - 1) =
      x * exp (r * t) * (1 + (K / x - 1) * exp (-(r * t))) := by
    rw [exp_neg]
    field_simp
    ring
  rw [logistic, h, mul_assoc, mul_comm K]
  exact mul_div_mul_left _ _ (mul_ne_zero hx he.ne')

-- After a round with positive prevalence, `f` is the logistic solution up to the next round.
private theorem eq_logistic (h : Screening κ K τ p s f) {n : ℕ} (hn : 0 < f (n * τ))
    {δ : ℝ} (hδ : δ ∈ Ico 0 τ) :
    f (n * τ + δ) = logistic κ K (f (n * τ)) δ := by
  have hd : ∀ t ∈ Ico (n * τ) ((n + 1) * τ),
      HasDerivWithinAt f (κ * f t * (1 - f t / K)) (Ici t) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h'
    · have hcont := h.right_continuous n
      have hs : Ioo (n * τ) ((n + 1) * τ) ∈ 𝓝[>] (n * τ) := Ioo_mem_nhdsGT ht.2
      refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo (n * τ) ((n + 1) * τ))
        (fun u hu => (h.logistic_between n u hu).differentiableAt.differentiableWithinAt)
        (hcont.mono fun u hu => hu.1.le) hs ?_
      have hc : Tendsto f (𝓝[>] (n * τ)) (𝓝 (f (n * τ))) :=
        hcont.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      refine Tendsto.congr' ?_ ((hc.const_mul κ).mul ((hc.div_const K).const_sub 1))
      filter_upwards [hs] with u hu using (h.logistic_between n u hu).deriv.symm
    · exact (h.logistic_between n t ⟨h', ht.2⟩).hasDerivWithinAt
  have hmem {u : ℝ} (hu : u ∈ Icc 0 δ) : n * τ + u ∈ Ico (n * τ) ((n + 1) * τ) :=
    ⟨by linarith [hu.1], by linarith [hu.2, hδ.2]⟩
  refine eqOn_logistic_of_hasDerivWithinAt (x := fun u => f (n * τ + u)) h.K_pos hn h.κ_pos.le
    ?_ ?_ (by simp) (right_mem_Icc.2 hδ.1)
  · intro u hu
    rcases hu.1.eq_or_lt with rfl | h'
    · have := h.right_continuous n
      refine ContinuousWithinAt.comp (t := Ici (n * τ)) (by simpa using this)
        (by fun_prop) fun u hu => by simpa using hu.1
    · have hc := (h.logistic_between n _ ⟨by linarith, (hmem hu).2⟩).continuousAt
      exact (ContinuousAt.comp (f := fun u => n * τ + u) hc
        (by fun_prop)).continuousWithinAt
  · intro u hu
    have := (hd _ (hmem (Ico_subset_Icc_self hu))).scomp u
      (((hasDerivAt_id u).const_add (n * τ)).hasDerivWithinAt (s := Ici u))
      fun w hw => by simpa using hw
    rwa [one_smul] at this

-- The prevalence after the next round.
private theorem next (h : Screening κ K τ p s f) {n : ℕ} (hn : 0 < f (n * τ)) :
    f ((n + 1) * τ) = (1 - p * s) * logistic κ K (f (n * τ)) τ := by
  refine tendsto_nhds_unique (h.screening n) (Tendsto.const_mul _ ?_)
  have hc : ContinuousAt (fun t => logistic κ K (f (n * τ)) (t - n * τ))
      ((n + 1) * τ) := by
    have hτ : 0 ≤ κ * τ := (mul_pos h.κ_pos h.τ_pos).le
    have := (hasDerivAt_logistic (r := κ) (t := τ) h.K_pos.ne'
      (logistic_denom_pos h.K_pos hn (Or.inl hτ)).ne').continuousAt
    exact this.comp_of_eq (f := fun t => t - n * τ) (by fun_prop) (by ring)
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ((n + 1) * τ)))
  rw [show (n + 1) * τ - n * τ = τ by ring] at hlim
  refine hlim.congr' ?_
  have hlt : n * τ < (n + 1) * τ := by linarith [h.τ_pos]
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  rw [← eq_logistic h hn ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  congr 1
  ring

private theorem pos (h : Screening κ K τ p s f) (n : ℕ) : 0 < f (n * τ) := by
  induction n with
  | zero => simpa using h.initial_pos
  | succ n ih =>
    have hden := logistic_denom_pos (r := κ) (t := τ) h.K_pos ih
      (Or.inl (mul_pos h.κ_pos h.τ_pos).le)
    push_cast
    rw [next h ih, logistic]
    have := h.K_pos
    have := h.p_mul_s_lt_one
    have : 0 < 1 - p * s := by linarith
    positivity

/-- **Eradication threshold: zero limiting prevalence.** In a community the expected prevalence
$f(t)$ of an infection follows the logistic equation $f' = \kappa f (1 - f/K)$ between screening
rounds, with $\kappa > 0$ and $K > 0$, and $f(0) > 0$. Round $n \ge 1$ is held at time
$S_n = n\tau$, with $\tau > 0$, and multiplies the prevalence by $1 - ps$: it removes the infected
who participate (fraction $p > 0$) and test positive (sensitivity $s > 0$), where $ps < 1$. The
value $f(S_n)$ is the prevalence just after round $n$: $f$ is continuous from the right at $S_n$,
and for $n \ge 1$ its value there is $1 - ps$ times its limit from the left. Write
$A_n = K / f(S_n) - 1$. Then:

1. $f(S_n + \delta) = K / (1 + A_n e^{-\kappa\delta})$ for $0 \le \delta < \tau$;
2. $A_{n+1} = \alpha A_n + \beta$ with $\alpha = e^{-\kappa\tau} / (1 - ps)$ and
   $\beta = ps / (1 - ps)$;
3. if $\tau \le \tau^* = -\log(1 - ps) / \kappa$, the average prevalence between consecutive rounds,
   $\frac{1}{\tau} \int_{S_n}^{S_{n+1}} f(t)\,dt$, tends to $0$ as $n \to \infty$.

The threshold $\tau^*$ does not depend on the carrying capacity $K$. The bounds $K \le 1$, $p \le 1$
and $s \le 1$ of the epidemiological model are not needed.

Source: H. de Vries, A. P. M. Wagelmans, E. Hasker, C. Lumbala, P. Lutumba, S. J. de Vlas, J. van
de Klundert, "Forecasting human African trypanosomiasis prevalences from population screening data
using continuous time models", PLoS Computational Biology (2016), Eqs. (4)–(8), Proposition 1,
section "Screening Requirements for Eradication", <https://doi.org/10.1371/journal.pcbi.1005103>,
PMCID PMC5033383. -/
theorem tendsto_average_prevalence_zero (hκ : 0 < κ) (hK : 0 < K) (hτ : 0 < τ) (hp : 0 < p)
    (hs : 0 < s) (hps : p * s < 1) (hf0 : 0 < f 0)
    (hlogistic : ∀ n : ℕ, ∀ t ∈ Ioo (n * τ) ((n + 1) * τ),
      HasDerivAt f (κ * f t * (1 - f t / K)) t)
    (hright : ∀ n : ℕ, ContinuousWithinAt f (Ici (n * τ)) (n * τ))
    (hround : ∀ n : ℕ,
      Tendsto (fun t => (1 - p * s) * f t) (𝓝[<] ((n + 1) * τ)) (𝓝 (f ((n + 1) * τ)))) :
    let A : ℕ → ℝ := fun n => K / f (n * τ) - 1
    (∀ n : ℕ, ∀ δ ∈ Ico 0 τ, f (n * τ + δ) = K / (1 + A n * exp (-(κ * δ)))) ∧
      (∀ n : ℕ, A (n + 1) = exp (-(κ * τ)) / (1 - p * s) * A n + p * s / (1 - p * s)) ∧
      (τ ≤ -log (1 - p * s) / κ →
        Tendsto (fun n : ℕ => 1 / τ * ∫ t in (n * τ)..((n + 1) * τ), f t) atTop (𝓝 0)) := by
  have h : Screening κ K τ p s f :=
    ⟨hκ, hK, hτ, hp, hs, hps, hf0, hlogistic, hright, hround⟩
  intro A
  have hq : 0 < 1 - p * s := by linarith [h.p_mul_s_lt_one]
  have hform (n : ℕ) (δ : ℝ) (hδ : δ ∈ Ico 0 τ) :
      f (n * τ + δ) = K / (1 + A n * exp (-(κ * δ))) := by
    rw [eq_logistic h (pos h n) hδ, logistic_eq_div (pos h n).ne']
  have hnext (n : ℕ) : f ((n + 1) * τ) =
      (1 - p * s) * (K / (1 + A n * exp (-(κ * τ)))) := by
    rw [next h (pos h n), logistic_eq_div (pos h n).ne']
  have hA (n : ℕ) : 0 < 1 + A n := by
    have := div_pos hK (pos h n)
    simp only [A]
    linarith
  have hc := exp_pos (-(κ * τ))
  have hc₁ : exp (-(κ * τ)) < 1 := exp_lt_one_iff.2 (by linarith [mul_pos h.κ_pos h.τ_pos])
  have hden (n : ℕ) : 0 < 1 + A n * exp (-(κ * τ)) := by nlinarith [hA n]
  have hrec (n : ℕ) : A (n + 1) =
      exp (-(κ * τ)) / (1 - p * s) * A n + p * s / (1 - p * s) := by
    have := hden n
    rw [show A (n + 1) = K / f ((n + 1) * τ) - 1 by simp only [A]; push_cast; rfl, hnext]
    generalize exp (-(κ * τ)) = c at *
    generalize A n = a at *
    field_simp
    ring
  refine ⟨hform, hrec, fun hle => ?_⟩
  have hqc : 1 - p * s ≤ exp (-(κ * τ)) := by
    rw [← log_le_iff_le_exp hq]
    linarith [(le_div_iff₀' h.κ_pos).1 hle]
  -- each round adds at least a fixed positive amount to the odds
  set c := exp (-(κ * τ))
  set d := (1 - c) / (1 - p * s)
  have hd : 0 < d := div_pos (by linarith) hq
  have hstep (n : ℕ) : A n + d ≤ A (n + 1) := by
    rw [hrec, ← sub_nonneg]
    have : c / (1 - p * s) * A n + p * s / (1 - p * s) - (A n + d) =
        (c - (1 - p * s)) * (1 + A n) / (1 - p * s) := by
      simp only [d]
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg (by linarith) (hA n).le) hq.le
  have hlin (n : ℕ) : A 0 + n * d ≤ A n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [hstep n]
  have hAtop : Tendsto A atTop atTop :=
    tendsto_atTop_mono hlin (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
  have hbound : Tendsto (fun n => K / (1 + A n * c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ (hAtop.atTop_mul_const hc))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hAtop.eventually_ge_atTop 0] with n hn
  have hbd : ∀ t ∈ uIoc (n * τ) ((n + 1) * τ), ‖f t‖ ≤ K / (1 + A n * c) := by
    intro t ht
    rw [uIoc_of_le (by linarith [h.τ_pos])] at ht
    have hC : 0 < K / (1 + A n * c) := div_pos hK (hden n)
    rcases ht.2.eq_or_lt with rfl | h'
    · rw [hnext, norm_of_nonneg (mul_pos hq hC).le]
      exact mul_le_of_le_one_left hC.le (by linarith [mul_pos h.p_pos h.s_pos])
    · have hδ : t - n * τ ∈ Ico 0 τ := ⟨by linarith [ht.1], by linarith⟩
      have hcle : c ≤ exp (-(κ * (t - n * τ))) :=
        exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hδ.2.le h.κ_pos.le))
      have h₁ := mul_le_mul_of_nonneg_left hcle hn
      have h₂ := hden n
      rw [← add_sub_cancel (n * τ) t, hform n _ hδ,
        norm_of_nonneg (div_nonneg hK.le (by linarith))]
      exact div_le_div_of_nonneg_left hK.le h₂ (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [show (n + 1) * τ - n * τ = τ by ring, abs_of_pos h.τ_pos] at hint
  rw [norm_mul, norm_of_nonneg (one_div_pos.2 h.τ_pos).le, one_div, inv_mul_le_iff₀ h.τ_pos]
  linarith

end Domains.Biology.Epidemiology.PeriodicActiveScreening
