/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedInstability
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Vector demography of a dengue model with an early-life stage of the vectors

Mosquitoes pass through an early-life stage, of size $E$, and an adult stage, of size $N$. Adults
lay eggs at the rate $f(N) = N g(N)$; eggs die at rate $\mu_e$ and mature at rate $\delta$, and
adults die at rate $\mu_v$. However the adults split into susceptible and infected ones, the pair
$(E, N)$ solves the closed system

$$E' = N g(N) - (\delta + \mu_e) E, \qquad N' = \delta E - \mu_v N .$$

With $\phi = (\delta + \mu_e) \mu_v / \delta$, its positive states are the points
$(\mu_v N^* / \delta, N^*)$ with $g(N^*) = \phi$. Such a state is locally exponentially stable when
its vector demographic number $\mathcal R_v = f'(N^*) / \phi = 1 + g'(N^*) N^* / \phi$ is below $1$
and unstable when it is above $1$; the vector-free state is locally exponentially stable when
$g(0) < \phi$ and unstable when $g(0) > \phi$.

## Main results

* `vectorState_stability`: the closed system, its positive states, the vector demographic number,
  and their stability and instability.
* `vectorFree_stability`: stability and instability of the vector-free state.

## References

* [F. Sanchez and J. G. Calvo, *Dengue model with early-life stage of vectors and age-structure
  within host* (Section 2; Section 3.1, Lemmas 3.1 and 3.3)][sanchez2019dengue] (not read;
  unverified)
-/

public section

namespace Domains.Biology.Epidemiology.DengueVectorDemography

open MathlibExt.Analysis.ODE

/-- The vector field of the closed egg–adult system has, at every point, the derivative given by
its Jacobian matrix. -/
private theorem hasFDerivAt_field {δ μe μv : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (z : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ => ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1])
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        !![-(δ + μe), deriv (fun x => x * g x) (z 1); δ, -μv])) z := by
  have hgd : DifferentiableAt ℝ g (z 1) := (hg.differentiable one_ne_zero) _
  have hf : HasDerivAt (fun x => x * g x) (deriv (fun x => x * g x) (z 1)) (z 1) :=
    (differentiableAt_id.mul hgd).hasDerivAt
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0) (ContinuousLinearMap.proj 0) z :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1) (ContinuousLinearMap.proj 1) z :=
    hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := (hf.comp_hasFDerivAt z h1).sub (h0.const_smul (δ + μe))
    convert h using 1
    · funext w
      simp [smul_eq_mul]
    · ext v
      simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
  · have h := (h0.const_smul δ).sub (h1.const_smul μv)
    convert h using 1
    · funext w
      simp [smul_eq_mul]
    · ext v
      simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring

/-- Local exponential stability and instability of a zero of the field from the trace and
determinant of its Jacobian matrix. -/
private theorem stable_unstable {δ μe μv : ℝ} (hδ : 0 < δ) (hμe : 0 < μe) (hμv : 0 < μv)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (z : Fin 2 → ℝ)
    (hz : ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1] = 0) :
    (deriv (fun x => x * g x) (z 1) / ((δ + μe) * μv / δ) < 1 →
      IsLocallyExponentiallyStable
        (fun z : Fin 2 → ℝ => ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1]) z) ∧
    (1 < deriv (fun x => x * g x) (z 1) / ((δ + μe) * μv / δ) →
      ∃ ε > 0, ∀ η > 0, ∃ z₀ : Fin 2 → ℝ, ‖z₀ - z‖ < η ∧ ∃ T : ℝ, 0 ≤ T ∧
        ∃ x : ℝ → Fin 2 → ℝ, x 0 = z₀ ∧
          (∀ t ∈ Set.Icc 0 T, HasDerivAt x
            ((fun z : Fin 2 → ℝ => ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1])
              (x t)) t) ∧
          ε ≤ ‖x T - z‖) := by
  set b := deriv (fun x => x * g x) (z 1) with hb
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![-(δ + μe), b; δ, -μv] with hJ
  have hφ : 0 < (δ + μe) * μv / δ := by positivity
  have htr : J.trace = -(δ + μe) - μv := by
    simp [hJ, Matrix.trace_fin_two, sub_eq_add_neg]
  have hdet : J.det = δ * ((δ + μe) * μv / δ - b) := by
    rw [hJ, Matrix.det_fin_two_of]
    field_simp
  refine ⟨fun hR => ?_, fun hR => ?_⟩
  · have hlt : b < (δ + μe) * μv / δ := by rwa [div_lt_one hφ] at hR
    have hH : J.IsHurwitz :=
      (MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos J).2
        ⟨by rw [htr]; linarith, by rw [hdet]; exact mul_pos hδ (by linarith)⟩
    obtain ⟨r, C, α, hr, hC, hα, h⟩ :=
      MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hz
        (hasFDerivAt_field hg z) hH
    exact ⟨r, C, α, hr, hC, hα, fun x hx h0 t ht => h x hx h0 t ht⟩
  · have hgt : (δ + μe) * μv / δ < b := by rwa [one_lt_div hφ] at hR
    have hpos : ∃ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < μ.re :=
      (MathlibExt.Biology.Dynamics.PlanarStability.exists_spectrum_re_pos_iff J).2
        (Or.inr (by rw [hdet]; exact mul_neg_of_pos_of_neg hδ (by linarith)))
    have hC : ContDiff ℝ 1
        (fun z : Fin 2 → ℝ => ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1]) := by
      have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 0) :=
        contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)
      have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 1) :=
        contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)
      rw [contDiff_pi]
      intro i
      fin_cases i
      · simpa using (h1.mul (hg.comp h1)).sub (contDiff_const.mul h0)
      · simpa using (contDiff_const.mul h0).sub (contDiff_const.mul h1)
    exact MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt hz hC
      (hasFDerivAt_field hg z) hpos

/-- **Positive vector states of a dengue model with an early-life stage of the vectors.** Let
eggs die at rate $\mu_e > 0$ and mature at rate $\delta > 0$, let adult vectors die at rate
$\mu_v > 0$, and let the $N$ adults lay eggs at the rate $f(N) = N g(N)$ for a continuously
differentiable function $g$ on the real line. Let $\phi = (\delta + \mu_e) \mu_v / \delta$ and let
$F(E, N) = (N g(N) - (\delta + \mu_e) E,\ \delta E - \mu_v N)$ be the field of the egg–adult system
$(E, N)' = F(E, N)$. Then:

1. if the egg stage $E$, the susceptible adults $S$ and the infected adults $I$ solve
   $E' = (S + I) g(S + I) - (\delta + \mu_e) E$, $S' = \delta E - \beta_v B S - \mu_v S$ and
   $I' = \beta_v B S - \mu_v I$ for an infection rate $\beta_v$ and any force of infection $B$,
   then $(E, S + I)$ solves the egg–adult system;
2. for $N > 0$, the point $(E, N)$ is a zero of $F$ exactly when $g(N) = \phi$ and
   $E = \mu_v N / \delta$;
3. at such a positive vector state the vector demographic number
   $\mathcal R_v = f'(N) / \phi$ equals $1 + g'(N) N / \phi$;
4. if $\mathcal R_v < 1$, the state is locally exponentially stable;
5. if $\mathcal R_v > 1$, the state is unstable: there is $\varepsilon > 0$ such that arbitrarily
   close to it a solution of the system on some interval $[0, T]$ reaches distance $\varepsilon$
   from it.

Requiring $g$ to be continuously differentiable on the whole real line is introduced here.

Source: Derived here from the repository page
[Vector demographic number and basic reproductive number of an age-structured dengue model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/dengue-with-vector-early-life-stage/vector-demographic-number-and-basic-reproductive-number-of-an-age-structured-dengue-model.md),
which credits [F. Sanchez and J. G. Calvo, *Dengue model with early-life stage of vectors and
age-structure within host* (Section 2; Section 3.1, Lemmas 3.1 and 3.3)][sanchez2019dengue] (not
read; unverified). -/
theorem vectorState_stability (δ μe μv : ℝ) (hδ : 0 < δ) (hμe : 0 < μe) (hμv : 0 < μv)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hF : ∀ z, F z = ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1]) :
    (∀ (βv : ℝ) (B E S I : ℝ → ℝ) (t : ℝ),
      HasDerivAt E ((S t + I t) * g (S t + I t) - (δ + μe) * E t) t →
      HasDerivAt S (δ * E t - βv * B t * S t - μv * S t) t →
      HasDerivAt I (βv * B t * S t - μv * I t) t →
      HasDerivAt (fun s => ![E s, S s + I s]) (F ![E t, S t + I t]) t) ∧
    (∀ E N : ℝ, 0 < N →
      (F ![E, N] = 0 ↔ g N = (δ + μe) * μv / δ ∧ E = μv * N / δ)) ∧
    (∀ N : ℝ, 0 < N → g N = (δ + μe) * μv / δ →
      deriv (fun x => x * g x) N / ((δ + μe) * μv / δ) =
        1 + deriv g N * N / ((δ + μe) * μv / δ)) ∧
    (∀ N : ℝ, 0 < N → g N = (δ + μe) * μv / δ →
      deriv (fun x => x * g x) N / ((δ + μe) * μv / δ) < 1 →
      IsLocallyExponentiallyStable F ![μv * N / δ, N]) ∧
    (∀ N : ℝ, 0 < N → g N = (δ + μe) * μv / δ →
      1 < deriv (fun x => x * g x) N / ((δ + μe) * μv / δ) →
      ∃ ε > 0, ∀ η > 0, ∃ z₀ : Fin 2 → ℝ, ‖z₀ - ![μv * N / δ, N]‖ < η ∧ ∃ T : ℝ, 0 ≤ T ∧
        ∃ x : ℝ → Fin 2 → ℝ, x 0 = z₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (F (x t)) t) ∧
          ε ≤ ‖x T - ![μv * N / δ, N]‖) := by
  have hFe : F = fun z : Fin 2 → ℝ => ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1] :=
    funext hF
  subst hFe
  have hφ : 0 < (δ + μe) * μv / δ := by positivity
  -- The positive vector states.
  have hzero : ∀ E N : ℝ, 0 < N →
      (![N * g N - (δ + μe) * E, δ * E - μv * N] = 0 ↔
        g N = (δ + μe) * μv / δ ∧ E = μv * N / δ) := by
    intro E N hN
    constructor
    · intro h
      have h0 : N * g N - (δ + μe) * E = 0 := by simpa using congrFun h 0
      have h1 : δ * E - μv * N = 0 := by simpa using congrFun h 1
      have hE : E = μv * N / δ := by
        rw [eq_div_iff hδ.ne']
        linarith
      refine ⟨?_, hE⟩
      rw [hE] at h0
      have h2 : N * (g N * δ - (δ + μe) * μv) = 0 := by
        have h3 : (N * g N - (δ + μe) * (μv * N / δ)) * δ = 0 := by rw [h0, zero_mul]
        rw [← h3]
        field_simp
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact absurd h4 hN.ne'
      · rw [eq_div_iff hδ.ne']
        linarith
    · rintro ⟨hgN, hE⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply]
        rw [hgN, hE]
        field_simp
        ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.zero_apply]
        rw [hE]
        field_simp
        ring
  refine ⟨?_, fun E N hN => by simpa using hzero E N hN, ?_, fun N hN hgN hR => ?_,
    fun N hN hgN hR => ?_⟩
  · -- The closed egg–adult system.
    intro βv B E S I t hE hS hI
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hE
    · have h := hS.add hI
      convert h using 1
      · rfl
      · simp
        ring
  · -- The vector demographic number.
    intro N hN hgN
    have hgd : DifferentiableAt ℝ g N := (hg.differentiable one_ne_zero) _
    have hd : deriv (fun x => x * g x) N = g N + N * deriv g N := by
      have h : HasDerivAt (fun x => x * g x) (1 * g N + N * deriv g N) N :=
        (hasDerivAt_id' N).mul hgd.hasDerivAt
      rw [h.deriv]
      ring
    rw [hd, hgN]
    field_simp
  · have hz := (hzero (μv * N / δ) N hN).2 ⟨hgN, rfl⟩
    have h := (stable_unstable hδ hμe hμv hg ![μv * N / δ, N] (by simpa using hz)).1
    simpa using h hR
  · have hz := (hzero (μv * N / δ) N hN).2 ⟨hgN, rfl⟩
    have h := (stable_unstable hδ hμe hμv hg ![μv * N / δ, N] (by simpa using hz)).2
    simpa using h hR

/-- **Stability of the vector-free state of a dengue model with an early-life stage of the
vectors.** Let eggs die at rate $\mu_e > 0$ and mature at rate $\delta > 0$, let adult vectors die
at rate $\mu_v > 0$, and let the $N$ adults lay eggs at the rate $N g(N)$ for a continuously
differentiable function $g$ on the real line. Let $\phi = (\delta + \mu_e) \mu_v / \delta$ and let
$F(E, N) = (N g(N) - (\delta + \mu_e) E,\ \delta E - \mu_v N)$ be the field of the egg–adult
system. Then the vector-free state $(0, 0)$ is a zero of $F$; it is locally exponentially stable if
$g(0) < \phi$; and it is unstable if $g(0) > \phi$: there is $\varepsilon > 0$ such that
arbitrarily close to it a solution of the system on some interval $[0, T]$ reaches distance
$\varepsilon$ from it.

Requiring $g$ to be continuously differentiable on the whole real line is introduced here.

Source: Derived here from the repository page
[Vector demographic number and basic reproductive number of an age-structured dengue model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/dengue-with-vector-early-life-stage/vector-demographic-number-and-basic-reproductive-number-of-an-age-structured-dengue-model.md),
which credits [F. Sanchez and J. G. Calvo, *Dengue model with early-life stage of vectors and
age-structure within host* (Section 2; Section 3.1, Lemmas 3.1 and 3.3)][sanchez2019dengue] (not
read; unverified). -/
theorem vectorFree_stability (δ μe μv : ℝ) (hδ : 0 < δ) (hμe : 0 < μe) (hμv : 0 < μv)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hF : ∀ z, F z = ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1]) :
    F 0 = 0 ∧
      (g 0 < (δ + μe) * μv / δ → IsLocallyExponentiallyStable F 0) ∧
      ((δ + μe) * μv / δ < g 0 →
        ∃ ε > 0, ∀ η > 0, ∃ z₀ : Fin 2 → ℝ, ‖z₀ - 0‖ < η ∧ ∃ T : ℝ, 0 ≤ T ∧
          ∃ x : ℝ → Fin 2 → ℝ, x 0 = z₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (F (x t)) t) ∧
            ε ≤ ‖x T - 0‖) := by
  have hFe : F = fun z : Fin 2 → ℝ => ![z 1 * g (z 1) - (δ + μe) * z 0, δ * z 0 - μv * z 1] :=
    funext hF
  subst hFe
  have hφ : 0 < (δ + μe) * μv / δ := by positivity
  have hz : ![(0 : Fin 2 → ℝ) 1 * g ((0 : Fin 2 → ℝ) 1) - (δ + μe) * (0 : Fin 2 → ℝ) 0,
      δ * (0 : Fin 2 → ℝ) 0 - μv * (0 : Fin 2 → ℝ) 1] = 0 := by
    ext i
    fin_cases i <;> simp
  have hd : deriv (fun x => x * g x) ((0 : Fin 2 → ℝ) 1) = g 0 := by
    have hgd : DifferentiableAt ℝ g 0 := (hg.differentiable one_ne_zero) _
    have h : HasDerivAt (fun x => x * g x) (1 * g 0 + 0 * deriv g 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul hgd.hasDerivAt
    simp only [Pi.zero_apply]
    rw [h.deriv]
    ring
  have h := stable_unstable hδ hμe hμv hg 0 hz
  rw [hd] at h
  refine ⟨hz, fun hlt => h.1 ?_, fun hgt => h.2 ?_⟩
  · rwa [div_lt_one hφ]
  · rwa [one_lt_div hφ]

end Domains.Biology.Epidemiology.DengueVectorDemography
