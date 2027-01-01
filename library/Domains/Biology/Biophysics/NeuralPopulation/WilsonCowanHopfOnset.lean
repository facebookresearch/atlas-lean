/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanConnectome
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Hopf onset of a Wilson–Cowan node

One excitatory and one inhibitory Wilson–Cowan population without refractoriness follow
`τE E' = -E + SE (cEE E - cEI I + P)` and `τI I' = -I + SI (cIE E - cII I + Q)`.
`wilsonCowanNode_hopf_onset_criterion` says when the Jacobian of this node at an equilibrium has a
pair of nonzero purely imaginary eigenvalues, and gives their frequency.

The criterion is a statement about the linearization. It does not say that a periodic orbit is
born: a Hopf bifurcation also needs a parameter along which the pair crosses the imaginary axis.

The gains only need to be continuously differentiable. When they also meet the conditions of
`coupled_wilson_cowan_connectome`, the node is that model for one region, without coupling and
without refractoriness, and the theorem says so.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.NeuralPopulation

open Matrix
open MathlibExt.Biology.Dynamics.PlanarStability (IsCharRoot mem_spectrum_iff_isCharRoot)
open WantedExt.Biology.WilsonCowanConnectomeWanted (coupled_wilson_cowan_connectome)

-- The derivative of one rate `y ↦ (-y i + S (a * y 0 - b * y 1 + c)) / τ` of the node.
private theorem hasFDerivAt_rate {S : ℝ → ℝ} {s a b c τ : ℝ} {x : Fin 2 → ℝ} (i : Fin 2)
    (hS : HasDerivAt S s (a * x 0 - b * x 1 + c)) :
    HasFDerivAt (fun y : Fin 2 → ℝ => (-y i + S (a * y 0 - b * y 1 + c)) / τ)
      (τ⁻¹ • (-ContinuousLinearMap.proj i +
        s • (a • ContinuousLinearMap.proj 0 - b • ContinuousLinearMap.proj 1)) :
        (Fin 2 → ℝ) →L[ℝ] ℝ) x := by
  have h (j : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).hasFDerivAt
    (x := x)
  have hu := (((h 0).const_mul a).sub ((h 1).const_mul b)).add_const c
  simpa [div_eq_inv_mul] using ((h i).neg.add (hS.comp_hasFDerivAt x hu)).const_mul τ⁻¹

-- For real `ω ≠ 0`, `i ω` is an eigenvalue exactly when the trace is `0` and the determinant `ω²`.
private theorem mul_I_mem_spectrum_iff {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (hω : ω ≠ 0) :
    (ω : ℂ) * Complex.I ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      J.trace = 0 ∧ J.det = ω ^ 2 := by
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, Complex.ext_iff]
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
    Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : J.trace * ω = 0 := by linarith
    exact ⟨(mul_eq_zero.1 h3).resolve_right hω, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    constructor <;> ring

-- If the trace is `0` and the determinant is `ω²`, the eigenvalues are exactly `i ω` and `-i ω`.
private theorem spectrum_eq_pair {J : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℝ} (ht : J.trace = 0)
    (hd : J.det = ω ^ 2) :
    spectrum ℂ (J.map (algebraMap ℝ ℂ)) =
      {(ω : ℂ) * Complex.I, -((ω : ℂ) * Complex.I)} := by
  ext z
  have h : z ^ 2 - ((0 : ℝ) : ℂ) * z + ((ω ^ 2 : ℝ) : ℂ) =
      (z - ω * Complex.I) * (z + ω * Complex.I) := by
    push_cast
    linear_combination (ω : ℂ) ^ 2 * Complex.I_sq
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, ht, hd, h, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Purely imaginary eigenvalue (Hopf onset) criterion for a Wilson–Cowan node.** Let
$c_{EE}, c_{EI}, c_{IE}, c_{II} > 0$ be synaptic weights, $\tau_E, \tau_I > 0$ time constants and
$P, Q$ real inputs, and let $S_E, S_I : \mathbb{R} \to \mathbb{R}$ be continuously differentiable
gains. The node without refractoriness is the system
$$\tau_E \dot E = -E + S_E(c_{EE} E - c_{EI} I + P), \qquad
  \tau_I \dot I = -I + S_I(c_{IE} E - c_{II} I + Q).$$
Let $(E, I)$ be an equilibrium at which the slopes $s_E = S_E'(c_{EE} E - c_{EI} I + P)$ and
$s_I = S_I'(c_{IE} E - c_{II} I + Q)$ are positive. Then:

* if $S_E$ and $S_I$ are moreover smooth, strictly increasing and $[0, 1]$-valued, the node is the
  coupled Wilson–Cowan connectome model with one region, coupling strength $0$ and refractory
  constants $0$, for every nonnegative structural matrix;
* the Jacobian of the node at $(E, I)$ is
  $$J = \begin{pmatrix} (c_{EE} s_E - 1)/\tau_E & -c_{EI} s_E/\tau_E \\
    c_{IE} s_I/\tau_I & -(c_{II} s_I + 1)/\tau_I \end{pmatrix};$$
* $J$ has a pair of complex eigenvalues $\pm i\omega$ with $\omega > 0$ if and only if
  $c_{EE} s_E - 1 = \frac{\tau_E}{\tau_I}(c_{II} s_I + 1)$ and
  $c_{EI} c_{IE} s_E s_I > \frac{\tau_E}{\tau_I}(c_{II} s_I + 1)^2$;
* in that case the eigenvalues of $J$ are exactly $\pm i\omega_0$, where
  $$\omega_0 = \sqrt{\frac{c_{EI} c_{IE} s_E s_I}{\tau_E \tau_I} -
    \frac{(c_{II} s_I + 1)^2}{\tau_I^2}} > 0.$$

The criterion concerns the linearization only; it does not assert that a periodic orbit exists. The
equilibrium equations and the positivity of the two slopes describe the setting, and the proof does
not use them.

Sources: H. R. Wilson and J. D. Cowan, "Excitatory and inhibitory interactions in localized
populations of model neurons", Biophysical Journal 12(1) (1972), 1–24, §3,
https://doi.org/10.1016/S0006-3495(72)86068-5; F. C. Hoppensteadt and E. M. Izhikevich, *Weakly
Connected Neural Networks*, Springer, 1997, Chapter 2, https://doi.org/10.1007/978-1-4612-1828-9;
G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010,
Chapter 11, https://doi.org/10.1007/978-0-387-87708-2. -/
theorem wilsonCowanNode_hopf_onset_criterion {cEE cEI cIE cII τE τI P Q : ℝ}
    (hcEE : 0 < cEE) (hcEI : 0 < cEI) (hcIE : 0 < cIE) (hcII : 0 < cII)
    (hτE : 0 < τE) (hτI : 0 < τI)
    {SE SI : ℝ → ℝ} (hSE : ContDiff ℝ 1 SE) (hSI : ContDiff ℝ 1 SI) {E I : ℝ}
    (_hE : -E + SE (cEE * E - cEI * I + P) = 0)
    (_hI : -I + SI (cIE * E - cII * I + Q) = 0)
    (_hsE : 0 < deriv SE (cEE * E - cEI * I + P))
    (_hsI : 0 < deriv SI (cIE * E - cII * I + Q)) :
    let sE := deriv SE (cEE * E - cEI * I + P)
    let sI := deriv SI (cIE * E - cII * I + Q)
    let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x =>
      ![(-x 0 + SE (cEE * x 0 - cEI * x 1 + P)) / τE,
        (-x 1 + SI (cIE * x 0 - cII * x 1 + Q)) / τI]
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(cEE * sE - 1) / τE, -(cEI * sE) / τE;
         cIE * sI / τI, -(cII * sI + 1) / τI]
    let ω₀ : ℝ := √(cEI * cIE * sE * sI / (τE * τI) - (cII * sI + 1) ^ 2 / τI ^ 2)
    (∀ (hSE_smooth : ContDiff ℝ (⊤ : ℕ∞) SE) (hSI_smooth : ContDiff ℝ (⊤ : ℕ∞) SI)
        (hSE_increasing : StrictMono SE) (hSI_increasing : StrictMono SI)
        (hSE_range : ∀ u, 0 ≤ SE u ∧ SE u ≤ 1) (hSI_range : ∀ u, 0 ≤ SI u ∧ SI u ≤ 1)
        (C : Matrix (Fin 1) (Fin 1) ℝ) (hC : ∀ k j, 0 ≤ C k j) (x : Fin 2 → ℝ),
      (coupled_wilson_cowan_connectome 1 le_rfl cEE cEI cIE cII τE τI 0 0 0
          hcEE.le hcEI.le hcIE.le hcII.le hτE hτI le_rfl le_rfl le_rfl C hC
          (fun _ => P) (fun _ => Q) SE SI hSE_smooth hSI_smooth hSE_increasing hSI_increasing
          hSE_range hSI_range).1 (fun _ => x 0, fun _ => x 1) =
        (fun _ => F x 0, fun _ => F x 1)) ∧
      HasFDerivAt F (LinearMap.toContinuousLinearMap (toLin' J)) ![E, I] ∧
      ((∃ ω : ℝ, 0 < ω ∧ (ω : ℂ) * Complex.I ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ∧
          -((ω : ℂ) * Complex.I) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ))) ↔
        cEE * sE - 1 = τE / τI * (cII * sI + 1) ∧
          τE / τI * (cII * sI + 1) ^ 2 < cEI * cIE * sE * sI) ∧
      (cEE * sE - 1 = τE / τI * (cII * sI + 1) →
        τE / τI * (cII * sI + 1) ^ 2 < cEI * cIE * sE * sI →
          0 < ω₀ ∧ spectrum ℂ (J.map (algebraMap ℝ ℂ)) =
            {(ω₀ : ℂ) * Complex.I, -((ω₀ : ℂ) * Complex.I)}) := by
  intro sE sI F J ω₀
  have htr : J.trace = 0 ↔ cEE * sE - 1 = τE / τI * (cII * sI + 1) := by
    simp only [J, trace_fin_two_of]
    field_simp
    constructor <;> intro h <;> linarith
  -- With trace `0` the determinant is the radicand of `ω₀`.
  have hdet (h : cEE * sE - 1 = τE / τI * (cII * sI + 1)) :
      J.det = cEI * cIE * sE * sI / (τE * τI) - (cII * sI + 1) ^ 2 / τI ^ 2 := by
    simp only [J, det_fin_two_of, h]
    field_simp
    ring
  have hpos : 0 < cEI * cIE * sE * sI / (τE * τI) - (cII * sI + 1) ^ 2 / τI ^ 2 ↔
      τE / τI * (cII * sI + 1) ^ 2 < cEI * cIE * sE * sI := by
    have h : cEI * cIE * sE * sI / (τE * τI) - (cII * sI + 1) ^ 2 / τI ^ 2 =
        (cEI * cIE * sE * sI - τE / τI * (cII * sI + 1) ^ 2) / (τE * τI) := by
      field_simp
    rw [h, div_pos_iff_of_pos_right (mul_pos hτE hτI), sub_pos]
  have hpair (h1 : cEE * sE - 1 = τE / τI * (cII * sI + 1))
      (h2 : τE / τI * (cII * sI + 1) ^ 2 < cEI * cIE * sE * sI) :
      0 < ω₀ ∧ spectrum ℂ (J.map (algebraMap ℝ ℂ)) =
        {(ω₀ : ℂ) * Complex.I, -((ω₀ : ℂ) * Complex.I)} :=
    ⟨Real.sqrt_pos.2 (hpos.2 h2), spectrum_eq_pair (htr.2 h1)
      ((hdet h1).trans (Real.sq_sqrt (hpos.2 h2).le).symm)⟩
  refine ⟨fun h1 h2 h3 h4 h5 h6 C hC x => ?_, ?_, ⟨?_, ?_⟩, hpair⟩
  · rw [(coupled_wilson_cowan_connectome 1 le_rfl cEE cEI cIE cII τE τI 0 0 0 hcEE.le hcEI.le
      hcIE.le hcII.le hτE hτI le_rfl le_rfl le_rfl C hC (fun _ => P) (fun _ => Q) SE SI h1 h2 h3 h4
      h5 h6).2.2.2 rfl rfl (x 0) (x 1)]
    simp [F]
  · have hE' : HasDerivAt SE sE (cEE * ![E, I] 0 - cEI * ![E, I] 1 + P) :=
      (hSE.differentiable one_ne_zero _).hasDerivAt
    have hI' : HasDerivAt SI sI (cIE * ![E, I] 0 - cII * ![E, I] 1 + Q) :=
      (hSI.differentiable one_ne_zero _).hasDerivAt
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine (hasFDerivAt_rate 0 hE').congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [J, dotProduct, Fin.sum_univ_two]
      ring
    · refine (hasFDerivAt_rate 1 hI').congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [J, dotProduct, Fin.sum_univ_two]
      ring
  · rintro ⟨ω, hω, h, -⟩
    obtain ⟨h1, h2⟩ := (mul_I_mem_spectrum_iff hω.ne').1 h
    have h3 := htr.1 h1
    exact ⟨h3, hpos.1 (by rw [← hdet h3, h2]; positivity)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hpair h1 h2
    exact ⟨ω₀, h3, by rw [h4]; simp, by rw [h4]; simp⟩

end Domains.Biology.Biophysics.NeuralPopulation
