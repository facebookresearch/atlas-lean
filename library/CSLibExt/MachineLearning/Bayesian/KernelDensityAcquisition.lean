/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact

/-!
# Kernel-density acquisition function

A rule for choosing the next point of a black-box minimization, used as a cheap substitute for
a Gaussian-process posterior: every past observation carries a function on the domain (a kernel
density in the source), the observed values are combined with these functions as weights (a
weighted average when the weights are nonnegative with a positive sum), and one constant term,
the uniform density `1 / μ(X)` of a domain of positive finite measure, enters both the
numerator, scaled by a sampling parameter `λ`, and the denominator.

For observed values `f k` and functions `p k` on a space `X` carrying a measure `μ`:

* `kernelSurrogate f p x = (∑ k, f k * p k x) / ∑ k, p k x`, for nonnegative weights a weighted
  average of the observed values;
* `kernelDensityAcquisition μ f p lam x`, the same quotient with `lam * u` added to the
  numerator and `u` to the denominator, where `u = 1 / μ(X)`; when `0 < μ(X) < ∞`, `u` is the
  density of the uniform probability measure `μ / μ(X)` with respect to `μ`.

## Main results

* `kernelDensityAcquisition_denominator_pos`: both denominators are positive for positive
  weights and at least one observation.
* `kernelDensityAcquisition_eq_mix`: for nonnegative weights the acquisition function is
  `P / (P + u)` times the surrogate plus `u / (P + u)` times `λ`, where `P = ∑ k, p k x` and
  `u = 1 / μ(X)`; when `P + u > 0` this is a weighted average of the surrogate and `λ`.
* `kernelDensityAcquisition_strictMono`: it is strictly increasing in `λ`, with derivative
  `u / (P + u)` in `(0, 1]`.
* `kernelSurrogate_eq_one_and_kernelDensityAcquisition_zero_lt_one`: with one observation of
  value `1`, the surrogate is `1` and the acquisition function at `λ = 0` is below `1`.
* `exists_forall_kernelDensityAcquisition_le`: on a compact space with continuous weights the
  acquisition function has a minimizer.
* `not_exists_forall_kernelDensityAcquisition_le_Ioo`: on the open interval `(0, 1)` with
  positive continuous weights it may have none.

## Implementation notes

The definitions take arbitrary real weights and any finite index type: positivity is a
hypothesis of the results that need it. The uniform term is `(μ Set.univ).toReal⁻¹`, which is
`0` when `μ(X)` is `0` or `∞`; it is the real value of Mathlib's `MeasureTheory.pdf.uniformPDF`
on the whole space, and the surrogate is the center of mass `Finset.centerMass` of the observed
values with the weights `p k x`. The tests check both.

## References

* [F. Häse, L. M. Roch, C. Kreisbeck and A. Aspuru-Guzik, *PHOENICS: A universal deep Bayesian
  optimizer* (§III A–C, Eqs. (10)–(12))][hase2018phoenics]
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace Cslib.MachineLearning.Bayesian

variable {X ι : Type*} [Fintype ι]

/-- **Kernel-regression surrogate.** For a finite family of observed values $f_k$ and real
functions $p_k$ on a set $X$, the surrogate at $x \in X$ is

$$s(x) = \frac{\sum_k f_k \, p_k(x)}{\sum_k p_k(x)},$$

read as $0$ when the denominator vanishes.

Source: introduced here, for the approximation of the objective of [F. Häse, L. M. Roch,
C. Kreisbeck and A. Aspuru-Guzik, *PHOENICS: A universal deep Bayesian optimizer* (§III A,
Eq. (11))][hase2018phoenics], which is defined there for the kernel densities of Eq. (10), one
for each observed parameter point. -/
noncomputable def kernelSurrogate (f : ι → ℝ) (p : ι → X → ℝ) (x : X) : ℝ :=
  (∑ k, f k * p k x) / ∑ k, p k x

/-- **Kernel-density acquisition function.** Let $\mu$ be a measure on a measurable space $X$,
let $f_k$ be a finite family of observed values and $p_k$ real functions on $X$, and let
$\lambda$ be real. With the uniform term $u = 1/\mu(X)$, read as $0$ when $\mu(X)$ is $0$ or
$\infty$, the acquisition function at $x \in X$ is

$$\alpha_\lambda(x) = \frac{\sum_k f_k \, p_k(x) + \lambda u}{\sum_k p_k(x) + u},$$

read as $0$ when the denominator vanishes.

Source: introduced here, for the acquisition function of [F. Häse, L. M. Roch, C. Kreisbeck and
A. Aspuru-Guzik, *PHOENICS: A universal deep Bayesian optimizer* (§III B,
Eq. (12))][hase2018phoenics], which is defined there for the kernel densities of Eq. (10) and the
uniform distribution on the parameter domain. -/
noncomputable def kernelDensityAcquisition [MeasurableSpace X] (μ : Measure X) (f : ι → ℝ)
    (p : ι → X → ℝ) (lam : ℝ) (x : X) : ℝ :=
  (∑ k, f k * p k x + lam * (μ Set.univ).toReal⁻¹) / (∑ k, p k x + (μ Set.univ).toReal⁻¹)

variable [MeasurableSpace X] {μ : Measure X} {f : ι → ℝ} {p : ι → X → ℝ}

/-- **Positive denominators of the kernel-density acquisition function.** Let $\mu$ be a
measure on a measurable space $X$, let there be at least one observation, and let the weights
$p_k(x)$ at a point $x$ be positive. Then $\sum_k p_k(x) > 0$ and
$\sum_k p_k(x) + 1/\mu(X) > 0$, where $1/\mu(X)$ is read as $0$ when $\mu(X)$ is $0$ or
$\infty$.

Source: derived here. -/
theorem kernelDensityAcquisition_denominator_pos [Nonempty ι] {x : X}
    (hp : ∀ k, 0 < p k x) :
    0 < ∑ k, p k x ∧ 0 < ∑ k, p k x + (μ Set.univ).toReal⁻¹ := by
  have h : 0 < ∑ k, p k x := Finset.sum_pos (fun k _ => hp k) Finset.univ_nonempty
  exact ⟨h, add_pos_of_pos_of_nonneg h (inv_nonneg.2 ENNReal.toReal_nonneg)⟩

/-- **The acquisition function in terms of the surrogate.** Let $\mu$ be a measure on a
measurable space $X$, let $f_k$ be finitely many observed values, and let the weights $p_k(x)$
at a point $x$ be nonnegative. Write $P = \sum_k p_k(x)$ and $u = 1/\mu(X)$, read as $0$ when
$\mu(X)$ is $0$ or $\infty$, and write $s(x) = \sum_k f_k \, p_k(x) / P$ for the
kernel-regression surrogate and $\alpha_\lambda(x) = (\sum_k f_k \, p_k(x) + \lambda u) / (P + u)$
for the acquisition function, each quotient read as $0$ when its denominator vanishes. Then for
every real $\lambda$,

$$\alpha_\lambda(x) = \frac{P}{P + u} \, s(x) + \frac{u}{P + u} \, \lambda,$$

with the same reading of the quotients.

Source: derived here. -/
theorem kernelDensityAcquisition_eq_mix {x : X} (hp : ∀ k, 0 ≤ p k x) (lam : ℝ) :
    kernelDensityAcquisition μ f p lam x =
      (∑ k, p k x) / (∑ k, p k x + (μ Set.univ).toReal⁻¹) * kernelSurrogate f p x +
        (μ Set.univ).toReal⁻¹ / (∑ k, p k x + (μ Set.univ).toReal⁻¹) * lam := by
  set P := ∑ k, p k x with hP
  set u := (μ Set.univ).toReal⁻¹ with hu
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k _ => hp k
  have hu0 : 0 ≤ u := inv_nonneg.2 ENNReal.toReal_nonneg
  unfold kernelDensityAcquisition kernelSurrogate
  rw [← hP, ← hu]
  rcases hP0.eq_or_lt with hPz | hPpos
  · -- With no weight at `x`, every weight vanishes there, and so does the weighted sum.
    have hzero : ∀ k, p k x = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).1 hPz.symm k (Finset.mem_univ k)
    have hF : ∑ k, f k * p k x = 0 := by simp [hzero]
    rw [hF, ← hPz]
    rcases hu0.eq_or_lt with huz | hupos
    · simp [← huz]
    · field_simp
  · have hden : 0 < P + u := add_pos_of_pos_of_nonneg hPpos hu0
    field_simp

/-- **The sampling parameter acts monotonically.** Let $\mu$ be a finite measure on a
measurable space $X$ with $\mu(X) > 0$, let $f_k$ be finitely many observed values, and let the
weights $p_k(x)$ at a point $x$ be nonnegative. Write $P = \sum_k p_k(x)$, $u = 1/\mu(X)$ and
$\alpha_\lambda(x) = (\sum_k f_k \, p_k(x) + \lambda u) / (P + u)$ for the acquisition function.
Then $\lambda \mapsto \alpha_\lambda(x)$ has derivative $u / (P + u)$ at every real $\lambda$,
this derivative lies in $(0, 1]$, and $\lambda \mapsto \alpha_\lambda(x)$ is strictly increasing.

Source: derived here. -/
theorem kernelDensityAcquisition_strictMono [IsFiniteMeasure μ] [NeZero μ] {x : X}
    (hp : ∀ k, 0 ≤ p k x) :
    (∀ lam, HasDerivAt (fun l => kernelDensityAcquisition μ f p l x)
      ((μ Set.univ).toReal⁻¹ / (∑ k, p k x + (μ Set.univ).toReal⁻¹)) lam) ∧
    0 < (μ Set.univ).toReal⁻¹ / (∑ k, p k x + (μ Set.univ).toReal⁻¹) ∧
    (μ Set.univ).toReal⁻¹ / (∑ k, p k x + (μ Set.univ).toReal⁻¹) ≤ 1 ∧
    StrictMono fun l => kernelDensityAcquisition μ f p l x := by
  set P := ∑ k, p k x with hP
  set u := (μ Set.univ).toReal⁻¹ with hu
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k _ => hp k
  have hu0 : 0 < u := inv_pos.2 (ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ _))
  have hden : 0 < P + u := add_pos_of_nonneg_of_pos hP0 hu0
  have hderiv : ∀ lam, HasDerivAt (fun l => kernelDensityAcquisition μ f p l x) (u / (P + u))
      lam := by
    intro lam
    have h := ((hasDerivAt_id lam).mul_const u).const_add (∑ k, f k * p k x) |>.div_const (P + u)
    simpa [kernelDensityAcquisition, ← hP, ← hu] using h
  have hpos : 0 < u / (P + u) := div_pos hu0 hden
  refine ⟨hderiv, hpos, (div_le_one hden).2 (by linarith), ?_⟩
  exact strictMono_of_deriv_pos fun lam => (hderiv lam).deriv ▸ hpos

/-- **At $\lambda = 0$ the acquisition rule and the surrogate disagree.** Let $\mu$ be a
finite measure on a measurable space $X$ with $\mu(X) > 0$, write $u = 1/\mu(X)$, and take one
observation, of value $1$, with a positive function $q$ on $X$ as its weight, so that the
kernel-regression surrogate is $s(x) = 1 \cdot q(x) / q(x)$ and the acquisition function at
$\lambda = 0$ is $\alpha_0(x) = (1 \cdot q(x) + 0 \cdot u) / (q(x) + u)$. Then for every
$x \in X$, $s(x) = 1$, while $\alpha_0(x) = q(x) / (q(x) + u) < 1$.

Source: derived here. -/
theorem kernelSurrogate_eq_one_and_kernelDensityAcquisition_zero_lt_one [IsFiniteMeasure μ]
    [NeZero μ] {q : X → ℝ} (hq : ∀ x, 0 < q x) (x : X) :
    kernelSurrogate (fun _ : Unit => (1 : ℝ)) (fun _ => q) x = 1 ∧
    kernelDensityAcquisition μ (fun _ : Unit => (1 : ℝ)) (fun _ => q) 0 x =
      q x / (q x + (μ Set.univ).toReal⁻¹) ∧
    kernelDensityAcquisition μ (fun _ : Unit => (1 : ℝ)) (fun _ => q) 0 x < 1 := by
  have hu0 : 0 < (μ Set.univ).toReal⁻¹ :=
    inv_pos.2 (ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ _))
  have hform : kernelDensityAcquisition μ (fun _ : Unit => (1 : ℝ)) (fun _ => q) 0 x =
      q x / (q x + (μ Set.univ).toReal⁻¹) := by
    simp [kernelDensityAcquisition]
  refine ⟨by simp [kernelSurrogate, (hq x).ne'], hform, ?_⟩
  rw [hform, div_lt_one (by linarith [hq x])]
  linarith

/-- **A minimizer exists on a compact domain.** Let $X$ be a nonempty compact topological space
with a measurable structure, let $\mu$ be a finite measure on $X$ with $\mu(X) > 0$, let $f_k$ be
finitely many observed values, let the weights $p_k$ be continuous and nonnegative, and write
$u = 1/\mu(X)$ and $\alpha_\lambda(x) = (\sum_k f_k \, p_k(x) + \lambda u) / (\sum_k p_k(x) + u)$
for the acquisition function. Then for every real $\lambda$ there is $x_0 \in X$ with
$\alpha_\lambda(x_0) \le \alpha_\lambda(x)$ for all $x \in X$.

Source: derived here. -/
theorem exists_forall_kernelDensityAcquisition_le [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [IsFiniteMeasure μ] [NeZero μ] (hc : ∀ k, Continuous (p k))
    (hp : ∀ k x, 0 ≤ p k x) (lam : ℝ) :
    ∃ x₀, ∀ x, kernelDensityAcquisition μ f p lam x₀ ≤ kernelDensityAcquisition μ f p lam x := by
  have hu0 : 0 < (μ Set.univ).toReal⁻¹ :=
    inv_pos.2 (ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ _))
  have hcont : Continuous (kernelDensityAcquisition μ f p lam) := by
    refine Continuous.div ?_ ?_ fun x => ?_
    · exact (continuous_finsetSum _ fun k _ => continuous_const.mul (hc k)).add continuous_const
    · exact (continuous_finsetSum _ fun k _ => hc k).add continuous_const
    · exact (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => hp k x) hu0).ne'
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨x₀, fun x => hx₀ (Set.mem_univ x)⟩

/-- **Positive continuous weights need not give a minimizer.** Let $X = (0, 1)$ carry Lebesgue
measure $\mu$, take one observation, of value $0$, with weight $p(x) = x$, and take
$\lambda = 1$, so that the acquisition function is $\alpha_1(x) = (0 \cdot x + 1 \cdot u) / (x + u)$
with $u = 1/\mu(X) = 1$. Then $p$ is positive and continuous on $X$, $\alpha_1(x) = 1 / (1 + x)$
for every $x \in X$, and no $x_0 \in X$ satisfies $\alpha_1(x_0) \le \alpha_1(x)$ for all
$x \in X$.

Source: derived here. -/
theorem not_exists_forall_kernelDensityAcquisition_le_Ioo :
    (∀ x : Set.Ioo (0 : ℝ) 1, 0 < (x : ℝ)) ∧ Continuous (fun x : Set.Ioo (0 : ℝ) 1 => (x : ℝ)) ∧
    (∀ x : Set.Ioo (0 : ℝ) 1,
      kernelDensityAcquisition (Measure.comap Subtype.val volume) (fun _ : Unit => (0 : ℝ))
        (fun _ (y : Set.Ioo (0 : ℝ) 1) => (y : ℝ)) 1 x = 1 / (1 + x)) ∧
    ¬ ∃ x₀ : Set.Ioo (0 : ℝ) 1, ∀ x : Set.Ioo (0 : ℝ) 1,
      kernelDensityAcquisition (Measure.comap Subtype.val volume) (fun _ : Unit => (0 : ℝ))
          (fun _ (y : Set.Ioo (0 : ℝ) 1) => (y : ℝ)) 1 x₀ ≤
        kernelDensityAcquisition (Measure.comap Subtype.val volume) (fun _ : Unit => (0 : ℝ))
          (fun _ (y : Set.Ioo (0 : ℝ) 1) => (y : ℝ)) 1 x := by
  have hvol : ((Measure.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) volume)
      Set.univ).toReal⁻¹ = 1 := by
    rw [comap_subtype_coe_apply measurableSet_Ioo, Set.image_univ, Subtype.range_coe,
      Real.volume_Ioo]
    norm_num
  have hform : ∀ x : Set.Ioo (0 : ℝ) 1,
      kernelDensityAcquisition (Measure.comap Subtype.val volume) (fun _ : Unit => (0 : ℝ))
        (fun _ (y : Set.Ioo (0 : ℝ) 1) => (y : ℝ)) 1 x = 1 / (1 + x) := by
    intro x
    simp only [kernelDensityAcquisition, hvol, Finset.univ_unique, Finset.sum_singleton]
    ring
  refine ⟨fun x => x.2.1, continuous_subtype_val, hform, fun ⟨x₀, hx₀⟩ => ?_⟩
  have h0 := x₀.2.1
  have h1 := x₀.2.2
  have hy := hx₀ ⟨((x₀ : ℝ) + 1) / 2, by linarith, by linarith⟩
  rw [hform, hform] at hy
  have : 1 / (1 + (((x₀ : ℝ) + 1) / 2)) < 1 / (1 + x₀) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  exact absurd hy (not_le.2 this)

end Cslib.MachineLearning.Bayesian
