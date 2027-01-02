/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stability of fitness maxima under modified-gradient dynamics

The continuous-time multivariate breeder's equation $\dot{\bar z} = G(t)\,\nabla \ln \bar W(\bar z)$
is a modified-gradient system $x' = P(t)\,\nabla f(x)$, with $P(t)$ the genetic
variance-covariance matrix and $f$ the log mean fitness.

* `field`, `IsSolution`: the modified-gradient vector field and its solutions from a starting time.
* `IsUniformlyStable`, `IsAsymptoticallyStable`: uniform stability of an equilibrium, and uniform
  stability together with convergence to it of every solution starting close enough, the closeness
  not depending on the starting time.
* `isUniformlyStable`: for an open set $D$, a function $f$ continuously differentiable on $D$ with a
  strict local maximum at $\bar x \in D$, and positive semi-definite matrices $P(t)$ for $t \ge 0$,
  the maximum $\bar x$ is a uniformly stable equilibrium of $x' = P(t)\,\nabla f(x)$.
-/

public section

open Filter Topology Metric Set Matrix

namespace Domains.Biology.PopulationGenetics.Classical.ModifiedGradientStability

variable {n : ℕ}

/-- **Modified-gradient vector field.** For an $n \times n$ matrix $P(t)$ depending on a time $t$
and a function $f$ on $\mathbb R^n$ (differentiable in the model; the gradient is taken to be $0$
where $f$ is not differentiable), the modified-gradient system is

$$x' = P(t)\,\nabla f(x),$$

and its vector field at time $t$ and state $x$ is $P(t)\,\nabla f(x)$, the matrix $P(t)$ applied to
the gradient of $f$ at $x$. In the breeder's equation $P(t)$ is the genetic variance-covariance
matrix and $f$ the log mean fitness.

Source: as defined on the repository page *Stability of fitness maxima under
modified-gradient dynamics with a time-varying G-matrix*
(`stability-of-fitness-maxima-under-modified-gradient-dynamics.md` in
`stability-under-a-time-varying-g-matrix` under
`graph/roadmap/Biology/quantitative-genetics/lande-s-selection-gradient`),
which credits B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative
genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 2
(hypotheses H0–H3, Theorem 1) and Section 3 (Theorem 2), with locators in the numbering of the
preprint *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423
(not read; unverified). -/
@[expose] noncomputable def field (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (P t *ᵥ ⇑(gradient f x))

/-- **Solutions of the modified-gradient system.** For matrices $P(t)$, a function $f$ on
$\mathbb R^n$, a set $D \subseteq \mathbb R^n$ and a starting time $t_0$, a solution from $t_0$ in
$D$ is a function $x$ of time such that, at every time $t \ge t_0$, $x(t) \in D$ and $x$ has
derivative $x'(t) = P(t)\,\nabla f(x(t))$ at $t$ within $[t_0, \infty)$: a two-sided derivative
for $t > t_0$ and a right-hand one at $t_0$.

Solutions defined on the whole half-line $[t_0, \infty)$ are introduced here.

Source: as defined on the repository page *Stability of fitness maxima under
modified-gradient dynamics with a time-varying G-matrix*
(`stability-of-fitness-maxima-under-modified-gradient-dynamics.md` in
`stability-under-a-time-varying-g-matrix` under
`graph/roadmap/Biology/quantitative-genetics/lande-s-selection-gradient`),
which credits B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative
genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 2
(hypotheses H0–H3, Theorem 1) and Section 3 (Theorem 2), with locators in the numbering of the
preprint *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423
(not read; unverified). -/
@[expose] def IsSolution (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin n))) (t₀ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, t₀ ≤ t → x t ∈ D ∧ HasDerivWithinAt x (field P f t (x t)) (Ici t₀) t

/-- **Uniform stability of an equilibrium of a modified-gradient system.** A point $\bar x$ is a
uniformly stable equilibrium of the
modified-gradient system $x' = P(t)\,\nabla f(x)$ in a set $D$ when for every $\varepsilon > 0$
there is $\delta > 0$ such that, for every starting time $t_0 \ge 0$, every solution $x$ from $t_0$
in $D$ with $|x(t_0) - \bar x| < \delta$ satisfies $|x(t) - \bar x| < \varepsilon$ for all
$t \ge t_0$. Here $\delta$ does not depend on $t_0$.

This reading for solutions on the whole half-line $[t_0, \infty)$ is introduced here.

Source: as defined on the repository page *Stability of fitness maxima under
modified-gradient dynamics with a time-varying G-matrix*
(`stability-of-fitness-maxima-under-modified-gradient-dynamics.md` in
`stability-under-a-time-varying-g-matrix` under
`graph/roadmap/Biology/quantitative-genetics/lande-s-selection-gradient`),
which credits B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative
genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 2
(hypotheses H0–H3, Theorem 1) and Section 3 (Theorem 2), with locators in the numbering of the
preprint *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423
(not read; unverified). -/
@[expose] def IsUniformlyStable (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t₀, 0 ≤ t₀ → ∀ x, IsSolution P f D t₀ x → dist (x t₀) z < δ →
    ∀ t, t₀ ≤ t → dist (x t) z < ε

/-- **Asymptotic stability with a uniform radius.** A point $\bar x$ is an asymptotically stable
equilibrium of the modified-gradient system $x' = P(t)\,\nabla f(x)$ in a set $D$ when it is
uniformly stable and there is $\delta > 0$ such that, for every starting time $t_0 \ge 0$, every
solution $x$ from $t_0$ in $D$ with $|x(t_0) - \bar x| < \delta$ converges to $\bar x$ as
$t \to \infty$. The radius $\delta$ does not depend on $t_0$, but the speed of convergence may.

Source: as defined on the repository page *Stability of fitness maxima under
modified-gradient dynamics with a time-varying G-matrix*
(`stability-of-fitness-maxima-under-modified-gradient-dynamics.md` in
`stability-under-a-time-varying-g-matrix` under
`graph/roadmap/Biology/quantitative-genetics/lande-s-selection-gradient`),
which credits B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative
genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 2
(hypotheses H0–H3, Theorem 1) and Section 3 (Theorem 2), with locators in the numbering of the
preprint *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423
(not read; unverified). -/
@[expose] def IsAsymptoticallyStable (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsUniformlyStable P f D z ∧ ∃ δ > 0, ∀ t₀, 0 ≤ t₀ → ∀ x, IsSolution P f D t₀ x →
    dist (x t₀) z < δ → Tendsto x atTop (𝓝 z)

/-- **Uniform stability of a fitness maximum.** Let $D \subseteq \mathbb R^n$ be open, let $f$ be
continuously differentiable on $D$ with a strict local maximum at $\bar x \in D$, so that
$f(x) < f(\bar x)$ for every $x \neq \bar x$ in some ball about $\bar x$, and let $P(t)$ be
positive semi-definite for every $t \ge 0$. Then $\bar x$ is a uniformly stable equilibrium of the
modified-gradient system $x' = P(t)\,\nabla f(x)$ in $D$: for every $\varepsilon > 0$ there is
$\delta > 0$ such that, for every starting time $t_0 \ge 0$, every solution from $t_0$ in $D$
starting within $\delta$ of $\bar x$ stays within $\varepsilon$ of $\bar x$ at all later times.

The statement needs neither a continuously differentiable gradient of $f$, only a continuous one,
nor any regularity of $P$, nor a connected $D$; these weakenings of the page's hypothesis (H0) are
derived here.

Source: as stated on the repository page *Stability of fitness maxima under
modified-gradient dynamics with a time-varying G-matrix*
(`stability-of-fitness-maxima-under-modified-gradient-dynamics.md` in
`stability-under-a-time-varying-g-matrix` under
`graph/roadmap/Biology/quantitative-genetics/lande-s-selection-gradient`),
which credits B. J. Ridenhour and J. R. Ridenhour, *Stability of equilibria in quantitative
genetic models based on modified-gradient systems*, J. Biol. Dyn. 12(1) (2018), 39–50, Section 2
(hypotheses H0–H3, Theorem 1) and Section 3 (Theorem 2), with locators in the numbering of the
preprint *Stability of equilibria in modified-gradient systems*, arXiv:1608.04423
(not read; unverified). -/
theorem isUniformlyStable {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ 1 f D) (hP : ∀ t, 0 ≤ t → (P t).PosSemidef) (hz : z ∈ D)
    (hmax : ∃ r > 0, ∀ x ∈ ball z r, x ≠ z → f x < f z) :
    IsUniformlyStable P f D z := by
  obtain ⟨r, hr, hmax⟩ := hmax
  obtain ⟨r', hr', hr'D⟩ := Metric.isOpen_iff.1 hD z hz
  intro ε hε
  set ρ := min ε (min r r') / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρε : ρ < ε := by
    have := min_le_left ε (min r r'); linarith
  have hρr : ρ < r := by
    have := min_le_right ε (min r r'); have := min_le_left r r'
    have : 0 < min ε (min r r') := by positivity
    linarith
  have hρr' : ρ < r' := by
    have := min_le_right ε (min r r'); have := min_le_right r r'
    have : 0 < min ε (min r r') := by positivity
    linarith
  have hsph : sphere z ρ ⊆ D := fun x hx => hr'D (by rw [mem_ball, mem_sphere.1 hx]; exact hρr')
  have hm : ∃ m > 0, ∀ x ∈ sphere z ρ, f x ≤ f z - m := by
    rcases (sphere z ρ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x0, hx0, hx0max⟩ := (isCompact_sphere z ρ).exists_isMaxOn h
        ((hf.continuousOn).mono hsph)
      have hx0ne : x0 ≠ z := by
        intro h'
        rw [h', mem_sphere, dist_self] at hx0
        linarith
      have hlt := hmax x0 (by rw [mem_ball, mem_sphere.1 hx0]; exact hρr) hx0ne
      exact ⟨f z - f x0, by linarith, fun x hx => by linarith [isMaxOn_iff.1 hx0max x hx]⟩
  obtain ⟨m, hm, hmle⟩ := hm
  have hcx : ContinuousAt f z := (hf.continuousOn).continuousAt (hD.mem_nhds hz)
  obtain ⟨δ', hδ', hδ'f⟩ := Metric.continuousAt_iff.1 hcx m hm
  refine ⟨min δ' ρ, lt_min hδ' hρpos, fun t₀ ht₀ x hx hx0 t ht => ?_⟩
  have hdiff : ∀ s, t₀ ≤ s → HasFDerivAt f (fderiv ℝ f (x s)) (x s) := fun s hs =>
    ((hf.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds (hx s hs).1)).hasFDerivAt
  have hcont : ContinuousOn (fun s => f (x s)) (Ici t₀) := fun s hs =>
    (hdiff s hs).continuousAt.comp_continuousWithinAt (hx s hs).2.continuousWithinAt
  -- Along a solution `f` is nondecreasing: its derivative is `∇f ⬝ P ∇f ≥ 0`.
  have hmono : MonotoneOn (fun s => f (x s)) (Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hcont
      (f' := fun s => fderiv ℝ f (x s) (field P f s (x s))) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs ⊢
      exact HasFDerivAt.comp_hasDerivWithinAt s (hdiff s (le_of_lt hs))
        ((hx s (le_of_lt hs)).2.mono Ioi_subset_Ici_self)
    · rw [interior_Ici] at hs
      have hPs := (hP s (ht₀.trans (le_of_lt hs))).dotProduct_mulVec_nonneg
        (⇑(gradient f (x s)))
      simp only [← inner_gradient_left, field, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct_comm] using hPs
  have hstart : f z - m < f (x t₀) := by
    have := hδ'f (lt_of_lt_of_le hx0 (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at this
    linarith
  by_contra hfar
  replace hfar := not_lt.1 hfar
  have hgcont : ContinuousOn (fun s => dist (x s) z) (Icc t₀ t) := fun s hs =>
    ((hx s hs.1).2.continuousWithinAt.mono Icc_subset_Ici_self).dist continuousWithinAt_const
  obtain ⟨τ, hτ, hτρ⟩ := intermediate_value_Icc ht hgcont
    ⟨(lt_of_lt_of_le hx0 (min_le_right _ _)).le, le_trans hρε.le hfar⟩
  have hle := hmle (x τ) (by rw [mem_sphere]; exact hτρ)
  have hge := hmono (Set.mem_Ici.2 le_rfl) hτ.1 hτ.1
  linarith

end Domains.Biology.PopulationGenetics.Classical.ModifiedGradientStability
