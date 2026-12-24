/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Qualitative equivalence and robustness of vector fields

Two autonomous systems $\dot y = f(y)$ and $\dot x = g(x)$ on regions $U, V \subseteq \mathbb R^N$
are qualitatively equivalent when a homeomorphism of $U$ onto $V$ and its inverse carry the
solution curves of each system, after strictly increasing changes of time, onto solution curves of
the other. A system is robust on a set $K$ when, for every continuously differentiable
perturbation $F(z, \mu)$ with $F(z, 0) = 0$, the perturbed system $\dot z = f(z) + F(z, \mu)$ is
qualitatively equivalent to $\dot y = f(y)$ on $K$ for all small $\mu > 0$. A family of systems
undergoes a robust bifurcation at a parameter $\beta^*$ when it is not robust there, and when for
every $\varepsilon > 0$ and every such perturbation $F(z, \beta, \mu)$ of the family, for all small
$\mu > 0$ some parameter within $\varepsilon$ of $\beta^*$ makes the perturbed system qualitatively
equivalent to the system at $\beta^*$.

## Main definitions

* `MathlibExt.Dynamics.CarriesSolutions`: a map from one region to another carries the solution
  curves of one system onto solution curves of another, after strictly increasing changes of time.
* `MathlibExt.Dynamics.QualitativelyEquivalent`: qualitative equivalence of a system in one region
  with a system in another region.
* `MathlibExt.Dynamics.IsRobust`: robustness of a system on a set.
* `MathlibExt.Dynamics.IsRobustBifurcation`: robust bifurcations of a family of systems depending
  on parameters.

## Main results

* `MathlibExt.Dynamics.QualitativelyEquivalent.refl`,
  `MathlibExt.Dynamics.QualitativelyEquivalent.symm`,
  `MathlibExt.Dynamics.QualitativelyEquivalent.trans`: qualitative equivalence is reflexive,
  symmetric and transitive.
* `MathlibExt.Dynamics.qualitativelyEquivalent_image_add`: if $g(z + c) = h(z)$ for every $z$, then
  $\dot x = g(x)$ in $U + c$ is qualitatively equivalent to $\dot z = h(z)$ in $U$, for every set
  $U$.

## Implementation notes

The state space is `Fin N → ℝ` with its sup norm, and a vector field is a map
`(Fin N → ℝ) → Fin N → ℝ`. Solutions are Mathlib's integral curves (`IsIntegralCurveOn`), with
derivatives taken within the time set. The time sets are the intervals of `ℝ` (its order-connected
subsets, possibly empty, a single point or unbounded), and a change of time is a strictly
increasing map from one interval onto another.

## References

* [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3)
  (not read; unverified)][plesa2025mappingv3]
* [T. Plesa, *Mapping dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025))
  (not read; unverified)][plesa2025mapping]
-/

public section

open Set

namespace MathlibExt.Dynamics

variable {N : ℕ}

/-- **Carrying solutions onto solutions.** Let $f, g$ be vector fields on $\mathbb R^N$, let
$U, V \subseteq \mathbb R^N$ and let $\Phi$ map $U$ into $V$. Then $\Phi$ *carries the solutions
of $\dot y = f(y)$ in $U$ onto solutions of $\dot x = g(x)$ in $V$, keeping the direction of time*,
when the following holds. For every interval $I \subseteq \mathbb R$ (possibly empty, a single
point or unbounded) and every curve $\gamma$ with $\gamma(t) \in U$ and
$\gamma'(t) = f(\gamma(t))$ for all $t \in I$, there are a strictly increasing map $\tau$ on $I$
whose image $\tau(I)$ is an interval and a curve $\delta$ with $\delta'(s) = g(\delta(s))$ for all
$s \in \tau(I)$, such that $\Phi(\gamma(t)) = \delta(\tau(t))$ for every $t \in I$. Derivatives
are taken within $I$ and within $\tau(I)$ respectively.

Source: introduced here, for the solution condition in the qualitative equivalence of [T. Plesa,
*Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3, Definition A.1, p. 21)
(not read; unverified)][plesa2025mappingv3], where the image of each solution in $U$ is a solution
in $V$ and the direction of time is preserved; here this is a strictly increasing change of time.
The preprint states it for polynomial vector fields (its systems (2) and (4), p. 3)
(not read; unverified) and applies it to continuously differentiable ones (Theorem G.1, p. 29)
(not read; unverified). -/
def CarriesSolutions (f g : (Fin N → ℝ) → Fin N → ℝ) {U V : Set (Fin N → ℝ)} (Φ : U → V) :
    Prop :=
  ∀ (I : Set ℝ) (γ : ℝ → Fin N → ℝ) (hγ : ∀ t ∈ I, γ t ∈ U), I.OrdConnected →
    IsIntegralCurveOn γ (fun _ => f) I →
      ∃ (τ : ℝ → ℝ) (δ : ℝ → Fin N → ℝ), StrictMonoOn τ I ∧ (τ '' I).OrdConnected ∧
        IsIntegralCurveOn δ (fun _ => g) (τ '' I) ∧
          ∀ t (ht : t ∈ I), (Φ ⟨γ t, hγ t ht⟩ : Fin N → ℝ) = δ (τ t)

-- Unfolds `CarriesSolutions`.
theorem carriesSolutions_iff {f g : (Fin N → ℝ) → Fin N → ℝ} {U V : Set (Fin N → ℝ)}
    {Φ : U → V} :
    CarriesSolutions f g Φ ↔
      ∀ (I : Set ℝ) (γ : ℝ → Fin N → ℝ) (hγ : ∀ t ∈ I, γ t ∈ U), I.OrdConnected →
        IsIntegralCurveOn γ (fun _ => f) I →
          ∃ (τ : ℝ → ℝ) (δ : ℝ → Fin N → ℝ), StrictMonoOn τ I ∧ (τ '' I).OrdConnected ∧
            IsIntegralCurveOn δ (fun _ => g) (τ '' I) ∧
              ∀ t (ht : t ∈ I), (Φ ⟨γ t, hγ t ht⟩ : Fin N → ℝ) = δ (τ t) :=
  Iff.rfl

/-- **Qualitative equivalence.** Let $f, g$ be vector fields on $\mathbb R^N$ and
$U, V \subseteq \mathbb R^N$. The system $\dot y = f(y)$ in $U$ is *qualitatively equivalent* to
$\dot x = g(x)$ in $V$ when there is a homeomorphism $\Phi$ of $U$ onto $V$ (a continuous
bijection with continuous inverse) such that $\Phi$ carries the solutions of the first system in
$U$ onto solutions of the second in $V$, and $\Phi^{-1}$ carries the solutions of the second
system in $V$ onto solutions of the first in $U$, both keeping the direction of time. Here a map
$\Psi$ from a set $A$ to a set $B$ carries the solutions of $\dot y = a(y)$ in $A$ onto solutions
of $\dot x = b(x)$ in $B$ when for every interval $I$ and every curve $\gamma$ in $A$ with
$\gamma'(t) = a(\gamma(t))$ on $I$ there are a strictly increasing map $\tau$ on $I$ with
interval image and a curve $\delta$ with $\delta'(s) = b(\delta(s))$ on $\tau(I)$ such that
$\Psi(\gamma(t)) = \delta(\tau(t))$ for all $t \in I$, derivatives being taken within $I$ and
within $\tau(I)$.

Source: introduced here, for the qualitative equivalence of [T. Plesa, *Mapping dynamical systems
into chemical reactions* (arXiv:2406.03473v3, Definition A.1, p. 21)
(not read; unverified)][plesa2025mappingv3], which is defined there for polynomial vector fields
(its systems (2) and (4), p. 3) (not read; unverified) and applied to continuously differentiable
ones (Theorem G.1, p. 29) (not read; unverified); [T. Plesa, *Mapping dynamical systems into
chemical reactions* (Nonlinear Dynamics 113(22) (2025), definition of robust systems)
(not read; unverified)][plesa2025mapping]. -/
def QualitativelyEquivalent (f : (Fin N → ℝ) → Fin N → ℝ) (U : Set (Fin N → ℝ))
    (g : (Fin N → ℝ) → Fin N → ℝ) (V : Set (Fin N → ℝ)) : Prop :=
  ∃ Φ : U ≃ₜ V, CarriesSolutions f g Φ ∧ CarriesSolutions g f Φ.symm

-- Unfolds `QualitativelyEquivalent`.
theorem qualitativelyEquivalent_iff {f g : (Fin N → ℝ) → Fin N → ℝ} {U V : Set (Fin N → ℝ)} :
    QualitativelyEquivalent f U g V ↔
      ∃ Φ : U ≃ₜ V, CarriesSolutions f g Φ ∧ CarriesSolutions g f Φ.symm :=
  Iff.rfl

/-- **Robust system.** A vector field $f$ on $\mathbb R^N$ is *robust* on a set
$K \subseteq \mathbb R^N$ when the following holds for every map
$F : \mathbb R^N \times \mathbb R \to \mathbb R^N$ that is continuously differentiable on
$\mathbb R^N \times [0, \infty)$ and satisfies $F(z, 0) = 0$ for all $z$: for some $\mu_0 > 0$
and every $\mu \in (0, \mu_0)$ the systems $\dot z = f(z) + F(z, \mu)$ and $\dot y = f(y)$, both in
$K$, are qualitatively equivalent. That is, some homeomorphism $\Phi$ of $K$ onto itself and its
inverse carry the solutions of each system in $K$ onto solutions of the other in $K$: for
every interval $I$ and every solution curve $\gamma$ in $K$ on $I$ there are a strictly
increasing map $\tau$ on $I$ with interval image and a solution curve $\delta$ of the other
system on $\tau(I)$ with $\Phi(\gamma(t)) = \delta(\tau(t))$ (or $\Phi^{-1}(\gamma(t)) =
\delta(\tau(t))$) for all $t \in I$, derivatives being taken within $I$ and within $\tau(I)$.

Source: introduced here, for the robust systems of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition 2.1, p. 3)
(not read; unverified)][plesa2025mappingv3], which are defined there for polynomial vector fields
and compact $K$ (its system (2) and Definition 2.1, p. 3) (not read; unverified), and applied to
continuously differentiable fields (Theorem G.1, p. 29) (not read; unverified); [T. Plesa, *Mapping
dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), definition of robust
systems) (not read; unverified)][plesa2025mapping]. -/
def IsRobust (f : (Fin N → ℝ) → Fin N → ℝ) (K : Set (Fin N → ℝ)) : Prop :=
  ∀ F : (Fin N → ℝ) → ℝ → Fin N → ℝ, ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ Ici 0) →
    (∀ z, F z 0 = 0) →
      ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, QualitativelyEquivalent (fun z => f z + F z μ) K f K

-- Unfolds `IsRobust`.
theorem isRobust_iff {f : (Fin N → ℝ) → Fin N → ℝ} {K : Set (Fin N → ℝ)} :
    IsRobust f K ↔
      ∀ F : (Fin N → ℝ) → ℝ → Fin N → ℝ, ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ Ici 0) →
        (∀ z, F z 0 = 0) →
          ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, QualitativelyEquivalent (fun z => f z + F z μ) K f K :=
  Iff.rfl

-- The identity carries solutions onto themselves.
private lemma carriesSolutions_id (f : (Fin N → ℝ) → Fin N → ℝ) (U : Set (Fin N → ℝ)) :
    CarriesSolutions f f (id : U → U) := fun _ γ _ hI hγ =>
  ⟨id, γ, strictMonoOn_id, by rwa [image_id], by rwa [image_id], fun _ _ => rfl⟩

-- Carrying solutions is stable under composition.
private lemma CarriesSolutions.comp {f g h : (Fin N → ℝ) → Fin N → ℝ} {U V W : Set (Fin N → ℝ)}
    {Φ : U → V} {Ψ : V → W} (hΦ : CarriesSolutions f g Φ) (hΨ : CarriesSolutions g h Ψ) :
    CarriesSolutions f h (Ψ ∘ Φ) := by
  intro I γ hγ hI hγc
  obtain ⟨τ₁, δ₁, hτ₁, hI₁, hδ₁, hΦγ⟩ := hΦ I γ hγ hI hγc
  have hδ₁V : ∀ s ∈ τ₁ '' I, δ₁ s ∈ V := by
    rintro s ⟨t, ht, rfl⟩
    rw [← hΦγ t ht]
    exact (Φ ⟨γ t, hγ t ht⟩).2
  obtain ⟨τ₂, δ₂, hτ₂, hI₂, hδ₂, hΨδ⟩ := hΨ (τ₁ '' I) δ₁ hδ₁V hI₁ hδ₁
  refine ⟨τ₂ ∘ τ₁, δ₂, hτ₂.comp hτ₁ (mapsTo_image τ₁ I), by rwa [image_comp],
    by rwa [image_comp], fun t ht => ?_⟩
  have hsub : Φ ⟨γ t, hγ t ht⟩ = ⟨δ₁ (τ₁ t), hδ₁V _ (mem_image_of_mem τ₁ ht)⟩ :=
    Subtype.ext (hΦγ t ht)
  simp only [Function.comp_apply, hsub]
  exact hΨδ (τ₁ t) (mem_image_of_mem τ₁ ht)

-- The witness is the identity of `U`, with the identity change of time.
/-- **Qualitative equivalence is reflexive.** For every vector field $f$ on $\mathbb R^N$ and
every $U \subseteq \mathbb R^N$, the system $\dot y = f(y)$ in $U$ is qualitatively equivalent to
itself: some homeomorphism of $U$ onto itself and its inverse carry each solution curve in $U$ on
an interval $I$, after a strictly increasing change of time from $I$ onto an interval, onto a
solution curve in $U$, derivatives being taken within the time intervals.

Source: derived here, for the qualitative equivalence of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition A.1, p. 21)
(not read; unverified)][plesa2025mappingv3] and [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), definition of robust systems)
(not read; unverified)][plesa2025mapping]. -/
theorem QualitativelyEquivalent.refl (f : (Fin N → ℝ) → Fin N → ℝ) (U : Set (Fin N → ℝ)) :
    QualitativelyEquivalent f U f U :=
  ⟨Homeomorph.refl U, carriesSolutions_id f U, carriesSolutions_id f U⟩

/-- **Qualitative equivalence is symmetric.** Let $f, g$ be vector fields on $\mathbb R^N$ and
$U, V \subseteq \mathbb R^N$. If $\dot y = f(y)$ in $U$ is qualitatively equivalent to
$\dot x = g(x)$ in $V$ (a homeomorphism of $U$ onto $V$ and its inverse carry the solution curves
of each system, after strictly increasing changes of time, onto solution curves of the other),
then $\dot x = g(x)$ in $V$ is qualitatively equivalent to $\dot y = f(y)$ in $U$.

Source: derived here, for the qualitative equivalence of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition A.1, p. 21)
(not read; unverified)][plesa2025mappingv3] and [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), definition of robust systems)
(not read; unverified)][plesa2025mapping]. -/
theorem QualitativelyEquivalent.symm {f g : (Fin N → ℝ) → Fin N → ℝ} {U V : Set (Fin N → ℝ)}
    (h : QualitativelyEquivalent f U g V) : QualitativelyEquivalent g V f U := by
  obtain ⟨Φ, h₁, h₂⟩ := h
  exact ⟨Φ.symm, h₂, by rwa [Homeomorph.symm_symm]⟩

/-- **Qualitative equivalence is transitive.** Let $f, g, h$ be vector fields on $\mathbb R^N$
and $U, V, W \subseteq \mathbb R^N$. If $\dot y = f(y)$ in $U$ is qualitatively equivalent to
$\dot x = g(x)$ in $V$, and $\dot x = g(x)$ in $V$ is qualitatively equivalent to
$\dot w = h(w)$ in $W$ (in each case a homeomorphism between the two sets and its inverse carry
the solution curves of each system, after strictly increasing changes of time, onto solution
curves of the other), then $\dot y = f(y)$ in $U$ is qualitatively equivalent to
$\dot w = h(w)$ in $W$.

Source: derived here, for the qualitative equivalence of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition A.1, p. 21)
(not read; unverified)][plesa2025mappingv3] and [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), definition of robust systems)
(not read; unverified)][plesa2025mapping]. -/
theorem QualitativelyEquivalent.trans {f g h : (Fin N → ℝ) → Fin N → ℝ}
    {U V W : Set (Fin N → ℝ)} (h₁ : QualitativelyEquivalent f U g V)
    (h₂ : QualitativelyEquivalent g V h W) : QualitativelyEquivalent f U h W := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := h₁
  obtain ⟨Ψ, hΨ, hΨ'⟩ := h₂
  exact ⟨Φ.trans Ψ, hΦ.comp hΨ, hΨ'.comp hΦ'⟩

-- The witness is the translation `x ↦ x - c`, with no change of time.
/-- **Translations give qualitative equivalences.** Let $g, h$ be vector fields on
$\mathbb R^N$ and $c \in \mathbb R^N$ with $g(z + c) = h(z)$ for every $z$. Then for every
$U \subseteq \mathbb R^N$ the system $\dot x = g(x)$ in $U + c = \{z + c : z \in U\}$ is
qualitatively equivalent to $\dot z = h(z)$ in $U$: some homeomorphism of $U + c$ onto $U$ and its
inverse carry each solution curve of one system on an interval $I$, after a strictly increasing
change of time from $I$ onto an interval, onto a solution curve of the other, derivatives being
taken within the time intervals.

Source: derived here, for the qualitative equivalence of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition A.1, p. 21)
(not read; unverified)][plesa2025mappingv3] and [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), definition of robust systems)
(not read; unverified)][plesa2025mapping]; the preprint's proof of Theorem 4.1 uses it for the
translation $x = z + T / \mu$ (p. 11) (not read; unverified). -/
theorem qualitativelyEquivalent_image_add {g h : (Fin N → ℝ) → Fin N → ℝ} {c : Fin N → ℝ}
    (hgh : ∀ z, g (z + c) = h z) (U : Set (Fin N → ℝ)) :
    QualitativelyEquivalent g ((fun z => z + c) '' U) h U := by
  refine ⟨((Homeomorph.addRight c).image U).symm, ?_, ?_⟩
  · intro I γ hγ hI hγc
    refine ⟨id, fun t => γ t - c, strictMonoOn_id, by rwa [image_id], ?_, fun t ht => ?_⟩
    · rw [image_id]
      intro t ht
      change HasDerivWithinAt (fun t => γ t - c) (h (γ t - c)) I t
      rw [← hgh (γ t - c), sub_add_cancel]
      exact (hγc t ht).sub_const c
    · exact (Homeomorph.image_symm_apply_coe (Homeomorph.addRight c) U ⟨γ t, hγ t ht⟩).trans
        (by simp [Homeomorph.addRight_symm, sub_eq_add_neg])
  · intro I γ hγ hI hγc
    refine ⟨id, fun t => γ t + c, strictMonoOn_id, by rwa [image_id], ?_, fun t ht => ?_⟩
    · rw [image_id]
      intro t ht
      change HasDerivWithinAt (fun t => γ t + c) (g (γ t + c)) I t
      rw [hgh (γ t)]
      exact (hγc t ht).add_const c
    · exact Homeomorph.image_apply_coe (Homeomorph.addRight c) U ⟨γ t, hγ t ht⟩

/-- **Robust bifurcation.** Let $f(y, \beta)$ be a vector field on $\mathbb R^N$ depending on
parameters $\beta \in \mathbb R^P$, let $\beta^* \in \mathbb R^P$ and $K \subseteq \mathbb R^N$.
The system $\dot y = f(y, \beta)$ *undergoes a robust bifurcation at $\beta^*$ in $K$* when the
following two conditions hold.

* The system $\dot y = f(y, \beta^*)$ is not robust on $K$: for some map
  $F : \mathbb R^N \times \mathbb R \to \mathbb R^N$ continuously differentiable on
  $\mathbb R^N \times [0, \infty)$ with $F(z, 0) = 0$ for all $z$, there is no $\mu_0 > 0$ such
  that the systems $\dot z = f(z, \beta^*) + F(z, \mu)$ and $\dot y = f(y, \beta^*)$,
  both in $K$, are qualitatively equivalent for all $\mu \in (0, \mu_0)$.
* For every $\varepsilon > 0$ and every map
  $F : \mathbb R^N \times \mathbb R^P \times \mathbb R \to \mathbb R^N$ continuously differentiable
  on $\mathbb R^N \times \mathbb R^P \times [0, \infty)$ with $F(z, \beta, 0) = 0$ for all $z$ and
  $\beta$, for some $\mu_0 > 0$ and every $\mu \in (0, \mu_0)$ some $\beta^{**}$ with
  $\|\beta^{**} - \beta^*\| < \varepsilon$ (sup norm) makes
  $\dot z = f(z, \beta^{**}) + F(z, \beta^{**}, \mu)$ in $K$ qualitatively equivalent to
  $\dot y = f(y, \beta^*)$ in $K$.

Here two systems in $K$ are qualitatively equivalent when some homeomorphism $\Phi$ of $K$ onto
itself and its inverse carry the solution curves of each system on any interval $I$, after a
strictly increasing change of time from $I$ onto an interval, onto solution curves of the other,
derivatives being taken within the time intervals.

Source: introduced here, for the robust bifurcations of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition 4.2, p. 13; §4.2, pp. 12–13)
(not read; unverified)][plesa2025mappingv3], which are defined there for compact $K$ and for
polynomial vector fields depending continuously differentiably on the parameters (its system (27),
p. 12) (not read; unverified); [T. Plesa, *Mapping dynamical systems into chemical reactions*
(Nonlinear Dynamics 113(22) (2025), Theorem 4.4) (not read; unverified)][plesa2025mapping]. -/
def IsRobustBifurcation {P : ℕ} (f : (Fin N → ℝ) → (Fin P → ℝ) → Fin N → ℝ) (β₀ : Fin P → ℝ)
    (K : Set (Fin N → ℝ)) : Prop :=
  ¬ IsRobust (fun y => f y β₀) K ∧
    ∀ ε > 0, ∀ F : (Fin N → ℝ) → (Fin P → ℝ) → ℝ → Fin N → ℝ,
      ContDiffOn ℝ 1 (fun w : (Fin N → ℝ) × (Fin P → ℝ) × ℝ => F w.1 w.2.1 w.2.2)
        (univ ×ˢ univ ×ˢ Ici 0) →
      (∀ z β, F z β 0 = 0) →
      ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, ∃ β, dist β β₀ < ε ∧
        QualitativelyEquivalent (fun z => f z β + F z β μ) K (fun y => f y β₀) K

-- Unfolds `IsRobustBifurcation`.
theorem isRobustBifurcation_iff {P : ℕ} {f : (Fin N → ℝ) → (Fin P → ℝ) → Fin N → ℝ}
    {β₀ : Fin P → ℝ} {K : Set (Fin N → ℝ)} :
    IsRobustBifurcation f β₀ K ↔
      ¬ IsRobust (fun y => f y β₀) K ∧
        ∀ ε > 0, ∀ F : (Fin N → ℝ) → (Fin P → ℝ) → ℝ → Fin N → ℝ,
          ContDiffOn ℝ 1 (fun w : (Fin N → ℝ) × (Fin P → ℝ) × ℝ => F w.1 w.2.1 w.2.2)
            (univ ×ˢ univ ×ˢ Ici 0) →
          (∀ z β, F z β 0 = 0) →
          ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, ∃ β, dist β β₀ < ε ∧
            QualitativelyEquivalent (fun z => f z β + F z β μ) K (fun y => f y β₀) K :=
  Iff.rfl

end MathlibExt.Dynamics
