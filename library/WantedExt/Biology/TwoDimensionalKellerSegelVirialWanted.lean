/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-dimensional Keller–Segel virial identity

* `keller_segel_virial_identity` states the exact second-moment (virial) identity for
  classical solutions of the whole-plane two-dimensional parabolic–elliptic
  Patlak–Keller–Segel system.
-/

@[expose] public section

namespace WantedExt.Biology.TwoDimensionalKellerSegelVirialWanted

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
open scoped BigOperators ContDiff Topology

/-- **Second moment.** The second moment $I(t) = \int_{\mathbb{R}^2} |x|^2 u(x, t)\, dx$ of the cell
density $u$ at time $t$, where $|x|$ is the Euclidean norm on the plane and $dx$ is Lebesgue
measure. -/
noncomputable def secondMoment (u : Plane → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, ‖x‖ ^ 2 * u x t ∂volume

/-- **Two-dimensional Keller–Segel virial identity.**
For a smooth, nonnegative, rapidly decaying solution $(u, v)$ of the whole-plane two-dimensional
parabolic–elliptic Patlak–Keller–Segel system with sensitivity $\chi > 0$ and positive mass $M =
\int_{\mathbb{R}^2} u_0\, dx > 0$, with finite second moment $I(t) = \int_{\mathbb{R}^2} |x|^2 u(x,
t)\, dx$, the second moment has time derivative $4 M \left(1 - \frac{\chi M}{8\pi}\right)$ at every
time $t \in (0, T)$, and hence evolves linearly as $I(t) = I(0) + 4 M \left(1 - \frac{\chi
M}{8\pi}\right) t$ for $t \in [0, T)$. The constant vanishes exactly at the critical mass $M_c =
\frac{8\pi}{\chi}$.

Smoothness is joint infinite differentiability of the cell density and the chemical potential; rapid
decay is Schwartz density slices; the second moment is finite on $[0, T)$. Mass conservation and a
locally uniform integrable bound for the time derivative of the second-moment integrand are the
source-backed analytic conditions making differentiation under the integral sign and whole-plane
integration by parts legitimate.

Sources: J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", Comptes Rendus Mathématique 339(9) (2004), 611–616, https://doi.org/10.1016/j.crma.2004.08.011; A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", Electronic Journal of Differential Equations 2006(44) (2006), 1–33, §2.1, https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf. -/
theorem_wanted keller_segel_virial_identity
    (χ : ℝ) (hχ : 0 < χ)
    (u₀ : Plane → ℝ) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x) (hM : 0 < mass u₀)
    (T : ℝ) (hT : 0 < T)
    (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution χ u₀ T u v)
    (hsmooth_u : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => u z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hsmooth_v : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => v z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hdecay : ∀ t ∈ Set.Ico 0 T, ∃ w : SchwartzMap Plane ℝ,
      ∀ x, w x = u x t)
    (hmoment : ∀ t ∈ Set.Ico 0 T,
      Integrable (fun x => ‖x‖ ^ 2 * u x t) volume)
    (hmass : ∀ t ∈ Set.Ioo 0 T, mass (fun x => u x t) = mass u₀)
    (hdom : ∀ t ∈ Set.Ioo 0 T, ∃ ε : ℝ, 0 < ε ∧
      ∃ b : Plane → ℝ, Integrable b volume ∧
        ∀ s ∈ Set.Ioo 0 T, |s - t| < ε →
          ∀ x, |‖x‖ ^ 2 * timeDeriv u x s| ≤ b x) :
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => secondMoment u s)
        (4 * mass u₀ * (1 - χ * mass u₀ / (8 * Real.pi))) t) ∧
    ∀ t ∈ Set.Ico 0 T, secondMoment u t =
      secondMoment u 0 + 4 * mass u₀ * (1 - χ * mass u₀ / (8 * Real.pi)) * t

end WantedExt.Biology.TwoDimensionalKellerSegelVirialWanted
