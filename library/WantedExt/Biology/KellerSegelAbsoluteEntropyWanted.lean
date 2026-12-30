/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Absolute entropy from signed entropy and the second moment

For a nonnegative density on the plane with finite mass, finite second moment and finite signed
entropy, the module states the bound of the absolute entropy `∫ u |log u|` by the signed entropy,
the second moment and the mass recorded on the repository page.
-/

@[expose] public section

namespace WantedExt.Biology.KellerSegelAbsoluteEntropyWanted

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted

/-- **Absolute entropy from signed entropy and the second moment.** Let $u \geq 0$ be a density
on the plane $\mathbb{R}^2$ with finite mass $M = \int_{\mathbb{R}^2} u \, dx$, finite second
moment $I = \int_{\mathbb{R}^2} |x|^2 u \, dx$, where $|x|$ is the Euclidean norm, and finite
signed entropy $\int_{\mathbb{R}^2} u \log u \, dx$, with the natural logarithm and
$u \log u = u \lvert \log u \rvert = 0$ where $u = 0$. The repository page states that
$\int_{\mathbb{R}^2} u \lvert \log u \rvert \, dx \leq \int_{\mathbb{R}^2} u \log u \, dx + I +
2 M \log(2 \pi) + 2 / e$. Reading the finite mass, second moment and signed entropy as
integrability of $u$, $|x|^2 u$ and $u \log u$, and stating the integrability of
$u \lvert \log u \rvert$, which follows from that of $u \log u$ since
$\lvert u \log u \rvert = u \lvert \log u \rvert$ for $u \geq 0$, are introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/pattern-formation/`
`chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/`
`absolute-entropy-from-second-moment.md`, which credits [A. Blanchet, J. Dolbeault and
B. Perthame, *Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties
of the solutions* (Lemma 2.6, p. 9)][blanchet2006kellersegel] (not read; unverified). -/
theorem_wanted integral_mul_abs_log_le (u : Plane → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hmass : Integrable u) (hmoment : Integrable fun x => ‖x‖ ^ 2 * u x)
    (hentropy : Integrable fun x => u x * Real.log (u x)) :
    Integrable (fun x => u x * |Real.log (u x)|) ∧
      ∫ x, u x * |Real.log (u x)| ≤
        (∫ x, u x * Real.log (u x)) + (∫ x, ‖x‖ ^ 2 * u x) +
          2 * mass u * Real.log (2 * Real.pi) + 2 / Real.exp 1

end WantedExt.Biology.KellerSegelAbsoluteEntropyWanted
