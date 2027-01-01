/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Physiology.AnisotropicDiffusion
public import PhyslibExt.CondensedMatter.Transport.FickDiffusion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The orientation-averaged helium-3 signal: closed form and small-b limit

This module states, as a wanted theorem, the error-function closed form of the voxel signal of
the anisotropic diffusion model of helium-3 in acinar airways, and the limit of its apparent
diffusion coefficient as the diffusion weighting tends to zero.

## Main statements

* `helium3_signal_closed_form_and_small_b_limit`: the statement above.

## References

* [D. A. Yablonskiy et al., *Quantitative in vivo assessment of lung microstructure at the
  alveolar level with hyperpolarized ³He diffusion MRI* (Theory, Equation 5 (the closed form
  with the error function, after the averaging over $g(\alpha) = \sin\alpha/2$) and the
  Discussion)][yablonskiy2002quantitative] (not read; unverified)
* [A. Sukstanskii and D. Yablonskiy, *In vivo lung morphometry with hyperpolarized 3He diffusion
  MRI: Theoretical background* (accepted author manuscript in PubMed Central; equation numbers are
  those of that manuscript: Equation (2), the orientation-averaged signal in the second form
  displayed above)][sukstanskii2008vivo] (not read; unverified)
-/

public section

namespace WantedExt.Biology.HeliumSignalClosedFormWanted

open Filter WantedExt.Biology.AnisotropicDiffusionWanted CondensedMatter.Diffusion
open scoped Topology

/-- **Closed form and small-b limit of the orientation-averaged helium-3 signal.** In the
anisotropic diffusion model of the helium-3 signal in acinar airways, with $D_L > D_T > 0$, for
every $b > 0$

$$
S(b) = S_0 \exp(-b \bar D) \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2}
  \exp\Bigl(\frac{b D_{AN}}{3}\Bigr)\, \Phi\bigl[(b D_{AN})^{1/2}\bigr]
  = S_0\, e^{-b D_T} \left(\frac{\pi}{4 b D_{AN}}\right)^{1/2} \Phi\bigl[(b D_{AN})^{1/2}\bigr],
$$

where $\Phi = 1 - \operatorname{erfc}$ is the error function. Writing
$\mathrm{ADC}(b) = -\frac1b \ln\bigl(S(b)/S_0\bigr)$,

$$
\lim_{b \to 0^+} \mathrm{ADC}(b) = \bar D .
$$

Here the model is main's `anisotropicDiffusionModel D_L D_T S₀`, written `m`, with its baseline
signal $S_0 > 0$. $S(b)$ is `m.voxelSignal b`, $\bar D$ is `m.meanDiffusivity` and $D_{AN}$ is
`m.anisotropy`. erfc is main's `CondensedMatter.Diffusion.erfc`, the square root
$(\cdot)^{1/2}$ is `Real.sqrt`, and the limit $b \to 0^+$ is along `𝓝[>] 0`.

Source: as stated on the repository page `graph/roadmap/Biology/physiology/respiration/`
`mathematical-respiratory-physiology/gas-diffusion-imaging/`
`closed-form-and-limits-of-the-orientation-averaged-helium-3-signal.md`, which credits
[D. A. Yablonskiy et al., *Quantitative in vivo assessment of lung microstructure at the alveolar
level with hyperpolarized ³He diffusion MRI* (Theory, Equation 5 (the closed form with the error
function, after the averaging over $g(\alpha) = \sin\alpha/2$) and the
Discussion)][yablonskiy2002quantitative] (not read; unverified) and [A. Sukstanskii and
D. Yablonskiy, *In vivo lung morphometry with hyperpolarized 3He diffusion MRI: Theoretical
background* (accepted author manuscript in PubMed Central; equation numbers are those of that
manuscript: Equation (2), the orientation-averaged signal in the second form displayed
above)][sukstanskii2008vivo] (not read; unverified). -/
public theorem_wanted helium3_signal_closed_form_and_small_b_limit (D_L D_T S₀ : ℝ)
    (hLT : D_T < D_L) (hT : 0 < D_T) (hS₀ : 0 < S₀) (m : SignalModel D_L D_T S₀)
    (hm : m = anisotropicDiffusionModel D_L D_T S₀ hLT hT hS₀) :
    (∀ b : ℝ, 0 < b →
      m.voxelSignal b = S₀ * Real.exp (-b * m.meanDiffusivity) *
          Real.sqrt (Real.pi / (4 * b * m.anisotropy)) * Real.exp (b * m.anisotropy / 3) *
          (1 - erfc (Real.sqrt (b * m.anisotropy))) ∧
      m.voxelSignal b = S₀ * Real.exp (-b * D_T) *
          Real.sqrt (Real.pi / (4 * b * m.anisotropy)) *
          (1 - erfc (Real.sqrt (b * m.anisotropy)))) ∧
    Tendsto (fun b => -(1 / b) * Real.log (m.voxelSignal b / S₀)) (𝓝[>] 0)
      (𝓝 m.meanDiffusivity)

end WantedExt.Biology.HeliumSignalClosedFormWanted
