/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.Numerical.ObservedOrder

@[expose] public section

namespace WantedExt.Analysis.GridConvergenceIndexWanted

/-- **Grid convergence index.** Let $h_1>0$ and $h_2=rh_1$ be fine and coarse
spacings, with $r>1$, and let $f_1,f_2\in\mathbb{R}$ be their computed values,
with $f_1\ne0$. For a supplied order $p>0$ and safety factor $F_s>0$, the
fine and coarse fractional indices are the pair
$\left(F_s|\varepsilon|/(r^p-1),\,
F_s|\varepsilon|r^p/(r^p-1)\right)$, where
$\varepsilon=(f_2-f_1)/f_1$ and $r^p$ is the real power.
The supplied order may be formal or an
[observed order](observed-order-of-accuracy.md) from a third grid.

Source: *Fluid Dynamic and Thermal Performance of a V-Shape Slotted Cylinder*,
Energies 17(23) (2024), Article 6192, §3.1, equations (12)–(13).
<https://www.MDPI.com/1996-1073/17/23/6192>

Source: J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn
Research Center (2021), sections “Richardson Extrapolation” and
“Grid Convergence Index (GCI)”.
<https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>

Source: International Towing Tank Conference, *Uncertainty Analysis in CFD
Verification and Validation, Methodology and Procedures*, Revision 04 (2021),
§4.4, “Estimating Uncertainties with Factors of Safety”.
<https://www.ittc.info/media/9765/75-03-01-01.pdf> -/
def_wanted gridConvergenceIndex (h₁ h₂ r f₁ f₂ p Fₛ : ℝ)
    (_h₁pos : 0 < h₁) (_hspacing : h₂ = r * h₁) (_hr : 1 < r)
    (_hf₁ : f₁ ≠ 0) (_hp : 0 < p) (_hFₛ : 0 < Fₛ) :
    { gci : ℝ × ℝ //
      let ε := (f₂ - f₁) / f₁
      gci.1 = Fₛ * |ε| / (r ^ p - 1) ∧
        gci.2 = Fₛ * |ε| * r ^ p / (r ^ p - 1) }

end WantedExt.Analysis.GridConvergenceIndexWanted
