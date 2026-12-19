/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Newtonian volume potential of a radial source

For a radial volume density $f(x) = F(|x|)$ in dimension $n \ge 3$, the whole-space Newtonian
potential normalized at infinity is the volume potential
$u(x) = -\frac{1}{(n-2)\sigma_n}\int_{\mathbb{R}^n}|x-y|^{2-n} F(|y|)\,dy$, where $\sigma_n$ is
the area of the unit sphere. With the sign convention $\Delta u = f$, this potential is radial
with profile $U(r)$ and vanishes at infinity.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot
of 7 June 2021, §7.2.1, (7.2.8); §7.2, Definition 7.2.2(a); §7.2.3, Theorem 7.2.3,
(7.2.10)–(7.2.13); §7.3.1, radial setup.
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=268
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

namespace WantedExt.Analysis.NewtonianVolumePotentialWanted

-- Internal helper: area of the unit sphere in $\mathbb{R}^n$.
private noncomputable def sphereArea (n : ℕ) : ℝ :=
  (volume : Measure (Rn n)).toSphere.real Set.univ

-- Internal helper: whole-space Newtonian potential of the radial source.
private noncomputable def newtonianPotential (n : ℕ) (F : ℝ → ℝ) (x : Rn n) : ℝ :=
  -(1 / (((n : ℝ) - 2) * sphereArea n)) *
    ∫ y, Real.rpow ‖x - y‖ ((2 : ℝ) - (n : ℝ)) * F ‖y‖ ∂volume

-- Internal helper: radial profile of the Newtonian potential.
private noncomputable def newtonianProfile (n : ℕ) (F : ℝ → ℝ) (hn : 3 ≤ n) (r : ℝ) : ℝ :=
  newtonianPotential n F (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) r)

/-- **Newtonian volume potential of a radial source.** Let $n \ge 3$ and write $f(x) = F(|x|)$
for a radial volume density on $\mathbb{R}^n$. Suppose that the Newtonian integrand
$y \mapsto |x-y|^{2-n} F(|y|)$ is Lebesgue integrable for every $x \in \mathbb{R}^n$.
Then the whole-space Newtonian potential $u$ normalized at infinity is the function given by
the volume integral
$u(x) = -\frac{1}{(n-2)\sigma_n}\int_{\mathbb{R}^n}|x-y|^{2-n} F(|y|)\,dy$ with $\sigma_n$ the
area of the unit sphere; it tends to zero at infinity and is radial, with $u(x) = U(|x|)$ for
the radial profile $U(r) = u(r e_1)$, where $e_1$ is the first standard basis vector.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot
of 7 June 2021, §7.2.1, (7.2.8); §7.2, Definition 7.2.2(a); §7.2.3, Theorem 7.2.3,
(7.2.10)–(7.2.13); §7.3.1, radial setup.
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=268 -/
public def_wanted newtonianVolumePotential (n : ℕ) (hn : 3 ≤ n) (F : ℝ → ℝ)
    (hint : ∀ x : Rn n,
      Integrable (fun y => Real.rpow ‖x - y‖ ((2 : ℝ) - (n : ℝ)) * F ‖y‖) volume) :
    { u : Rn n → ℝ //
      (∀ x, u x = newtonianPotential n F x) ∧
      Filter.Tendsto u (Filter.cocompact (Rn n)) (nhds 0) ∧
      ∀ x, u x = newtonianProfile n F hn ‖x‖ }

end WantedExt.Analysis.NewtonianVolumePotentialWanted
