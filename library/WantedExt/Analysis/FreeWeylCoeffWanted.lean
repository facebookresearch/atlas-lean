/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace WantedExt.Analysis.FreeWeylCoeffWanted

/-- **Free Weyl coefficient.** For $0 \le \alpha < \pi$, let $c_\alpha(z, \cdot)$ and
$s_\alpha(z, \cdot)$, for every $z \in \mathbb{C}$, be the solutions of $-u'' = zu$ on
$(0, \infty)$, continuous from the right at $0$ with genuine right-hand derivatives and initial
data $(c_\alpha(z, 0), c_\alpha'(z, 0)) = (\cos \alpha, -\sin \alpha)$ and
$(s_\alpha(z, 0), s_\alpha'(z, 0)) = (\sin \alpha, \cos \alpha)$, where at $0$ the prime denotes
the right-hand derivative. For $z \in \mathbb{C} \setminus \mathbb{R}$ the free Weyl coefficient
$m_\alpha(z)$ is the complex number $m$ for which $c_\alpha(z, \cdot) + m s_\alpha(z, \cdot)$ is
square integrable on $(0, \infty)$ with respect to Lebesgue measure, the coefficient of $c_\alpha$
being fixed at one. The conditions $0 \le \alpha < \pi$ are the source's setting; the definition
does not use them. From Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition,
§9.2–§9.3, specialized to the free example on p. 237. -/
def_wanted freeWeylCoeff (α : ℝ) (_hα0 : 0 ≤ α) (_hαπ : α < Real.pi)
    (z : ℂ) (hz : z.im ≠ 0) :
    { m : ℂ //
      ∃ C S Cp Sp : ℂ → ℝ → ℂ,
        (∀ z' : ℂ,
          C z' 0 = (Real.cos α : ℂ) ∧
          HasDerivWithinAt (C z') (-(Real.sin α : ℂ)) (Set.Ici 0) 0 ∧
          S z' 0 = (Real.sin α : ℂ) ∧
          HasDerivWithinAt (S z') (Real.cos α : ℂ) (Set.Ici 0) 0 ∧
          (∀ x ∈ Set.Ioi (0 : ℝ),
            HasFDerivAt (C z') (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Cp z' x)) x) ∧
          (∀ x ∈ Set.Ioi (0 : ℝ),
            HasFDerivAt (Cp z') (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-z' * C z' x)) x) ∧
          (∀ x ∈ Set.Ioi (0 : ℝ),
            HasFDerivAt (S z') (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Sp z' x)) x) ∧
          (∀ x ∈ Set.Ioi (0 : ℝ),
            HasFDerivAt (Sp z') (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-z' * S z' x)) x)) ∧
        MeasureTheory.MemLp (fun x => C z x + m * S z x) 2
          (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) }

end WantedExt.Analysis.FreeWeylCoeffWanted
