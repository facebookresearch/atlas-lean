/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FriedrichsMollifier
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Tests for the standard Friedrichs mollifier: the kernel for `n ≥ 1` is the kernel of the general
construction; on the one-point space `ℝ⁰`, which the statement for `n ≥ 1` excludes, the kernel is
the constant `1`; the kernel is positive on the open unit ball and vanishes on the unit sphere;
the rescaling at scale `1` is the identity; mollifications of a constant converge to it; and the
mollification identity holds for a closed set and a function that is not locally integrable.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.FriedrichsMollifier

open MeasureTheory Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.FriedrichsMollifierWanted

/-! ### The kernel -/

/-- For `n ≥ 1` the mollifier is the general construction's kernel. -/
example (n : ℕ) (hn : 0 < n) : (friedrichsMollifier n hn).1 = (friedrichsMollifierAnyDim n).1 :=
  rfl

/-- On the one-point space `ℝ⁰`, where Lebesgue measure is the Dirac mass at `0`, the general
mollifier is the constant `1`. -/
example (x : E 0) : (friedrichsMollifierAnyDim 0).1 x = 1 := by
  obtain ⟨C, -, -, -, hint⟩ := (friedrichsMollifierAnyDim 0).2.2.1
  generalize (friedrichsMollifierAnyDim 0).1 = η at hint ⊢
  rw [volume_euclideanSpace_eq_dirac, integral_dirac] at hint
  rwa [Subsingleton.elim x 0]

/-- The kernel is positive on the open unit ball. -/
example (n : ℕ) (x : E n) (hx : ‖x‖ < 1) : 0 < (friedrichsMollifierAnyDim n).1 x := by
  obtain ⟨C, hC, hformula, -, -⟩ := (friedrichsMollifierAnyDim n).2.2.1
  rw [hformula x hx]
  positivity

/-- The kernel vanishes on the unit sphere. -/
example (x : E 3) (hx : ‖x‖ = 1) : (friedrichsMollifierAnyDim 3).1 x = 0 :=
  (friedrichsMollifierAnyDim 3).2.2.1.choose_spec.2.2.1 x hx.ge

/-- The rescaling at scale `1` leaves a kernel unchanged. -/
example (n : ℕ) (η : E n → ℝ) : mollifierRescaled η 1 = η := by
  funext x
  simp [mollifierRescaled]

/-! ### Mollifications -/

/-- The mollifications of a constant function converge to the constant. -/
example (c : ℝ) (x : E 2) :
    Tendsto (fun ε : ℝ => mollification (friedrichsMollifierAnyDim 2).1 (fun _ => c) Set.univ ε
      ⟨x, Set.mem_univ x, Or.inl rfl⟩) (𝓝[>] 0) (𝓝 c) :=
  (friedrichsMollifierAnyDim 2).2.2.2.2.1 (fun _ => c) x continuous_const

/-- The mollification identity of the general construction for the closed ball `B̄(0, 3)` of
`ℝ²`, which is not open, and for `y ↦ ‖y‖⁻¹ ^ 3`, which is not locally integrable near `0`. -/
example (ε : ℝ) (hε : 0 < ε) (x : ↥(mollifierDomain (Metric.closedBall (0 : E 2) 3) ε)) :
    mollification (friedrichsMollifierAnyDim 2).1 (fun y => ‖y‖⁻¹ ^ 3)
        (Metric.closedBall (0 : E 2) 3) ε x =
      ∫ y in Metric.ball (0 : E 2) ε,
        mollifierRescaled (friedrichsMollifierAnyDim 2).1 ε y * ‖(↑x - y : E 2)‖⁻¹ ^ 3 :=
  (friedrichsMollifierAnyDim 2).2.2.2.2.2 _ _ ε hε x

end MathlibExtTest.Analysis.FriedrichsMollifier
