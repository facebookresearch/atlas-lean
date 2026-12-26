/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.InputToStateStability.Basic

/-! # Input-to-state stability and ISS-Lyapunov characterization -/

@[expose] public section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff Interval

namespace WantedExt.Physics

noncomputable section

/-- A `C¹` system `ẋ = f (x, d)` with `f (0, 0) = 0` is input-to-state stable if and only if
it admits a smooth (`C^∞`) ISS-Lyapunov function in implication form; moreover the
implication and dissipation forms are equivalent for the same `V`. The `L∞` norm is the
essential supremum on `[0, ∞)`.

Source: E. D. Sontag and Y. Wang, On Characterizations of the Input-to-State Stability
Property, Systems & Control Letters 24(5) (1995), 351–359,
doi:10.1016/0167-6911(94)00050-6. -/
public theorem_wanted input_to_state_stable_iff_iss_lyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ 1 f) (hf0 : f (0, 0) = 0) :
    (IsInputToStateStable f ↔ ∃ V, IsISSLyapunov f V) ∧
    ∀ V, IsISSLyapunov f V ↔ IsISSLyapunovDiss f V

end

end WantedExt.Physics
