/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferInvariants
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Bellman–Åström Markov parameters of compartmental LTI structures

The Markov parameters `M_r = C A^r B` are the time derivatives at `0` of the
impulse response and the Laurent coefficients at infinity of the transfer matrix.
-/

@[expose] public section

namespace WantedExt.Biology.MarkovParametersWanted

open scoped Matrix BigOperators
open WantedExt.Biology.LtiTransferIdentifiabilityWanted

/-- The `r`-th Markov parameter `M_r(θ) = C(θ) A(θ)^r B(θ)`, a `k × m` matrix. -/
def markovParameter {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (r : ℕ) : Matrix (Fin k) (Fin m) ℝ :=
  S.C θ * (S.A θ) ^ r * S.B θ

/-- The impulse-response matrix `H(t; θ) = C(θ) e^{t A(θ)} B(θ)`. -/
noncomputable def impulseResponse {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (t : ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  S.C θ * NormedSpace.exp (t • S.A θ) * S.B θ

/-- The transfer-matrix evaluation `W(s; θ) = C(θ) (sI - A(θ))⁻¹ B(θ)` at complex `s`,
with `C(θ)`, `A(θ)` and `B(θ)` coerced to complex matrices (the inverse is taken to be `0` when
`sI - A(θ)` is singular). -/
noncomputable def transferEval {n m k p : ℕ} (S : LTIStructure n m k p)
    (θ : Fin p → ℝ) (s : ℂ) : Matrix (Fin k) (Fin m) ℂ :=
  (S.C θ).map Complex.ofReal *
    (s • (1 : Matrix (Fin n) (Fin n) ℂ) - (S.A θ).map Complex.ofReal)⁻¹ *
    (S.B θ).map Complex.ofReal

/-- **Bellman–Åström Markov expansions for compartmental LTI structures.** Let `n, m, k, p > 0`,
let `S` be a compartmental LTI structure, and let `θ ∈ Θ` with zero initial state `x₀(θ) = 0`.
With Markov parameters `M_r(θ) = C(θ) A(θ)^r B(θ)`, impulse response
`H(t; θ) = C(θ) e^{t A(θ)} B(θ)`, and transfer evaluation `W(s; θ) = C(θ)(sI - A(θ))⁻¹B(θ)`
at complex `s` (with `C`, `A`, `B` coerced to complex matrices):
the impulse response is the entry-wise sum `H(t) = ∑ M_r t^r / r! ` for every real `t`;
each Markov parameter is the entry-wise `r`-th time derivative `M_r = H^{(r)}(0)` at `0`;
and for complex `s` with `‖s‖ > ρ(A(θ))` (the spectral radius over `ℂ`, a bound implied by
every operator-norm bound `|s| > ‖A(θ)‖`, by `spectrum.spectralRadius_le_nnNorm`), the transfer
evaluation is the entry-wise Laurent sum `W(s) = ∑ M_r s^{-(r+1)}` at infinity.

Source: R. Bellman and K. J. Åström, "On structural identifiability", Mathematical Biosciences
7(3–4) (1970), 329–339, Section 2 (Markov parameters `C A^r B`),
https://doi.org/10.1016/0025-5564(70)90132-X; C. Cobelli and J. J. DiStefano III, "Parameter and
structural identifiability concepts and ambiguities: a critical review and analysis", American
Journal of Physiology-Regulatory, Integrative and Comparative Physiology 239(1) (1980), R7–R24,
https://doi.org/10.1152/ajpregu.1980.239.1.R7. -/
theorem_wanted markov_expansions (n m k p : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hp : 0 < p)
    (S : LTIStructure n m k p)
    (hcomp : IsCompartmental S)
    (θ : Fin p → ℝ) (hθ : θ ∈ S.Theta) (hx0 : S.x0 θ = 0) :
    (∀ (t : ℝ) (i : Fin k) (j : Fin m), HasSum
      (fun r : ℕ => (t ^ r / (Nat.factorial r : ℝ)) * ((markovParameter S θ r) i j))
      ((impulseResponse S θ t) i j))
    ∧ (∀ (r : ℕ) (i : Fin k) (j : Fin m), (markovParameter S θ r) i j =
      iteratedDeriv r (fun t : ℝ => (impulseResponse S θ t) i j) 0)
    ∧ (∀ (s : ℂ), spectralRadius ℂ ((S.A θ).map Complex.ofReal) < ↑‖s‖₊ →
      ∀ (i : Fin k) (j : Fin m), HasSum
      (fun r : ℕ => ((s ^ (r + 1))⁻¹ : ℂ) * ↑((markovParameter S θ r) i j))
      ((transferEval S θ s) i j))

end WantedExt.Biology.MarkovParametersWanted
