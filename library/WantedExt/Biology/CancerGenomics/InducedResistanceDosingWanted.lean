/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.InducedResistanceDosing

/-!
# Time-optimal dosing with drug-induced resistance: maximum principle and synthesis

Greene, Sanchez-Tapia and Sontag's maximum-principle analysis of the time-optimal dosing problem
of `Domains.Biology.CancerGenomics.InducedResistanceDosing`, for parameters `P` (rates `ε ≥ 0`,
`α ≥ 0`, `d > 0`, `0 ≤ p_r < 1`, maximal dose `M > 0`, critical volume `0 < V_c < 1 - ε`) and an
initial state `x₀` in the pre-failure region `Ω_c` with `x₀₁ > 0`. Before the trajectory first
reaches the critical line `x₁ + x₂ = V_c`, an optimal trajectory carries an extremal lift of the
unconstrained maximum principle; for `α > 0`, under the source's standing assumption
`c / a ≤ V_c` and `c / b ≤ V_c`, the optimal dose takes only the values `0` and `M` there; and,
when either that assumption holds with `α > 0` or `α = 0` and `ε > 0`, every optimal dose has the
switching structure `(YX)ⁿ u_p Y` on `[0, t_c]`.

The proved parts of the analysis (the boundary control, the location of singular arcs on the line
`a x₁ + b x₂ = c` and their absence for `α = 0`) are in the model module.

## References

* J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, "Mathematical details on a cancer resistance
  model", *Frontiers in Bioengineering and Biotechnology* 8 (2020), 501, Sections 4–5,
  <https://doi.org/10.3389/fbioe.2020.00501>.
-/

open MeasureTheory Set Domains.Biology.CancerGenomics.InducedResistanceDosing

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted

/-- **Maximum principle before the critical line** (Greene, Sanchez-Tapia and Sontag 2020,
Theorems 1 and 6). Let `u` with trajectory `x` be time-optimal from `x₀` with failure time `T`,
where `x₀ ∈ Ω_c` and `x₀₁ > 0`. Let `t₁ > 0` be the first time on the critical line:
`x₁(t₁) + x₂(t₁) = V_c` and `x₁(t) + x₂(t) < V_c` for every `t ∈ [0, t₁)`. Then for every
`δ` with `0 < δ < t₁` there is an extremal lift `(p₀, p)` of `(x, u)` on `[0, t₁ - δ]`: `p₀ ≥ 0`,
`p` solves the adjoint equation (24), `(p₀, p(t)) ≠ 0`, `u` minimizes the Hamiltonian over
`[0, M]` almost everywhere, and the Hamiltonian vanishes almost everywhere.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Theorem 1, and Section 4.2, Theorem 6. -/
public theorem_wanted exists_isExtremalLift_of_isTimeOptimal (P : Params) {x₀ : ℝ × ℝ}
    {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T t₁ δ : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1) (ht₁ : 0 < t₁)
    (hN : tumourVolume (x t₁) = P.Vc) (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc)
    (hδ : 0 < δ) (hδt : δ < t₁) :
    ∃ p₀ p, IsExtremalLift P u x (t₁ - δ) p₀ p

/-- **Singular arcs are not optimal** (Greene, Sanchez-Tapia and Sontag 2020, Theorem 16). Let
`α > 0`, and let `c / a ≤ V_c` and `c / b ≤ V_c` for the coefficients `a`, `b`, `c` of the line
of singular arcs (`lineA`, `lineB`, `lineC`). Let `u` with trajectory `x` be time-optimal from
`x₀` with failure time `T`, where `x₀ ∈ Ω_c` and `x₀₁ > 0`, and let `t₁` be such that
`x₁(t) + x₂(t) < V_c` for every `t ∈ [0, t₁)`. Then `u(t) ∈ {0, M}` for almost every
`t ∈ [0, t₁)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eqs. (37)–(39), (49) and Theorem 14, and
Section 4.4, Theorem 16 and Eqs. (68)–(73). -/
public theorem_wanted bangBang_before_criticalLine (P : Params) (hα : 0 < P.α)
    (hA : lineC P / lineA P ≤ P.Vc) (hB : lineC P / lineB P ≤ P.Vc) {x₀ : ℝ × ℝ}
    {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T t₁ : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1)
    (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc) :
    ∀ᵐ t ∂(volume.restrict (Ico 0 t₁)), u t = 0 ∨ u t = P.M

/-- **Synthesis of the time-optimal dose** (Greene, Sanchez-Tapia and Sontag 2020, Theorem 17).
Assume either `α > 0` with `c / a ≤ V_c` and `c / b ≤ V_c` for the coefficients `a`, `b`, `c`
of the line of singular arcs (`lineA`, `lineB`, `lineC`), or `α = 0` and `ε > 0`. Let `u` with
trajectory `x` be time-optimal from `x₀` with failure time `T`, where `x₀ ∈ Ω_c` and `x₀₁ > 0`.
Then `u` has the switching structure `(YX)ⁿ u_p Y` on `[0, T]`: maximal-dose (`Y`) and
treatment-free (`X`) arcs alternate, then the boundary control `u_p` holds the tumour at `V_c`,
then a final maximal-dose arc, any of these arcs possibly absent.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 5, Theorem 17 and Eq. (74). -/
public theorem_wanted hasSwitchingStructure_of_isTimeOptimal (P : Params)
    (hP : (0 < P.α ∧ lineC P / lineA P ≤ P.Vc ∧ lineC P / lineB P ≤ P.Vc) ∨
      (P.α = 0 ∧ 0 < P.ε))
    {x₀ : ℝ × ℝ} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ} (hopt : IsTimeOptimal P x₀ u x T)
    (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1) :
    HasSwitchingStructure P u x T

end WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted
