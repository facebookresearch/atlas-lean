/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Threshold for the SEQIR model with precautions and lockdown

Only the exposed compartment transmits. The infected block for the next-generation
calculation is ordered as exposed, quarantined, hospitalized. To describe both sides
of the crossing, continue the equilibrium formulas to real compartment sizes and vary
recruitment, keeping all rates fixed. This makes both equilibrium branches affine.
-/

open Filter Set Topology MathlibExt.Biology.Epidemiology.NextGenerationMatrix

namespace WantedExt.Biology.Epidemiology.SEQIRLockdown

/-- **Basic reproduction number and endemic equilibrium of the SEQIR model.**
The roadmap attributes the following claim to Mandal et al. Take positive recruitment $A$,
transmission $β$, transfer rates $b_1,b_2,α,c,σ,η$ and natural mortality $d$, with disease
mortality $δ ≥ 0$, lockdown removal rate $u ≥ 0$ and precaution fractions $ρ_1,ρ_2 ∈ (0,1)$.
Write $k=β(1-ρ_1)(1-ρ_2)$, $K=b_2+α+σ+d$, $m=b_1+c+d$, $L=η+d+δ$ and
$D=b_2(c+d)+(α+σ+d)m$. In the order $S,E,Q,I,R$ the rates of change are
$A-kSE+b_1Q-(d+u)S$, $kSE-KE$, $b_2E-mQ$, $αE+cQ-LI$ and $ηI+σE-dR+uS$.

The disease-free state is $(A/(d+u),0,0,0,uA/(d(d+u)))$. The next-generation spectral
radius $R_0=kA/((d+u)K)$ decreases strictly in each precaution fraction and in $u$;
it equals one exactly at $u=kA/K-d$ (which need not be nonnegative). An equilibrium
with $E>0$ exists exactly for $R_0>1$ and is then unique. Its coordinates are $S=K/k$,
$E=m(kA-(d+u)K)/(kD)$, $Q=b_2E/m$, $I=(αE+cQ)/L$ and $R=(ηI+σE+uS)/d$.

The disease-free state is locally asymptotically stable below one and unstable above.
At one the branches meet transversely: the exposed coordinate on the second branch
has positive slope in recruitment. Near the crossing that branch is unstable below
and locally asymptotically stable above. Stability in real state space means Lyapunov
stability on finite solution segments; local attraction includes forward existence
and convergence from every sufficiently close initial point. No stability verdict
at equality is part of the claim.

Source: [M. Mandal et al., *A model based study on the dynamics of COVID-19: Prediction
and control* (§§2, 3.2–3.4, system (1), Eq. (3), Theorems 3.2 and 3.3)][mandal2020model]
(not read; unverified). -/
theorem_wanted reproductionNumber_and_endemicEquilibrium
    (A β ρ₁ ρ₂ b₁ b₂ α c σ η d δ u : ℝ)
    (hA : 0 < A) (hβ : 0 < β) (hρ₁ : ρ₁ ∈ Ioo 0 1) (hρ₂ : ρ₂ ∈ Ioo 0 1)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hα : 0 < α) (hc : 0 < c) (hσ : 0 < σ)
    (hη : 0 < η) (hd : 0 < d) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    let k := β * (1 - ρ₁) * (1 - ρ₂)
    let K := b₂ + α + σ + d
    let m := b₁ + c + d
    let L := η + d + δ
    let D := b₂ * (c + d) + (α + σ + d) * m
    let V : Matrix (Fin 3) (Fin 3) ℝ := !![K, 0, 0; -b₂, m, 0; -α, -c, L]
    let number (r s v : ℝ) :=
      let F : Matrix (Fin 3) (Fin 3) ℝ :=
        !![β * (1 - r) * (1 - s) * (A / (d + v)), 0, 0; 0, 0, 0; 0, 0, 0]
      R0 F V
    let R₀ := number ρ₁ ρ₂ u
    let field (a : ℝ) (x : Fin 5 → ℝ) :=
      ![a - k * x 0 * x 1 + b₁ * x 2 - d * x 0 - u * x 0,
        k * x 0 * x 1 - K * x 1, b₂ * x 1 - m * x 2,
        α * x 1 + c * x 2 - L * x 3, η * x 3 + σ * x 1 - d * x 4 + u * x 0]
    let free (a : ℝ) := ![a / (d + u), 0, 0, 0, u * a / (d * (d + u))]
    let branch (a : ℝ) :=
      let S := K / k
      let E := m * (k * a - (d + u) * K) / (k * D)
      let Q := b₂ * E / m
      let I := (α * E + c * Q) / L
      ![S, E, Q, I, (η * I + σ * E + u * S) / d]
    let stable (a : ℝ) (z : Fin 5 → ℝ) :=
      ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ x : ℝ → Fin 5 → ℝ,
        IsIntegralCurveOn x (fun _ => field a) (Icc 0 T) → dist (x 0) z < r → dist (x T) z < ε
    let las (a : ℝ) (z : Fin 5 → ℝ) :=
      stable a z ∧ ∃ r > (0 : ℝ), ∀ y, dist y z < r →
        (∃ x, x 0 = y ∧ IsIntegralCurveOn x (fun _ => field a) (Ici 0)) ∧
        ∀ x, x 0 = y → IsIntegralCurveOn x (fun _ => field a) (Ici 0) → Tendsto x atTop (𝓝 z)
    let critical := (d + u) * K / k
    R₀ = k * A / ((d + u) * K) ∧
    StrictAntiOn (fun r => number r ρ₂ u) (Ioo 0 1) ∧
    StrictAntiOn (fun s => number ρ₁ s u) (Ioo 0 1) ∧
    StrictAntiOn (number ρ₁ ρ₂) (Ici 0) ∧
    (R₀ = 1 ↔ u = k * A / K - d) ∧
    (∀ x, field A x = 0 ∧ x 1 = 0 ↔ x = free A) ∧
    (∀ x, field A x = 0 ∧ 0 < x 1 ↔ 1 < R₀ ∧ x = branch A) ∧
    (R₀ < 1 → las A (free A)) ∧ (1 < R₀ → ¬stable A (free A)) ∧
    branch critical = free critical ∧
    (∃ slope > (0 : ℝ), HasDerivAt (fun a => branch a 1) slope critical) ∧
    ∃ r > (0 : ℝ), ∀ a ∈ Ioo (critical - r) (critical + r),
      0 < a ∧ field a (branch a) = 0 ∧
      (a < critical → ¬stable a (branch a)) ∧ (critical < a → las a (branch a))

end WantedExt.Biology.Epidemiology.SEQIRLockdown
