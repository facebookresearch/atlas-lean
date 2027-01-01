/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.NetworkRobustness
public import MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
public import WantedExt.Biology.HamiltonJacobiNoiseFilteringWanted

/-!
# Mean-square robustness and evolvability of a stochastic gene network

The stochastic criteria concern solutions of the linear Itô equation. The actual
finite-horizon energy gain and the best level certified by a quadratic weight are
distinct optimisation problems.
-/

public section

namespace GeneRegulatoryNetwork.Robustness

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open WantedExt.Biology.HamiltonJacobiNoiseFilteringWanted
open MathlibExt.LinearAlgebra.Matrix.ConjugateGradient (condNum)

/-- **Linear Itô model for a fluctuating gene network.** For a real drift matrix $A$,
fluctuations $D_l$, input matrix $B$ and driving processes $w_l$, the state $x$ starts
almost surely at $x_0$ and solves

$$dx = (Ax+Bv)\,dt + \sum_{l=1}^L D_l x\,dw_l.$$

The state and stimulus are jointly measurable, adapted and square integrable in time and
probability on finite intervals. The state has almost surely continuous paths. The drift is
integrable on each such interval and the diffusion coordinates are Itô-approximable. The
integral equation holds almost surely at each time. The noise law is specified separately.

Source: [B.-S. Chen and Y.-P. Lin, *On the interplay between the evolvability and network
robustness in an evolutionary biological network: a systems biology approach*
(Eqs. 4–7 and 12–13) (not read; unverified)][chenLin2011evolvability]. -/
def IsNetworkSolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n m L : ℕ}
    (μ : Measure Ω) (F : Filtration ℝ≥0 mΩ) (w : Fin L → ℝ≥0 → Ω → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : State n)
    (x : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → State m) : Prop :=
  (∀ᵐ ω ∂μ, x 0 ω = x₀) ∧
    IsErrorSolution μ F w (fun _ y => A.toEuclideanLin y) (fun _ _ => B)
      (fun _ y => Matrix.of fun i l => (D l).toEuclideanLin y i) x v

/-- **Matrix inequality criteria for network robustness and evolvability.** On a filtered
probability space let the drivers be independent standard Brownian motions adapted to the
filtration, with joint increments independent of the past. Consider all solutions of the
linear network equation with deterministic initial state, drift $A$, fluctuations $D_l$
and stimulus matrix $B$. All norms are Euclidean.

For each positive definite symmetric $P$, if its quadratic drift $Q$ is negative semidefinite,
then without stimuli the expected quadratic storage is non-increasing and the mean square
of the state is at most $\kappa(P)\|x_0\|^2$ at every time. Here $\kappa$ is the ratio of
largest to smallest eigenvalue (zero in dimension zero). Strict negative definiteness also
gives mean-square convergence to zero; the non-strict condition alone does not assert this.

A joint certificate at $ρ>0$ gives the strict drift criterion and, on every finite horizon,
bounds expected terminal storage plus expected state energy by initial storage plus $ρ$
times expected input energy. Energy is the time integral of the squared norm. From zero
initial state the least nonnegative bound on the energy ratio over all stimuli is at most
$ρ$. This formulation includes inputs of zero energy without dividing by zero.

If the positive certified levels are nonempty and $B$ is nonzero, they have a minimum over
all positive definite weights. Only this last assertion excludes $B=0$. The block criterion
for the same feasible pairs is `isJointCertificate_iff_block`.

Source: [B.-S. Chen and Y.-P. Lin, *On the interplay between the evolvability and network
robustness in an evolutionary biological network: a systems biology approach*
(Eqs. 4–7, 12–13, 20–21 and Propositions 1–3) (not read; unverified)][chenLin2011evolvability]. -/
theorem_wanted networkRobustness_and_evolvability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {n m L : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℝ≥0 mΩ)
    (w : Fin L → ℝ≥0 → Ω → ℝ) (hw : ∀ l, IsBrownianReal (w l) μ)
    (hadapted : ∀ l, Adapted F (w l))
    (hind : iIndepFun (fun l ω t => w l t ω) μ)
    (hincr : ∀ s t, s ≤ t → Indep (F s)
      (MeasurableSpace.comap (fun ω l => w l t ω - w l s ω) inferInstance) μ)
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    let solves := IsNetworkSolution μ F w A D B
    let energy := fun {d : ℕ} (y : ℝ≥0 → Ω → State d) => meanEnergy μ (fun t ω => ‖y t ω‖ ^ 2)
    let levels := fun T => {g : ℝ | 0 ≤ g ∧ ∀ x v, solves 0 x v →
      energy x T ≤ ENNReal.ofReal g * energy v T}
    let certified := {ρ : ℝ | ∃ P, IsJointCertificate A D B P ρ}
    (∀ (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef), (-lyapunovDrift A D P).PosSemidef →
      ∀ x₀ x, solves x₀ x 0 →
        Antitone (fun t => ∫⁻ ω, ENNReal.ofReal (errorPenalty P (x t ω)) ∂μ) ∧
        (∀ t, (∫⁻ ω, ENNReal.ofReal (‖x t ω‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (condNum hP * ‖x₀‖ ^ 2)) ∧
        ((-lyapunovDrift A D P).PosDef →
          Tendsto (fun t => ∫⁻ ω, ENNReal.ofReal (‖x t ω‖ ^ 2) ∂μ) atTop (𝓝 0))) ∧
    (∀ P ρ, IsJointCertificate A D B P ρ →
      (-lyapunovDrift A D P).PosDef ∧
      (∀ x₀ x v, solves x₀ x v → ∀ T,
        (∫⁻ ω, ENNReal.ofReal (errorPenalty P (x T ω)) ∂μ) + energy x T ≤
          ENNReal.ofReal (errorPenalty P x₀) + ENNReal.ofReal ρ * energy v T) ∧
      (∀ T, ∃ g, IsLeast (levels T) g ∧ g ≤ ρ)) ∧
    (B ≠ 0 → certified.Nonempty → ∃ ρ₀, IsLeast certified ρ₀)

end GeneRegulatoryNetwork.Robustness
