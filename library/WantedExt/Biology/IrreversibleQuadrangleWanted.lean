/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexBalancedGLV
public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import MathlibExt.Topology.Inside
public import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Dynamics.PoincareBendixson

/-!
# Oscillations in the irreversible quadrangle

The Poincaré–Bendixson theorem is a proof prerequisite, not an assumption on the field
outside the positive quadrant.
-/

@[expose] public section

namespace WantedExt.Biology.IrreversibleQuadrangle

open Filter Set Topology
open Domains.Biology.Dynamics.ComplexBalancedGLV (EGraph)
open MathlibExt.Analysis.ODE.PlanarFlowStability
open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open MathlibExt.Biology.Dynamics.PlanarStability (IsCharRoot)
open WantedExt.Biology.WilsonCowanStabilityWanted (jacobian)

/-- **Limit cycles and Dulac stability of the irreversible quadrangle.** Boros and Hofbauer
consider finite planar mass-action networks with distinct real complexes, no self-loops,
positive rates and reaction vectors spanning the plane. An edge from $(a,b)$ to $(c,d)$ contributes
$\kappa x^a y^b (c-a,d-b)$ on the open positive quadrant. They report that at deficiency zero
there are no nonconstant periodic orbits there, and under weak reversibility there is a globally
asymptotically stable positive equilibrium.

The target for the directed cycle through four such complexes is their deficiency-one case:
the cycle is weakly reversible and has deficiency one. At any positive rates all positive initial
states have positive global forward solutions, which eventually stay in a common compact subset
of the quadrant. The unique positive equilibrium has positive Jacobian determinant. Negative
trace gives local asymptotic stability; positive trace gives a repellor. At zero trace the
Jacobian has purely imaginary eigenvalues. Local asymptotic stability means global asymptotic
stability on some neighborhood of the equilibrium. Repulsion means local asymptotic stability
in reversed time.

If neither coordinate sequence $u$ has $u_i < u_{i+3} < u_{i+1} < u_{i+2}$ for any cyclic index
$i$, the equilibrium is globally asymptotically stable and there is no nonconstant periodic orbit.
For $(0,1),(1,0),(1,2),(0,3)$ some positive rates give a repellor inside a stable limit cycle;
for $(0,1),(0,0),(1,2),(1,5)$ some give at least three limit cycles. A limit cycle is an isolated
nonconstant periodic orbit, counted by its image; stability is Lyapunov stability of that image.
The citation to §3.1 is for the first example.

Source: [B. Boros and J. Hofbauer, *Oscillations in planar deficiency-one mass-action systems*
(§2, Definitions 1–4 and Theorems 1–3; §§3.1–3.3,
Proposition 1)][boros2024oscillations] (not read; unverified). -/
theorem_wanted irreversible_quadrangle :
    let D : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
    let xy := finTwoArrowEquiv ℝ
    let planar (F : (Fin 2 → ℝ) → Fin 2 → ℝ) := xy ∘ F ∘ xy.symm
    let forward (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ → ℝ × ℝ) :=
      IsIntegralCurveOn z (fun _ => f) (Ici 0) ∧ MapsTo z (Ici 0) D
    let permanent (f : ℝ × ℝ → ℝ × ℝ) :=
      (∀ q ∈ D, ∃ z, z 0 = q ∧ forward f z) ∧
      ∃ K ⊆ D, IsCompact K ∧ ∀ z, forward f z → ∀ᶠ t in atTop, z t ∈ K
    let sink (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :=
      ∃ U ∈ 𝓝 p, U ⊆ D ∧ IsGloballyAsymptoticallyStable f U p
    let cycle (f : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) :=
      (∃ γ, IsPeriodicOrbit f D γ ∧ range γ = C) ∧
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C ⊆ U ∧
        ∀ γ, IsPeriodicOrbit f D γ → range γ ⊆ U → range γ = C
    let stableCycle (f : ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)) :=
      cycle f C ∧ ∀ V : Set (ℝ × ℝ), IsOpen V → C ⊆ V →
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C ⊆ U ∧ ∀ z, forward f z → z 0 ∈ U → MapsTo z (Ici 0) V
    let ordered (u : Fin 4 → ℝ) :=
      ∃ i, u i < u (i + 3) ∧ u (i + 3) < u (i + 1) ∧ u (i + 1) < u (i + 2)
    let exampleNet (v : Fin 4 → Fin 2 → ℕ) : ReactionNetwork (Fin 2) (Fin 4) :=
      ⟨v, fun i => v (i + 1)⟩
    (∀ (m : ℕ) (G : EGraph 2 (Fin m)), G.network.stoichiometricSubspace = ⊤ →
      G.deficiency = 0 → ∀ k : G.edges → ℝ, (∀ r, 0 < k r) →
        let f := planar (G.network.massActionField k)
        (¬ ∃ γ, IsPeriodicOrbit f D γ) ∧
        (G.network.IsWeaklyReversible → ∃ p, IsGloballyAsymptoticallyStable f D p)) ∧
    (∀ G : EGraph 2 (Fin 4), G.edges = {(0, 1), (1, 2), (2, 3), (3, 0)} →
      G.network.stoichiometricSubspace = ⊤ →
      G.network.IsWeaklyReversible ∧ G.deficiency = 1 ∧ ∀ k : G.edges → ℝ, (∀ r, 0 < k r) →
        let F := G.network.massActionField k
        let f := planar F
        permanent f ∧ ∃ p ∈ D, f p = 0 ∧ (∀ q ∈ D, f q = 0 → q = p) ∧
          let J := jacobian F (xy.symm p)
          0 < J.det ∧ (J.trace < 0 → sink f p) ∧
          (0 < J.trace → sink (-f) p) ∧
          (J.trace = 0 → ∀ z, IsCharRoot J.trace J.det z → z.re = 0 ∧ z.im ≠ 0) ∧
          ((∀ s, ¬ ordered (fun i => G.vertex i s)) →
            (¬ ∃ γ, IsPeriodicOrbit f D γ) ∧ IsGloballyAsymptoticallyStable f D p)) ∧
    (let N := exampleNet ![![0, 1], ![1, 0], ![1, 2], ![0, 3]]
     N.IsWeaklyReversible ∧ ∃ k : Fin 4 → ℝ, (∀ r, 0 < k r) ∧
       let f := planar (N.massActionField k)
       ∃ p C, sink (-f) p ∧ stableCycle f C ∧ p ∈ C.inside) ∧
    (let N := exampleNet ![![0, 1], ![0, 0], ![1, 2], ![1, 5]]
     N.IsWeaklyReversible ∧ ∃ k : Fin 4 → ℝ, (∀ r, 0 < k r) ∧
       ∃ C : Fin 3 → Set (ℝ × ℝ), Function.Injective C ∧
         ∀ i, cycle (planar (N.massActionField k)) (C i))

end WantedExt.Biology.IrreversibleQuadrangle
