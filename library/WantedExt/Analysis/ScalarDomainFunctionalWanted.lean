/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
public import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

/-!
# Scalar domain functional with a free boundary term
-/

@[expose] public section

namespace WantedExt.Analysis.ScalarDomainFunctionalWanted

open MeasureTheory Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis (HasBoundaryOfClass)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (surfaceMeasure)

/-- **Scalar domain functional with a free boundary term.** Let $n\ge 2$ and let
$\Omega\subset\mathbb R^n$ be a nonempty, connected, bounded open domain with smooth
boundary. Let $\Sigma\subseteq\partial\Omega$ carry prescribed
values $g$, and let $\Gamma=\partial\Omega\setminus\Sigma$ be relatively open in
$\partial\Omega$. Suppose the real integrands $L(x,z,p)$ and
$M(x,z)$ are smooth on $\overline\Omega\times\mathbb R\times\mathbb R^n$ and
$\overline\Gamma\times\mathbb R$, respectively. The functional on smooth real fields
up to $\overline\Omega$ satisfying $u=g$ on $\Sigma$ is defined by
$\Phi[u]=\int_\Omega L(x,u(x),\nabla u(x))\,dx+
\int_\Gamma M(x,u(x))\,dS(x)$.
Here $dx$ is coordinate Lebesgue volume and $dS$ is normalized
$(n-1)$-dimensional Hausdorff measure on $\partial\Omega$.

Source: Victor Ivrii, [*Partial Differential Equations*]
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=320),
University of Toronto APM346, snapshot of 7 June 2021,
§10.3.1, (10.3.1)–(10.3.3), pp. 306–307, and
§10.4.1, (10.4.1)–(10.4.4), p. 310. -/
def_wanted scalarDomainFunctional
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : Set (E n)) (hΩ : Bornology.IsBounded Ω) (hconnected : IsConnected Ω)
    (hboundary : ∀ k : ℕ, HasBoundaryOfClass k Ω)
    (S : Set (E n)) (hS : S ⊆ frontier Ω)
    (hfree : IsOpen {x : frontier Ω | (x : E n) ∉ S})
    (g : E n → ℝ) (L : E n → ℝ → E n → ℝ) (M : E n → ℝ → ℝ)
    (hL : ContDiffOn ℝ ∞ (fun q : E n × (ℝ × E n) => L q.1 q.2.1 q.2.2)
      (closure Ω ×ˢ (univ ×ˢ univ)))
    (hM : ContDiffOn ℝ ∞ (fun q : E n × ℝ => M q.1 q.2)
      (closure (frontier Ω \ S) ×ˢ univ)) :
    let e := WithLp.equiv 2 (Fin n → ℝ)
    let Γ := frontier Ω \ S
    {Φ : {u : E n → ℝ // ContDiffOn ℝ ∞ u (closure Ω) ∧ EqOn u g S} → ℝ //
      ∀ u, Φ u =
        (∫ x in Ω, L x (u.val x)
          (e.symm (MathlibExt.Probability.FokkerPlanck.grad
            (fun y => u.val (e.symm y)) (e x)))
          ∂(Measure.map e.symm (volume : Measure (Fin n → ℝ)))) +
        ∫ x in Γ, M x (u.val x) ∂(surfaceMeasure Ω)}

end WantedExt.Analysis.ScalarDomainFunctionalWanted
