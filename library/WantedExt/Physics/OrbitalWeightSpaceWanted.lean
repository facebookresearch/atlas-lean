/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis
public import MathlibExt.Analysis.Calculus.HigherPartials
public import WantedExt.Analysis.BochnerRieszCriticalExponent3DWanted

open MeasureTheory
open MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted
open Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis
open MetaMathlibExt

namespace WantedExt.Physics.OrbitalWeightSpaceWanted

/-- **Orbital weight spaces of polynomial Gaussians.** In units $\hbar = 1$, let $\mathcal{D}$
be the space of complex wave functions on $\mathbb{R}^3$ of the form $P(x) e^{-|x|^2/2}$ with
$P$ a complex polynomial, with the $L^2$ norm $\lVert\psi\rVert_2 =
(\int_{\mathbb{R}^3} |\psi(x)|^2\,dx)^{1/2}$. Write $p_j = -i\partial_{x_j}$ for the momentum
components, $L = x \times p$ for orbital angular momentum, $L^2 = L_1^2 + L_2^2 + L_3^2$ for its
square, and $L_{\pm} = L_1 \pm iL_2$ for the raising and lowering combinations. The third
component is $L_3 = -i(x_1\partial_{x_2} - x_2\partial_{x_1})$, with $L_1$ and $L_2$ obtained by
cycling the indices. For $\ell \ge 0$ and $m \in \mathbb{Z}$, the joint weight space
$\mathcal{H}_{\ell,m}$ consists of the $\psi \in \mathcal{D}$ satisfying
$L^2\psi = \ell(\ell+1)\psi$ and $L_3\psi = m\psi$, with the operators applied to the displayed
smooth representatives rather than to arbitrary $L^2$ functions. The combinations $L_{\pm}$ are
recorded here as notation; the weight space itself is defined using only $L^2$ and $L_3$.

Sources: Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate
Studies in Mathematics 157, §8.1, p. 208 (momentum convention) and §8.2, pp. 210–211,
https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=223; the pinned Physlib
orbital-component definition
(https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/AngularMomentum.lean#L76)
and raising/lowering combinations
(https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/AngularMomentum/DimThree.lean#L239). -/
public def_wanted orbitalWeightSpace (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (m : ℤ) :
  { V : Submodule ℂ (Lp ℂ 2 (volume : Measure R3)) //
    let env : R3 → ℝ :=
      contractedCartesianGaussian 0 0 0 (fun _ : Fin 1 => (1 / 2 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) 0;
    let toR3 : (Fin 3 → ℝ) → R3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm;
    let cpartial : (R3 → ℂ) → Fin 3 → R3 → ℂ := fun f j r =>
      ((partialDeriv (fun x : Fin 3 → ℝ => (f (toR3 x)).re) j ⇑r : ℝ) : ℂ) +
        Complex.I * ((partialDeriv (fun x : Fin 3 → ℝ => (f (toR3 x)).im) j ⇑r : ℝ) : ℂ);
    let bareL : Fin 3 → (R3 → ℂ) → R3 → ℂ := fun i g r =>
      -Complex.I * ((((r (i + 1) : ℝ)) : ℂ) * cpartial g (i + 2) r -
        (((r (i + 2) : ℝ)) : ℂ) * cpartial g (i + 1) r);
    ∃ (D : Submodule ℂ (Lp ℂ 2 (volume : Measure R3)))
      (rep : MvPolynomial (Fin 3) ℂ → Schwartz3)
      (L1 L2 L3 L2sq : Module.End ℂ (Lp ℂ 2 (volume : Measure R3))),
      (∀ P r, rep P r =
        MvPolynomial.eval (fun i => ((r i : ℝ) : ℂ)) P * ((env r : ℝ) : ℂ)) ∧
      (∀ ψ, ψ ∈ D ↔
        ∃ P, ∃ _h : MemLp ⇑(rep P) 2 (volume : Measure R3),
          ψ = _h.toLp ⇑(rep P)) ∧
      (∀ P, ∀ h : MemLp ⇑(rep P) 2 (volume : Measure R3),
        ∃ h1 : MemLp (bareL 0 ⇑(rep P)) 2 (volume : Measure R3),
          L1 (h.toLp ⇑(rep P)) = h1.toLp (bareL 0 ⇑(rep P))) ∧
      (∀ P, ∀ h : MemLp ⇑(rep P) 2 (volume : Measure R3),
        ∃ h2 : MemLp (bareL 1 ⇑(rep P)) 2 (volume : Measure R3),
          L2 (h.toLp ⇑(rep P)) = h2.toLp (bareL 1 ⇑(rep P))) ∧
      (∀ P, ∀ h : MemLp ⇑(rep P) 2 (volume : Measure R3),
        ∃ h3 : MemLp (bareL 2 ⇑(rep P)) 2 (volume : Measure R3),
          L3 (h.toLp ⇑(rep P)) = h3.toLp (bareL 2 ⇑(rep P))) ∧
      L2sq = L1 * L1 + L2 * L2 + L3 * L3 ∧
      V = D ⊓ Module.End.eigenspace L2sq ((ℓ * (ℓ + 1) : ℝ) : ℂ) ⊓
        Module.End.eigenspace L3 ((m : ℤ) : ℂ) }

end WantedExt.Physics.OrbitalWeightSpaceWanted
