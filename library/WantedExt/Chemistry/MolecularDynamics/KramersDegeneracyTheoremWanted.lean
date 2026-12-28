/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.TimeReversal
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Kramers' degeneracy theorem for odd-electron molecular systems

If a self-adjoint Hamiltonian commutes with an antiunitary time-reversal operator $\Theta$ with
$\Theta^2 = -I$, then $\psi$ and $\Theta\psi$ are orthogonal eigenvectors for the same
eigenvalue, and every eigenspace has even or infinite dimension. For $N$ electrons, time reversal
satisfies $\Theta^2 = (-1)^N$, so for an odd number of electrons every eigenspace of a
time-reversal-invariant electronic Hamiltonian on antisymmetric wavefunctions has even or
infinite dimension.

## Conventions

* The inner product is conjugate-linear in its first argument. An antiunitary operator is a
  bijective conjugate-linear isometry of the Hilbert space onto itself; it then satisfies
  $\langle \Theta\psi, \Theta\varphi \rangle = \langle \varphi, \psi \rangle$.
* Multiplicities are complex dimensions of eigenspaces; even or infinite dimension is stated as:
  if the eigenspace is finite-dimensional, its dimension is even.
* Spin label $0$ is spin up.

## References

* M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem in nonrelativistic QED*, Letters
  in Mathematical Physics 89 (2009), 21–31, §2.2, Proposition 2.2 and its proof; numbers from
  arXiv:0809.4471v1; https://doi.org/10.1007/s11005-009-0313-8.
* M. J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20 (1952),
  65–71, abstract, read through OpenAlex; https://doi.org/10.1119/1.1933118.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory
open scoped InnerProductSpace

/-- **Kramers' theorem, abstract form.** Let $\Theta$ be an antiunitary operator on a complex
Hilbert space with $\Theta^2 = -I$, and let $H$ be a self-adjoint operator whose domain $\Theta$
maps onto itself, with $H\Theta\psi = \Theta H\psi$ for $\psi$ in the domain. Then

1. $\langle \psi, \Theta\psi \rangle = 0$ and $\|\Theta\psi\| = \|\psi\|$ for every $\psi$;
2. if $H\psi = E\psi$ with $\psi \ne 0$, then $\Theta\psi$ is an eigenvector for the same $E$,
   and $\psi$, $\Theta\psi$ are linearly independent;
3. every eigenspace $\ker(H - E)$ is mapped into itself by $\Theta$, and its complex dimension is
   even or infinite.

Source: M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem in nonrelativistic QED*,
Letters in Mathematical Physics 89 (2009), 21–31, §2.2, Proposition 2.2 and its proof, which
give items 1 and 2 and the double degeneracy of every eigenvalue; numbers from
arXiv:0809.4471v1; https://doi.org/10.1007/s11005-009-0313-8. The cited sources do not state
that finite multiplicities are even; it is part of the statement to prove. -/
public theorem_wanted kramers_degeneracy {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (Θ : 𝓗 ≃ₗᵢ⋆[ℂ] 𝓗)
    (hΘ2 : ∀ ψ, Θ (Θ ψ) = -ψ) (H : 𝓗 →ₗ.[ℂ] 𝓗) (hH : IsSelfAdjoint H)
    (hdom : Θ '' (H.domain : Set 𝓗) = (H.domain : Set 𝓗))
    (hcomm : ∀ (ψ : H.domain) (hΘψ : Θ ψ ∈ H.domain), H ⟨Θ ψ, hΘψ⟩ = Θ (H ψ)) :
    (∀ ψ : 𝓗, ⟪ψ, Θ ψ⟫_ℂ = 0 ∧ ‖Θ ψ‖ = ‖ψ‖) ∧
    (∀ (E : ℝ) (ψ : H.domain), (ψ : 𝓗) ≠ 0 → H ψ = (E : ℂ) • (ψ : 𝓗) →
      ∃ hΘψ : Θ ψ ∈ H.domain, H ⟨Θ ψ, hΘψ⟩ = (E : ℂ) • Θ ψ ∧
        LinearIndependent ℂ ![(ψ : 𝓗), Θ ψ]) ∧
    ∀ E : ℝ,
      (∀ ψ : H.domain, ψ ∈ relEigenspace H ⊤ E →
        ∃ hΘψ : Θ ψ ∈ H.domain, (⟨Θ ψ, hΘψ⟩ : H.domain) ∈ relEigenspace H ⊤ E) ∧
      (FiniteDimensional ℂ (relEigenspace H ⊤ E) →
        Even (Module.finrank ℂ (relEigenspace H ⊤ E)))

/-- **Kramers' theorem for $N$ electrons.** On
$L^2\big((\mathbb R^3 \times \{\uparrow, \downarrow\})^N\big)$ there is an antiunitary operator
$\Theta$, equal almost everywhere to the time reversal
$(\Theta\psi)(x; s) = (\mathrm i\sigma_y)^{\otimes N} \overline{\psi(x; s)}$, such that
$\Theta^2 = (-1)^N I$, $\Theta$ maps antisymmetric wavefunctions to antisymmetric ones, and
$\Theta$ maps the domain of the clamped-nuclei Hamiltonian $H$ of nuclei with charges $Z$ at
positions $R$ (the identity on spin) onto itself and commutes with $H$ there. If $N$ is odd,
then for every self-adjoint operator $H$ whose domain $\Theta$ maps onto itself and that commutes
with $\Theta$ (the Coulomb Hamiltonian, or one with time-reversal-invariant spin terms), each
eigenspace of $H$ within the antisymmetric subspace has even or infinite dimension.

Source: M. J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20 (1952),
65–71, abstract, read through OpenAlex, which states that energy levels of systems with an odd
number of electrons stay at least doubly degenerate in any purely electric field;
https://doi.org/10.1119/1.1933118. M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem
in nonrelativistic QED*, Letters in Mathematical Physics 89 (2009), 21–31, §2.2,
Proposition 2.2, the abstract form used; numbers from arXiv:0809.4471v1;
https://doi.org/10.1007/s11005-009-0313-8. The cited sources do not state the explicit form of
$\Theta$ or that finite multiplicities are even; they are part of the statement to prove. -/
public theorem_wanted kramers_degeneracy_odd_electron (N K : ℕ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (W : Submodule ℂ (Lp ℂ 2 (spinMeasure N)))
    (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetricSpinWave ψ) :
    ∃ Θ : Lp ℂ 2 (spinMeasure N) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (spinMeasure N),
      (∀ ψ, ⇑(Θ ψ) =ᵐ[spinMeasure N] timeReversalPointwise ⇑ψ) ∧
      (∀ ψ, Θ (Θ ψ) = ((-1 : ℂ) ^ N) • ψ) ∧
      (∀ ψ, ψ ∈ W → Θ ψ ∈ W) ∧
      (∀ H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N),
        IsSpinSchrodingerOperator (electronicPotential Z R) H →
          Θ '' (H.domain : Set (Lp ℂ 2 (spinMeasure N))) = H.domain ∧
          ∀ (ψ : H.domain) (hΘψ : Θ ψ ∈ H.domain), H ⟨Θ ψ, hΘψ⟩ = Θ (H ψ)) ∧
      (Odd N → ∀ H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N),
        IsSelfAdjoint H →
        Θ '' (H.domain : Set (Lp ℂ 2 (spinMeasure N))) = H.domain →
        (∀ (ψ : H.domain) (hΘψ : Θ ψ ∈ H.domain), H ⟨Θ ψ, hΘψ⟩ = Θ (H ψ)) →
        ∀ E : ℝ, FiniteDimensional ℂ (relEigenspace H W E) →
          Even (Module.finrank ℂ (relEigenspace H W E)))

end WantedExt.Chemistry.MolecularDynamics
