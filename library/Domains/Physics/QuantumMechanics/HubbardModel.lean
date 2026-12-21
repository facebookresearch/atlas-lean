/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Hubbard model

Operators of the Hubbard model of electrons on a finite set of sites, written with annihilation
operators $c_{x\sigma}$ on a complex Hilbert space: occupation numbers, the total number of
electrons, the Hubbard Hamiltonian and the square of the total spin.

## Conventions

* Spin label $0$ is spin up and $1$ is spin down; $c^\dagger$ is the Hilbert-space adjoint.
* The hopping amplitudes $t_{xy}$ are real, and the hopping term carries no minus sign.
* Nothing here assumes that the $c_{x\sigma}$ satisfy the canonical anticommutation relations.

## References

* H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal of
  Physics: Condensed Matter 10 (1998), 4353–4378, §2.1, Eqs. (2.3)–(2.5), and §2.2,
  Eqs. (2.6)–(2.8); numbers from arXiv:cond-mat/9512169v4;
  https://doi.org/10.1088/0953-8984/10/20/004.
-/

@[expose] public section

noncomputable section

namespace Domains.Physics.QuantumMechanics.HubbardModel

variable {V : Type*} [Fintype V]
variable {𝓕 : Type*} [NormedAddCommGroup 𝓕] [InnerProductSpace ℂ 𝓕] [CompleteSpace 𝓕]

/-- The occupation number $n_{x\sigma} = c^\dagger_{x\sigma} c_{x\sigma}$ of site $x$ and spin
$\sigma$.

Source: H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal
of Physics: Condensed Matter 10 (1998), 4353–4378, §2.1, the number operator defined before
Eq. (2.1); numbers from arXiv:cond-mat/9512169v4;
https://doi.org/10.1088/0953-8984/10/20/004. -/
def siteOccupation (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) (x : V) (σ : Fin 2) : 𝓕 →L[ℂ] 𝓕 :=
  ContinuousLinearMap.adjoint (c x σ) * c x σ

/-- The total number of electrons $\hat N = \sum_{x} \sum_{\sigma} n_{x\sigma}$.

Source: H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal
of Physics: Condensed Matter 10 (1998), 4353–4378, §2.2, Eq. (2.6); numbers from
arXiv:cond-mat/9512169v4; https://doi.org/10.1088/0953-8984/10/20/004. -/
def totalParticleNumber (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) : 𝓕 →L[ℂ] 𝓕 :=
  ∑ x, ∑ σ, siteOccupation c x σ

/-- The Hubbard Hamiltonian
$H = \sum_{\sigma} \sum_{x, y} t_{xy}\, c^\dagger_{x\sigma} c_{y\sigma} +
U \sum_{x} n_{x\uparrow} n_{x\downarrow}$ with real hopping amplitudes $t_{xy}$ and on-site
interaction $U$.

Source: H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal
of Physics: Condensed Matter 10 (1998), 4353–4378, §2.1, Eqs. (2.3)–(2.5), with the same $U$ on
every site; numbers from arXiv:cond-mat/9512169v4;
https://doi.org/10.1088/0953-8984/10/20/004. -/
def hubbardHamiltonian (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) (t : Matrix V V ℝ) (U : ℝ) :
    𝓕 →L[ℂ] 𝓕 :=
  (∑ σ, ∑ x, ∑ y, (t x y : ℂ) • (ContinuousLinearMap.adjoint (c x σ) * c y σ)) +
    (U : ℂ) • ∑ x, siteOccupation c x 0 * siteOccupation c x 1

/-- The square $S_x^2 + S_y^2 + S_z^2$ of the total spin, with
$S_a = \frac12 \sum_{x} \sum_{\sigma, \tau} c^\dagger_{x\sigma} (\sigma_a)_{\sigma\tau}
c_{x\tau}$ for the Pauli matrices $\sigma_a$, written out as
$S_x = \frac12 \sum_x (c^\dagger_{x\uparrow} c_{x\downarrow} + c^\dagger_{x\downarrow}
c_{x\uparrow})$, $S_y = \frac12 \sum_x (-\mathrm i\, c^\dagger_{x\uparrow} c_{x\downarrow} +
\mathrm i\, c^\dagger_{x\downarrow} c_{x\uparrow})$ and
$S_z = \frac12 \sum_x (n_{x\uparrow} - n_{x\downarrow})$.

Source: H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal
of Physics: Condensed Matter 10 (1998), 4353–4378, §2.2, Eqs. (2.7)–(2.8); numbers from
arXiv:cond-mat/9512169v4; https://doi.org/10.1088/0953-8984/10/20/004. -/
def totalSpinSquared (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) : 𝓕 →L[ℂ] 𝓕 :=
  let Sx : 𝓕 →L[ℂ] 𝓕 := (1 / 2 : ℂ) • ∑ x,
    (ContinuousLinearMap.adjoint (c x 0) * c x 1 + ContinuousLinearMap.adjoint (c x 1) * c x 0)
  let Sy : 𝓕 →L[ℂ] 𝓕 := (1 / 2 : ℂ) • ∑ x,
    ((-Complex.I) • (ContinuousLinearMap.adjoint (c x 0) * c x 1) +
      Complex.I • (ContinuousLinearMap.adjoint (c x 1) * c x 0))
  let Sz : 𝓕 →L[ℂ] 𝓕 := (1 / 2 : ℂ) • ∑ x, (siteOccupation c x 0 - siteOccupation c x 1)
  Sx * Sx + Sy * Sy + Sz * Sz

end Domains.Physics.QuantumMechanics.HubbardModel
