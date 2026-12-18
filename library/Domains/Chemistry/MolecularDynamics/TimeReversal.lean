/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.MolecularDynamics.ClampedNuclei
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Time reversal of electrons with spin

The time-reversal map of $N$ electrons with spin $\frac12$: complex conjugation followed by the
spin matrix $\mathrm i\sigma_y$ on each electron.

## Conventions

* Spin label $0$ is spin up and $1$ is spin down.
* The map is written pointwise, on functions of positions and spins.

## References

* M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem in nonrelativistic QED*, Letters in
  Mathematical Physics 89 (2009), 21–31, §2.3, p. 4, the Pauli matrices, the involution on the space
  with spin and the time reversal of Eq. (1); numbers from arXiv:0809.4471v1;
  https://doi.org/10.1007/s11005-009-0313-8.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.MolecularDynamics

/-- The real matrix $\mathrm i\sigma_y$ with rows $(0, 1)$ and $(-1, 0)$, in the basis with
spin up first.

Source: M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem in nonrelativistic QED*,
Letters in Mathematical Physics 89 (2009), 21–31, §2.3, p. 4, the Pauli matrix $\sigma_2$, of
which this is $\mathrm i$ times; numbers from arXiv:0809.4471v1;
https://doi.org/10.1007/s11005-009-0313-8. -/
def timeReversalSpinMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- The time reversal of a function $\psi(x; s)$ of the positions and spins of $N$ electrons:
$(\Theta\psi)(x; s) = \sum_{s'} \big(\prod_{i} (\mathrm i\sigma_y)_{s_i s'_i}\big)
\overline{\psi(x; s')}$, that is, $(\mathrm i\sigma_y)^{\otimes N}$ applied to the complex
conjugate of $\psi$.

Source: M. Loss, T. Miyao and H. Spohn, *Kramers degeneracy theorem in nonrelativistic QED*,
Letters in Mathematical Physics 89 (2009), 21–31, §2.3, Eq. (1), p. 4, the one-particle time
reversal $\vartheta = \sigma_2 J$, with $J = j \oplus j$ for an involution $j$, here complex
conjugation; numbers from arXiv:0809.4471v1; https://doi.org/10.1007/s11005-009-0313-8. The
tensor product over the $N$ electrons and the factor $\mathrm i$ are derived here. -/
def timeReversalPointwise {N : ℕ} (ψ : ElectronConfig N × SpinConfig N → ℂ)
    (z : ElectronConfig N × SpinConfig N) : ℂ :=
  ∑ s' : SpinConfig N,
    ((∏ i, timeReversalSpinMatrix (z.2 i) (s' i) : ℝ) : ℂ) * starRingEnd ℂ (ψ (z.1, s'))

end Domains.Chemistry.MolecularDynamics
