/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Domains.Chemistry.ElectronicStructure.HartreeFock

/-! # Lieb–Simon existence theorem for Hartree–Fock ground states -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open MeasureTheory
open scoped ComplexConjugate

/-- The spinor $\chi$ with weak derivatives $G_\chi$ solves the Hartree–Fock equation
$F_\gamma\chi = \varepsilon\chi$ in weak form for the Fock operator built from spin orbitals
$\varphi$: $\langle\psi, F_\gamma\chi\rangle = \varepsilon\sum_s\int\overline{\psi(s, x)}\,
\chi(s, x)\,dx$ for every spinor $\psi$ whose components are compactly supported and
continuously differentiable.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Eq. (30) and the sentence after it;
https://doi.org/10.4007/annals.2003.158.509. -/
def IsFockEigenfunction {q N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → PhysicalSpace)
    (φ : Fin N → Fin q → PhysicalSpace → ℂ) (χ : Fin q → PhysicalSpace → ℂ)
    (Gχ : Fin q → Fin 3 → PhysicalSpace → ℂ) (ε : ℝ) : Prop :=
  ∀ ψ : Fin q → PhysicalSpace → ℂ, (∀ s, ContDiff ℝ 1 (ψ s)) → (∀ s, HasCompactSupport (ψ s)) →
    fockForm Z R φ ψ χ Gχ = (ε : ℂ) * ∑ s, ∫ x, conj (ψ s x) * χ s x

/-- The Lieb–Simon existence theorem. Let $q \ge 1$ be the number of spin states, and let
$K \ge 1$ nuclei have charges $Z_k > 0$ at distinct positions $R_k$, with $Z = \sum_k Z_k$. If
$N < Z + 1$, then:

1. the Hartree–Fock energy $E^{\mathrm{HF}}(N)$ is attained by an admissible $N$-tuple of spin
   orbitals;
2. for every minimizer $(\varphi, G)$ there are a unitary $N \times N$ matrix $U$ and reals
   $\varepsilon_i < 0$ such that the orbitals $\varphi'_i = \sum_j U_{ij}\varphi_j$, with weak
   derivatives $\sum_j U_{ij}G_j$, form a minimizer and solve the Hartree–Fock equations
   $F_\gamma\varphi'_i = \varepsilon_i\varphi'_i$ in weak form, $F_\gamma$ the Fock operator
   built from $\varphi$.

Here an infimum of a set of reals that is empty or not bounded below, an integral of a function
that is not integrable, and a quotient by $0$ are $0$.

Source: E. H. Lieb and B. Simon, *The Hartree-Fock theory for Coulomb systems*, Communications
in Mathematical Physics 53 (1977), 185–194, §2, Theorem 2.4 and its proof, p. 191 (for
$N < Z + 1$, a minimizer exists, its orbitals after a unitary change solve the Hartree–Fock
equations, and all $\varepsilon_i < 0$), with the Hartree–Fock equations (7) and the remark on
the unitary change, p. 187; the paper takes the kinetic energy $-\Delta$ and two spin states,
and notes on p. 185 that $q$ spin states need only notational changes;
https://doi.org/10.1007/bf01609845. Part 1 for one nucleus and two spin values: J. P. Solovej,
*The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576,
§3, Theorem 3.4; https://doi.org/10.4007/annals.2003.158.509. -/
public theorem_wanted lieb_simon_hartree_fock_existence (q : ℕ) (hq : 1 ≤ q) (N : ℕ)
    (K : ℕ) (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace)
    (hR : Function.Injective R) (hN : (N : ℝ) < ∑ k, Z k + 1) :
    (∃ φ G, IsHartreeFockMinimizer q N Z R φ G) ∧
    ∀ φ G, IsHartreeFockMinimizer q N Z R φ G →
      ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ ε : Fin N → ℝ,
        IsHartreeFockMinimizer q N Z R (fun i s x => ∑ j, U i j * φ j s x)
          (fun i s a x => ∑ j, U i j * G j s a x) ∧
        (∀ i, ε i < 0) ∧
        ∀ i, IsFockEigenfunction Z R φ (fun s x => ∑ j, U i j * φ j s x)
          (fun s a x => ∑ j, U i j * G j s a x) (ε i)

end WantedExt.Chemistry.ElectronicStructure
