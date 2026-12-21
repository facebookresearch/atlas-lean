/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Chemistry.ElectronicStructure.ThomasFermi

/-! # Scott correction theorem for heavy atoms and molecules -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open Filter

/-- The Scott correction. Let $q \ge 1$ be the number of spin states, and fix $K \ge 1$ nuclei
with relative charges $z_k > 0$, $\sum_k z_k = 1$, at distinct positions $r_k$. For integers
$Z \ge 1$ put $Z_k = z_kZ$, $R_k = Z^{-1/3}r_k$ and $N = Z$. Then, as $Z \to \infty$,

$$E^{\mathrm Q}_Z(z_kZ, Z^{-1/3}r_k) = Z^{7/3}E^{\mathrm{TF}}_{\le}(1; z_k, r_k) +
\frac q4\sum_k(z_kZ)^2 + o(Z^2),$$

where $E^{\mathrm Q}_N$ is the clamped-nuclei ground-state energy of $N$ electrons with nuclear
repulsion, kinetic energy $-\frac12\Delta$, and $E^{\mathrm{TF}}_{\le}$ is the Thomas–Fermi
energy with at most the given number of electrons, nuclear repulsion included. Here an infimum
of a set of reals that is empty or not bounded below, an integral of a function that is not
integrable, and a quotient by $0$ are $0$, and powers with real exponents are real powers.

Source: V. Ja. Ivrii and I. M. Sigal, *Asymptotics of the Ground State Energies of Large Coulomb
Systems*, Annals of Mathematics 138 (1993), 243–335, as cited in C. L. Fefferman and L. A. Seco,
*On the Dirac and Schwinger corrections to the ground-state energy of an atom*, Advances in
Mathematics 107 (1994), 1–185, Introduction, the sentence after Eq. (4), reference [IS] (not
read; unverified). H. Siedentop and R. Weikard, *On the leading energy correction for the
statistical model of the atom: Interacting case*, Communications in Mathematical Physics 112
(1987), 471–490, abstract (the upper bound for atoms); https://doi.org/10.1007/bf01218487. C. L.
Fefferman and L. A. Seco, *On the Dirac and Schwinger corrections to the ground-state energy of
an atom*, Advances in Mathematics 107 (1994), 1–185, Introduction, Eq. (4), states the atomic
case for one spin state and kinetic energy $-\Delta$; https://doi.org/10.1006/aima.1994.1060. -/
public theorem_wanted scott_correction (q : ℕ) (hq : 1 ≤ q) (K : ℕ) (hK : 1 ≤ K)
    (z : Fin K → ℝ) (hz : ∀ k, 0 < z k) (hzsum : ∑ k, z k = 1) (r : Fin K → PhysicalSpace)
    (hr : Function.Injective r) :
    Asymptotics.IsLittleO atTop
      (fun Z : ℕ =>
        clampedNucleiEnergy q Z (fun k => z k * Z) (fun k => (Z : ℝ) ^ (-(1 / 3 : ℝ)) • r k) -
          ((Z : ℝ) ^ (7 / 3 : ℝ) * relaxedThomasFermiEnergy q z r 1 +
            (q / 4 : ℝ) * ∑ k, (z k * Z) ^ 2))
      (fun Z : ℕ => (Z : ℝ) ^ 2)

end WantedExt.Chemistry.ElectronicStructure
