/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Chemistry.ElectronicStructure.ThomasFermi

/-! # Lieb–Simon asymptotic exactness theorem for Thomas–Fermi theory -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open Filter Topology

/-- The Lieb–Simon theorem. Let $q \ge 1$ be the number of spin states, and fix $K \ge 1$
nuclei with charges $z_k > 0$ at distinct positions $r_k$ and a real $\lambda > 0$. For real
$Z > 0$ put $Z_k = z_kZ$ and $R_k = Z^{-1/3}r_k$, and let $N(Z) \ge 1$ be integers, given for
every real $Z$, with $N(Z)/Z \to \lambda$ as $Z \to \infty$. Write $E^{\mathrm{TF}}_{\le}$ for
the Thomas–Fermi energy with at most the given number of electrons and nuclear repulsion
included, and $E^{\mathrm Q}_N$ for the clamped-nuclei ground-state energy of $N$ electrons
with nuclear repulsion. Then
$E^{\mathrm{TF}}_{\le}(\lambda Z; z_kZ, Z^{-1/3}r_k) = Z^{7/3}E^{\mathrm{TF}}_{\le}(\lambda;
z_k, r_k)$ for every $Z > 0$, and

$$\lim_{Z \to \infty}\frac{E^{\mathrm Q}_{N(Z)}(z_kZ, Z^{-1/3}r_k)}{Z^{7/3}}
= E^{\mathrm{TF}}_{\le}(\lambda; z_k, r_k).$$

Here an infimum of a set of reals that is empty or not bounded below, an integral of a function
that is not integrable, and a quotient by $0$ are $0$, and powers with real exponents are real
powers.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §4, first paragraph,
reference [17] (not read; unverified). -/
public theorem_wanted lieb_simon_asymptotic_exactness (q : ℕ) (hq : 1 ≤ q) (K : ℕ)
    (hK : 1 ≤ K) (z : Fin K → ℝ) (hz : ∀ k, 0 < z k) (r : Fin K → PhysicalSpace)
    (hr : Function.Injective r) (lam : ℝ) (hlam : 0 < lam) (N : ℝ → ℕ)
    (hNpos : ∀ Z, 0 < N Z) (hN : Tendsto (fun Z : ℝ => (N Z : ℝ) / Z) atTop (𝓝 lam)) :
    (∀ Z : ℝ, 0 < Z →
      relaxedThomasFermiEnergy q (fun k => z k * Z) (fun k => Z ^ (-(1 / 3 : ℝ)) • r k)
          (lam * Z) =
        Z ^ (7 / 3 : ℝ) * relaxedThomasFermiEnergy q z r lam) ∧
    Tendsto (fun Z : ℝ =>
        clampedNucleiEnergy q (N Z) (fun k => z k * Z) (fun k => Z ^ (-(1 / 3 : ℝ)) • r k) /
          Z ^ (7 / 3 : ℝ))
      atTop (𝓝 (relaxedThomasFermiEnergy q z r lam))

/-- For one nucleus of charge $z > 0$ at the origin, $q \ge 1$ spin states and $\lambda > 0$,
the Thomas–Fermi energy with at most $\lambda$ electrons is negative. Here an infimum of a set
of reals that is empty or not bounded below, an integral of a function that is not integrable,
and a quotient by $0$ are $0$.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §4, first paragraph,
reference [17] (not read; unverified). -/
public theorem_wanted relaxedThomasFermiEnergy_atom_neg (q : ℕ) (hq : 1 ≤ q) (z : ℝ)
    (hz : 0 < z) (lam : ℝ) (hlam : 0 < lam) :
    relaxedThomasFermiEnergy q (fun _ : Fin 1 => z) (fun _ => 0) lam < 0

end WantedExt.Chemistry.ElectronicStructure
