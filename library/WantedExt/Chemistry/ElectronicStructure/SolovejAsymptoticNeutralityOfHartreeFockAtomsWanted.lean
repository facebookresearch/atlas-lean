/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.HartreeFock

/-! # Solovej's asymptotic neutrality theorem for Hartree–Fock atoms -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- Solovej's ionization theorem for Hartree–Fock atoms. Take $q = 2$ spin values and one
nucleus of real charge $Z > 0$ at the origin, so that $V(x) = Z/|x|$ and there is no nuclear
repulsion, and let $E^{\mathrm{HF}}(N, Z)$ be the Hartree–Fock energy of $N$ electrons; say
that $(N, Z)$ binds when $E^{\mathrm{HF}}(N, Z)$ is attained by an admissible $N$-tuple of spin
orbitals. There is a constant $C > 0$ such that:

1. for every real $Z > 0$ and every integer $N \ge 1$ with $N \ge Z + C$, the pair $(N, Z)$ does
   not bind;
2. for every integer $Z \ge 1$, the ionization energy of the neutral atom satisfies
   $0 \le E^{\mathrm{HF}}(Z - 1, Z) - E^{\mathrm{HF}}(Z, Z) \le C$.

Here an infimum of a set of reals that is empty or not bounded below, an integral of a function
that is not integrable, and a quotient by $0$ are $0$.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), 509–576, §3, Definition 3.1, Remark 3.3 (the lower bound $0$),
Theorem 3.6 (part 1) and Theorem 3.8 (part 2); numbers from arXiv:math-ph/0012026v3;
https://doi.org/10.4007/annals.2003.158.509. -/
public theorem_wanted solovej_hartree_fock_ionization :
    let E : ℕ → ℝ → ℝ := fun N Z => hartreeFockEnergy 2 N (fun _ : Fin 1 => Z) (fun _ => 0)
    let Binds : ℕ → ℝ → Prop := fun N Z =>
      ∃ φ G, IsHartreeFockMinimizer 2 N (fun _ : Fin 1 => Z) (fun _ => 0) φ G
    ∃ C : ℝ, 0 < C ∧
      (∀ Z : ℝ, 0 < Z → ∀ N : ℕ, 1 ≤ N → Z + C ≤ N → ¬ Binds N Z) ∧
      ∀ Z : ℕ, 1 ≤ Z → 0 ≤ E (Z - 1) Z - E Z Z ∧ E (Z - 1) Z - E Z Z ≤ C

end WantedExt.Chemistry.ElectronicStructure
