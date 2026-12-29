/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Real.Basic

/-!
# Pariser–Parr–Pople closed-shell self-consistent-field model

The overlap matrix is the identity (zero differential overlap). The core matrix has the
diagonal `U r - ∑_{s ≠ r} Z s * γ r s` and the off-diagonal resonance integrals `β r s`. The
Fock construction adds `∑_t P t t * γ r t - P r r * γ r r / 2` on the diagonal and subtracts
`P r s * γ r s / 2` off it. The self-consistency relation is the conjunction that the
declaration's type spells out. Each entry is defined by cases on `r = s`, so the clauses hold
by unfolding.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry

open scoped BigOperators

/-- The Pariser–Parr–Pople model for `2 * m` π electrons on `n` sites, with one spatial orbital
per site, valence-state potentials `U`, effective core charges `Z`, repulsion integrals `γ`
(including one-centre terms), and off-diagonal resonance integrals `β`.

The data comprise the zero-differential-overlap matrix `S`, core matrix `H` (whose diagonal is
`α`), Fock construction `F` on real symmetric densities, and the exact SCF relation `scf`.
The relation uses a real orthogonal coefficient matrix `C`, the diagonal energy matrix
`Matrix.diagonal ε`, and a set `occupied` of `m` doubly occupied columns. We explicitly adopt
the standard restricted closed-shell density and aufbau convention, which the first source
does not spell out: occupied energies are at most all unoccupied energies, allowing ties.
Empirical parameter formulas are left unspecified. Jorner et al. take `γ` to be one- and
two-centre electron-repulsion integrals and `β` two-centre resonance integrals; the equations
here allow arbitrary real site potentials and core charges, any symmetric real `γ`, and any real
`β` symmetric off the diagonal, including values with no such physical interpretation. This
defines the equations without asserting existence, uniqueness, or convergence of their solutions.

Sources: K. Jorner, R. Pollice, C. Lavigne and A. Aspuru-Guzik,
*Ultrafast Computational Screening of Molecules with Inverted Singlet–Triplet Energy Gaps
Using the Pariser–Parr–Pople Semiempirical Quantum Chemistry Method*, J. Phys. Chem. A 128
(2024), 2445–2456, “PPP Theory”, Eqs. (1)–(5), https://doi.org/10.1021/acs.jpca.3c06357;
M. D. Fabian, N. Glaser and G. C. Solomon, *The PPP model – a minimum viable parametrisation
of conjugated chemistry for modern computing applications*, Digital Discovery 5 (2026),
482–496, §3.1.3, Eq. (4), https://doi.org/10.1039/d5dd00445d. -/
@[nolint unusedArguments]
def pariserParrPopleModel (n m : ℕ) (hm : m ≤ n)
    (U Z : Fin n → ℝ) (γ β : Matrix (Fin n) (Fin n) ℝ)
    (hγ : γ.IsSymm) (hβ : ∀ r s : Fin n, r ≠ s → β r s = β s r) :
    { model : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
        (Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) ×
        (Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
          (Fin n → ℝ) → Finset (Fin n) → Prop) //
      let (S, H, F, scf) := model
      S = 1 ∧
      (∀ r : Fin n, H r r = U r - ∑ s ∈ Finset.univ.erase r, Z s * γ r s) ∧
      (∀ r s : Fin n, r ≠ s → H r s = β r s) ∧
      (∀ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm →
        (∀ r : Fin n, F P r r = H r r + (∑ t : Fin n, P t t * γ r t) -
          (1 / 2 : ℝ) * P r r * γ r r) ∧
        (∀ r s : Fin n, r ≠ s → F P r s = H r s - (1 / 2 : ℝ) * P r s * γ r s)) ∧
      (∀ (P C : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → ℝ) (occupied : Finset (Fin n)),
        scf P C ε occupied ↔
          P.IsSymm ∧
          C ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
          occupied.card = m ∧
          (∀ r s : Fin n, P r s = 2 * ∑ i ∈ occupied, C r i * C s i) ∧
          (∀ i ∈ occupied, ∀ j : Fin n, j ∉ occupied → ε i ≤ ε j) ∧
          F P * C = C * Matrix.diagonal ε) } :=
  let H : Matrix (Fin n) (Fin n) ℝ := fun r s =>
    if r = s then U r - ∑ t ∈ Finset.univ.erase r, Z t * γ r t else β r s
  let F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun P r s =>
    if r = s then H r r + (∑ t : Fin n, P t t * γ r t) - (1 / 2 : ℝ) * P r r * γ r r
    else H r s - (1 / 2 : ℝ) * P r s * γ r s
  let scf : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
      (Fin n → ℝ) → Finset (Fin n) → Prop := fun P C ε occupied =>
    P.IsSymm ∧
    C ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    occupied.card = m ∧
    (∀ r s : Fin n, P r s = 2 * ∑ i ∈ occupied, C r i * C s i) ∧
    (∀ i ∈ occupied, ∀ j : Fin n, j ∉ occupied → ε i ≤ ε j) ∧
    F P * C = C * Matrix.diagonal ε
  ⟨(1, H, F, scf), rfl, fun r => by simp [H], fun r s hrs => by simp [H, hrs],
    fun P _ => ⟨fun r => by simp [F], fun r s hrs => by simp [F, hrs]⟩,
    fun _ _ _ _ => Iff.rfl⟩

end WantedExt.Chemistry
