/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Translation-invariant nearest-neighbour lattice Hamiltonians -/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace WantedExt.Physics

namespace LatticeHamiltonian

noncomputable section

/-- Coordinates of `{1, …, L}^r`, with `Fin L` shifted by one in `position`. -/
abbrev FiniteSite (r L : ℕ) := Fin r → Fin L

/-- Inclusion of the finite system into the existing integer lattice. -/
def position {r L : ℕ} (k : FiniteSite r L) : StatMech.Lattice.Site r :=
  fun a => (k a : ℕ) + (1 : ℤ)

/-- Each open-boundary bond is oriented in its increasing coordinate direction and counted once. -/
def bonds {r L : ℕ} (a : Fin r) : Finset (FiniteSite r L × FiniteSite r L) := by
  classical
  exact Finset.univ.filter fun p =>
    (StatMech.Lattice.hypercubicLattice r).Adj (position p.1) (position p.2) ∧
      (p.1 a : ℕ) + 1 = (p.2 a : ℕ) ∧ ∀ b, b ≠ a → p.1 b = p.2 b

/-- A local site carries `ℂ^d` with its Euclidean inner product. -/
abbrev LocalHilbert (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Product-basis labels, one local basis index per site. -/
abbrev Configuration (d r L : ℕ) := FiniteSite r L → Fin d

/-- The many-site Hilbert space in its orthonormal product basis. -/
abbrev SystemHilbert (d r L : ℕ) := EuclideanSpace ℂ (Configuration d r L)

/-- The tensor product of the copies of the local Hilbert space. -/
abbrev TensorHilbert (d r L : ℕ) :=
  PiTensorProduct ℂ (fun _ : FiniteSite r L => LocalHilbert d)

/-- The standard tensor-product basis identifies the tensor product with configuration vectors. -/
def tensorCoordinates (d r L : ℕ) : TensorHilbert d r L ≃ₗ[ℂ] SystemHilbert d r L :=
  (Basis.piTensorProduct (fun _ : FiniteSite r L =>
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis)).equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Configuration d r L → ℂ)).symm

abbrev OnSiteMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev TwoSiteMatrix (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

abbrev SystemMatrix (d r L : ℕ) := Matrix (Configuration d r L) (Configuration d r L) ℂ

/-- The local matrix on `k`, tensored with the identity on every other site. -/
def onSite {d r L : ℕ} (A : OnSiteMatrix d) (k : FiniteSite r L) : SystemMatrix d r L := by
  classical
  exact fun s t => A (s k) (t k) *
    ∏ x ∈ Finset.univ.erase k, (if s x = t x then (1 : ℂ) else 0)

/-- The ordered two-site matrix on `k, l`, tensored with the identity off these sites. -/
def onBond {d r L : ℕ} (A : TwoSiteMatrix d) (k l : FiniteSite r L) :
    SystemMatrix d r L := by
  classical
  exact fun s t => A (s k, s l) (t k, t l) *
    ∏ x ∈ (Finset.univ.erase k).erase l, (if s x = t x then (1 : ℂ) else 0)

/-- Fixed on-site and directional matrices repeated at every site and open-boundary bond. -/
def hamiltonian {d r : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : SystemMatrix d r L :=
  (∑ a : Fin r, ∑ p ∈ bonds (L := L) a, onBond (h₂ a) p.1 p.2) +
    ∑ k : FiniteSite r L, onSite h₁ k

/-- The square-lattice Hamiltonian: `hRow` on every bond within a row, `hCol` on every bond within
a column, and `h₁` on every site. Coordinate `0` varies the column within a row; coordinate `1`
varies the row within a column. -/
def squareHamiltonian {d : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (hRow hCol : TwoSiteMatrix d) : SystemMatrix d 2 L :=
  hamiltonian L h₁ ![hRow, hCol]

/-- The chain Hamiltonian: `h₂` on every pair of consecutive sites `(i, i + 1)` for
`i = 1, …, N - 1`, plus `h₁` on every site. -/
def chainHamiltonian {d : ℕ} (N : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : TwoSiteMatrix d) : SystemMatrix d 1 N :=
  hamiltonian N h₁ (fun _ => h₂)

/-- The square-lattice local interaction strength: the maximum of the Euclidean operator norms of
`hRow`, `hCol` and `h₁`. -/
def localInteractionStrength {d : ℕ} (h₁ : OnSiteMatrix d)
    (hRow hCol : TwoSiteMatrix d) : ℝ :=
  max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d × Fin d) hRow‖
    (max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d × Fin d) hCol‖
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) h₁‖)

/-- Real parts of characteristic roots sorted increasingly, retaining their multiplicities.
For the Hermitian Hamiltonians below these are precisely the real eigenvalues. -/
def energyLevels {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : List ℝ :=
  (H.charpoly.roots.map Complex.re).sort (· ≤ ·)

/-- The lowest eigenvalue; the default is unused for the permitted nonempty systems. -/
def groundEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ :=
  (energyLevels H).getD 0 0

/-- Difference of the two lowest eigenvalues, counted with multiplicity.
The defaults are unused when `d ≥ 2` and the size is permitted. -/
def spectralGap {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ :=
  (energyLevels H).getD 1 0 - groundEnergy H

/-- Frustration-freeness of a finite system: every summand is positive semidefinite and
its ground-state energy vanishes. -/
def IsFrustrationFree {d r : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : Prop :=
  (∀ k : FiniteSite r L, (onSite h₁ k).PosSemidef) ∧
    (∀ a : Fin r, ∀ p ∈ bonds (L := L) a, (onBond (h₂ a) p.1 p.2).PosSemidef) ∧
    groundEnergy (hamiltonian L h₁ h₂) = 0

/-- The matrix of a fixed product basis, obtained from one unitary local basis
at each lattice site. -/
def productBasis {d r : ℕ} (L : ℕ)
    (U : StatMech.Lattice.Site r → Matrix.unitaryGroup (Fin d) ℂ) : SystemMatrix d r L :=
  fun s t => ∏ k : FiniteSite r L, (U (position k)).val (s k) (t k)

/-- Diagonality in the orthonormal basis with change-of-basis matrix `B`. -/
def DiagonalIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Prop :=
  ∀ s t, s ≠ t → (B.conjTranspose * A * B) s t = 0

/-- Classical families have all summands diagonal in one fixed product basis, shared by every
system size. The local basis may depend on the lattice site, but not on the term or the size. -/
def IsClassical {d r : ℕ} (minSize : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : Prop :=
  ∃ U : StatMech.Lattice.Site r → Matrix.unitaryGroup (Fin d) ℂ,
    ∀ L : ℕ, minSize ≤ L →
      (∀ k : FiniteSite r L, DiagonalIn (onSite h₁ k) (productBasis L U)) ∧
        ∀ a : Fin r, ∀ p ∈ bonds (L := L) a,
          DiagonalIn (onBond (h₂ a) p.1 p.2) (productBasis L U)

/-- The finite-dimensional spectral properties, including at least two levels and the exact
multiplicity-preserving list obtained by reversing Mathlib's decreasing eigenvalue list. -/
def SystemProperties {d r : ℕ} (L : ℕ) (h₁ : OnSiteMatrix d)
    (h₂ : Fin r → TwoSiteMatrix d) : Prop :=
  Function.Injective (position (r := r) (L := L)) ∧
    Set.range (position (r := r) (L := L)) =
      {k : StatMech.Lattice.Site r | ∀ a, 1 ≤ k a ∧ k a ≤ (L : ℤ)} ∧
    (∀ k l : FiniteSite r L,
      (StatMech.Lattice.hypercubicLattice r).Adj (position k) (position l) ↔
        ∃ a : Fin r, (k, l) ∈ bonds a ∨ (l, k) ∈ bonds a) ∧
    Fintype.card (FiniteSite r L) = L ^ r ∧
    Module.finrank ℂ (SystemHilbert d r L) = d ^ (L ^ r) ∧
    2 ≤ Module.finrank ℂ (SystemHilbert d r L) ∧
    ∃ hH : (hamiltonian L h₁ h₂).IsHermitian,
      energyLevels (hamiltonian L h₁ h₂) = List.ofFn (fun i => hH.eigenvalues₀ i.rev) ∧
        (energyLevels (hamiltonian L h₁ h₂)).Pairwise (· ≤ ·) ∧
        (energyLevels (hamiltonian L h₁ h₂)).length = d ^ (L ^ r) ∧
        2 ≤ (energyLevels (hamiltonian L h₁ h₂)).length ∧
        0 ≤ spectralGap (hamiltonian L h₁ h₂)

end

end LatticeHamiltonian

open LatticeHamiltonian

/-- Translation-invariant nearest-neighbour Hamiltonians are specified by a fixed Hermitian
on-site `d × d` matrix and one fixed Hermitian `d² × d²` matrix per lattice direction, with `d ≥ 2`.
For square side lengths `L ≥ 2`, `squareHamiltonian L h₁ hRow hCol` is the sum of `hRow` over
consecutive columns in every row, `hCol` over consecutive rows in every column, and `h₁` over all
sites. For chain lengths `N ≥ 1`, `chainHamiltonian N h₁ h₂` is the consecutive-bond sum plus
the on-site sum. Both have open boundaries, using the existing hypercubic lattice; each local
matrix acts as the identity off its support. The same matrices are used at every size.

`TensorHilbert` is the tensor product of copies of `ℂ^d`; `tensorCoordinates` identifies it with
`SystemHilbert` in the product basis. `localInteractionStrength` is the maximum of the three
square-lattice Euclidean operator norms. `energyLevels` lists the eigenvalues increasingly with
multiplicity, `groundEnergy` is its first entry, and `spectralGap` is its second minus its first;
a degenerate ground state consequently has gap zero. The size bounds and `d ≥ 2` guarantee that
both entries exist. The square ground energy divided by `L²` has a finite real limit.

`IsFrustrationFree L` means that every summand is positive semidefinite and the ground energy is
zero. `IsClassical 2` for the square family and `IsClassical 1` for the chain family mean that all
summands are diagonal in a common fixed product basis. These are special-case predicates, not
hypotheses on arbitrary interactions.

Sources: T. Cubitt, D. Perez-Garcia and M. M. Wolf, "Undecidability of the spectral gap",
Forum of Mathematics, Pi 10, e14 (2022), doi:10.1017/fmp.2021.15;
arXiv:1502.04573v5, Section 1.1, "Definitions and notation".
J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, "Undecidability of the spectral gap in one
dimension", Physical Review X 10(3), 031038 (2020), doi:10.1103/PhysRevX.10.031038;
arXiv:1810.01858v2, introduction, equation (1). -/
public theorem_wanted translationInvariantNearestNeighbourHamiltonians
    (d : ℕ) (hd : 2 ≤ d) (h₁ : OnSiteMatrix d) (hRow hCol h₂ : TwoSiteMatrix d)
    (hh₁ : h₁.IsHermitian) (hhRow : hRow.IsHermitian) (hhCol : hCol.IsHermitian)
    (hh₂ : h₂.IsHermitian) :
    (∀ L : ℕ, 2 ≤ L → SystemProperties L h₁ ![hRow, hCol]) ∧
    (∀ N : ℕ, 1 ≤ N → SystemProperties N h₁ (fun _ : Fin 1 => h₂)) ∧
    ∃ Eρ : ℝ, Tendsto (fun L : ℕ =>
      groundEnergy (squareHamiltonian L h₁ hRow hCol) / (L : ℝ) ^ 2) atTop (𝓝 Eρ)

end WantedExt.Physics
