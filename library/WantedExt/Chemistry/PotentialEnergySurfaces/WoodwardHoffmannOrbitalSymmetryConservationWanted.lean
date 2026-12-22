/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Instances.Matrix

/-! # Woodward–Hoffmann orbital symmetry conservation and the Dewar–Zimmerman rule -/

@[expose] public section

namespace WantedExt.Chemistry.PotentialEnergySurfaces

/-- **Gapped closed shell.** For a real $n\times n$ matrix $A$ (a one-electron matrix) and a
natural number $M$ of doubly occupied orbitals: some real $c$ that is not a root of the
characteristic polynomial of $A$ has exactly $M$ roots, counted with multiplicity, below it.

Source: R. B. Woodward and R. Hoffmann, *The Conservation of Orbital Symmetry*, Angewandte Chemie
International Edition in English 8 (1969) (abstract, p. 781),
<https://doi.org/10.1002/anie.196907811>; the closed-shell gap condition is credited to the body of
the same article (not read; unverified). -/
def HasClosedShellGap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : ℕ) : Prop :=
  ∃ c : ℝ, (A.charpoly.roots.filter (· < c)).card = M ∧ c ∉ A.charpoly.roots

/-- **Equal symmetry content of the occupied spaces.** Let a group $C$ act on $\mathbb R^n$
through orthogonal matrices $\rho(g)$. For a real $n\times n$ matrix $B$ and $M\in\mathbb N$, let
the occupied space $O_M(B)$ be the sum of the eigenspaces of $B$ for the reals $\mu$ with at most
$M$ roots (counted with multiplicity) of the characteristic polynomial at most $\mu$. The real
matrices $A$ and $A'$ have occupied spaces of equal symmetry content for $M$ when, for every
finite-dimensional real representation $\sigma$ of $C$ on a space $X$, the span of the linear maps
$T:X\to\mathbb R^n$ with $T\sigma(g)=\rho(g)T$ for all $g$ and range inside $O_M(A)$ has the same
dimension as the corresponding span for $O_M(A')$.

Source: R. B. Woodward and R. Hoffmann, *The Conservation of Orbital Symmetry*, Angewandte Chemie
International Edition in English 8 (1969) (abstract, p. 781), which states that concerted
reactions proceed easily when reactant and product orbitals match in symmetry,
<https://doi.org/10.1002/anie.196907811>. -/
def HaveSameOccupiedSymmetry {n : ℕ} {C : Type*} [Group C]
    (ρ : C →* Matrix.orthogonalGroup (Fin n) ℝ) (A A' : Matrix (Fin n) (Fin n) ℝ) (M : ℕ) :
    Prop :=
  let occ : Matrix (Fin n) (Fin n) ℝ → Submodule ℝ (Fin n → ℝ) := fun B =>
    ⨆ (μ : ℝ) (_ : (B.charpoly.roots.filter (· ≤ μ)).card ≤ M),
      Module.End.eigenspace (Matrix.toLin' B) μ
  ∀ (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (σ : Representation ℝ C X),
    let homDim : Submodule ℝ (Fin n → ℝ) → ℕ := fun S =>
      Module.finrank ℝ (Submodule.span ℝ {T : X →ₗ[ℝ] (Fin n → ℝ) |
        (∀ g : C, T ∘ₗ σ g = Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) ℝ) ∘ₗ T) ∧
          LinearMap.range T ≤ S})
    homDim (occ A) = homDim (occ A')

/-- **Woodward–Hoffmann orbital symmetry conservation.** As stated by Woodward and Hoffmann (1969,
abstract p. 781 and body of the article), the target statement to prove here: let $C$ be a finite
group acting on $\mathbb R^n$ through orthogonal matrices $\rho(g)$, and let $s\mapsto h(s)$ be a
family of real symmetric $n\times n$ matrices, continuous on $[0,1]$, commuting with every
$\rho(g)$. Let $1\le M<n$ and assume that $h(s)$ has a gapped closed shell for $M$ for every
$s\in[0,1]$. Then for all $s,s'\in[0,1]$ the occupied spaces of $h(s)$ and $h(s')$ have equal
symmetry content for $M$.

Source: R. B. Woodward and R. Hoffmann, *The Conservation of Orbital Symmetry*, Angewandte Chemie
International Edition in English 8 (1969) (abstract, p. 781), which states that orbital symmetry
is conserved in concerted reactions, <https://doi.org/10.1002/anie.196907811>; the one-electron
model with a gap along a symmetric path is credited to the body of the same article
(not read; unverified). -/
public theorem_wanted orbitalSymmetry_conserved {n : ℕ} {C : Type*} [Group C] [Fintype C]
    (ρ : C →* Matrix.orthogonalGroup (Fin n) ℝ) (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hsymm : ∀ s, (h s).IsSymm)
    (hcomm : ∀ (g : C) (s : ℝ), (ρ g : Matrix (Fin n) (Fin n) ℝ) * h s = h s * ρ g)
    (M : ℕ) (hM : 1 ≤ M) (hMn : M < n)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasClosedShellGap (h s) M) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, HaveSameOccupiedSymmetry ρ (h s) (h s') M

/-- **Symmetry-forbidden reactions.** As stated by Woodward and Hoffmann (1969, abstract p. 781 and
body of the article), the target statement to prove here: with $C$, $\rho$, $h$ and $M$ as in the
conservation statement (the family symmetric for every $s$ and commuting with every $\rho(g)$),
assume gapped closed shells for $M$ only at $s=0$ and $s=1$. If the occupied spaces of $h(0)$ and
$h(1)$ do not have equal symmetry content for $M$, then $h(s)$ has no gapped closed shell for $M$
for some $s\in[0,1]$.

Source: R. B. Woodward and R. Hoffmann, *The Conservation of Orbital Symmetry*, Angewandte Chemie
International Edition in English 8 (1969) (abstract, p. 781), which states that concerted reactions
proceed with difficulty when reactant and product orbitals do not match in symmetry,
<https://doi.org/10.1002/anie.196907811>; the closing of the gap along the path is credited to the
body of the same article (not read; unverified). -/
public theorem_wanted gap_closes_of_symmetry_mismatch {n : ℕ} {C : Type*} [Group C]
    [Fintype C] (ρ : C →* Matrix.orthogonalGroup (Fin n) ℝ) (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hcont : ContinuousOn h (Set.Icc 0 1)) (hsymm : ∀ s, (h s).IsSymm)
    (hcomm : ∀ (g : C) (s : ℝ), (ρ g : Matrix (Fin n) (Fin n) ℝ) * h s = h s * ρ g)
    (M : ℕ) (hM : 1 ≤ M) (hMn : M < n)
    (hgap₀ : HasClosedShellGap (h 0) M) (hgap₁ : HasClosedShellGap (h 1) M)
    (hdiff : ¬ HaveSameOccupiedSymmetry ρ (h 0) (h 1) M) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ¬ HasClosedShellGap (h s) M

/-- **Dewar–Zimmerman rule.** As stated by Dewar (1966, p. 75) and Zimmerman (1966, p. 1564), the
target statement to prove here: let $n\ge3$, $\alpha\in\mathbb R$, $\beta<0$ and signs
$\sigma_0,\dots,\sigma_{n-1}\in\{\pm1\}$, and let $h(\sigma)=\alpha I+\beta A(\sigma)$ be the cyclic
Hückel matrix, where $A(\sigma)_{i,i+1}=A(\sigma)_{i+1,i}=\sigma_i$ with indices modulo $n$ and all
other entries are $0$. The array is of Hückel type if $\prod_i\sigma_i=1$ and of Möbius type if
$\prod_i\sigma_i=-1$. Then:

* for signs $d_i\in\{\pm1\}$ and $D=\operatorname{diag}(d_i)$, $D\,h(\sigma)\,D=h(\sigma')$ with
  $\sigma'_i=d_i\sigma_id_{i+1}$, and $\prod_i\sigma'_i=\prod_i\sigma_i$;
* the roots of the characteristic polynomial, with multiplicity, are $\alpha+2\beta\cos(2\pi k/n)$
  for Hückel type and $\alpha+2\beta\cos((2k+1)\pi/n)$ for Möbius type, $k=0,\dots,n-1$;
* for even $N$ with $2\le N\le2n-2$, $h(\sigma)$ has a gapped closed shell for $N/2$ if and only if
  $N\equiv2\pmod4$ for Hückel type or $N\equiv0\pmod4$ for Möbius type; and otherwise some root
  $\mu$ has multiplicity exactly $2$ with exactly $N/2-1$ roots, counted with multiplicity, below
  it.

Source: M. J. S. Dewar, *A molecular orbital theory of organic chemistry—VIII: Aromaticity and
electrocyclic reactions*, Tetrahedron 22, Supplement 8 (1966), p. 75 (not read; unverified),
<https://doi.org/10.1016/s0040-4020(01)82171-2>; H. E. Zimmerman, *On Molecular Orbital Correlation
Diagrams, the Occurrence of Möbius Systems in Cyclization Reactions, and Factors Controlling
Ground- and Excited-State Reactions. I*, Journal of the American Chemical Society 88 (1966), p. 1564
(not read; unverified), <https://doi.org/10.1021/ja00959a052>; R. F. Langler, G. Salgado and
C. Mendizabal, *Hückel and Möbius annulenes: relationships between their Hückel-level orbitals and
their Hückel-level energies*, Química Nova 23 (2000), p. 841, for the orbital energies of Hückel
annulenes as the vertices of a regular polygon inscribed with a vertex down in a circle, crediting
A. A. Frost and B. Musulin, and of Möbius annulenes as those of a polygon inscribed with a side
down, crediting H. E. Zimmerman, and p. 843, for Hückel annulenes with $4k+2$ $\pi$ electrons being
aromatic and those with $4k$ antiaromatic, <https://doi.org/10.1590/s0100-40422000000600020>. -/
public theorem_wanted dewarZimmerman_rule (n : ℕ) (hn : 3 ≤ n) (α β : ℝ) (hβ : β < 0)
    (σ : Fin n → ℤˣ) :
    let huckel : (Fin n → ℤˣ) → Matrix (Fin n) (Fin n) ℝ := fun τ =>
      α • (1 : Matrix (Fin n) (Fin n) ℝ) + β • Matrix.of fun i j =>
        if j = finRotate n i then ((τ i : ℤ) : ℝ)
        else if i = finRotate n j then ((τ j : ℤ) : ℝ) else 0
    (∀ d : Fin n → ℤˣ,
      Matrix.diagonal (fun i => ((d i : ℤ) : ℝ)) * huckel σ *
          Matrix.diagonal (fun i => ((d i : ℤ) : ℝ)) =
        huckel (fun i => d i * σ i * d (finRotate n i)) ∧
      ∏ i, (d i * σ i * d (finRotate n i)) = ∏ i, σ i) ∧
    (∏ i, σ i = 1 → (huckel σ).charpoly.roots =
      (Multiset.range n).map fun k : ℕ => α + 2 * β * Real.cos (2 * Real.pi * k / n)) ∧
    (∏ i, σ i = -1 → (huckel σ).charpoly.roots =
      (Multiset.range n).map fun k : ℕ => α + 2 * β * Real.cos ((2 * k + 1) * Real.pi / n)) ∧
    ∀ N : ℕ, Even N → 2 ≤ N → N ≤ 2 * n - 2 →
      (HasClosedShellGap (huckel σ) (N / 2) ↔
        (∏ i, σ i = 1 ∧ N % 4 = 2) ∨ (∏ i, σ i = -1 ∧ N % 4 = 0)) ∧
      (¬ HasClosedShellGap (huckel σ) (N / 2) →
        ∃ μ : ℝ,
          Polynomial.rootMultiplicity μ (huckel σ).charpoly = 2 ∧
          ((huckel σ).charpoly.roots.filter (· < μ)).card = N / 2 - 1)

end WantedExt.Chemistry.PotentialEnergySurfaces
