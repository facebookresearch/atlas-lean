/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Physics.QuantumMechanics.HubbardModel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Lieb's theorem on the ground-state spin of the half-filled Hubbard model

For the repulsive Hubbard model at half filling on a connected bipartite graph with an even
number of sites, the ground state is unique up to the $(2S + 1)$-fold spin degeneracy and has
total spin $S = \frac12\big||V_+| - |V_-|\big|$.

## Conventions

* The fermionic Fock space over $\ell^2(V) \otimes \mathbb C^2$ is any complex Hilbert space of
  dimension $2^{2|V|}$ with annihilation operators $c_{x\sigma}$ that satisfy the canonical
  anticommutation relations; the statement is made for every such choice.
* Spin label $0$ is spin up and $1$ is spin down; $c^\dagger$ is the Hilbert-space adjoint.
* $2S = \big||V_+| - |V_-|\big|$, and $S(S + 1)$ is computed in the complex numbers.

## References

* H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal of
  Physics: Condensed Matter 10 (1998), 4353–4378, §2.1, Eqs. (2.1)–(2.5), §2.2, Eqs. (2.6)–(2.8),
  §5.1 (half filling) and §5.2, Definition 5.1 and Theorem 5.2; numbers from
  arXiv:cond-mat/9512169v4; https://doi.org/10.1088/0953-8984/10/20/004.
* E. H. Lieb, *Two theorems on the Hubbard model*, Physical Review Letters 62 (1989), 1201–1204,
  abstract, read through OpenAlex; https://doi.org/10.1103/physrevlett.62.1201.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Physics.QuantumMechanics.HubbardModel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {𝓕 : Type*} [NormedAddCommGroup 𝓕] [InnerProductSpace ℂ 𝓕] [CompleteSpace 𝓕]

/-- Operators $c_{x\sigma}$, for sites $x$ and spins $\sigma$, satisfy the canonical
anticommutation relations $\{c_{x\sigma}, c^\dagger_{y\tau}\} = \delta_{xy}\delta_{\sigma\tau}$
and $\{c_{x\sigma}, c_{y\tau}\} = 0$, where $\{A, B\} = AB + BA$.

Source: H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal
of Physics: Condensed Matter 10 (1998), 4353–4378, §2.1, Eqs. (2.1)–(2.2); numbers from
arXiv:cond-mat/9512169v4; https://doi.org/10.1088/0953-8984/10/20/004. -/
def IsCAR (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) : Prop :=
  (∀ x σ y τ, c x σ * ContinuousLinearMap.adjoint (c y τ) +
      ContinuousLinearMap.adjoint (c y τ) * c x σ = if x = y ∧ σ = τ then 1 else 0) ∧
    ∀ x σ y τ, c x σ * c y τ + c y τ * c x σ = 0

/-- **Lieb's theorem.** Let $G$ be a finite connected graph with an even number $|V|$ of sites
and a bipartition $V = V_+ \sqcup V_-$ such that every edge joins $V_+$ to $V_-$; let $t$ be a
real symmetric matrix with $t_{xy} \ne 0$ exactly when $x$ and $y$ are joined by an edge (so
$t_{xx} = 0$), and let $U > 0$. On a complex Hilbert space of dimension $2^{2|V|}$ with operators
$c_{x\sigma}$ satisfying the canonical anticommutation relations, let
$H = \sum_\sigma \sum_{x,y} t_{xy}\, c^\dagger_{x\sigma} c_{y\sigma} +
U \sum_x n_{x\uparrow} n_{x\downarrow}$, restricted to the half-filled subspace on which the
number of electrons is $|V|$. Then $H$ has a lowest eigenvalue $E_0$ on that subspace, its
eigenspace there has dimension $2S + 1$, and every vector in it is an eigenvector of the square
of the total spin with eigenvalue $S(S + 1)$, where $S = \frac12\big||V_+| - |V_-|\big|$. The
signs of the $t_{xy}$ are arbitrary.

Source: H. Tasaki, *The Hubbard model: an introduction and selected rigorous results*, Journal
of Physics: Condensed Matter 10 (1998), 4353–4378, §5.2, Theorem 5.2 with Definition 5.1, and
§5.1 for half filling, crediting E. H. Lieb (1989); numbers from arXiv:cond-mat/9512169v4;
https://doi.org/10.1088/0953-8984/10/20/004. E. H. Lieb, *Two theorems on the Hubbard model*,
Physical Review Letters 62 (1989), 1201–1204, abstract, read through OpenAlex;
https://doi.org/10.1103/physrevlett.62.1201. -/
public theorem_wanted lieb_hubbard_ground_state_spin [FiniteDimensional ℂ 𝓕]
    (G : SimpleGraph V) (hG : G.Connected) (hV : Even (Fintype.card V)) (Vp : Finset V)
    (hbip : ∀ x y, G.Adj x y → (x ∈ Vp ↔ y ∉ Vp))
    (t : Matrix V V ℝ) (ht : t.IsSymm) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (U : ℝ) (hU : 0 < U)
    (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) (hc : IsCAR c)
    (hdim : Module.finrank ℂ 𝓕 = 2 ^ (2 * Fintype.card V)) :
    let H := hubbardHamiltonian c t U
    let halfFilled : Submodule ℂ 𝓕 :=
      LinearMap.ker (totalParticleNumber c - (Fintype.card V : ℂ) • (1 : 𝓕 →L[ℂ] 𝓕)).toLinearMap
    let twoS : ℕ := ((Vp.card : ℤ) - ((Finset.univ \ Vp).card : ℤ)).natAbs
    let S : ℂ := (twoS : ℂ) / 2
    ∃ E₀ : ℝ,
      (∀ (E : ℝ) (ψ : 𝓕), ψ ∈ halfFilled → ψ ≠ 0 → H ψ = (E : ℂ) • ψ → E₀ ≤ E) ∧
      let ground : Submodule ℂ 𝓕 :=
        halfFilled ⊓ LinearMap.ker (H - (E₀ : ℂ) • (1 : 𝓕 →L[ℂ] 𝓕)).toLinearMap
      Module.finrank ℂ ground = twoS + 1 ∧
        ∀ ψ ∈ ground, totalSpinSquared c ψ = (S * (S + 1)) • ψ

end WantedExt.Chemistry.MolecularDynamics
