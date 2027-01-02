/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.CondensedMatter.Topology.ChernNumber

/-!
# Integrality of the Chern number of a two-dimensional Bloch band

For a smooth periodic Bloch Hamiltonian over the Brillouin torus and an isolated simple band, the
first Chern number `(1/2π) ∫ Ω` is an integer; the Chern numbers of all `N` bands sum to zero; and a
nonzero Chern number obstructs a smooth periodic eigenvector section.

## Main declarations

* `chernNumber_mem_int`: the Chern number of an isolated simple band is an integer.
* `sum_chernNumber_eq_zero`: the Chern numbers of all `N` bands sum to zero.
* `chernNumber_eq_zero_of_smooth_periodic_gauge`: a smooth periodic unit eigenvector section forces
  the Chern number to vanish.

## Sources

* [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Chapter 2,
  §§2.2.2–2.2.4, 2.4)][asboth2016topological].
-/

@[expose] public section

open scoped ContDiff Matrix

namespace WantedExt.Physics

open CondensedMatter.BandTheory CondensedMatter.Topology

local notation "BrillouinPlane" => EuclideanSpace ℝ (Fin 2)

/-- **The Chern number of an isolated simple band is an integer.** Let `b` be a basis of the
Brillouin plane, let `H` be a smooth `b`-periodic family of Hermitian `N × N` matrices with
`N ≥ 2`, and let `E` be an isolated simple band of `H` with smooth rank-one eigenprojection `P`
(`IsIsolatedSimpleBand`). Then `chernNumber b P = (1/2π) ∫_{ℝ²/Λ*} Ω`, with `Ω` the Berry curvature
of `P` and `Λ*` the `ℤ`-span of `b`, is an integer.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.4, (2.38), (2.41))][asboth2016topological]. -/
public theorem_wanted chernNumber_mem_int {N : ℕ} (hN : 2 ≤ N)
    (b : Module.Basis (Fin 2) ℝ BrillouinPlane)
    (H : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ) (hH : IsBlochHamiltonian b H)
    (E : BrillouinPlane → ℝ) (P : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ)
    (hP : IsIsolatedSimpleBand H E P) :
    ∃ n : ℤ, chernNumber b P = n

/-- **The Chern numbers of all bands sum to zero.** Let `b` be a basis of the Brillouin plane, let
`H` be a smooth `b`-periodic family of Hermitian `N × N` matrices with `N ≥ 2`, and let
`E α`, `α : Fin N`, be isolated simple bands of `H` with smooth rank-one eigenprojections `P α`
whose eigenvalues are pairwise distinct at every `k`, so that they are all `N` bands of `H`. Then
the sum of their Chern numbers is `0`.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.4, (2.59)–(2.60))][asboth2016topological], where the Berry curvatures of all eigenstates of
a Hamiltonian sum to zero at every parameter value. -/
public theorem_wanted sum_chernNumber_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (b : Module.Basis (Fin 2) ℝ BrillouinPlane)
    (H : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ) (hH : IsBlochHamiltonian b H)
    (E : Fin N → BrillouinPlane → ℝ) (P : Fin N → BrillouinPlane → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ α, IsIsolatedSimpleBand H (E α) (P α))
    (hE : ∀ k, Function.Injective fun α => E α k) :
    ∑ α, chernNumber b (P α) = 0

/-- **A smooth periodic Bloch gauge forces a vanishing Chern number.** Let `b` be a basis of the
Brillouin plane, let `H` be a smooth `b`-periodic family of Hermitian `N × N` matrices with
`N ≥ 2`, and let `E` be an isolated simple band of `H` with smooth rank-one eigenprojection `P`.
If there is a smooth `b`-periodic family `u (k)` of unit vectors of `ℂᴺ` with
`H (k) u (k) = E (k) u (k)` for all `k`, then `chernNumber b P = 0`. Equivalently, a nonzero Chern
number rules out a globally smooth periodic Bloch gauge.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.3, (2.34))][asboth2016topological]. -/
public theorem_wanted chernNumber_eq_zero_of_smooth_periodic_gauge {N : ℕ} (hN : 2 ≤ N)
    (b : Module.Basis (Fin 2) ℝ BrillouinPlane)
    (H : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ) (hH : IsBlochHamiltonian b H)
    (E : BrillouinPlane → ℝ) (P : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ)
    (hP : IsIsolatedSimpleBand H E P) (u : BrillouinPlane → Fin N → ℂ)
    (hu : ∀ a, ContDiff ℝ ∞ fun k => u k a) (hper : ∀ (i : Fin 2) k, u (k + b i) = u k)
    (hunit : ∀ k, star (u k) ⬝ᵥ u k = 1) (heig : ∀ k, H k *ᵥ u k = (E k : ℂ) • u k) :
    chernNumber b P = 0

end WantedExt.Physics
