/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

/-!
# Vertex count and finiteness of general phylogenetic networks

The target combines the size formula for arbitrary finite vertex and edge types with the
finiteness of the two labelled classes.
-/

namespace WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs

/-- For natural numbers $k$ and $\ell$ with $\ell \ge 1$, a rooted binary phylogenetic network
with $\ell$ leaves and $k$ vertices of indegree two has $n = 2\ell + 2k - 1$ vertices.
In particular $n$ is odd and $\ell + k = (n + 1)/2$. Parallel edges are allowed.

At fixed $k$, the networks with $\ell$ labelled leaves form a finite set of size
$\tilde G_{k,\ell}$ up to vertex permutations preserving leaf labels and edge multiplicities.
For every natural number $n$, the networks with $n$ labelled vertices, distinguished by their
edge multiplicity matrices, form a finite set of size $G_{k,n}$.

Source: [M. Mansouri, *Counting general phylogenetic networks* (§2.1, p. 43 and §4.0.2, p. 52)
(not read; unverified)][mansouri2022counting]. -/
public theorem_wanted generalNetwork_vertexCount_and_finiteness (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (∀ (V E : Type*) [Finite V] [Finite E] (N : RootedBinaryNetwork (Fin ℓ) V E),
      Nat.card {v // Nat.card {e // N.tgt e = v} = 2} = k →
      Nat.card V = 2 * ℓ + 2 * k - 1 ∧ ℓ + k = (Nat.card V + 1) / 2 ∧ Odd (Nat.card V)) ∧
    Nonempty (Quot (leafIso (k := k) (ℓ := ℓ) (P := fun _ ↦ True)) ≃
      Fin (leafCount k ℓ (fun _ ↦ True))) ∧
    ∀ n : ℕ, Nonempty ({M : NetworkMatrix n // ∃ l label, Realizes k n l M label} ≃
      Fin (vertexCount k n (fun _ ↦ True)))

end WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted
