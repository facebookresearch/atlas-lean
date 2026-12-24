/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.BinaryCochain
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Augmented binary cochains and reduced cohomology

The target relates the incidence matrix description of the coboundary to subface sums,
reduced degree-zero cohomology to connectivity, and the weighted norm to support probability.
-/

public section

namespace MathlibExt.Combinatorics.BinaryCochain

open RationalSimplicialHomologyShared PureWeightedComplexOfRank

/-- **Cochains and the coboundary operator over the two-element field.** Let $X$ be a pure
weighted simplicial complex of dimension $d ≥ 0$. Cochains of degree $k-1$ are binary
functions on its $k$-vertex faces. Evaluation at the empty face identifies degree $-1$
with the field. For $0 ≤ k ≤ d$ the coboundary sums the values on the $k$-vertex subfaces
of each $(k+1)$-vertex face modulo two. In degree $-1$ it gives the constant function with
the value at the empty face, and its image consists of the zero and one functions.
Two successive coboundaries vanish for $k+1 ≤ d$. Reduced cohomology in degree zero,
the quotient of the kernel by the incoming image, vanishes exactly when the graph on
singleton faces joining distinct vertices whose union is a face is connected. For
$0 ≤ i ≤ d$ the weighted norm is the probability of a nonzero value under the induced
law on faces of dimension $i$.

Sources:
- N. Linial, R. Meshulam, *Homological connectivity of random 2-complexes*, Combinatorica
  26 (2006) 475-487 (not read; unverified).
- M. Gromov, *Singularities, expanders and topology of maps. Part 2: from combinatorics
  to topology via algebraic isoperimetry*, Geometric and Functional Analysis 20 (2010)
  416-526 (not read; unverified).
- Y. Dikstein, I. Dinur, A. Lubotzky, *Low acceptance agreement tests via bounded-degree
  symplectic HDXs*, FOCS (2024), arXiv:2402.01078, Section 2 (the augmented coboundary)
  (not read; unverified).
- T. Kaufman, D. Kazhdan, A. Lubotzky, *Ramanujan complexes and bounded degree topological
  expanders*, FOCS (2014); Geometric and Functional Analysis 26 (2016), arXiv:1408.6351
  (not read; unverified). -/
public theorem_wanted augmented_coboundary_spec {K : Finset (Finset ℕ)} {d : ℕ}
    (X : PureWeightedComplex K d) :
    Function.Bijective (fun c : BinaryCochain K 0 => c X.emptyFace) ∧
    (∀ k ≤ d, ∀ (f : BinaryCochain K k) (σ : facesOfCard K (k + 1)),
      coboundary K k f σ = ∑ τ ∈ subfaces σ k, f τ) ∧
    (∀ (c : BinaryCochain K 0) (v : facesOfCard K 1), coboundary K 0 c v = c X.emptyFace) ∧
    (↑(coboundaries K 0) : Set (BinaryCochain K 1)) = {0, 1} ∧
    (∀ k, k + 1 ≤ d → (coboundary K (k + 1)).comp (coboundary K k) = 0) ∧
    (Subsingleton (ReducedCohomology K 0) ↔
      (SimpleGraph.fromRel fun v w : facesOfCard K 1 => v.val ∪ w.val ∈ K).Connected) ∧
    (∀ (i : ℕ) (hi : i ≤ d) (f : BinaryCochain K (i + 1)),
      weightedNorm X hi f = ((X.faceLaw (Nat.succ_le_succ hi)).toOuterMeasure
        {σ | f σ ≠ 0}).toReal)

end MathlibExt.Combinatorics.BinaryCochain
