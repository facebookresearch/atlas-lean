/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The number of vertices of a binary phylogenetic network

The degree conditions of a binary phylogenetic network give its vertex count by counting
incoming and outgoing edges.

## Main results

* `WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.card_of_isNetwork`:
  the vertex count plus one is twice the sum of the leaf and reticulation counts.

## References

* Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
  networks with few reticulation vertices: exact enumeration and corrections", Australasian
  Journal of Combinatorics 81 (2021), 257–282, <https://ajc.maths.uq.edu.au/v81.p257>;
  arXiv:2006.15784, <https://doi.org/10.48550/arXiv.2006.15784>, Section 1.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree outNeighborhood)

/-- **The number of vertices of a binary phylogenetic network** (Fuchs, Gittenberger and
Mansouri, Section 1). A finite network with $\ell$ leaves and $k$ reticulation vertices has
$2\ell + 2k - 1$ vertices.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Section 1 (the degrees of the four kinds of vertex, which give this count). -/
public theorem card_of_isNetwork {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (h : IsNetwork G r) :
    Fintype.card V + 1 = 2 * leafCount G + 2 * reticulationCount G := by
  classical
  have hcard (p : V → Prop) [DecidablePred p] :
      Nat.card {v // p v} = ∑ v : V, if p v then 1 else 0 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_ones, Finset.sum_filter]
  have hout (v : V) : outDegree G v = ∑ w : V, if G.Adj v w then 1 else 0 := by
    rw [outDegree, ← Set.fintypeCard_eq_ncard, ← Nat.card_eq_fintype_card]
    exact hcard (G.Adj v)
  have hin (v : V) : inDegree G v = ∑ u : V, if G.Adj u v then 1 else 0 :=
    hcard (fun u => G.Adj u v)
  have hedges : ∑ v : V, outDegree G v = ∑ v : V, inDegree G v := by
    simp only [hout, hin]
    exact Finset.sum_comm
  have hdegree (v : V) :
      outDegree G v + 2 * (if outDegree G v = 0 then 1 else 0) +
        2 * (if inDegree G v = 2 then 1 else 0) =
      inDegree G v + 1 + (if v = r then 1 else 0) := by
    by_cases hv : v = r
    · subst v
      simp [h.2.2.1, h.2.2.2.1]
    · rcases h.2.2.2.2 v hv with ⟨hi, ho | ho⟩ | ⟨hi, ho⟩ <;>
        simp [hi, ho, hv]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun v _ => hdegree v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hleaves := hcard (fun v => outDegree G v = 0)
  have hreticulations := hcard (fun v => inDegree G v = 2)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  change Fintype.card V + 1 = 2 * Nat.card {v // outDegree G v = 0} +
    2 * Nat.card {v // inDegree G v = 2}
  omega

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
