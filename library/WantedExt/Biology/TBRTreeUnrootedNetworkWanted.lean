/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TBRTreeUnrootedNetwork
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Distances and shortest paths in unrooted phylogenetic network space

All networks are proper, binary, unrooted and have the same finite label set within each
comparison. A network of tier zero is a tree. Distances count all three kinds of TBR moves,
including when both endpoints have the same tier.

Sources: R. Janssen and J. Klawitter, *Rearrangement operations on unrooted phylogenetic networks*,
arXiv:1906.04468v2, §§4, 6, 7.
-/

@[expose] public section

namespace Phylogenetics.UnrootedTBR

/-- If a proper unrooted binary network `N` of tier `r` displays a tree `T` on the same `n`
taxa, then `N` reaches `T` by exactly `r` legal edge deletions through proper networks. Here
`T` is a tier-zero network and display means a label-preserving subdivision embedding.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Lemma 4.5 (display implies deletions). -/
public theorem_wanted deletions_of_displays_tree {n r : ℕ} (N T : Network (Fin n))
    (hN : N.val.surplus = r) (hT : T.val.surplus = 0) (hd : Displays N T) :
    Sequence (· = .delete) r N T

/-- If a proper network `N` of tier `r` displays a proper network `M` of tier `s` on the same
`n` taxa, the distance from `M` to `N` is `r − s`, and there is a sequence of `r − s` legal
deletions from `N` to `M`.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Corollary 4.6. -/
public theorem_wanted displayedNetwork_distance {n r s : ℕ} (N M : Network (Fin n))
    (hN : N.val.surplus = r) (hM : M.val.surplus = s) (hd : Displays N M) :
    distance M N = ((r - s : ℕ) : ℕ∞) ∧ Sequence (· = .delete) (r - s) N M

/-- For a tree `T` and proper network `N` of tier `r` on the same `n` taxa, some tree `S`
displayed by `N` minimizes the distance from `T` among all displayed trees, and the distance
from `T` to `N` is that attained distance plus `r`.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Theorem 4.13. -/
public theorem_wanted treeNetwork_min_distance {n r : ℕ} (T N : Network (Fin n))
    (hT : T.val.surplus = 0) (hN : N.val.surplus = r) :
    ∃ S : Network (Fin n), S.val.surplus = 0 ∧ Displays N S ∧
      distance T N = distance T S + r ∧
      ∀ S' : Network (Fin n), S'.val.surplus = 0 → Displays N S' → distance T S ≤ distance T S'

/-- Two trees `T,S` on the same `n` taxa displayed by one proper network `N` of tier `r` have
TBR distance at most `r`.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Corollary 4.12. -/
public theorem_wanted displayedTrees_distance_le {n r : ℕ} (N T S : Network (Fin n))
    (hN : N.val.surplus = r) (hT : T.val.surplus = 0) (hS : S.val.surplus = 0)
    (hdT : Displays N T) (hdS : Displays N S) : distance T S ≤ r

/-- For proper networks `N,M` on a nonempty set of `n` taxa in tiers `r ≥ s`, there are trees
`T,S` displayed by `N,M`, respectively, whose finite TBR distance `d` is minimal among all such
pairs. The network distance is at most `d + r`. The nonempty taxon set excludes leafless networks.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Corollary 4.8 and §5 (connectivity). -/
public theorem_wanted network_distance_le_min_displayedPair {n r s : ℕ} (N M : Network (Fin n))
    (hn : 0 < n) (hN : N.val.surplus = r) (hM : M.val.surplus = s) (hrs : s ≤ r) :
    ∃ (T S : Network (Fin n)) (d : ℕ), T.val.surplus = 0 ∧ S.val.surplus = 0 ∧
      Displays N T ∧ Displays M S ∧ distance T S = d ∧
      (∀ A B : Network (Fin n), A.val.surplus = 0 → B.val.surplus = 0 →
        Displays N A → Displays M B → (d : ℕ∞) ≤ distance A B) ∧ distance N M ≤ (d : ℕ∞) + r

/-- For proper networks `N,M` on a nonempty set of `n` taxa in tiers `r ≥ s`, their TBR distance
is at most `r` plus the distance between any trees `T,S` displayed by `N,M`, respectively.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Corollary 4.8 (pointwise consequence). -/
public theorem_wanted network_distance_le_displayedPair {n r s : ℕ} (N M T S : Network (Fin n))
    (hn : 0 < n) (hN : N.val.surplus = r) (hM : M.val.surplus = s) (hrs : s ≤ r)
    (hT : T.val.surplus = 0) (hS : S.val.surplus = 0) (hdT : Displays N T)
    (hdS : Displays M S) : distance N M ≤ distance T S + r := by
  obtain ⟨_, _, _, _, _, _, _, _, least, bound⟩ :=
    ❰network_distance_le_min_displayedPair❱ N M hn hN hM hrs
  exact bound.trans (add_le_add (least T S hT hS hdT hdS) le_rfl)

/-- If proper networks `N,M` in tiers `r ≥ s` on the same `n` taxa display a common tree `T`,
their distance is at most `r`.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Corollary 4.9. -/
public theorem_wanted network_distance_le_commonTree {n r s : ℕ} (N M T : Network (Fin n))
    (hN : N.val.surplus = r) (hM : M.val.surplus = s) (hrs : s ≤ r)
    (hT : T.val.surplus = 0) (hdN : Displays N T) (hdM : Displays M T) : distance N M ≤ r

/-- In a shortest sequence between any proper networks on `n` taxa, a deletion never precedes an
addition: any concatenation of a prefix, a deletion, a middle sequence, an addition and a suffix
is strictly longer than the distance between its endpoints.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Lemma 4.7. -/
public theorem_wanted no_deletion_before_addition {n a b c : ℕ} (N A B C D M : Network (Fin n))
    (prefixPath : Sequence (fun _ => True) a N A) (del : Step .delete A B)
    (middlePath : Sequence (fun _ => True) b B C) (add : Step .add C D)
    (suffixPath : Sequence (fun _ => True) c D M) : distance N M < ((a + b + c + 2 : ℕ) : ℕ∞)

/-- For binary trees `T,S` on the same `n` taxa there is a shortest full-space TBR sequence of
relocations, and every step in any shortest sequence is a relocation. Thus the intrinsic tree
distance equals the full-space distance and no shortest sequence leaves tier zero.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Theorem 6.1. -/
public theorem_wanted treeSpace_isometric {n : ℕ} (T S : Network (Fin n))
    (hT : T.val.surplus = 0) (hS : S.val.surplus = 0) :
    (∃ k : ℕ, distance T S = k ∧ Sequence (· = .move) k T S) ∧
    ∀ (a b : ℕ) (A B : Network (Fin n)) (i : Kind), Sequence (fun _ => True) a T A →
      Step i A B → Sequence (fun _ => True) b B S → distance T S = ((a + b + 1 : ℕ) : ℕ∞) →
      i = .move

/-- A vertex count, an edge list and a leaf list present `N` on `n` taxa when vertex indices
biject with the vertices, edge positions biject with the edges preserving unordered ends, and the
`n` leaf indices list the labels in order.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, §§2, 7 (networks and distance inputs);
the finite encoding is specified here. -/
def PresentsNetwork {n : ℕ} (t : ℕ × List (ℕ × ℕ) × List ℕ) (N : Network (Fin n)) : Prop :=
  ∃ (v : N.val.graph.Vertex ≃ Fin t.1) (e : Fin t.2.1.length ≃ N.val.graph.Edge),
    t.2.2.length = n ∧ (∀ i, t.2.2[i.val]? = some (v (N.val.label i)).val) ∧
    ∀ j, let p := t.2.1.get j
         let a := (v (N.val.graph.end₁ (e j))).val
         let b := (v (N.val.graph.end₂ (e j))).val
         p = (a, b) ∨ p = (b, a)

/-- For fixed `r`, a bitstring is accepted if it decodes to the common taxon count, two
vertex counts with edge lists and leaf lists in taxon order, and a bound `k`, presenting proper
networks of tier `r` at full-space TBR distance at most `k`. Distinct list positions may represent
parallel edges. Decoding failures and invalid network presentations are rejected. Natural-number
payloads need not be canonical: a successfully decoded one is tested by its value, not its bits.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Theorem 7.3 (fixed-tier distance problem);
the bitstring threshold language is the decision formulation used here. -/
noncomputable def fixedTierDistanceLanguage (r : ℕ) : Cslib.Complexity.DecisionProblem := by
  classical
  let Raw := ℕ × List (ℕ × ℕ) × List ℕ
  exact fun bits =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × Raw × Raw × ℕ) bits with
    | none => false
    | some (n, a, b, k) => decide (∃ N M : Network (Fin n),
        PresentsNetwork a N ∧ PresentsNetwork b M ∧ N.val.surplus = r ∧ M.val.surplus = r ∧
          distance N M ≤ k)

/-- For each fixed reticulation number `r`, deciding whether the TBR distance between two proper
networks in tier `r` on the same variable-sized taxon set is at most the input bound is NP-hard
under polynomial-time many-one reductions.
Sources: Janssen and Klawitter, arXiv:1906.04468v2, Theorem 7.3 and its distance-preserving
reduction from tree TBR distance. -/
public theorem_wanted fixedTierDistance_npHard (r : ℕ) :
    Cslib.Complexity.NPHard (fixedTierDistanceLanguage r)

end Phylogenetics.UnrootedTBR
