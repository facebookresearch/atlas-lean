/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-! # Labeling invariance of mul-tree Robinson–Foulds distance -/

public section

namespace WantedExt.Biology.Phylogenetics

open WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- Let `t` be an unrooted mul-tree with internal degrees at least three and `s` a singly
labeled unrooted binary species tree containing every label of `t`. In the extension of `s`,
each repeated species bears a star of its copies. The extension restricted to the labels of
`t` has the multiplicities of `t`; its internal split sides are precisely the preimages of
species split sides with at least two copies on each side. Both orientations are included.

Every two consistent full differentiations of `t` and this restricted extension give the same
ordinary Robinson–Foulds distance. A differentiation uses the identities of the leaves of `t`
and a label-preserving bijection to the leaves of the extension.

One polynomial-time function of a list of such gene trees and `s` returns the profile distance.
For each entry a consistent differentiation exists, and the result is the sum of the ordinary
distances for any such choices, with repeated entries counted separately. Inputs use the
binary vertex-label and edge-list encodings of `TreeCode`, and the output is binary.

Source: ATLAS, *Labeling invariance of mul-tree RF distance* (Setting and Theorem), citing
[R. Chaudhary, J. G. Burleigh and D. Fernández-Baca, *Inferring species trees from incongruent
multi-copy gene trees using the Robinson-Foulds distance* (Preliminaries, Theorem 3)
(not read; unverified)][chaudhary2013mulrf]. -/
public theorem_wanted mulRF_labeling_invariance_and_profile :
    let mulTree := fun t : TreeCode =>
      WellFormed t ∧ ∀ v, (graph t).degree v = 1 ∨ 3 ≤ (graph t).degree v
    let species := fun s : TreeCode =>
      WellFormed s ∧ Function.Injective (leafLabel s) ∧
        ∀ v, (graph s).degree v = 1 ∨ (graph s).degree v = 3
    let gene := fun t s : TreeCode =>
      mulTree t ∧ ∀ l : Leaf t, ∃ x : Leaf s, leafLabel t l = leafLabel s x
    let extension := fun t s u : TreeCode =>
      mulTree u ∧ MatchingMultiplicities t u ∧
        ∀ A : Finset (Leaf u), 2 ≤ A.card → 2 ≤ Aᶜ.card →
          (A ∈ splitSides (graph u) (fun l : Leaf u => l.val) ↔
            ∃ B ∈ splitSides (graph s) (fun x : Leaf s => x.val),
              A = Finset.univ.filter fun l : Leaf u => leafLabel u l ∈ B.image (leafLabel s))
    let rf := fun (t u : TreeCode) (e : Leaf t ≃ Leaf u) =>
      ordinaryRF (graph t) (graph u) (fun l : Leaf t => l.val) (fun l => (e l).val)
    (∀ t s u : TreeCode, species s → gene t s → extension t s u →
      ∀ e f : Leaf t ≃ Leaf u, Consistent t u e → Consistent t u f → rf t u e = rf t u f) ∧
    ∃ score : List TreeCode × TreeCode → ℕ, Cslib.Complexity.IsPolyTime score ∧
      ∀ (p : List TreeCode) (s : TreeCode), species s → (∀ t ∈ p, gene t s) →
        (∀ t ∈ p, ∃ u, extension t s u ∧ ∃ e, Consistent t u e) ∧
        ∀ (u : Fin p.length → TreeCode) (e : ∀ i, Leaf (p.get i) ≃ Leaf (u i)),
          (∀ i, extension (p.get i) s (u i) ∧ Consistent (p.get i) (u i) (e i)) →
            score (p, s) = ∑ i, rf (p.get i) (u i) (e i)

end WantedExt.Biology.Phylogenetics
