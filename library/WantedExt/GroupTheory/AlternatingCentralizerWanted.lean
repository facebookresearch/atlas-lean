/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite

namespace WantedExt.GroupTheory.AlternatingCentralizerWanted

/-- **The centralizer of an even permutation inside the alternating group.**
For `n ≥ 2` and `g ∈ Aₙ`, the image of `C_{Aₙ}(g)` under the inclusion into `Sₙ` is
`C_{Sₙ}(g) ∩ Aₙ`. If no odd permutation commutes with `g`, this image is all of
`C_{Sₙ}(g)`. If an odd permutation commutes with `g`, then
`2 * |C_{Aₙ}(g)| = |C_{Sₙ}(g)|`, equivalently `|C_{Aₙ}(g)| = ½ |C_{Sₙ}(g)|`.
Cardinalities use `ENat.card`; both centralizers are finite.

The no-odd condition is expressed as `C_{Sₙ}(g) ≤ Aₙ`, whose cycle-type
characterization is already `Equiv.Perm.centralizer_le_alternating_iff`.

Source: P. J. Cameron, [*Notes on finite group theory*]
(https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013,
§2.2.1, first paragraph of the proof of Proposition 2.2.5, p. 49. -/
public theorem_wanted alternatingCentralizer_eq_intersection_and_card
    (n : ℕ) (hn : 2 ≤ n) (g : alternatingGroup (Fin n)) :
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin n))} : Set (Equiv.Perm (Fin n)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin n)))
    C_A.map (alternatingGroup (Fin n)).subtype = C_S ⊓ alternatingGroup (Fin n) ∧
      (C_S ≤ alternatingGroup (Fin n) →
        C_A.map (alternatingGroup (Fin n)).subtype = C_S) ∧
      ((∃ σ : Equiv.Perm (Fin n), σ ∈ C_S ∧ σ.sign = -1) →
        2 * ENat.card C_A = ENat.card C_S)

end WantedExt.GroupTheory.AlternatingCentralizerWanted
