/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Centralizers in the alternating group

For `n ≥ 2` and `g ∈ Aₙ`, the centralizer of `g` in `Aₙ` consists of the even elements of its
centralizer in `Sₙ`.

## References

* [P. J. Cameron, *Notes on finite group theory* (§2.2.1, proof of Proposition 2.2.5,
  p. 49)][cameron2013finitegroups]
-/

namespace WantedExt.GroupTheory.AlternatingCentralizerWanted

-- Inclusion into the ambient group preserves and reflects commutation.
private theorem map_centralizer_singleton_subtype {G : Type*} [Group G] (H : Subgroup G) (g : H) :
    (Subgroup.centralizer {g}).map H.subtype = Subgroup.centralizer {(g : G)} ⊓ H := by
  rw [← Subgroup.subgroupOf_map_subtype]
  congr 1
  ext x
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
  exact (commute_map_iff H.subtype_injective).symm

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
public theorem alternatingCentralizer_eq_intersection_and_card
    (n : ℕ) (hn : 2 ≤ n) (g : alternatingGroup (Fin n)) :
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin n))} : Set (Equiv.Perm (Fin n)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin n)))
    C_A.map (alternatingGroup (Fin n)).subtype = C_S ⊓ alternatingGroup (Fin n) ∧
      (C_S ≤ alternatingGroup (Fin n) →
        C_A.map (alternatingGroup (Fin n)).subtype = C_S) ∧
      ((∃ σ : Equiv.Perm (Fin n), σ ∈ C_S ∧ σ.sign = -1) →
        2 * ENat.card C_A = ENat.card C_S) := by
  intro C_S C_A
  let A := alternatingGroup (Fin n)
  have hmap : C_A.map A.subtype = C_S ⊓ A := map_centralizer_singleton_subtype A g
  refine ⟨hmap, fun h ↦ hmap.trans (inf_eq_left.mpr h), ?_⟩
  rintro ⟨σ, hσ, hodd⟩
  have hσA : σ ∉ A := by simp [A, hodd]
  have instNontrivialFin : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hdvd : A.relIndex C_S ∣ 2 := by
    simpa [A] using A.relIndex_dvd_index_of_normal C_S
  have hindex : A.relIndex C_S = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left fun h ↦
      hσA (Subgroup.relIndex_eq_one.mp h hσ)
  have hcard := A.relIndex_mul_card C_S
  rw [hindex, inf_comm, ← hmap, Subgroup.card_subtype] at hcard
  simp only [ENat.card_eq_coe_natCard]
  exact_mod_cast hcard

end WantedExt.GroupTheory.AlternatingCentralizerWanted
