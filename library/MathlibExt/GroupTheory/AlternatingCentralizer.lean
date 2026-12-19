/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Centralizer of an even permutation in the alternating group

Proves `alternatingCentralizer_eq_intersection_and_card`: for `n ≥ 2` and `g ∈ Aₙ`,
the image of `C_{Aₙ}(g)` in `Sₙ` equals `C_{Sₙ}(g) ∩ Aₙ`, equals `C_{Sₙ}(g)` when
`C_{Sₙ}(g) ≤ Aₙ`, and has half the cardinality of `C_{Sₙ}(g)` when an odd permutation
commutes with `g`.

## References

* [P. J. Cameron, *Notes on finite group theory* (§2.2.1, proof of Proposition 2.2.5,
  first paragraph, p. 49)][cameron2013notes]
-/

set_option autoImplicit false

namespace WantedExt.GroupTheory.AlternatingCentralizerWanted

/-- **The centralizer of an even permutation inside the alternating group.**
For `n ≥ 2` and `g ∈ Aₙ`, the image of `C_{Aₙ}(g)` under the inclusion into `Sₙ` is
`C_{Sₙ}(g) ∩ Aₙ`. If no odd permutation commutes with `g`, this image is all of
`C_{Sₙ}(g)`. If an odd permutation commutes with `g`, then
`2 * |C_{Aₙ}(g)| = |C_{Sₙ}(g)|`, equivalently `|C_{Aₙ}(g)| = ½ |C_{Sₙ}(g)|`.
Cardinalities use `ENat.card`; both centralizers are finite.

The no-odd condition is expressed as `C_{Sₙ}(g) ≤ Aₙ`, whose cycle-type
characterization is already `Equiv.Perm.centralizer_le_alternating_iff`. The hypothesis
`_hn : 2 ≤ n` stays in the signature to match the wanted statement and is intentionally
unused in the proof: `alternatingGroup (Fin n)` is defined for all `n : ℕ`, the
intersection and `C_S ≤ A_n` identities hold unconditionally, and when `n < 2` no odd
permutation exists in `Equiv.Perm (Fin n)` so the odd-commuting premise is vacuous.

Source: [P. J. Cameron, *Notes on finite group theory* (§2.2.1, first paragraph of the
proof of Proposition 2.2.5, p. 49)][cameron2013notes]. -/
public theorem alternatingCentralizer_eq_intersection_and_card
    (n : ℕ) (_hn : 2 ≤ n) (g : alternatingGroup (Fin n)) :
    let C_S := Subgroup.centralizer ({(g : Equiv.Perm (Fin n))} : Set (Equiv.Perm (Fin n)))
    let C_A := Subgroup.centralizer ({g} : Set (alternatingGroup (Fin n)))
    C_A.map (alternatingGroup (Fin n)).subtype = C_S ⊓ alternatingGroup (Fin n) ∧
      (C_S ≤ alternatingGroup (Fin n) →
        C_A.map (alternatingGroup (Fin n)).subtype = C_S) ∧
      ((∃ σ : Equiv.Perm (Fin n), σ ∈ C_S ∧ σ.sign = -1) →
        2 * ENat.card C_A = ENat.card C_S) := by
  classical
  intro C_S C_A
  have hmap : C_A.map (alternatingGroup (Fin n)).subtype = C_S ⊓ alternatingGroup (Fin n) := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.coe_subtype, C_A, C_S,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨congrArg Subtype.val hy, y.property⟩
    · rintro ⟨hx, hA⟩
      exact ⟨⟨x, hA⟩, Subtype.ext hx, rfl⟩
  refine ⟨hmap, fun hle => ?_, fun ⟨σ, hσ_mem, hσ_sign⟩ => ?_⟩
  · rw [hmap, inf_eq_left.mpr hle]
  · let evenS : Finset C_S := Finset.univ.filter fun x : C_S => x.val.sign = 1
    let oddS : Finset C_S := Finset.univ.filter fun x : C_S => x.val.sign = -1
    have hunion : evenS ∪ oddS = Finset.univ := by
      ext x
      simp only [evenS, oddS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Int.units_eq_one_or x.val.sign
    have hdisj : Disjoint evenS oddS := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [evenS, oddS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2
      exact absurd h2 (by decide)
    have heq_even_odd : evenS.card = oddS.card := by
      let σC : C_S := ⟨σ, hσ_mem⟩
      refine Finset.card_bij (fun x _ => x * σC) ?_ ?_ ?_
      · intro x hx
        simp only [evenS, oddS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        change (x.val * σ).sign = -1
        rw [map_mul, hx, hσ_sign, one_mul]
      · intro x₁ _ x₂ _ h
        exact mul_right_cancel h
      · intro x hx
        refine ⟨x * σC⁻¹, ?_, by simp⟩
        simp only [evenS, oddS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        change (x.val * σ⁻¹).sign = 1
        rw [map_mul, map_inv, hx, hσ_sign]
        decide
    have hcard_CA : Fintype.card C_A = evenS.card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun (y : C_A) _ => (⟨(y.val : Equiv.Perm (Fin n)), ?_⟩ : C_S)) ?_ ?_ ?_
      · rw [Subgroup.mem_centralizer_singleton_iff]
        exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp y.property)
      · intro y _
        simp only [evenS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Equiv.Perm.mem_alternatingGroup.mp y.val.property
      · intro y₁ _ y₂ _ h
        exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      · intro x hx
        simp only [evenS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxA : x.val ∈ alternatingGroup (Fin n) := Equiv.Perm.mem_alternatingGroup.mpr hx
        have hxCA : (⟨x.val, hxA⟩ : alternatingGroup (Fin n)) ∈ C_A := by
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property)
        exact ⟨⟨⟨x.val, hxA⟩, hxCA⟩, Finset.mem_univ _, rfl⟩
    have hcard_CS : Fintype.card C_S = 2 * Fintype.card C_A := by
      have htot : evenS.card + oddS.card = Fintype.card C_S := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      omega
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, hcard_CS]
    push_cast
    rfl

end WantedExt.GroupTheory.AlternatingCentralizerWanted
