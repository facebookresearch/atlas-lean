/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import MathlibExt.GroupTheory.SimpleGroupOrderSixty

/-!
# `PSL₂(𝔽₄)` and `PSL₂(𝔽₅)` are isomorphic to `A₅`

For fields `F₄` and `F₅` with four and five elements, the projective special linear groups
`PSL₂(F₄)` and `PSL₂(F₅)` are both isomorphic to the alternating group `A₅`, and hence to each
other.

Both groups are simple (Mathlib's `Matrix.ProjectiveSpecialLinearGroup.rank_two_simple`, for fields
with at least four elements) and have order `60`: `|SL₂(F)| = q(q² - 1)` (`Matrix.card_SL_field`)
and the center of `SL₂(F)` is the group of square roots of unity of `F`, of order `1` for `q = 4`
and `2` for `q = 5`. A simple group of order `60` is isomorphic to `A₅`
(`IsSimpleGroup.nonempty_mulEquiv_alternatingGroup_of_card_eq_sixty`).

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.nonempty_fin_two_mulEquiv_alternatingGroup_five`

## References

* P. J. Cameron, *Classical Groups*, Chapter 2, §2.5, Theorem 2.11(a), p. 22, and
  Exercise 2.7(b), p. 24 (not read; unverified).
* P. J. Cameron, *Notes on finite group theory*, October 2013, §2.3.2, p. 59, cases `q = 4` and
  `q = 5`, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf.
-/

@[expose] public section

namespace Matrix.ProjectiveSpecialLinearGroup

private lemma card_fin_two_of_card_rootsOfUnity {F : Type*} [Field F] [Finite F] {c : ℕ}
    (hc : Nat.card (rootsOfUnity 2 F) = c) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) F) =
      Nat.card (SpecialLinearGroup (Fin 2) F) / c := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  change Nat.card (SpecialLinearGroup (Fin 2) F ⧸
    Subgroup.center (SpecialLinearGroup (Fin 2) F)) = _
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
    Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity' (R := F) (0 : Fin 2)).toEquiv,
    Fintype.card_fin, hc]

private lemma card_fin_two_eq_sixty_of_card_eq_four {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) : Nat.card (ProjectiveSpecialLinearGroup (Fin 2) F) = 60 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 4 := by rw [← Nat.card_eq_fintype_card, hF]
  have hroots : Nat.card (rootsOfUnity 2 F) = 1 := by
    have hle : Nat.card (rootsOfUnity 2 F) ≤ 2 := card_rootsOfUnity F 2
    have hdvd : Nat.card (rootsOfUnity 2 F) ∣ 3 := by
      have := Subgroup.card_subgroup_dvd_card (rootsOfUnity 2 F)
      rwa [Nat.card_units, hF] at this
    have hpos : 0 < Nat.card (rootsOfUnity 2 F) := Nat.card_pos
    interval_cases h : Nat.card (rootsOfUnity 2 F) <;> simp_all
  rw [card_fin_two_of_card_rootsOfUnity hroots, card_SL_field, hq]
  decide

private lemma card_fin_two_eq_sixty_of_card_eq_five {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 5) : Nat.card (ProjectiveSpecialLinearGroup (Fin 2) F) = 60 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 5 := by rw [← Nat.card_eq_fintype_card, hF]
  have hroots : Nat.card (rootsOfUnity 2 F) = 2 := by
    have hle : Nat.card (rootsOfUnity 2 F) ≤ 2 := card_rootsOfUnity F 2
    have hdvd : Nat.card (rootsOfUnity 2 F) ∣ 4 := by
      have := Subgroup.card_subgroup_dvd_card (rootsOfUnity 2 F)
      rwa [Nat.card_units, hF] at this
    have hne : (-1 : Fˣ) ≠ 1 := by
      intro h
      have h2 : (2 : F) = 0 := by
        have := congrArg (fun u : Fˣ => (u : F)) h
        simp only [Units.val_neg, Units.val_one] at this
        linear_combination -this
      have hchar : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h2)
      obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
      have hp2 : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hchar
      rw [hq, hp2] at hn
      have : (2 : ℕ) ∣ 2 ^ (n : ℕ) := dvd_pow_self 2 n.ne_zero
      omega
    have hmem : (-1 : Fˣ) ∈ rootsOfUnity 2 F := by
      rw [mem_rootsOfUnity]
      simp
    have hgt : 1 < Nat.card (rootsOfUnity 2 F) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨⟨-1, hmem⟩, 1, fun h => hne (congrArg Subtype.val h)⟩⟩
    omega
  rw [card_fin_two_of_card_rootsOfUnity hroots, card_SL_field, hq]
  decide

/-- **$\mathrm{PSL}_2(\mathbb F_4)$ and $\mathrm{PSL}_2(\mathbb F_5)$ are isomorphic to $A_5$.**
For a field $\mathbb F_4$ with four elements and a field $\mathbb F_5$ with five elements, the
projective special linear groups $\mathrm{PSL}_2(\mathbb F_4)$ and $\mathrm{PSL}_2(\mathbb F_5)$
(the quotients of $\mathrm{SL}_2$ by its center) are both isomorphic to the alternating group $A_5$
on five letters.

Source: P. J. Cameron, *Classical Groups*, Chapter 2, §2.5, Theorem 2.11(a), p. 22, and
Exercise 2.7(b), p. 24 (not read; unverified); P. J. Cameron, *Notes on finite group theory*,
October 2013, §2.3.2, p. 59, cases $q = 4$ and $q = 5$,
https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf. -/
theorem nonempty_fin_two_mulEquiv_alternatingGroup_five
    (F₄ F₅ : Type*) [Field F₄] [Finite F₄] [Field F₅] [Finite F₅]
    (h₄ : Nat.card F₄ = 4) (h₅ : Nat.card F₅ = 5) :
    Nonempty (ProjectiveSpecialLinearGroup (Fin 2) F₄ ≃* alternatingGroup (Fin 5)) ∧
      Nonempty (ProjectiveSpecialLinearGroup (Fin 2) F₅ ≃* alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) F₄) :=
    rank_two_simple (by omega)
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) F₅) :=
    rank_two_simple (by omega)
  exact ⟨IsSimpleGroup.nonempty_mulEquiv_alternatingGroup_of_card_eq_sixty
      (card_fin_two_eq_sixty_of_card_eq_four h₄),
    IsSimpleGroup.nonempty_mulEquiv_alternatingGroup_of_card_eq_sixty
      (card_fin_two_eq_sixty_of_card_eq_five h₅)⟩

end Matrix.ProjectiveSpecialLinearGroup
