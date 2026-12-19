/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.Slender
public import Mathlib.Computability.DFA

/-!
# Counting-regular languages

A counting-regular language has the same number of words of each length as one regular language.
The witness alphabet is finite but need not be the original alphabet. Strong counting-regularity
requires the analogous property after intersecting with every regular language over the original
alphabet. The regular count witness can depend on the filter.

Reference: O. H. Ibarra, I. McQuillan, and B. Ravikumar, *On counting functions and slenderness
of languages*, Theoretical Computer Science 777 (2019), 356–378;
[arXiv:1903.03504v1](https://arxiv.org/abs/1903.03504v1), §2, p. 3.
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability ENat

variable {α β : Type*}

/-- A language is counting-regular when a single regular language over some finite alphabet
has the same number of words at every length. The witness alphabet is presented as `Fin k`. -/
def IsCountingRegular (L : Language α) : Prop :=
  ∃ (k : ℕ) (R : Language (Fin k)), R.IsRegular ∧
    ∀ n, countAtLength L n = countAtLength R n

/-- A language is strongly counting-regular when its intersection with each regular language
over the same alphabet is counting-regular. -/
def IsStronglyCountingRegular (L : Language α) : Prop :=
  ∀ R : Language α, R.IsRegular → IsCountingRegular (L ⊓ R)

/-- Two languages with the same number of words at every length are either both counting-regular
or both not counting-regular, even when their alphabets differ. -/
theorem isCountingRegular_congr_counts {L : Language α} {M : Language β}
    (h : ∀ n, countAtLength L n = countAtLength M n) :
    IsCountingRegular L ↔ IsCountingRegular M := by
  constructor
  · rintro ⟨k, R, hR, hL⟩
    exact ⟨k, R, hR, fun n => (h n).symm.trans (hL n)⟩
  · rintro ⟨k, R, hR, hM⟩
    exact ⟨k, R, hR, fun n => (h n).trans (hM n)⟩

/-- Pulling back a language by a bijection of alphabets applied letter by letter preserves its
number of words at every length. -/
theorem countAtLength_relabel (e : α ≃ β) (L : Language β) (n : ℕ) :
    countAtLength (List.map e ⁻¹' L) n = countAtLength L n := by
  change (lengthFiber (List.map e ⁻¹' L) n).encard = (lengthFiber L n).encard
  have h : lengthFiber (List.map e ⁻¹' L) n = List.map e ⁻¹' lengthFiber L n := by
    ext w
    change (w.map e ∈ L ∧ w.length = n) ↔ (w.map e ∈ L ∧ (w.map e).length = n)
    rw [List.length_map]
  rw [h, Set.encard_preimage_of_bijective (List.map_bijective_iff.mpr e.bijective)]

/-- Every regular language over a finite alphabet is counting-regular. -/
theorem isCountingRegular_of_isRegular [Finite α] {L : Language α} (h : L.IsRegular) :
    IsCountingRegular L := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e := (Fintype.equivFin α).symm
  obtain ⟨σ, hσ, M, hM⟩ := h
  refine ⟨Fintype.card α, (M.comap e).accepts, ⟨σ, hσ, M.comap e, rfl⟩, fun n => ?_⟩
  rw [DFA.accepts_comap, hM, countAtLength_relabel]

/-- Regular languages over finite alphabets are strongly counting-regular. -/
theorem isStronglyCountingRegular_of_isRegular [Finite α] {L : Language α}
    (h : L.IsRegular) : IsStronglyCountingRegular L :=
  fun _ hR => isCountingRegular_of_isRegular (h.inf hR)

/-- Strong counting-regularity implies counting-regularity, using the language of all words
as the regular filter. -/
theorem IsStronglyCountingRegular.isCountingRegular {L : Language α}
    (h : IsStronglyCountingRegular L) : IsCountingRegular L := by
  let M : DFA α Unit := ⟨fun _ _ => (), (), Set.univ⟩
  have htop : (⊤ : Language α).IsRegular :=
    ⟨Unit, inferInstance, M, by ext w; exact iff_of_true (Set.mem_univ _) (Set.mem_univ _)⟩
  rw [← inf_top_eq L]
  exact h ⊤ htop

/-- Intersecting a strongly counting-regular language with a regular filter preserves strong
counting-regularity. -/
theorem IsStronglyCountingRegular.inf_regular {L R : Language α}
    (h : IsStronglyCountingRegular L) (hR : R.IsRegular) :
    IsStronglyCountingRegular (L ⊓ R) := by
  intro S hS
  rw [inf_assoc]
  exact h (R ⊓ S) (hR.inf hS)

end Cslib.Language
