/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RNADesignExtension

/-! # Instances of RNA Design Extension in the Watson–Crick model -/

@[expose] public section

open Cslib.Bioinformatics.RNA.Nussinov
open Domains.Biology.ComputationalBiology.CombinatorialRNADesign
open Domains.Biology.ComputationalBiology.RNADesignExtension
open Domains.Biology.Omics.MiRNADuplexScore (Base)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

namespace DomainsTest.Biology.ComputationalBiology.RNADesignExtension

/-- The structure `(()()((.)))` of Example 1 of the source is the dot-bracket word of its five
pairs.

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(§2, Example 1)][bonnet2018designing]. -/
example : dotBracket 11 {(0, 10), (1, 2), (3, 4), (5, 9), (6, 8)} =
    [1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 2] := by
  decide

/-- The sequence `21423121343` of Example 1 of the source extends its partial sequence
`214??1?1343`, the source's `?` being the code `0` here; changing one labelled base breaks it.

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(§2, Example 1)][bonnet2018designing]. -/
example : IsExtension [.C, .A, .U, .C, .G, .A, .C, .A, .G, .U, .G]
      [2, 1, 4, 0, 0, 1, 0, 1, 3, 4, 3] ∧
    ¬ IsExtension [.C, .A, .U, .C, .G, .A, .C, .A, .G, .U, .A]
      [2, 1, 4, 0, 0, 1, 0, 1, 3, 4, 3] := by
  simp [IsExtension, baseCode]

/-- The two positions of a pair of a secondary structure of `s` lie in `s`, in increasing order,
and carry bases that may pair. -/
private theorem mem_isStructure {pair : Base → Base → Prop} {s : List Base}
    {P : Finset (ℕ × ℕ)} (hP : IsStructure pair 0 s P) {p : ℕ × ℕ} (hp : p ∈ P) :
    ∃ h : p.2 < s.length, ∃ h' : p.1 < p.2, pair (s[p.1]'(h'.trans h)) s[p.2] := by
  obtain ⟨a, b, ha, hb, hab⟩ := hP.compl p hp
  obtain ⟨h₁, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h₂, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact ⟨h₂, by simpa using hP.loop p hp, hab⟩

/-- A secondary structure `R` of `s` containing every secondary structure of `s` has a design: `s`
itself. -/
private theorem isDesignFor_of_forall_subset {pair : Base → Base → Prop} {s : List Base}
    {R : Finset (ℕ × ℕ)} (hR : IsStructure pair 0 s R)
    (hsub : ∀ P, IsStructure pair 0 s P → P ⊆ R) : IsDesignFor pair s R := fun P =>
  ⟨fun hP => Finset.eq_of_subset_of_card_le (hsub P hP.1) (hP.2 R hR),
    fun h => h ▸ ⟨hR, fun Q hQ => Finset.card_le_card (hsub Q hQ)⟩⟩

/-- In `GAC` the only positions that can pair in the Watson–Crick model are the first and the
last. -/
private theorem gac_pair : ∀ i j : Fin 3, i < j →
    allowedPair false ([.G, .A, .C] : List Base)[i] ([.G, .A, .C] : List Base)[j] →
      (i : ℕ) = 0 ∧ (j : ℕ) = 2 := by
  decide

/-- `GAC` is a design for the structure `(.)` in the Watson–Crick model. -/
private theorem isDesignFor_gac : IsDesignFor (allowedPair false) [.G, .A, .C] {(0, 2)} := by
  have hR : IsStructure (allowedPair false) 0 [.G, .A, .C] {(0, 2)} :=
    ⟨by simp, by simp [allowedPair], by simp, by simp⟩
  refine isDesignFor_of_forall_subset hR fun P hP p hp => ?_
  obtain ⟨h, h', hpair⟩ := mem_isStructure hP hp
  obtain ⟨h₁, h₂⟩ := gac_pair ⟨p.1, h'.trans h⟩ ⟨p.2, h⟩ h' hpair
  simp only [Finset.mem_singleton]
  exact Prod.ext h₁ h₂

/-- **A yes-instance.** The structure `(.)` with the partial labelling `?A?`, and with no base
prescribed, extends to the design `GAC`. -/
example : rnaDesignExtensionDec (bitEncode (([1, 0, 2] : List ℕ), ([0, 1, 0] : List ℕ))) = true ∧
    rnaDesignExtensionDec (bitEncode (([1, 0, 2] : List ℕ), ([0, 0, 0] : List ℕ))) = true := by
  simp only [rnaDesignExtensionDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor <;>
    exact ⟨{(0, 2)}, [.G, .A, .C], by decide, by simp [IsExtension, baseCode], isDesignFor_gac⟩

/-- **The empty instance** is a yes-instance: the empty sequence is a design for the empty set of
pairs. -/
example : rnaDesignExtensionDec (bitEncode (([] : List ℕ), ([] : List ℕ))) = true := by
  simp only [rnaDesignExtensionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨∅, [], rfl, List.Forall₂.nil, isDesignFor_of_forall_subset (by constructor <;> simp)
    fun P hP p hp => ?_⟩
  obtain ⟨h, -⟩ := mem_isStructure hP hp
  exact absurd h (Nat.not_lt_zero _)

/-- **A no-instance forced by the labelling.** The structure `(.)` with the labelling `CCG` is no
yes-instance: `CCG` also folds into `.()`, with as many pairs. -/
example : rnaDesignExtensionDec (bitEncode (([1, 0, 2] : List ℕ), ([2, 2, 3] : List ℕ))) =
    false := by
  simp only [rnaDesignExtensionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨R, s, hR, hs, hd⟩
  obtain ⟨b₀, b₁, b₂, rfl⟩ : ∃ b₀ b₁ b₂, s = [b₀, b₁, b₂] := by
    rcases hs with _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | _⟩⟩⟩
    exact ⟨_, _, _, rfl⟩
  have hbases : b₀ = .C ∧ b₁ = .C ∧ b₂ = .G := by
    simp only [IsExtension, List.forall₂_cons, List.Forall₂.nil, and_true] at hs
    refine ⟨?_, ?_, ?_⟩ <;>
      [cases b₀; cases b₁; cases b₂] <;> simp [baseCode] at hs ⊢
  obtain ⟨rfl, rfl, rfl⟩ := hbases
  have hmax : IsMaxArcSet (allowedPair false) [.C, .C, .G] {(1, 2)} :=
    ⟨⟨by simp, by simp [allowedPair], by simp, by simp⟩, fun Q hQ =>
      (card_le_nussinov _ 0 _ Q hQ).trans (by simp [nussinov, listMax, List.finRange, allowedPair])⟩
  obtain rfl := (hd _).mp hmax
  exact absurd hR (by decide)

/-- **A structure word that is not well nested** gives a no-instance: in `)(` the closing
parenthesis comes first. -/
example : rnaDesignExtensionDec (bitEncode (([2, 1] : List ℕ), ([0, 0] : List ℕ))) = false := by
  simp only [rnaDesignExtensionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨R, s, hR, -, hd⟩
  have h0 : (if ∃ p ∈ R, p.1 = 0 then 1 else if ∃ p ∈ R, p.2 = 0 then 2 else 0) = 2 :=
    Option.some.inj (congrArg List.head? hR)
  obtain ⟨p, hp, hp₂⟩ : ∃ p ∈ R, p.2 = 0 := by
    by_contra h
    split_ifs at h0
    omega
  have := ((hd R).mpr rfl).1.loop p hp
  omega

/-- The parameters of the exact algorithms read off an encoded instance: the structure `(.)` has
length `3`, and the labelling `?A?` leaves `2` positions unlabelled; the empty bitstring encodes
no instance. -/
example : structureLength (bitEncode (([1, 0, 2] : List ℕ), ([0, 1, 0] : List ℕ))) = 3 ∧
    unlabelledCount (bitEncode (([1, 0, 2] : List ℕ), ([0, 1, 0] : List ℕ))) = 2 ∧
    structureLength [] = 0 ∧ rnaDesignExtensionDec [] = false := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> simp [structureLength, unlabelledCount]

end DomainsTest.Biology.ComputationalBiology.RNADesignExtension
