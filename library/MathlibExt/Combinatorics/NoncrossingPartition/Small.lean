/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by Tsutomu Okano (@toskua) with Meta Muse;
ported with permission.
-/

module

public import MathlibExt.Combinatorics.NoncrossingPartition.Operations
import MathlibExt.Combinatorics.Finpartition.Card
import MathlibExt.Combinatorics.Finpartition.Atomise
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Embedding.Set

/-!
# Small-arity classification for noncrossing partitions

This file classifies noncrossing partitions through arity three and gives
finite equivalences used to evaluate sums over proper partitions.
-/

@[expose] public section

open Finpartition Finset

namespace NoncrossingPartition

/-- **Noncrossing partitions of one point are indiscrete.** Every noncrossing partition of the
one-point set $\{0\}$ equals the indiscrete noncrossing partition of $\{0\}$. -/
theorem eq_indiscrete_one (P : NoncrossingPartition 1) : P = indiscrete 1 := by
  rw [eq_indiscrete_iff_val_eq_top]
  have hs : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  rw [Finpartition.eq_top_iff_card_parts_eq_one P.val hs]
  have h_ge : 1 ≤ P.val.parts.card :=
    Finpartition.one_le_card_parts_of_nonempty P.val hs
  have h_le : P.val.parts.card ≤ 1 := by
    have h := Finpartition.card_parts_le_card (P := P.val)
    have h_univ : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
    omega
  omega

/-- **The discrete and indiscrete partitions of a two-element set differ.** The discrete
noncrossing partition of $\{0, 1\}$ is not equal to the indiscrete noncrossing partition of
$\{0, 1\}$. -/
theorem discrete_two_ne_indiscrete_two : discrete 2 ≠ indiscrete 2 := by
  intro h
  have h_discrete : (discrete 2).val.parts.card = 2 := by
    rw [discrete_parts, card_map]
    simp
  have h_indiscrete : (indiscrete 2).val.parts.card = 1 := by
    rw [indiscrete_parts_pos (by decide)]
    simp
  have h_eq : (discrete 2).val.parts.card = (indiscrete 2).val.parts.card := by
    rw [h]
  rw [h_discrete, h_indiscrete] at h_eq
  exact absurd h_eq (by decide)

/-- **Classification of noncrossing partitions of a two-element set.** Every noncrossing partition
of $\{0, 1\}$ is either the discrete or the indiscrete noncrossing partition of $\{0, 1\}$. -/
theorem eq_discrete_or_indiscrete_two (P : NoncrossingPartition 2) :
    P = discrete 2 ∨ P = indiscrete 2 := by
  have hs : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  have h_le : P.val.parts.card ≤ 2 := by
    have h := Finpartition.card_parts_le_card (P := P.val)
    have h_univ : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    omega
  have h_ge : 1 ≤ P.val.parts.card :=
    Finpartition.one_le_card_parts_of_nonempty P.val hs
  have h_choice : P.val.parts.card = 1 ∨ P.val.parts.card = 2 := by omega
  rcases h_choice with h1 | h2
  · right
    rw [eq_indiscrete_iff_val_eq_top, Finpartition.eq_top_iff_card_parts_eq_one P.val hs]
    exact h1
  · left
    rw [eq_discrete_iff_val_eq_bot, eq_bot_iff_card_parts_eq_card]
    have h_univ : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    omega

/-- Provide `Unique (NoncrossingPartition 1)` via `eq_indiscrete_one`. -/
instance : Unique (NoncrossingPartition 1) where
  default := indiscrete 1
  uniq P := eq_indiscrete_one P

/-- **Noncrossing partitions of the empty set.** There is exactly one noncrossing partition of the
empty set, that is, of $\{0, \dots, n-1\}$ for $n = 0$. -/
@[simp]
theorem card_zero : Fintype.card (NoncrossingPartition 0) = 1 :=
  Fintype.card_unique

/-- **Noncrossing partitions of a one-element set.** There is exactly one noncrossing partition
of $\{0\}$. -/
@[simp]
theorem card_one : Fintype.card (NoncrossingPartition 1) = 1 :=
  Fintype.card_unique

def twoEquiv : NoncrossingPartition 2 ≃ Fin 2 where
  toFun P := if P = discrete 2 then 0 else 1
  invFun
    | 0 => discrete 2
    | 1 => indiscrete 2
  left_inv P := by
    by_cases h : P = discrete 2
    · simp [h]
    · have hP : P = indiscrete 2 := by
        rcases eq_discrete_or_indiscrete_two P with hD | hI
        · exact absurd hD h
        · exact hI
      have h_if : (if P = discrete 2 then (0 : Fin 2) else 1) = 1 := ite_eq_right h
      calc (match (if P = discrete 2 then (0 : Fin 2) else 1) with
            | 0 => discrete 2
            | 1 => indiscrete 2) = indiscrete 2 := by rw [h_if]
        _ = P := hP.symm
  right_inv
    | 0 => by simp
    | 1 => by
      have h_ne : ¬ indiscrete 2 = discrete 2 := fun h => discrete_two_ne_indiscrete_two h.symm
      simp [h_ne]

/-- **Noncrossing partitions of a two-element set.** There are exactly two noncrossing partitions
of $\{0, 1\}$. -/
@[simp]
theorem card_two : Fintype.card (NoncrossingPartition 2) = 2 := by
  rw [Fintype.card_congr twoEquiv]
  simp

@[simp]
theorem twoEquiv_apply_discrete : twoEquiv (discrete 2) = 0 := by
  simp [twoEquiv]

@[simp]
theorem twoEquiv_apply_indiscrete : twoEquiv (indiscrete 2) = 1 := by
  have h_ne : ¬ indiscrete 2 = discrete 2 := fun h => discrete_two_ne_indiscrete_two h.symm
  simp [twoEquiv, h_ne]

@[simp]
theorem twoEquiv_symm_apply_zero : (twoEquiv.symm 0) = discrete 2 := rfl

@[simp]
theorem twoEquiv_symm_apply_one : (twoEquiv.symm 1) = indiscrete 2 := rfl

/-- **The proper noncrossing partition of two points.** Call a noncrossing partition of $\{0, 1\}$
proper if it is not the indiscrete one. This is the bijection from a one-element set onto the set
of proper noncrossing partitions of $\{0, 1\}$, sending its element to the discrete noncrossing
partition; in particular the discrete partition is the only proper one. -/
def properTwoEquiv : Unit ≃ { P : NoncrossingPartition 2 // P ≠ indiscrete 2 } where
  toFun _ := ⟨discrete 2, discrete_two_ne_indiscrete_two⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    intro ⟨P, hP⟩
    have h_eq : P = discrete 2 := by
      rcases eq_discrete_or_indiscrete_two P with hD | hI
      · exact hD
      · exact absurd hI hP
    exact Subtype.ext h_eq.symm

@[simp]
theorem properTwoEquiv_apply : properTwoEquiv () = ⟨discrete 2, discrete_two_ne_indiscrete_two⟩ :=
  rfl

@[simp]
theorem properTwoEquiv_symm_apply (P : NoncrossingPartition 2) (hP : P ≠ indiscrete 2) :
    properTwoEquiv.symm ⟨P, hP⟩ = () :=
  rfl

/-!
### Arity three – two-block constructor and classification
-/

/-- **Two-block partition of three points.** For $a \in \{0, 1, 2\}$, this is the noncrossing
partition of $\{0, 1, 2\}$ whose blocks are $\{a\}$ and $\{0, 1, 2\} \setminus \{a\}$. -/
def twoBlockPartition (a : Fin 3) : NoncrossingPartition 3 :=
  ⟨Finpartition.atomise Finset.univ ({ {a} } : Finset (Finset (Fin 3))),
    isNoncrossing_of_le_three (by decide) _⟩

@[simp]
theorem twoBlockPartition_parts (a : Fin 3) :
    (twoBlockPartition a).val.parts = { {a}, Finset.univ.erase a } := by
  simpa only [twoBlockPartition, sdiff_singleton_eq_erase] using
    Finpartition.atomise_singleton_parts (subset_univ {a}) (singleton_nonempty a)
      univ_nontrivial.sdiff_singleton_nonempty

@[simp]
theorem twoBlockPartition_parts_card (a : Fin 3) :
    (twoBlockPartition a).val.parts.card = 2 := by
  rw [twoBlockPartition_parts]
  exact card_pair (by decide +revert)

private lemma twoBlockPartition_injective :
    Function.Injective (twoBlockPartition : Fin 3 → NoncrossingPartition 3) := by
  apply Function.Injective.of_comp (f := fun P : NoncrossingPartition 3 => P.val.parts)
  simp only [Function.Injective, Function.comp_apply, twoBlockPartition_parts]
  decide

private lemma twoBlockPartition_surjective_on_two_blocks (P : NoncrossingPartition 3)
    (h_card : P.val.parts.card = 2) : ∃ a, P = twoBlockPartition a := by
  obtain ⟨B, C, hne, hparts⟩ := card_eq_two.mp h_card
  have hB : B ∈ P.val.parts := by simp [hparts]
  have hC : C ∈ P.val.parts := by simp [hparts]
  have hd : Disjoint B C := P.val.disjoint hB hC hne
  have hu : B ∪ C = univ := by simpa [hparts] using P.val.biUnion_parts
  have hsingle : ∃ a, B = {a} ∨ C = {a} := by
    rw [exists_or, ← card_eq_one, ← card_eq_one]
    have hsum : B.card + C.card = 3 := by
      rw [← card_union_of_disjoint hd, hu, card_fin]
    have hBpos := P.val.one_le_card_of_mem_parts hB
    have hCpos := P.val.one_le_card_of_mem_parts hC
    omega
  obtain ⟨a, ha⟩ := hsingle
  refine ⟨a, ext (Finpartition.ext ?_)⟩
  rw [hparts, twoBlockPartition_parts, ← sdiff_singleton_eq_erase, ← hu]
  rcases ha with h | h
  · rw [← h, union_sdiff_cancel_left hd]
  · rw [← h, union_sdiff_cancel_right hd, pair_comm]

/-- **Noncrossing partitions of three points have one, two or three blocks.** Every noncrossing
partition of $\{0, 1, 2\}$ has one, two, or three blocks. -/
theorem three_card_one_two_three (P : NoncrossingPartition 3) :
    P.val.parts.card = 1 ∨ P.val.parts.card = 2 ∨ P.val.parts.card = 3 := by
  have h_le : P.val.parts.card ≤ 3 := by
    have h := Finpartition.card_parts_le_card (P := P.val)
    have h_univ : (Finset.univ : Finset (Fin 3)).card = 3 := Finset.card_fin 3
    omega
  have hs : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  have h_ge : 1 ≤ P.val.parts.card :=
    Finpartition.one_le_card_parts_of_nonempty P.val hs
  omega

/-- **A noncrossing partition of three points with one block is indiscrete.** If a noncrossing
partition $P$ of $\{0, 1, 2\}$ has exactly one block, then $P$ is the indiscrete noncrossing
partition of $\{0, 1, 2\}$. -/
theorem eq_indiscrete_of_card_one_three (P : NoncrossingPartition 3)
    (h_card : P.val.parts.card = 1) : P = indiscrete 3 := by
  rw [eq_indiscrete_iff_val_eq_top]
  have hs : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  rw [Finpartition.eq_top_iff_card_parts_eq_one P.val hs]
  exact h_card

/-- **A noncrossing partition of three points with three blocks is discrete.** If a noncrossing
partition $P$ of $\{0, 1, 2\}$ has exactly three blocks, then $P$ is the discrete noncrossing
partition of $\{0, 1, 2\}$. -/
theorem eq_discrete_of_card_three_three (P : NoncrossingPartition 3)
    (h_card : P.val.parts.card = 3) : P = discrete 3 := by
  rw [eq_discrete_iff_val_eq_bot, eq_bot_iff_card_parts_eq_card]
  have h_univ : (Finset.univ : Finset (Fin 3)).card = 3 := Finset.card_fin 3
  omega

/-- **Classification of noncrossing partitions of a three-element set.** Every noncrossing
partition $P$ of $\{0, 1, 2\}$ is the discrete noncrossing partition of $\{0, 1, 2\}$, the
indiscrete noncrossing partition of $\{0, 1, 2\}$, or, for some $a \in \{0, 1, 2\}$, the
two-block noncrossing partition whose blocks are $\{a\}$ and $\{0, 1, 2\} \setminus \{a\}$. -/
theorem eq_discrete_or_indiscrete_or_twoBlock_three (P : NoncrossingPartition 3) :
    P = discrete 3 ∨ P = indiscrete 3 ∨ ∃ a : Fin 3, P = twoBlockPartition a := by
  have h_card := three_card_one_two_three P
  rcases h_card with h1 | h2 | h3
  · exact Or.inr (Or.inl (eq_indiscrete_of_card_one_three P h1))
  · have h_exists := twoBlockPartition_surjective_on_two_blocks P h2
    exact Or.inr (Or.inr h_exists)
  · exact Or.inl (eq_discrete_of_card_three_three P h3)

/-- **The discrete and indiscrete partitions of a three-element set differ.** The discrete
noncrossing partition of $\{0, 1, 2\}$ is not equal to the indiscrete noncrossing partition of
$\{0, 1, 2\}$. -/
theorem discrete_three_ne_indiscrete_three :
    discrete 3 ≠ indiscrete 3 := by
  intro h
  have h_discrete : (discrete 3).val.parts.card = 3 := by
    rw [discrete_parts, Finset.card_map]
    simp
  have h_indiscrete : (indiscrete 3).val.parts.card = 1 := by
    rw [indiscrete_parts_pos (by decide)]
    simp
  have h_card : (discrete 3).val.parts.card = (indiscrete 3).val.parts.card := by
    rw [h]
  omega

/-- **The two-block partitions of three points are not indiscrete.** For every
$a \in \{0, 1, 2\}$, the noncrossing partition of $\{0, 1, 2\}$ with blocks $\{a\}$ and
$\{0, 1, 2\} \setminus \{a\}$ is different from the indiscrete noncrossing partition of
$\{0, 1, 2\}$. -/
theorem twoBlockPartition_ne_indiscrete_three (a : Fin 3) :
    twoBlockPartition a ≠ indiscrete 3 := by
  intro h
  have h_indiscrete : (indiscrete 3).val.parts.card = 1 := by
    rw [indiscrete_parts_pos (by decide)]
    simp
  have h_card : (twoBlockPartition a).val.parts.card =
      (indiscrete 3).val.parts.card := by rw [h]
  rw [twoBlockPartition_parts_card, h_indiscrete] at h_card
  exact absurd h_card (by decide)

/-- **Enumerating the two-block noncrossing partitions of three points.** The map sending
$a \in \{0, 1, 2\}$ to the partition of $\{0, 1, 2\}$ with blocks $\{a\}$ and
$\{0, 1, 2\} \setminus \{a\}$ is a bijection from $\{0, 1, 2\}$ onto the set of noncrossing
partitions of $\{0, 1, 2\}$ with exactly two blocks. -/
noncomputable def twoBlockEquiv :
    Fin 3 ≃ { P : NoncrossingPartition 3 // P.val.parts.card = 2 } :=
  Equiv.ofBijective
    (fun a => ⟨twoBlockPartition a, twoBlockPartition_parts_card a⟩)
    ⟨by
      intro a b h_eq
      have h_val : twoBlockPartition a = twoBlockPartition b := by
        have := congrArg Subtype.val h_eq
        exact this
      exact twoBlockPartition_injective h_val,
     by
      intro ⟨P, hP⟩
      obtain ⟨a, ha⟩ := twoBlockPartition_surjective_on_two_blocks P hP
      exact ⟨a, Subtype.ext ha.symm⟩⟩

@[simp]
theorem twoBlockEquiv_apply (a : Fin 3) :
    (twoBlockEquiv a).val = twoBlockPartition a :=
  rfl

@[simp]
theorem twoBlockEquiv_apply_parts_card (a : Fin 3) :
    (twoBlockEquiv a).val.val.parts.card = 2 :=
  twoBlockPartition_parts_card a

/-- **Enumerating the proper noncrossing partitions of three points.** Call a noncrossing
partition of $\{0, 1, 2\}$ proper if it is not the indiscrete one. Adjoin an extra element $\ast$
to $\{0, 1, 2\}$; this is the bijection from $\{\ast, 0, 1, 2\}$ onto the set of proper
noncrossing partitions of $\{0, 1, 2\}$ that sends $\ast$ to the discrete noncrossing partition
and each $a \in \{0, 1, 2\}$ to the noncrossing partition with blocks $\{a\}$ and
$\{0, 1, 2\} \setminus \{a\}$. -/
noncomputable def properThreeEquiv :
    Option (Fin 3) ≃ { P : NoncrossingPartition 3 // P ≠ indiscrete 3 } := by
  classical
  let optEquiv : Option (Fin 3) ≃ Unit ⊕ Fin 3 :=
    { toFun
      | none => Sum.inl ()
      | some a => Sum.inr a
      invFun
      | Sum.inl _ => none
      | Sum.inr a => some a
      left_inv := by
        intro o
        cases o <;> rfl
      right_inv := by
        intro s
        cases s with
        | inl u => cases u; rfl
        | inr _ => rfl }
  let discEquiv : Unit ≃ { P : NoncrossingPartition 3 // P = discrete 3 } :=
    { toFun _ := ⟨discrete 3, rfl⟩
      invFun _ := ()
      left_inv _ := rfl
      right_inv := fun ⟨P, hP⟩ => Subtype.ext hP.symm }
  have h_disj : Disjoint (fun P : NoncrossingPartition 3 => P = discrete 3)
                         (fun P => P.val.parts.card = 2) := by
    rw [Pi.disjoint_iff]
    intro P
    rw [Prop.disjoint_iff]
    rintro ⟨h1, h2⟩
    have h_disc : (discrete 3).val.parts.card = 3 := by
      rw [discrete_parts, Finset.card_map]
      simp
    have : P.val.parts.card = 3 := h1 ▸ h_disc
    omega
  have h_iff : ∀ P : NoncrossingPartition 3,
      (P = discrete 3 ∨ P.val.parts.card = 2) ↔ P ≠ indiscrete 3 := by
    intro P
    constructor
    · rintro (rfl | hcard) h_eq
      · exact discrete_three_ne_indiscrete_three h_eq
      · have h_ind_card : (indiscrete 3).val.parts.card = 1 := by
          rw [indiscrete_parts_pos (by decide)]
          simp
        have : P.val.parts.card = 1 := h_eq ▸ h_ind_card
        omega
    · intro h_ne
      have h_class := eq_discrete_or_indiscrete_or_twoBlock_three P
      rcases h_class with h_disc | h_ind | ⟨a, ha⟩
      · exact Or.inl h_disc
      · exact absurd h_ind h_ne
      · exact Or.inr (ha ▸ twoBlockPartition_parts_card a)
  let sumEquiv := discEquiv.sumCongr twoBlockEquiv
  let orSymm :=
    (subtypeOrEquiv (fun P : NoncrossingPartition 3 => P = discrete 3)
      (fun P => P.val.parts.card = 2) h_disj).symm
  let classEquiv :
      { P : NoncrossingPartition 3 // P = discrete 3 ∨ P.val.parts.card = 2 } ≃
        { P : NoncrossingPartition 3 // P ≠ indiscrete 3 } :=
    Equiv.subtypeEquivProp (funext fun P => propext (h_iff P))
  exact optEquiv.trans (sumEquiv.trans (orSymm.trans classEquiv))

@[simp]
theorem properThreeEquiv_none :
    properThreeEquiv none =
      ⟨discrete 3, discrete_three_ne_indiscrete_three⟩ := by
  apply Subtype.ext
  rfl

@[simp]
theorem properThreeEquiv_some (a : Fin 3) :
    properThreeEquiv (some a) =
      ⟨twoBlockPartition a, twoBlockPartition_ne_indiscrete_three a⟩ := by
  apply Subtype.ext
  rfl

@[simp]
theorem properThreeEquiv_symm_discrete :
    properThreeEquiv.symm ⟨discrete 3, discrete_three_ne_indiscrete_three⟩ = none := by
  exact properThreeEquiv.symm_apply_eq.mpr properThreeEquiv_none.symm

@[simp]
theorem properThreeEquiv_symm_twoBlock (a : Fin 3) :
    properThreeEquiv.symm
        ⟨twoBlockPartition a, twoBlockPartition_ne_indiscrete_three a⟩ =
      some a := by
  exact properThreeEquiv.symm_apply_eq.mpr (properThreeEquiv_some a).symm

/-- **Noncrossing partitions of a three-element set.** There are exactly five noncrossing
partitions of $\{0, 1, 2\}$. -/
@[simp]
theorem card_three : Fintype.card (NoncrossingPartition 3) = 5 := by
  classical
  have h_eq_indiscrete : { P : NoncrossingPartition 3 // P = indiscrete 3 } ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨indiscrete 3, rfl⟩
      left_inv := fun ⟨_, h⟩ => Subtype.ext h.symm
      right_inv := fun _ => rfl }
  have h_eq_proper : { P : NoncrossingPartition 3 // P ≠ indiscrete 3 } ≃ Option (Fin 3) :=
    properThreeEquiv.symm
  have h_sum : NoncrossingPartition 3 ≃ Unit ⊕ Option (Fin 3) :=
    Equiv.trans (Equiv.sumCompl (fun P => P = indiscrete 3)).symm
      (Equiv.sumCongr h_eq_indiscrete h_eq_proper)
  calc Fintype.card (NoncrossingPartition 3)
      = Fintype.card (Unit ⊕ Option (Fin 3)) := Fintype.card_congr h_sum
    _ = 5 := by simp

end NoncrossingPartition
