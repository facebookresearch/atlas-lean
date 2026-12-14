/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Family
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Ring.Parity

/-!
# Hurdles and fortresses of a noncrossing family

For a noncrossing family `𝒰` of blocks, the leaves are the blocks separating no two others, a
superhurdle is a leaf whose removal turns a non-leaf into a leaf, and the family is a fortress
when its number of leaves is odd and all its leaves are superhurdles. The quantity `tau` is the
number of leaves, plus one for a fortress. It is the least cost of clearing the family by moves
that delete one block (cost one) or all the blocks between two blocks (cost two): `tau_le_of_clr`
and `exists_clr`. This is the cover of the tree of unoriented components of Theorem 3 of the
reference below; here the tree is the separation relation `Sep` of `Family`, and the proof of both
bounds is derived from its tree properties.

## References

* [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
  (Theorem 3)][bergeron2004]
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

variable {α : Type*} (P : α → Finset ℕ)

/-- `U` is a leaf of `𝒰`: it separates no two other members. -/
def IsLeaf (𝒰 : Finset α) (U : α) : Prop :=
  U ∈ 𝒰 ∧ ¬ ∃ V ∈ 𝒰, ∃ W ∈ 𝒰, V ≠ U ∧ W ≠ U ∧ Sep P U V W

open Classical in
/-- The leaves of `𝒰`. -/
noncomputable def leaves (𝒰 : Finset α) : Finset α := 𝒰.filter (IsLeaf P 𝒰)

variable [DecidableEq α] in
/-- `U` is a superhurdle of `𝒰`: a leaf whose removal makes a non-leaf a leaf. -/
def IsSuper (𝒰 : Finset α) (U : α) : Prop :=
  IsLeaf P 𝒰 U ∧ ∃ V ∈ 𝒰, ¬ IsLeaf P 𝒰 V ∧ IsLeaf P (𝒰.erase U) V

variable [DecidableEq α] in
/-- `𝒰` is a fortress: an odd number of leaves, all of them superhurdles. -/
def IsFort (𝒰 : Finset α) : Prop :=
  Odd (leaves P 𝒰).card ∧ ∀ U, IsLeaf P 𝒰 U → IsSuper P 𝒰 U

open Classical in
variable [DecidableEq α] in
/-- The number of leaves, plus one for a fortress. -/
noncomputable def tau (𝒰 : Finset α) : ℕ := (leaves P 𝒰).card + if IsFort P 𝒰 then 1 else 0

variable {P}

theorem mem_leaves {𝒰 : Finset α} {U : α} : U ∈ leaves P 𝒰 ↔ IsLeaf P 𝒰 U := by
  classical
  unfold leaves
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem IsLeaf.mem {𝒰 : Finset α} {U : α} (h : IsLeaf P 𝒰 U) : U ∈ 𝒰 := h.1

/-- Leaves persist in subfamilies. -/
theorem IsLeaf.mono {𝒰 𝒰₁ : Finset α} {U : α} (h : IsLeaf P 𝒰 U) (hsub : 𝒰₁ ⊆ 𝒰) (hU : U ∈ 𝒰₁) :
    IsLeaf P 𝒰₁ U :=
  ⟨hU, fun ⟨V, hV, W, hW, h1, h2, h3⟩ => h.2 ⟨V, hsub hV, W, hsub hW, h1, h2, h3⟩⟩

variable {𝒲 : Finset α}

section Tree

variable (hW : NCFam P 𝒲) {𝒰 : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲)
include hW h𝒰

/-- With a root `R`, a member other than `R` is a leaf exactly when it separates no member from the
root. -/
theorem isLeaf_iff_root {R V : α} (hR : R ∈ 𝒰) (hV : V ∈ 𝒰) (hVR : V ≠ R) :
    IsLeaf P 𝒰 V ↔ ∀ W ∈ 𝒰, ¬ Sep P V W R := by
  constructor
  · intro h W hWm hs
    exact h.2 ⟨W, hWm, R, hR, (Ne.symm hs.1), hVR.symm, hs⟩
  · intro h
    refine ⟨hV, fun ⟨X, hX, Y, hY, hXV, hYV, hs⟩ => ?_⟩
    have h1 := h X hX
    have h2 : ¬ Sep P V R Y := fun hc => h Y hY (sep_symm hc)
    exact not_sep_trans hW (h𝒰 hV) (h𝒰 hX) (h𝒰 hR) (h𝒰 hY) (Ne.symm hXV) hVR (Ne.symm hYV) h1 h2 hs

open Classical in
/-- The members separated from the root `R` by `V`. -/
noncomputable def desc (𝒰 : Finset α) (R V : α) : Finset α := 𝒰.filter fun W => Sep P V W R

omit hW h𝒰 in
theorem mem_desc {𝒰 : Finset α} {R V W : α} : W ∈ desc (P := P) 𝒰 R V ↔ W ∈ 𝒰 ∧ Sep P V W R := by
  classical
  unfold desc; simp only [Finset.mem_filter]

/-- A non-leaf other than the root has a leaf that it separates from the root. -/
theorem exists_leaf_below {R K : α} (hR : R ∈ 𝒰) (hK : K ∈ 𝒰) (hKR : K ≠ R)
    (hnl : ¬ IsLeaf P 𝒰 K) : ∃ D, IsLeaf P 𝒰 D ∧ Sep P K D R := by
  have hne : (desc (P := P) 𝒰 R K).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    apply hnl
    rw [isLeaf_iff_root hW h𝒰 hR hK hKR]
    intro W hWm hs
    have : W ∈ desc (P := P) 𝒰 R K := mem_desc.mpr ⟨hWm, hs⟩
    rw [hc] at this
    exact absurd this (Finset.notMem_empty _)
  classical
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image _ (fun D => (desc (P := P) 𝒰 R D).card) hne
  obtain ⟨hD𝒰, hKD⟩ := mem_desc.mp hD
  have hDR : D ≠ R := sep_ne hW (h𝒰 hK) (h𝒰 hD𝒰) hKD
  refine ⟨D, ?_, hKD⟩
  rw [isLeaf_iff_root hW h𝒰 hR hD𝒰 hDR]
  intro W hWm hs
  have hKW : Sep P K W R := sep_trans hW (h𝒰 hK) (h𝒰 hD𝒰) (h𝒰 hWm) (h𝒰 hR) hKD hs
  have hsub : desc (P := P) 𝒰 R W ⊆ desc (P := P) 𝒰 R D := by
    intro X hX
    obtain ⟨hX𝒰, hX⟩ := mem_desc.mp hX
    exact mem_desc.mpr ⟨hX𝒰, sep_trans hW (h𝒰 hD𝒰) (h𝒰 hWm) (h𝒰 hX𝒰) (h𝒰 hR) hs hX⟩
  have hWnot : W ∉ desc (P := P) 𝒰 R W := fun h => (mem_desc.mp h).2.1 rfl
  have hWin : W ∈ desc (P := P) 𝒰 R D := mem_desc.mpr ⟨hWm, hs⟩
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => hWnot (e ▸ hWin)⟩)
  have hmin' := hmin W (mem_desc.mpr ⟨hWm, hKW⟩)
  omega

variable [DecidableEq α] in
/-- A family with a member other than `R` has a leaf other than `R`. -/
theorem exists_leaf_ne {R : α} (hR : R ∈ 𝒰) (hne : (𝒰.erase R).Nonempty) :
    ∃ D, IsLeaf P 𝒰 D ∧ D ≠ R := by
  obtain ⟨V, hV⟩ := hne
  rw [Finset.mem_erase] at hV
  by_cases hl : IsLeaf P 𝒰 V
  · exact ⟨V, hl, hV.1⟩
  · obtain ⟨D, hD, hs⟩ := exists_leaf_below hW h𝒰 hR hV.2 hV.1 hl
    exact ⟨D, hD, sep_ne hW (h𝒰 hV.2) (h𝒰 hD.1) hs⟩

/-- A family with two members has two leaves. -/
theorem two_leaves (h2 : 2 ≤ 𝒰.card) : ∃ A B, IsLeaf P 𝒰 A ∧ IsLeaf P 𝒰 B ∧ A ≠ B := by
  obtain ⟨R, hR⟩ : 𝒰.Nonempty := Finset.card_pos.mp (by omega)
  classical
  have hne : (𝒰.erase R).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hR]; omega
  obtain ⟨A, hA, hAR⟩ := exists_leaf_ne hW h𝒰 hR hne
  have hne' : (𝒰.erase A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hA.1]; omega
  obtain ⟨B, hB, hBA⟩ := exists_leaf_ne hW h𝒰 hA.1 hne'
  exact ⟨A, B, hA, hB, hBA.symm⟩

end Tree

section Path

variable (hW : NCFam P 𝒲)
include hW

/-- The middle one of three blocks on a branch separates the other two: if `L` is between `M` and
the root `A`, and `M` is between `U` and `A`, then `M` separates `L` from `U`. -/
theorem sep_mid {L M U A : α} (hL : L ∈ 𝒲) (hM : M ∈ 𝒲) (hU : U ∈ 𝒲) (hA : A ∈ 𝒲)
    (h1 : Sep P L M A) (h2 : Sep P M U A) : Sep P M L U := by
  by_contra hc
  have h3 : ¬ Sep P M L A := sep_asymm hW hL hM hA h1
  have h4 : ¬ Sep P M U L := fun h => hc (sep_symm h)
  exact not_sep_trans hW hM hU hL hA h2.1 (Ne.symm h1.1) h2.2.1 h4 h3 h2

open Classical in
/-- The blocks of `𝒲` between `A` and `B`, with `A` and `B`. -/
noncomputable def pathSet (P : α → Finset ℕ) (𝒲 : Finset α) (A B : α) : Finset α :=
  𝒲.filter fun K => K = A ∨ K = B ∨ Sep P K A B

omit hW in
theorem mem_pathSet {A B K : α} :
    K ∈ pathSet P 𝒲 A B ↔ K ∈ 𝒲 ∧ (K = A ∨ K = B ∨ Sep P K A B) := by
  classical
  unfold pathSet
  simp only [Finset.mem_filter]

/-- Two distinct blocks other than `A` on the path from the root `A` to `B` are comparable: one
separates the other from `A`. -/
theorem path_cmp {A B K K' : α} (hA : A ∈ 𝒲) (hB : B ∈ 𝒲) (hK : K ∈ pathSet P 𝒲 A B)
    (hK' : K' ∈ pathSet P 𝒲 A B) (hKA : K ≠ A) (hK'A : K' ≠ A) (hne : K ≠ K') :
    Sep P K K' A ∨ Sep P K' K A := by
  obtain ⟨hK𝒲, hKc⟩ := mem_pathSet.mp hK
  obtain ⟨hK'𝒲, hK'c⟩ := mem_pathSet.mp hK'
  by_cases hKB : K = B
  · subst hKB
    right
    rcases hK'c with e | e | e
    · exact absurd e hK'A
    · exact absurd e.symm hne
    · exact sep_symm e
  by_cases hK'B : K' = B
  · subst hK'B
    left
    rcases hKc with e | e | e
    · exact absurd e hKA
    · exact absurd e hKB
    · exact sep_symm e
  have s1 : Sep P K B A := by
    rcases hKc with e | e | e
    · exact absurd e hKA
    · exact absurd e hKB
    · exact sep_symm e
  have s2 : Sep P K' B A := by
    rcases hK'c with e | e | e
    · exact absurd e hK'A
    · exact absurd e hK'B
    · exact sep_symm e
  rcases sep_chain hW hK𝒲 hK'𝒲 hB hA s1 s2 with e | e | e
  · exact absurd e hne
  · exact Or.inl e
  · exact Or.inr e

/-- **Blocks on a path form a chain**: among three blocks on the path between `A` and `B`, one
separates the other two. -/
theorem path_triple {A B K1 K2 K3 : α} (hA : A ∈ 𝒲) (hB : B ∈ 𝒲) (h1 : K1 ∈ pathSet P 𝒲 A B)
    (h2 : K2 ∈ pathSet P 𝒲 A B) (h3 : K3 ∈ pathSet P 𝒲 A B) (d12 : K1 ≠ K2) (d13 : K1 ≠ K3)
    (d23 : K2 ≠ K3) : Sep P K1 K2 K3 ∨ Sep P K2 K1 K3 ∨ Sep P K3 K1 K2 := by
  have m1 := (mem_pathSet.mp h1).1
  have m2 := (mem_pathSet.mp h2).1
  have m3 := (mem_pathSet.mp h3).1
  by_cases a1 : K1 = A
  · subst a1
    have a2 : K2 ≠ K1 := Ne.symm d12
    have a3 : K3 ≠ K1 := Ne.symm d13
    rcases path_cmp hW hA hB h2 h3 a2 a3 d23 with c | c
    · exact Or.inr (Or.inl (sep_symm c))
    · exact Or.inr (Or.inr (sep_symm c))
  by_cases a2 : K2 = A
  · subst a2
    rcases path_cmp hW hA hB h1 h3 a1 (Ne.symm d23) d13 with c | c
    · exact Or.inl (sep_symm c)
    · exact Or.inr (Or.inr c)
  by_cases a3 : K3 = A
  · subst a3
    rcases path_cmp hW hA hB h1 h2 a1 a2 d12 with c | c
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
  have c12 := path_cmp hW hA hB h1 h2 a1 a2 d12
  have c13 := path_cmp hW hA hB h1 h3 a1 a3 d13
  have c23 := path_cmp hW hA hB h2 h3 a2 a3 d23
  have cyc : ∀ {X Y Z : α}, X ∈ 𝒲 → Y ∈ 𝒲 → Z ∈ 𝒲 → Sep P X Y A → Sep P Y Z A → Sep P Z X A →
      False := fun hX hY hZ s1 s2 s3 => sep_asymm hW hX hZ hA (sep_trans hW hX hY hZ hA s1 s2) s3
  rcases c12 with c12 | c12 <;> rcases c13 with c13 | c13 <;> rcases c23 with c23 | c23
  · exact Or.inr (Or.inl (sep_mid hW m1 m2 m3 hA c12 c23))
  · exact Or.inr (Or.inr (sep_mid hW m1 m3 m2 hA c13 c23))
  · exact (cyc m1 m2 m3 c12 c23 c13).elim
  · exact Or.inl (sep_symm (sep_mid hW m3 m1 m2 hA c13 c12))
  · exact Or.inl (sep_mid hW m2 m1 m3 hA c12 c13 |> sep_symm |> sep_symm)
  · exact (cyc m1 m3 m2 c13 c23 c12).elim
  · exact Or.inr (Or.inr (sep_symm (sep_mid hW m2 m3 m1 hA c23 c13)))
  · exact Or.inr (Or.inl (sep_symm (sep_mid hW m3 m2 m1 hA c23 c12)))

end Path

section Bound

variable [DecidableEq α] {𝒰 : Finset α}

/-- No three leaves lie in a set whose members form a chain. -/
theorem card_leaves_inter_le {S : Finset α}
    (hchain : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X ≠ Y → X ≠ Z → Y ≠ Z →
      Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y) : (leaves P 𝒰 ∩ S).card ≤ 2 := by
  by_contra hc
  rw [not_le, Finset.two_lt_card_iff] at hc
  obtain ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ⟩ := hc
  rw [Finset.mem_inter, mem_leaves] at hX hY hZ
  rcases hchain X hX.2 Y hY.2 Z hZ.2 hXY hXZ hYZ with h | h | h
  · exact hX.1.2 ⟨Y, hY.1.1, Z, hZ.1.1, Ne.symm hXY, Ne.symm hXZ, h⟩
  · exact hY.1.2 ⟨X, hX.1.1, Z, hZ.1.1, hXY, Ne.symm hYZ, h⟩
  · exact hZ.1.2 ⟨X, hX.1.1, Y, hY.1.1, hXZ, hYZ, h⟩

theorem tau_ge_card (𝒰 : Finset α) : (leaves P 𝒰).card ≤ tau P 𝒰 := by
  unfold tau; omega

theorem not_fort_tau {𝒰 : Finset α} (h : ¬ IsFort P 𝒰) : tau P 𝒰 = (leaves P 𝒰).card := by
  unfold tau; simp [h]

theorem fort_tau {𝒰 : Finset α} (h : IsFort P 𝒰) : tau P 𝒰 = (leaves P 𝒰).card + 1 := by
  unfold tau; simp [h]

/-- Deleting two leaves of a fortress that lie in a chain, when no other leaf appears, leaves a
fortress: the other leaves keep their witnesses. -/
theorem fort_sdiff {𝒰 S : Finset α} (hF : IsFort P 𝒰)
    (hchain : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X ≠ Y → X ≠ Z → Y ≠ Z →
      Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y)
    (hcard : (leaves P 𝒰 ∩ S).card = 2) (hEq : leaves P (𝒰 \ S) = leaves P 𝒰 \ S) :
    IsFort P (𝒰 \ S) := by
  have hsub : 𝒰 \ S ⊆ 𝒰 := Finset.sdiff_subset
  have hc := Finset.card_sdiff_add_card_inter (leaves P 𝒰) S
  obtain ⟨hodd, hsup⟩ := hF
  refine ⟨?_, fun C hC => ?_⟩
  · rw [Nat.odd_iff] at hodd ⊢
    rw [hEq]; omega
  · have hCmem : C ∈ leaves P 𝒰 \ S := hEq ▸ (mem_leaves.mpr hC)
    rw [Finset.mem_sdiff] at hCmem
    obtain ⟨hCΛ, hCS⟩ := hCmem
    obtain ⟨-, V, hV𝒰, hVnl, hVl⟩ := hsup C (mem_leaves.mp hCΛ)
    obtain ⟨C1, C2, hne, hpair⟩ := Finset.card_eq_two.mp hcard
    have hC1 : C1 ∈ leaves P 𝒰 ∩ S := by rw [hpair]; simp
    have hC2 : C2 ∈ leaves P 𝒰 ∩ S := by rw [hpair]; simp
    rw [Finset.mem_inter, mem_leaves] at hC1 hC2
    have hVS : V ∉ S := by
      intro hVS
      have n1 : V ≠ C1 := fun e => hVnl (e ▸ hC1.1)
      have n2 : V ≠ C2 := fun e => hVnl (e ▸ hC2.1)
      have n3 : C1 ≠ C := fun e => hCS (e ▸ hC1.2)
      have n4 : C2 ≠ C := fun e => hCS (e ▸ hC2.2)
      rcases hchain V hVS C1 hC1.2 C2 hC2.2 n1 n2 hne with h | h | h
      · exact hVl.2 ⟨C1, Finset.mem_erase.mpr ⟨n3, hC1.1.1⟩, C2,
          Finset.mem_erase.mpr ⟨n4, hC2.1.1⟩, Ne.symm n1, Ne.symm n2, h⟩
      · exact hC1.1.2 ⟨V, hV𝒰, C2, hC2.1.1, n1, hne.symm, h⟩
      · exact hC2.1.2 ⟨V, hV𝒰, C1, hC1.1.1, n2, hne, h⟩
    have hV' : V ∈ 𝒰 \ S := Finset.mem_sdiff.mpr ⟨hV𝒰, hVS⟩
    have hVC : V ≠ C := fun e => hVnl (e ▸ mem_leaves.mp hCΛ)
    refine ⟨hC, V, hV', fun hl => hVnl ?_, ?_⟩
    · have : V ∈ leaves P 𝒰 \ S := hEq ▸ (mem_leaves.mpr hl)
      exact mem_leaves.mp (Finset.mem_sdiff.mp this).1
    · exact hVl.mono (Finset.erase_subset_erase C hsub) (Finset.mem_erase.mpr ⟨hVC, hV'⟩)

/-- **Lower bound for deleting a chain.** Deleting a set of blocks that form a chain lowers `tau`
by at most two. -/
theorem tau_le_diff {𝒰 S : Finset α}
    (hchain : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X ≠ Y → X ≠ Z → Y ≠ Z →
      Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y) : tau P 𝒰 ≤ tau P (𝒰 \ S) + 2 := by
  set 𝒰' := 𝒰 \ S with h𝒰'
  have hsub : 𝒰' ⊆ 𝒰 := Finset.sdiff_subset
  have ha : leaves P 𝒰 \ S ⊆ leaves P 𝒰' := by
    intro x hx
    rw [Finset.mem_sdiff, mem_leaves] at hx
    rw [mem_leaves]
    exact hx.1.mono hsub (Finset.mem_sdiff.mpr ⟨hx.1.1, hx.2⟩)
  have hb := card_leaves_inter_le (P := P) (𝒰 := 𝒰) hchain
  have hc := Finset.card_sdiff_add_card_inter (leaves P 𝒰) S
  have hcard := Finset.card_le_card ha
  have hge := tau_ge_card (P := P) 𝒰'
  by_cases hF : IsFort P 𝒰
  · rw [fort_tau hF]
    by_cases hh : (leaves P 𝒰).card ≤ (leaves P 𝒰').card + 1
    · omega
    · have hEq : leaves P 𝒰' = leaves P 𝒰 \ S :=
        (Finset.eq_of_subset_of_card_le ha (by omega)).symm
      have hF' : IsFort P 𝒰' := fort_sdiff hF hchain (by omega) hEq
      rw [fort_tau hF']
      omega
  · rw [not_fort_tau hF]
    omega

/-- **Lower bound for deleting one block.** -/
theorem tau_le_erase (𝒰 : Finset α) (X : α) : tau P 𝒰 ≤ tau P (𝒰.erase X) + 1 := by
  by_cases hX : X ∈ 𝒰
  swap
  · rw [Finset.erase_eq_of_notMem hX]; omega
  set 𝒰' := 𝒰.erase X with h𝒰'
  have hsub : 𝒰' ⊆ 𝒰 := Finset.erase_subset _ _
  have ha : (leaves P 𝒰).erase X ⊆ leaves P 𝒰' := by
    intro x hx
    rw [Finset.mem_erase, mem_leaves] at hx
    rw [mem_leaves]
    exact hx.2.mono hsub (Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩)
  have hcard := Finset.card_le_card ha
  have hcE : ((leaves P 𝒰).erase X).card + 1 ≥ (leaves P 𝒰).card := by
    have := Finset.pred_card_le_card_erase (s := leaves P 𝒰) (a := X)
    omega
  have hge := tau_ge_card (P := P) 𝒰'
  by_cases hF : IsFort P 𝒰
  · rw [fort_tau hF]
    by_cases hXl : IsLeaf P 𝒰 X
    · obtain ⟨-, V, hV𝒰, hVnl, hVl⟩ := hF.2 X hXl
      have hVin : V ∈ leaves P 𝒰' \ (leaves P 𝒰).erase X := by
        rw [Finset.mem_sdiff, mem_leaves, Finset.mem_erase, mem_leaves]
        refine ⟨hVl, fun h => hVnl h.2⟩
      have : ((leaves P 𝒰).erase X).card + 1 ≤ (leaves P 𝒰').card := by
        have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨ha, fun e => by
            rw [e] at hVin
            exact (Finset.mem_sdiff.mp hVin).2 (Finset.mem_sdiff.mp hVin).1⟩)
        omega
      omega
    · have hnl : X ∉ leaves P 𝒰 := fun h => hXl (mem_leaves.mp h)
      rw [Finset.erase_eq_of_notMem hnl] at hcard hcE
      omega
  · rw [not_fort_tau hF]
    omega

end Bound

section Clear

variable [DecidableEq α] (P) (𝒲 : Finset α)

/-- `Clr P 𝒲 𝒰 k`: the family `𝒰` can be cleared with cost `k` by moves that delete one block of
`𝒲` (cost one) or all the blocks on the path between two blocks of `𝒲` (cost two). -/
inductive Clr : Finset α → ℕ → Prop
  | nil : Clr ∅ 0
  | single (X : α) {𝒰 : Finset α} {k : ℕ} : X ∈ 𝒲 → Clr (𝒰.erase X) k → Clr 𝒰 (k + 1)
  | pair (A B : α) {𝒰 : Finset α} {k : ℕ} : A ∈ 𝒲 → B ∈ 𝒲 →
      Clr (𝒰 \ pathSet P 𝒲 A B) k → Clr 𝒰 (k + 2)

variable {P 𝒲}

/-- A subfamily can be cleared at no greater cost. -/
theorem Clr.mono {𝒰 : Finset α} {k : ℕ} (h : Clr P 𝒲 𝒰 k) {𝒰₁ : Finset α} (hsub : 𝒰₁ ⊆ 𝒰) :
    ∃ k' ≤ k, Clr P 𝒲 𝒰₁ k' := by
  induction h generalizing 𝒰₁ with
  | nil =>
    have : 𝒰₁ = ∅ := Finset.subset_empty.mp hsub
    subst this
    exact ⟨0, le_rfl, Clr.nil⟩
  | single X hX _ ih =>
    obtain ⟨k', hk', h'⟩ := ih (Finset.erase_subset_erase X hsub)
    exact ⟨k' + 1, by omega, Clr.single X hX h'⟩
  | pair A B hA hB _ ih =>
    obtain ⟨k', hk', h'⟩ := ih (Finset.sdiff_subset_sdiff hsub le_rfl)
    exact ⟨k' + 2, by omega, Clr.pair A B hA hB h'⟩

omit [DecidableEq α] in
theorem leaves_empty : leaves P (∅ : Finset α) = ∅ := by
  unfold leaves; simp

theorem tau_empty : tau P (∅ : Finset α) = 0 := by
  have hF : ¬ IsFort P (∅ : Finset α) := by
    rintro ⟨hodd, -⟩
    rw [leaves_empty] at hodd
    exact (Nat.not_odd_zero hodd)
  rw [not_fort_tau hF, leaves_empty]; rfl

/-- **Lower bound.** Clearing `𝒰` costs at least `tau`.

Source: [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
(Theorem 3)][bergeron2004], which gives the least cost through the leaves and short branches of
the tree of unoriented components. The form with `tau`, the leaves plus one for a fortress of
superhurdles, and its proof from the separation relation are derived here. -/
theorem tau_le_of_clr (hW : NCFam P 𝒲) {𝒰 : Finset α} {k : ℕ} (h : Clr P 𝒲 𝒰 k) (h𝒰 : 𝒰 ⊆ 𝒲) :
    tau P 𝒰 ≤ k := by
  induction h with
  | nil => rw [tau_empty]
  | @single X 𝒰 k hX _ ih =>
    have := tau_le_erase (P := P) 𝒰 X
    have := ih (fun x hx => h𝒰 (Finset.mem_of_mem_erase hx))
    omega
  | @pair A B 𝒰 k hA hB _ ih =>
    have hS : 𝒰 \ pathSet P 𝒲 A B = 𝒰 \ (𝒰 ∩ pathSet P 𝒲 A B) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hchain : ∀ X ∈ 𝒰 ∩ pathSet P 𝒲 A B, ∀ Y ∈ 𝒰 ∩ pathSet P 𝒲 A B,
        ∀ Z ∈ 𝒰 ∩ pathSet P 𝒲 A B, X ≠ Y → X ≠ Z → Y ≠ Z →
        Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y := fun X hX Y hY Z hZ =>
      path_triple hW hA hB (Finset.mem_inter.mp hX).2 (Finset.mem_inter.mp hY).2
        (Finset.mem_inter.mp hZ).2
    have h1 := tau_le_diff (P := P) (𝒰 := 𝒰) hchain
    rw [← hS] at h1
    have h2 := ih (fun x hx => h𝒰 (Finset.mem_sdiff.mp hx).1)
    omega

end Clear

section Upper

variable [DecidableEq α] (hW : NCFam P 𝒲) {𝒰 : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲)

omit hW [DecidableEq α] in
/-- A leaf on the path between two members is one of them. -/
theorem leaf_mem_path {A B K : α} (hA : A ∈ 𝒰) (hB : B ∈ 𝒰) (hK : IsLeaf P 𝒰 K)
    (h : K ∈ pathSet P 𝒲 A B) : K = A ∨ K = B := by
  rcases (mem_pathSet.mp h).2 with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd ⟨A, hA, B, hB, Ne.symm e.1, Ne.symm e.2.1, e⟩ hK.2

include hW h𝒰

/-- A new leaf after deleting the path between two leaves separates every other remaining block from
the root. -/
theorem new_leaf_desc {A B V : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B)
    (hV : V ∈ leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰) :
    ∀ W ∈ 𝒰 \ pathSet P 𝒲 A B, W ≠ V → Sep P V W A := by
  rw [Finset.mem_sdiff, mem_leaves, mem_leaves] at hV
  obtain ⟨hVl', hVnl⟩ := hV
  have hV𝒰' := hVl'.1
  obtain ⟨hV𝒰, hVp⟩ := Finset.mem_sdiff.mp hV𝒰'
  have hVA : V ≠ A := fun e => hVnl (e ▸ hA)
  obtain ⟨D, hD, hVD⟩ := exists_leaf_below hW h𝒰 hA.1 hV𝒰 hVA hVnl
  have hDA : D ≠ A := sep_ne hW (h𝒰 hV𝒰) (h𝒰 hD.1) hVD
  have hDp : D ∉ pathSet P 𝒲 A B := by
    intro hDp
    rcases leaf_mem_path hA.1 hB.1 hD hDp with e | e
    · exact hDA e
    · subst e
      exact hVp (mem_pathSet.mpr ⟨h𝒰 hV𝒰, Or.inr (Or.inr (sep_symm hVD))⟩)
  have hD𝒰' : D ∈ 𝒰 \ pathSet P 𝒲 A B := Finset.mem_sdiff.mpr ⟨hD.1, hDp⟩
  have hDV : D ≠ V := fun e => hVnl (e ▸ hD)
  intro W hW𝒰' hWV
  by_contra hns
  have h1 : ¬ Sep P V W D := fun h => hVl'.2 ⟨W, hW𝒰', D, hD𝒰', hWV, hDV, h⟩
  have h2 : ¬ Sep P V D W := fun h => h1 (sep_symm h)
  have hW𝒰 := (Finset.mem_sdiff.mp hW𝒰').1
  exact not_sep_trans hW (h𝒰 hV𝒰) (h𝒰 hD.1) (h𝒰 hW𝒰) (h𝒰 hA.1) hVD.1 (Ne.symm hWV) hVA h2 hns hVD

/-- At most one new leaf appears when the path between two leaves is deleted. -/
theorem card_new_leaves_le {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) :
    (leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have ha' := Finset.mem_sdiff.mp ha
  have hb' := Finset.mem_sdiff.mp hb
  have hb𝒰' : b ∈ 𝒰 \ pathSet P 𝒲 A B := (mem_leaves.mp hb'.1).1
  have ha𝒰' : a ∈ 𝒰 \ pathSet P 𝒲 A B := (mem_leaves.mp ha'.1).1
  have s1 := new_leaf_desc hW h𝒰 hA hB ha b hb𝒰' (Ne.symm hne)
  have s2 := new_leaf_desc hW h𝒰 hA hB hb a ha𝒰' hne
  exact sep_asymm hW (h𝒰 (Finset.mem_sdiff.mp ha𝒰').1) (h𝒰 (Finset.mem_sdiff.mp hb𝒰').1)
    (h𝒰 hA.1) s1 s2

omit hW h𝒰 in
/-- The leaves of `𝒰` outside the path are leaves of `𝒰` minus the path. -/
theorem leaves_inter_leaves {A B : α} :
    leaves P (𝒰 \ pathSet P 𝒲 A B) ∩ leaves P 𝒰 = leaves P 𝒰 \ pathSet P 𝒲 A B := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, mem_leaves]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (Finset.mem_sdiff.mp h1.1).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.mono Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨h1.1, h2⟩), h1⟩

omit hW in
/-- The leaves of `𝒰` on the path between two leaves are those two. -/
theorem leaves_inter_path {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) (hAB : A ≠ B) :
    leaves P 𝒰 ∩ pathSet P 𝒲 A B = {A, B} := by
  ext x
  simp only [Finset.mem_inter, mem_leaves, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact leaf_mem_path hA.1 hB.1 h1 h2
  · rintro (rfl | rfl)
    · exact ⟨hA, mem_pathSet.mpr ⟨h𝒰 hA.1, Or.inl rfl⟩⟩
    · exact ⟨hB, mem_pathSet.mpr ⟨h𝒰 hB.1, Or.inr (Or.inl rfl)⟩⟩

omit hW in
/-- **Counting the leaves after deleting a path between two leaves.** -/
theorem card_leaves_pair {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) (hAB : A ≠ B) :
    (leaves P (𝒰 \ pathSet P 𝒲 A B)).card + 2 =
      (leaves P 𝒰).card + (leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰).card := by
  have h1 := Finset.card_sdiff_add_card_inter (leaves P (𝒰 \ pathSet P 𝒲 A B)) (leaves P 𝒰)
  have h2 := Finset.card_sdiff_add_card_inter (leaves P 𝒰) (pathSet P 𝒲 A B)
  rw [leaves_inter_leaves] at h1
  rw [leaves_inter_path h𝒰 hA hB hAB, Finset.card_pair hAB] at h2
  omega

/-- With two leaves only, the path between them contains everything. -/
theorem diff_path_empty {A B : α} (hA : IsLeaf P 𝒰 A) (hB : IsLeaf P 𝒰 B) (hAB : A ≠ B)
    (hcard : (leaves P 𝒰).card = 2) : 𝒰 \ pathSet P 𝒲 A B = ∅ := by
  have hsub : ({A, B} : Finset α) ⊆ leaves P 𝒰 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_leaves.mpr hA
    · rw [Finset.mem_singleton.mp hx]; exact mem_leaves.mpr hB
  have hEq : leaves P 𝒰 = {A, B} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hAB])).symm
  rw [Finset.eq_empty_iff_forall_notMem]
  intro K hK
  obtain ⟨hK𝒰, hKp⟩ := Finset.mem_sdiff.mp hK
  have hKA : K ≠ A := fun e => hKp (mem_pathSet.mpr ⟨h𝒰 hK𝒰, Or.inl e⟩)
  have hKB : K ≠ B := fun e => hKp (mem_pathSet.mpr ⟨h𝒰 hK𝒰, Or.inr (Or.inl e)⟩)
  have hnl : ¬ IsLeaf P 𝒰 K := by
    intro hl
    have := mem_leaves.mpr hl
    rw [hEq] at this
    rcases Finset.mem_insert.mp this with e | e
    · exact hKA e
    · exact hKB (Finset.mem_singleton.mp e)
  obtain ⟨D, hD, hKD⟩ := exists_leaf_below hW h𝒰 hA.1 hK𝒰 hKA hnl
  have hDmem := mem_leaves.mpr hD
  rw [hEq] at hDmem
  have hDA : D ≠ A := sep_ne hW (h𝒰 hK𝒰) (h𝒰 hD.1) hKD
  have hDB : D = B := by
    rcases Finset.mem_insert.mp hDmem with e | e
    · exact absurd e hDA
    · exact Finset.mem_singleton.mp e
  subst hDB
  exact hKp (mem_pathSet.mpr ⟨h𝒰 hK𝒰, Or.inr (Or.inr (sep_symm hKD))⟩)

/-- **Good pairs.** With at least four leaves, there are two leaves such that deleting the path
between them creates no new leaf. -/
theorem exists_good_pair (h4 : 4 ≤ (leaves P 𝒰).card) :
    ∃ A B, IsLeaf P 𝒰 A ∧ IsLeaf P 𝒰 B ∧ A ≠ B ∧
      leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅ := by
  have hne : (leaves P 𝒰).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hAΛ⟩ := hne
  have h3 : 2 < ((leaves P 𝒰).erase A).card := by
    rw [Finset.card_erase_of_mem hAΛ]; omega
  obtain ⟨B, D1, D2, hB, hD1, hD2, hBD1, hBD2, hD1D2⟩ := Finset.two_lt_card_iff.mp h3
  rw [Finset.mem_erase, mem_leaves] at hB hD1 hD2
  have hA := mem_leaves.mp hAΛ
  by_cases hN : leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅
  · exact ⟨A, B, hA, hB.2, Ne.symm hB.1, hN⟩
  -- a new leaf `V` appears after deleting the path between `A` and `B`
  obtain ⟨V, hV⟩ := Finset.nonempty_iff_ne_empty.mpr hN
  have hVn := Finset.mem_sdiff.mp hV
  have hV𝒰' := (mem_leaves.mp hVn.1).1
  have hVp := (Finset.mem_sdiff.mp hV𝒰').2
  have hV𝒰 := (Finset.mem_sdiff.mp hV𝒰').1
  have hnot : ∀ {D E : α}, IsLeaf P 𝒰 D → D ≠ A → D ≠ E → IsLeaf P 𝒰 E → IsLeaf P 𝒰 A →
      D ∉ pathSet P 𝒲 A E := by
    intro D E hD hDA hDE hE hA' hp
    rcases leaf_mem_path hA'.1 hE.1 hD hp with e | e
    · exact hDA e
    · exact hDE e
  have hD1' : D1 ∈ 𝒰 \ pathSet P 𝒲 A B :=
    Finset.mem_sdiff.mpr ⟨hD1.2.1, hnot hD1.2 hD1.1 (Ne.symm hBD1) hB.2 hA⟩
  have hD2' : D2 ∈ 𝒰 \ pathSet P 𝒲 A B :=
    Finset.mem_sdiff.mpr ⟨hD2.2.1, hnot hD2.2 hD2.1 (Ne.symm hBD2) hB.2 hA⟩
  have hVD1 := new_leaf_desc hW h𝒰 hA hB.2 hV D1 hD1' (fun e => hVn.2 (e ▸ mem_leaves.mpr hD1.2))
  have hVD2 := new_leaf_desc hW h𝒰 hA hB.2 hV D2 hD2' (fun e => hVn.2 (e ▸ mem_leaves.mpr hD2.2))
  have hVin : V ∈ pathSet P 𝒲 A D1 :=
    mem_pathSet.mpr ⟨h𝒰 hV𝒰, Or.inr (Or.inr (sep_symm hVD1))⟩
  refine ⟨A, D1, hA, hD1.2, Ne.symm hD1.1, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro V'' hV''
  have hV''n := Finset.mem_sdiff.mp hV''
  have hV''𝒰'' := (mem_leaves.mp hV''n.1).1
  have hV''p := (Finset.mem_sdiff.mp hV''𝒰'').2
  have hV''𝒰 := (Finset.mem_sdiff.mp hV''𝒰'').1
  have hB'' : B ∈ 𝒰 \ pathSet P 𝒲 A D1 :=
    Finset.mem_sdiff.mpr ⟨hB.2.1, hnot hB.2 hB.1 hBD1 hD1.2 hA⟩
  have hD2'' : D2 ∈ 𝒰 \ pathSet P 𝒲 A D1 :=
    Finset.mem_sdiff.mpr ⟨hD2.2.1, hnot hD2.2 hD2.1 (Ne.symm hD1D2) hD1.2 hA⟩
  have hV''B := new_leaf_desc hW h𝒰 hA hD1.2 hV'' B hB''
    (fun e => hV''n.2 (e ▸ mem_leaves.mpr hB.2))
  have hV''D2 := new_leaf_desc hW h𝒰 hA hD1.2 hV'' D2 hD2''
    (fun e => hV''n.2 (e ▸ mem_leaves.mpr hD2.2))
  rcases sep_chain hW (h𝒰 hV𝒰) (h𝒰 hV''𝒰) (h𝒰 hD2.2.1) (h𝒰 hA.1) hVD2 hV''D2 with e | e | e
  · exact hV''p (e ▸ hVin)
  · have := sep_trans hW (h𝒰 hV𝒰) (h𝒰 hV''𝒰) (h𝒰 hB.2.1) (h𝒰 hA.1) e hV''B
    exact hVp (mem_pathSet.mpr ⟨h𝒰 hV𝒰, Or.inr (Or.inr (sep_symm this))⟩)
  · have := sep_trans hW (h𝒰 hV''𝒰) (h𝒰 hV𝒰) (h𝒰 hD1.2.1) (h𝒰 hA.1) e hVD1
    exact hV''p (mem_pathSet.mpr ⟨h𝒰 hV''𝒰, Or.inr (Or.inr (sep_symm this))⟩)

omit hW h𝒰 in
/-- Deleting a leaf that is not a superhurdle creates no new leaf. -/
theorem leaves_erase_of_not_super {X : α} (hX : IsLeaf P 𝒰 X) (hns : ¬ IsSuper P 𝒰 X) :
    leaves P (𝒰.erase X) = (leaves P 𝒰).erase X := by
  ext V
  rw [mem_leaves, Finset.mem_erase, mem_leaves]
  constructor
  · intro hV
    have hVX : V ≠ X := (Finset.mem_erase.mp hV.1).1
    refine ⟨hVX, ?_⟩
    by_contra hnl
    exact hns ⟨hX, V, (Finset.mem_erase.mp hV.1).2, hnl, hV⟩
  · rintro ⟨hVX, hV⟩
    exact hV.mono (Finset.erase_subset _ _) (Finset.mem_erase.mpr ⟨hVX, hV.1⟩)

omit hW h𝒰 in
theorem one_le_tau_of_card_one {U : α} (h : 𝒰 = {U}) : 1 ≤ tau P 𝒰 := by
  have hl : IsLeaf P 𝒰 U := by
    refine ⟨by rw [h]; simp, fun ⟨V, hV, W, hW', hVU, _, _⟩ => ?_⟩
    rw [h, Finset.mem_singleton] at hV
    exact hVU hV
  have : U ∈ leaves P 𝒰 := mem_leaves.mpr hl
  have := Finset.card_pos.mpr ⟨U, this⟩
  have := tau_ge_card (P := P) 𝒰
  omega

/-- **Existence of a good move.** A nonempty family has a move that lowers `tau` by its cost. -/
theorem exists_move (hne : 𝒰.Nonempty) :
    (∃ X ∈ 𝒰, tau P (𝒰.erase X) + 1 ≤ tau P 𝒰) ∨
      (∃ A ∈ 𝒰, ∃ B ∈ 𝒰, A ≠ B ∧ tau P (𝒰 \ pathSet P 𝒲 A B) + 2 ≤ tau P 𝒰) := by
  by_cases h1 : 𝒰.card = 1
  · obtain ⟨U, hU⟩ := Finset.card_eq_one.mp h1
    left
    refine ⟨U, by rw [hU]; simp, ?_⟩
    have h1' := one_le_tau_of_card_one (P := P) hU
    rw [hU] at h1' ⊢
    rw [Finset.erase_singleton, tau_empty]
    omega
  have h2 : 2 ≤ 𝒰.card := by
    have := Finset.card_pos.mpr hne
    omega
  obtain ⟨A, B, hA, hB, hAB⟩ := two_leaves hW h𝒰 h2
  have hAΛ := mem_leaves.mpr hA
  have hBΛ := mem_leaves.mpr hB
  have hh : 2 ≤ (leaves P 𝒰).card := by
    have : ({A, B} : Finset α) ⊆ leaves P 𝒰 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hAΛ
      · rw [Finset.mem_singleton.mp hx]; exact hBΛ
    have := Finset.card_le_card this
    rw [Finset.card_pair hAB] at this
    exact this
  have hpair := card_leaves_pair h𝒰 hA hB hAB
  have hNle := card_new_leaves_le hW h𝒰 hA hB
  have hAmem : A ∈ 𝒰 \ pathSet P 𝒲 A B → False := fun h =>
    (Finset.mem_sdiff.mp h).2 (mem_pathSet.mpr ⟨h𝒰 hA.1, Or.inl rfl⟩)
  have hchain : ∀ X ∈ pathSet P 𝒲 A B, ∀ Y ∈ pathSet P 𝒲 A B, ∀ Z ∈ pathSet P 𝒲 A B,
      X ≠ Y → X ≠ Z → Y ≠ Z → Sep P X Y Z ∨ Sep P Y X Z ∨ Sep P Z X Y :=
    fun X hX Y hY Z hZ => path_triple hW (h𝒰 hA.1) (h𝒰 hB.1) hX hY hZ
  have hinter : (leaves P 𝒰 ∩ pathSet P 𝒲 A B).card = 2 := by
    rw [leaves_inter_path h𝒰 hA hB hAB, Finset.card_pair hAB]
  by_cases hF : IsFort P 𝒰
  · right
    refine ⟨A, hA.1, B, hB.1, hAB, ?_⟩
    rw [fort_tau hF]
    by_cases hN0 : (leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰).card = 0
    · have hN : leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅ := Finset.card_eq_zero.mp hN0
      have hEq : leaves P (𝒰 \ pathSet P 𝒲 A B) = leaves P 𝒰 \ pathSet P 𝒲 A B := by
        ext x
        constructor
        · intro hx
          by_cases hxl : x ∈ leaves P 𝒰
          · rw [← leaves_inter_leaves (𝒲 := 𝒲) (A := A) (B := B)]
            exact Finset.mem_inter.mpr ⟨hx, hxl⟩
          · exact absurd (Finset.mem_sdiff.mpr ⟨hx, hxl⟩) (by rw [hN]; simp)
        · intro hx
          rw [← leaves_inter_leaves (𝒲 := 𝒲) (A := A) (B := B)] at hx
          exact (Finset.mem_inter.mp hx).1
      have hF' := fort_sdiff hF hchain hinter hEq
      rw [fort_tau hF']
      omega
    · have hN1 : (leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰).card = 1 := by omega
      have hodd := hF.1
      rw [Nat.odd_iff] at hodd
      have hF' : ¬ IsFort P (𝒰 \ pathSet P 𝒲 A B) := by
        rintro ⟨h, -⟩
        rw [Nat.odd_iff] at h
        omega
      rw [not_fort_tau hF']
      omega
  · by_cases hodd : Odd (leaves P 𝒰).card
    · left
      have : ∃ X, IsLeaf P 𝒰 X ∧ ¬ IsSuper P 𝒰 X := by
        by_contra hc
        push Not at hc
        exact hF ⟨hodd, hc⟩
      obtain ⟨X, hX, hXs⟩ := this
      refine ⟨X, hX.1, ?_⟩
      have hl := leaves_erase_of_not_super hX hXs
      have hXΛ := mem_leaves.mpr hX
      have hF' : ¬ IsFort P (𝒰.erase X) := by
        rintro ⟨h, -⟩
        rw [hl, Finset.card_erase_of_mem hXΛ] at h
        rw [Nat.odd_iff] at h hodd
        omega
      rw [not_fort_tau hF', not_fort_tau hF, hl, Finset.card_erase_of_mem hXΛ]
      omega
    · right
      rw [Nat.not_odd_iff_even] at hodd
      -- an even number of leaves: find two leaves whose path creates no new leaf
      obtain ⟨A', B', hA', hB', hAB', hN⟩ : ∃ A B, IsLeaf P 𝒰 A ∧ IsLeaf P 𝒰 B ∧ A ≠ B ∧
          leaves P (𝒰 \ pathSet P 𝒲 A B) \ leaves P 𝒰 = ∅ := by
        by_cases h4 : 4 ≤ (leaves P 𝒰).card
        · exact exists_good_pair hW h𝒰 h4
        · have hc2 : (leaves P 𝒰).card = 2 := by
            obtain ⟨k, hk⟩ := hodd
            omega
          refine ⟨A, B, hA, hB, hAB, ?_⟩
          rw [diff_path_empty hW h𝒰 hA hB hAB hc2]
          simp [leaves_empty]
      have hpair' := card_leaves_pair h𝒰 hA' hB' hAB'
      rw [hN, Finset.card_empty] at hpair'
      refine ⟨A', hA'.1, B', hB'.1, hAB', ?_⟩
      have hF' : ¬ IsFort P (𝒰 \ pathSet P 𝒲 A' B') := by
        rintro ⟨h, -⟩
        rw [Nat.odd_iff] at h
        obtain ⟨k, hk⟩ := hodd
        omega
      rw [not_fort_tau hF', not_fort_tau hF]
      omega

end Upper

section Final

variable [DecidableEq α] (hW : NCFam P 𝒲)
include hW

/-- Every subfamily of `𝒲` of at most `n` blocks can be cleared at cost `tau`. -/
theorem exists_clr_aux : ∀ (n : ℕ) (𝒰 : Finset α), 𝒰.card = n → 𝒰 ⊆ 𝒲 →
    ∃ k, Clr P 𝒲 𝒰 k ∧ k ≤ tau P 𝒰 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro 𝒰 hc h𝒰
    by_cases hemp : 𝒰 = ∅
    · subst hemp
      exact ⟨0, Clr.nil, by rw [tau_empty]⟩
    have hne : 𝒰.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    rcases exists_move hW h𝒰 hne with ⟨X, hX, hlt⟩ | ⟨A, hA, B, hB, -, hlt⟩
    · have hcard : (𝒰.erase X).card < n := by
        rw [Finset.card_erase_of_mem hX, ← hc]
        exact Nat.sub_lt (Finset.card_pos.mpr hne) one_pos
      obtain ⟨k, hk, hkt⟩ := ih _ hcard (𝒰.erase X) rfl
        (fun x hx => h𝒰 (Finset.mem_of_mem_erase hx))
      exact ⟨k + 1, Clr.single X (h𝒰 hX) hk, by omega⟩
    · have hcard : (𝒰 \ pathSet P 𝒲 A B).card < n := by
        rw [← hc]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun e => ?_⟩
        have : A ∈ 𝒰 \ pathSet P 𝒲 A B := by rw [e]; exact hA
        exact (Finset.mem_sdiff.mp this).2 (mem_pathSet.mpr ⟨h𝒰 hA, Or.inl rfl⟩)
      obtain ⟨k, hk, hkt⟩ := ih _ hcard (𝒰 \ pathSet P 𝒲 A B) rfl
        (fun x hx => h𝒰 (Finset.mem_sdiff.mp hx).1)
      exact ⟨k + 2, Clr.pair A B (h𝒰 hA) (h𝒰 hB) hk, by omega⟩

/-- **Upper bound.** Every subfamily of `𝒲` can be cleared at cost `tau`.

Source: [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
(Theorem 3)][bergeron2004], which gives the least cost through the leaves and short branches of
the tree of unoriented components. The form with `tau`, the leaves plus one for a fortress of
superhurdles, and its proof from the separation relation are derived here. -/
theorem exists_clr {𝒰 : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) : ∃ k, Clr P 𝒲 𝒰 k ∧ k ≤ tau P 𝒰 :=
  exists_clr_aux hW _ 𝒰 rfl h𝒰

/-- `tau` is monotone: it is the least clearing cost. -/
theorem tau_mono {𝒰 𝒰₁ : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) (h1 : 𝒰₁ ⊆ 𝒰) : tau P 𝒰₁ ≤ tau P 𝒰 := by
  obtain ⟨k, hk, hkt⟩ := exists_clr hW h𝒰
  obtain ⟨k', hk', hc⟩ := hk.mono h1
  have := tau_le_of_clr hW hc (h1.trans h𝒰)
  omega

/-- Clearing a family from a subfamily by erasing one more block. -/
theorem tau_le_of_erase {𝒰 𝒰₀ : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) (h0 : 𝒰₀ ⊆ 𝒲) {X : α} (hX : X ∈ 𝒲)
    (h : 𝒰.erase X ⊆ 𝒰₀) : tau P 𝒰 ≤ tau P 𝒰₀ + 1 := by
  obtain ⟨k, hk, hkt⟩ := exists_clr hW h0
  obtain ⟨k', hk', hc⟩ := hk.mono h
  have := tau_le_of_clr hW (Clr.single X hX hc) h𝒰
  omega

/-- Clearing a family from a subfamily by deleting the path between two blocks. -/
theorem tau_le_of_pair {𝒰 𝒰₀ : Finset α} (h𝒰 : 𝒰 ⊆ 𝒲) (h0 : 𝒰₀ ⊆ 𝒲) {A B : α} (hA : A ∈ 𝒲)
    (hB : B ∈ 𝒲) (h : 𝒰 \ pathSet P 𝒲 A B ⊆ 𝒰₀) : tau P 𝒰 ≤ tau P 𝒰₀ + 2 := by
  obtain ⟨k, hk, hkt⟩ := exists_clr hW h0
  obtain ⟨k', hk', hc⟩ := hk.mono h
  have := tau_le_of_clr hW (Clr.pair A B hA hB hc) h𝒰
  omega

end Final

section Congr

variable {P' : α → Finset ℕ} {𝒰 : Finset α}
  (h : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∀ W ∈ 𝒰, Sep P U V W ↔ Sep P' U V W)

include h

theorem isLeaf_congr {𝒱 : Finset α} (hsub : 𝒱 ⊆ 𝒰) (U : α) :
    IsLeaf P 𝒱 U ↔ IsLeaf P' 𝒱 U := by
  unfold IsLeaf
  constructor
  · rintro ⟨hU, hn⟩
    exact ⟨hU, fun ⟨V, hV, W, hW, h1, h2, h3⟩ =>
      hn ⟨V, hV, W, hW, h1, h2, (h U (hsub hU) V (hsub hV) W (hsub hW)).mpr h3⟩⟩
  · rintro ⟨hU, hn⟩
    exact ⟨hU, fun ⟨V, hV, W, hW, h1, h2, h3⟩ =>
      hn ⟨V, hV, W, hW, h1, h2, (h U (hsub hU) V (hsub hV) W (hsub hW)).mp h3⟩⟩

variable [DecidableEq α] in
theorem isSuper_congr (U : α) : IsSuper P 𝒰 U ↔ IsSuper P' 𝒰 U := by
  unfold IsSuper
  have hs : 𝒰.erase U ⊆ 𝒰 := Finset.erase_subset _ _
  simp only [isLeaf_congr h (le_refl 𝒰), isLeaf_congr h hs]

theorem leaves_congr : leaves P 𝒰 = leaves P' 𝒰 := by
  ext U
  rw [mem_leaves, mem_leaves, isLeaf_congr h (le_refl 𝒰)]

variable [DecidableEq α] in
/-- `tau` depends only on the separation relation among the members. -/
theorem tau_congr : tau P 𝒰 = tau P' 𝒰 := by
  have hl := leaves_congr h
  have hF : IsFort P 𝒰 ↔ IsFort P' 𝒰 := by
    unfold IsFort
    simp only [hl, isLeaf_congr h (le_refl 𝒰), isSuper_congr h]
  by_cases h1 : IsFort P 𝒰
  · rw [fort_tau h1, fort_tau (hF.mp h1), hl]
  · rw [not_fort_tau h1, not_fort_tau (fun h2 => h1 (hF.mpr h2)), hl]

end Congr

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
