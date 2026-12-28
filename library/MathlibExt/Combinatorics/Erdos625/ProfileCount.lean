/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace Finset

variable {V : Type*}

/-- **Unordered block families of a given profile.** For a finite vertex set $s$ and a multiset
$m$ of nonnegative integers, this is the set of all families of nonempty, pairwise disjoint
subsets of $s$ whose multiset of sizes is exactly $m$. Vertices not in any block are allowed.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public def profileFamilies (s : Finset V) (m : Multiset ℕ) : Set (Finset (Finset V)) :=
  {P | P.val.map Finset.card = m ∧ (∀ B ∈ P, B.Nonempty ∧ B ⊆ s) ∧
    (P : Set (Finset V)).PairwiseDisjoint id}

variable [DecidableEq V] {s B : Finset V} {a : ℕ} {m : Multiset ℕ} {P : Finset (Finset V)}

private theorem erase_profile (h : P ∈ profileFamilies s (a ::ₘ m)) (hB : B ∈ P)
    (hc : B.card = a) : P.erase B ∈ profileFamilies (s \ B) m := by
  have hins := insert_erase hB
  have hmap := congrArg (fun Q : Finset (Finset V) => Q.val.map Finset.card) hins
  rw [insert_val_of_notMem (notMem_erase B P), Multiset.map_cons, hc, h.1] at hmap
  refine ⟨Multiset.cons_inj_right a |>.mp hmap, ?_, h.2.2.subset (erase_subset _ _)⟩
  intro C hC
  obtain ⟨hne, hm⟩ := mem_erase.mp hC
  exact ⟨(h.2.1 C hm).1, subset_sdiff.mpr ⟨(h.2.1 C hm).2, h.2.2 hm hB hne⟩⟩

private theorem outside_block (h : P ∈ profileFamilies (s \ B) m) : B ∉ P := by
  intro hB
  obtain ⟨⟨v, hv⟩, hsub⟩ := h.2.1 B hB
  exact (mem_sdiff.mp (hsub hv)).2 hv

private theorem insert_profile (h : P ∈ profileFamilies (s \ B) m) (hB : B.Nonempty)
    (hs : B ⊆ s) : insert B P ∈ profileFamilies s (B.card ::ₘ m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [insert_val_of_notMem (outside_block h), Multiset.map_cons, h.1]
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact ⟨hB, hs⟩
    · exact ⟨(h.2.1 C hC).1, (h.2.1 C hC).2.trans sdiff_subset⟩
  · rw [coe_insert]
    exact h.2.2.insert fun C hC _ => (subset_sdiff.mp (h.2.1 C hC).2).2.symm

private abbrev Marked (s : Finset V) (a : ℕ) (m : Multiset ℕ) :=
  Σ P : profileFamilies s (a ::ₘ m), {B : Finset V // B ∈ P.val ∧ B.card = a}

private abbrev Removed (s : Finset V) (a : ℕ) (m : Multiset ℕ) :=
  Σ B : s.powersetCard a, profileFamilies (s \ B.val) m

private def takeBlock (x : Marked s a m) : Removed s a m :=
  ⟨⟨x.2.val, mem_powersetCard.mpr ⟨(x.1.property.2.1 _ x.2.property.1).2, x.2.property.2⟩⟩,
    ⟨x.1.val.erase x.2.val, erase_profile x.1.property x.2.property.1 x.2.property.2⟩⟩

private def putBlock (ha : 0 < a) (x : Removed s a m) : Marked s a m :=
  have hc := (mem_powersetCard.mp x.1.property).2
  have hnon : x.1.val.Nonempty := card_pos.mp (by rw [hc]; exact ha)
  ⟨⟨insert x.1.val x.2.val, by
    simpa only [hc] using insert_profile x.2.property hnon (mem_powersetCard.mp x.1.property).1⟩,
    ⟨x.1.val, mem_insert_self _ _, hc⟩⟩

private def markEquiv (s : Finset V) (m : Multiset ℕ) {a : ℕ} (ha : 0 < a) :
    Marked s a m ≃ Removed s a m where
  toFun := takeBlock
  invFun := putBlock ha
  left_inv x := by
    have he : (putBlock ha (takeBlock x)).1 = x.1 := Subtype.ext (insert_erase x.2.property.1)
    apply Sigma.ext he
    exact (Subtype.heq_iff_coe_eq (fun _ => by rw [he])).mpr rfl
  right_inv x := by
    apply Sigma.ext (show (takeBlock (putBlock ha x)).1 = x.1 by rfl)
    exact heq_of_eq (Subtype.ext (erase_insert (outside_block x.2.property)))

omit [DecidableEq V] in
private theorem marked_count (P : profileFamilies s (a ::ₘ m)) :
    Nat.card {B : Finset V // B ∈ P.val ∧ B.card = a} = m.count a + 1 := by
  classical
  let F := P.val.filter (fun B => a = B.card)
  have he (B : Finset V) : (B ∈ P.val ∧ B.card = a) ↔ B ∈ F := by simp [F, eq_comm]
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hc := congrArg (Multiset.count a) P.property.1
  rw [Multiset.count_map, Multiset.count_cons_self] at hc
  exact hc

private theorem card_profile_cons [Finite V] (s : Finset V) (m : Multiset ℕ) {a : ℕ} (ha : 0 < a) :
    Nat.card (profileFamilies s (a ::ₘ m)) * (m.count a + 1) =
      ∑ B : s.powersetCard a, Nat.card (profileFamilies (s \ B.val) m) := by
  classical
  let instV := Fintype.ofFinite V
  have h := Nat.card_congr (markEquiv s m ha)
  change Nat.card (Σ P : profileFamilies s (a ::ₘ m), {B : Finset V // B ∈ P.val ∧ B.card = a}) =
    Nat.card (Σ B : s.powersetCard a, profileFamilies (s \ B.val) m) at h
  rw [Nat.card_sigma, Nat.card_sigma] at h
  simp_rw [fun P : profileFamilies s (a ::ₘ m) => marked_count P] at h
  simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card] using h

-- Permutations within each block and permutations of equal-sized blocks.
private abbrev symFactor (m : Multiset ℕ) :=
  (m.map Nat.factorial).prod * ∏ j ∈ m.toFinset, (m.count j).factorial

private theorem symFactor_cons (a : ℕ) (m : Multiset ℕ) :
    symFactor (a ::ₘ m) = (m.count a + 1) * a.factorial * symFactor m := by
  let f (j : ℕ) := (m.count j).factorial
  let g (j : ℕ) := ((a ::ₘ m).count j).factorial
  let R := ∏ j ∈ m.toFinset.erase a, f j
  have h1 : ∏ j ∈ m.toFinset, f j = f a * R := by
    by_cases ha : a ∈ m.toFinset
    · exact (mul_prod_erase _ f ha).symm
    · have hn : a ∉ m := by simpa using ha
      simp [R, erase_eq_of_notMem ha, f, Multiset.count_eq_zero_of_notMem hn]
  have h2 : ∏ j ∈ insert a m.toFinset, g j = g a * R := by
    rw [← mul_prod_erase _ g (mem_insert_self a m.toFinset), erase_insert_eq_erase]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    simp [f, g, ne_of_mem_erase hj]
  unfold symFactor
  rw [Multiset.map_cons, Multiset.prod_cons, Multiset.toFinset_cons]
  change a.factorial * (m.map Nat.factorial).prod * (∏ j ∈ insert a m.toFinset, g j) =
    (m.count a + 1) * a.factorial * ((m.map Nat.factorial).prod * ∏ j ∈ m.toFinset, f j)
  rw [h2, h1, show g a = (m.count a + 1) * f a by simp [g, f, Nat.factorial_succ]]
  ring

omit [DecidableEq V] in
private theorem card_profile_zero (s : Finset V) : Nat.card (profileFamilies s 0) = 1 := by
  have he : profileFamilies s 0 = {∅} := by
    ext P
    constructor
    · intro h
      have hc := congrArg Multiset.card h.1
      exact Finset.card_eq_zero.mp (by simpa using hc)
    · rintro rfl
      simp [profileFamilies]
  rw [he, Nat.card_unique]

omit [DecidableEq V] in
/-- **Exact number of unordered block families.** Let $s$ be a subset of a finite set with
$|s|=n$. Let $m$ be a multiset of positive integers of total size $v\le n$, and write $k_u$ for
the multiplicity of $u$ in $m$. If $N$ counts the unordered families of disjoint nonempty subsets
of $s$ with block sizes $m$, then $N (n-v)!\prod_{u:k_u>0}(u!)^{k_u} k_u! = n!$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite unordered count here allows uncovered vertices. -/
public theorem card_profileFamilies_mul [Finite V] (s : Finset V) (m : Multiset ℕ)
    (hpos : 0 ∉ m) (hfit : m.sum ≤ s.card) :
    Nat.card (profileFamilies s m) *
      ((m.map Nat.factorial).prod * ∏ j ∈ m.toFinset, (m.count j).factorial) *
        (s.card - m.sum).factorial = s.card.factorial := by
  classical
  change Nat.card (profileFamilies s m) * symFactor m * _ = _
  induction m using Multiset.induction_on generalizing s with
  | empty => rw [card_profile_zero s]; simp [symFactor]
  | cons a m ih =>
    have hm : 0 ∉ m := fun h => hpos (Multiset.mem_cons_of_mem h)
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => hpos (Multiset.mem_cons.mpr (Or.inl h.symm))
    rw [Multiset.sum_cons] at hfit ⊢
    let d := symFactor m * (s.card - (a + m.sum)).factorial
    have hs (B : s.powersetCard a) : Nat.card (profileFamilies (s \ B.val) m) * d =
        (s.card - a).factorial := by
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp B.property
      have hr : (s \ B.val).card = s.card - a := by rw [card_sdiff_of_subset hsub, hc]
      have hh := ih (s \ B.val) hm (by rw [hr]; omega)
      rw [hr, Nat.sub_sub] at hh
      simpa only [d, mul_assoc] using hh
    have hsum := congrArg (· * d) (card_profile_cons s m ha)
    rw [sum_mul] at hsum
    simp only [hs, sum_const, card_univ, Fintype.card_coe, card_powersetCard, nsmul_eq_mul,
      Nat.cast_id] at hsum
    rw [symFactor_cons]
    calc
      _ = a.factorial * ((Nat.card (profileFamilies s (a ::ₘ m)) * (m.count a + 1)) * d) := by
        dsimp [d]; ring
      _ = s.card.choose a * a.factorial * (s.card - a).factorial := by rw [hsum]; ring
      _ = _ := Nat.choose_mul_factorial_mul_factorial (by omega)

end Finset
