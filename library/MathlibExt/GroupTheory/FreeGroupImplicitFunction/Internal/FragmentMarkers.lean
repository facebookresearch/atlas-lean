/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.FragmentCodes
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Uniform markings of reduced words

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`.

The price of a word is the least number of fragments that spell it. A fragment is a word of length
at most one, or a segment of the reduced word of a parameter or of its inverse. A finite list of
patterns, closed under inversion, marks boundaries of a word, and the marked boundaries cut the word
into gaps. For a finite list of products without cancellation, the patterns can be chosen so that
the gaps of each product are those of its two factors, except near the ends of the factors. This
gives uniform markings (`markers`). Hence an equation that has a solution for all parameters
considered has solutions of bounded size relative to the parameters (`relative_bound`).
-/

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Fragments

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open FreeGroup hiding map_inv map_mul map_one
open SignedWordSystem.Run (tok)
local notation "rle" => SignedWordSystem.Run.code

/-! ### Distances along a word -/

-- Words in the signed generators of `F r`, reduced or not.
private abbrev Line (r : ℕ) := List (Fin r × Bool)

variable {r : ℕ} {x : Env r} {u v w : Line r} {i j k l a b h m n : ℕ}

-- A word of length at most one, or a segment of the reduced word of a parameter or of its inverse.
private def Fragment (x : Env r) (w : Line r) : Prop :=
  w.length ≤ 1 ∨ ∃ i e, w <:+: (face x i e).toWord

-- The word `w` is a concatenation of at most `n` fragments.
private def Budget (x : Env r) (n : ℕ) (w : Line r) : Prop :=
  ∃ L : List (Line r), L.length ≤ n ∧ (∀ t ∈ L, Fragment x t) ∧ L.flatten = w

-- One fragment for each letter is enough.
private theorem bounded (x : Env r) (w : Line r) : Budget x w.length w := by
  refine ⟨w.map fun a => [a], by simp, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
    exact Or.inl le_rfl
  · induction w with
    | nil => rfl
    | cons a w ih => rw [List.map_cons, List.flatten_cons, ih, List.singleton_append]

-- The least number of fragments that spell `w`.
private noncomputable def price (x : Env r) (w : Line r) : ℕ := by
  classical
  exact Nat.find (show ∃ n, Budget x n w from ⟨_, bounded x w⟩)

-- The part of `w` between the boundaries `i` and `j`: the letters with index `t` such that
-- `i ≤ t < j`.
private def seg (w : Line r) (i j : ℕ) : Line r := (w.drop i).take (j - i)

-- The price of the part of `w` between two boundaries. It is zero when `j ≤ i`.
private noncomputable def dist (x : Env r) (w : Line r) (i j : ℕ) : ℕ := price x (seg w i j)

-- The price is attained.
private theorem budget_price (x : Env r) (w : Line r) : Budget x (price x w) w := by
  classical
  exact Nat.find_spec (show ∃ n, Budget x n w from ⟨_, bounded x w⟩)

-- No decomposition is shorter than the price.
private theorem Budget.price_le (h : Budget x n w) : price x w ≤ n := by
  classical
  exact Nat.find_min' (show ∃ n, Budget x n w from ⟨_, bounded x w⟩) h

-- A segment of a fragment is a fragment.
private theorem Fragment.infix (h : Fragment x w) (he : u <:+: w) : Fragment x u := by
  rcases h with h | ⟨i, e, h⟩
  · exact Or.inl (he.length_le.trans h)
  · exact Or.inr ⟨i, e, he.trans h⟩

-- The inverse of a fragment is a fragment.
private theorem Fragment.inverse (h : Fragment x w) : Fragment x (invRev w) := by
  rcases h with h | ⟨i, e, l, t, he⟩
  · exact Or.inl (by rwa [invRev_length])
  have h' : face x i (!e) = (face x i e)⁻¹ := by cases e <;> simp [face]
  refine Or.inr ⟨i, !e, invRev t, invRev l, ?_⟩
  rw [h', toWord_inv, ← he, invRev_append, invRev_append, List.append_assoc]

private theorem Budget.take (h : Budget x n w) (j : ℕ) : Budget x n (w.take j) := by
  obtain ⟨L, hL, hf, rfl⟩ := h
  induction L generalizing n j with
  | nil => exact ⟨[], hL, hf, by simp⟩
  | cons a L ih =>
    rw [List.flatten_cons, List.take_append]
    obtain ⟨M, hm, hM, he⟩ := ih (n := L.length) (j - a.length) le_rfl
      (fun t ht => hf t (.tail _ ht))
    exact ⟨a.take j :: M, (Nat.succ_le_succ hm).trans hL,
      List.forall_mem_cons.mpr ⟨(hf a (.head _)).infix (List.take_prefix _ _).isInfix, hM⟩,
      by rw [List.flatten_cons, he]⟩

private theorem Budget.inverse (h : Budget x n w) : Budget x n (invRev w) := by
  obtain ⟨L, hL, hf, rfl⟩ := h
  refine ⟨(L.map invRev).reverse, by simpa, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact (hf u hu).inverse
  · clear hf hL
    induction L with
    | nil => rfl
    | cons a L ih => simp [List.flatten_append, ih, invRev_append]

-- A word and its inverse have the same price.
private theorem price_inv (x : Env r) (w : Line r) : price x (invRev w) = price x w := by
  apply le_antisymm (budget_price x w).inverse.price_le
  simpa only [invRev_invRev] using (budget_price x (invRev w)).inverse.price_le

-- A segment costs at most as much as the word.
private theorem price_infix (x : Env r) (h : u <:+: w) : price x u ≤ price x w := by
  have left (a b : Line r) : price x a ≤ price x (a ++ b) := by
    have h := (budget_price x (a ++ b)).take a.length
    rw [List.take_left] at h
    exact h.price_le
  obtain ⟨l, t, rfl⟩ := h
  apply le_trans _ (left _ _)
  rw [← price_inv x u, ← price_inv x (l ++ u), invRev_append]
  exact left _ _

-- The price is subadditive.
private theorem price_append (x : Env r) (u v : Line r) :
    price x (u ++ v) ≤ price x u + price x v := by
  obtain ⟨L, hl, hf, he⟩ := budget_price x u
  obtain ⟨R, hr, hg, he'⟩ := budget_price x v
  exact Budget.price_le ⟨L ++ R, by rw [List.length_append]; exact Nat.add_le_add hl hr,
    List.forall_mem_append.mpr ⟨hf, hg⟩, by rw [List.flatten_append, he, he']⟩

-- Only the empty word is free.
private theorem price_zero_iff (x : Env r) (w : Line r) : price x w = 0 ↔ w = [] := by
  constructor
  · intro h
    obtain ⟨L, hl, -, rfl⟩ := budget_price x w
    have hl' : L = [] := List.length_eq_zero_iff.mp (hl.trans h.le |>.antisymm (Nat.zero_le _))
    rw [hl']; rfl
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (bounded _ _).price_le

-- A fragment has price at most one.
private theorem Fragment.price_le (h : Fragment x w) : price x w ≤ 1 :=
  Budget.price_le ⟨[w], le_rfl, List.forall_mem_singleton.mpr h, List.flatten_singleton⟩

-- Prefixes take every price up to that of the word.
private theorem exists_price (x : Env r) (w : Line r) (h : k ≤ price x w) :
    ∃ j ≤ w.length, price x (w.take j) = k := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [(price_zero_iff x []).mpr rfl] at h
    exact ⟨0, le_rfl, (price_zero_iff _ _).mpr rfl |>.trans (Nat.eq_zero_of_le_zero h).symm⟩
  | append_singleton w a ih =>
    by_cases hk : k ≤ price x w
    · obtain ⟨j, hj, he⟩ := ih hk
      exact ⟨j, by simp; omega, by rwa [List.take_append_of_le_length hj]⟩
    · have hh := (price_append x w [a]).trans (Nat.add_le_add_left (bounded x [a]).price_le _)
      rw [List.length_singleton] at hh
      exact ⟨_, le_rfl, by rw [List.take_length]; omega⟩

-- The value of a word is a product of as many pieces as its price.
private theorem cost_price (x : Env r) (w : Line r) : CostLE x (price x w) (mk w) := by
  obtain ⟨L, hL, h, rfl⟩ := budget_price x w
  refine ⟨L.map mk, by simpa, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    rcases h t ht with hl | ⟨i, e, hi⟩
    · exact Or.inl (norm_mk_le.trans hl)
    · exact Or.inr ⟨i, e, by rw [toWord_mk, (isReduced_toWord.infix hi).reduce_eq]; exact hi⟩
  · clear h hL
    induction L with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.prod_cons, List.flatten_cons, ih, mul_mk]

-- Adjacent parts concatenate.
private theorem seg_join (w : Line r) (hi : i ≤ j) (hj : j ≤ k) :
    seg w i j ++ seg w j k = seg w i k := by
  unfold seg
  rw [show k - i = j - i + (k - j) by omega, List.take_add, List.drop_drop,
    Nat.add_sub_of_le hi]

-- A smaller part is a segment of a larger one.
private theorem seg_infix (w : Line r) (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ l) :
    seg w j k <:+: seg w i l :=
  ⟨seg w i j, seg w k l, by rw [seg_join _ hi hj, seg_join _ (hi.trans hj) hk]⟩

-- The distance is monotone under inclusion.
private theorem dist_sub (x : Env r) (w : Line r) (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ l) :
    dist x w j k ≤ dist x w i l := price_infix _ (seg_infix _ hi hj hk)

-- The triangle inequality along the word.
private theorem dist_triangle (x : Env r) (w : Line r) (hi : i ≤ j) (hj : j ≤ k) :
    dist x w i k ≤ dist x w i j + dist x w j k := by
  unfold dist
  rw [← seg_join w hi hj]
  exact price_append _ _ _

-- The word is the part between two boundaries with what comes before and after.
private theorem seg_decomp (w : Line r) (hi : i ≤ j) :
    w.take i ++ seg w i j ++ w.drop j = w := by
  rw [List.append_assoc, seg, show w.drop j = (w.drop i).drop (j - i) by
    rw [List.drop_drop, Nat.add_sub_of_le hi], List.take_append_drop, List.take_append_drop]

-- A part of a word is a segment of it.
private theorem seg_part (w : Line r) (hi : i ≤ j) : seg w i j <:+: w :=
  ⟨_, _, seg_decomp _ hi⟩

-- The length of a part.
private theorem seg_len (w : Line r) (hj : j ≤ w.length) : (seg w i j).length = j - i := by
  simp [seg, min_eq_left (show j - i ≤ w.length - i by omega)]

-- A part inside `u` is the same in `u v`.
private theorem seg_left (v : Line r) (hi : i ≤ j) (hj : j ≤ u.length) :
    seg (u ++ v) i j = seg u i j := by
  rw [seg, seg, List.drop_append_of_le_length (hi.trans hj),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

-- A part inside `v` is the same in `u v`, shifted by the length of `u`.
private theorem seg_right (u v : Line r) (i j : ℕ) :
    seg (u ++ v) (u.length + i) (u.length + j) = seg v i j := by
  rw [seg, seg, ← List.drop_drop, List.drop_left, Nat.add_sub_add_left]

-- Parts of the inverse word are the inverses of the parts.
private theorem seg_inv (w : Line r) (hi : i ≤ j) (hj : j ≤ w.length) :
    seg (invRev w) (w.length - j) (w.length - i) = invRev (seg w i j) := by
  have eq := congrArg (fun a => seg (invRev a) (w.length - j) (w.length - i)) (seg_decomp w hi)
  rw [invRev_append, invRev_append] at eq
  rw [← eq, seg, show (w.length - i) - (w.length - j) = j - i by omega,
    show w.length - j = (invRev (w.drop j)).length by simp, List.drop_left,
    show j - i = (invRev (seg w i j)).length by rw [invRev_length, seg_len _ hj], List.take_left]

-- The part between the two ends is the whole word.
private theorem seg_all (w : Line r) : seg w 0 w.length = w := by simp [seg]

-- The part from the start is a prefix.
@[simp] private theorem seg_initial (w : Line r) (j : ℕ) : seg w 0 j = w.take j := by simp [seg]

-- The part up to the end is a suffix.
@[simp] private theorem seg_final (w : Line r) (i : ℕ) : seg w i w.length = w.drop i := by
  rw [seg, List.take_of_length_le (by simp)]

-- The part between boundaries in the wrong order is empty.
private theorem seg_nil (w : Line r) (h : j ≤ i) : seg w i j = [] := by
  simp [seg, Nat.sub_eq_zero_of_le h]

-- The distance between boundaries in the wrong order is zero.
private theorem dist_nil (x : Env r) (w : Line r) (h : j ≤ i) : dist x w i j = 0 :=
  (price_zero_iff _ _).mpr (seg_nil w h)

-- Cutting a word raises the total price by at most one.
private theorem price_split (x : Env r) (u v : Line r) :
    price x u + price x v ≤ price x (u ++ v) + 1 := by
  obtain ⟨L, hl, hf, he⟩ := budget_price x (u ++ v)
  suffices ∀ a b : Line r, L.flatten = a ++ b → price x a + price x b ≤ L.length + 1 from
    (this u v he).trans (Nat.add_le_add_right hl _)
  clear he hl
  induction L with
  | nil =>
    intro a b h
    have h' := List.append_eq_nil_iff.mp h.symm
    rw [h'.1, h'.2, (price_zero_iff _ _).mpr rfl]
    exact Nat.zero_le _
  | cons c L ih =>
    intro a b h
    rw [List.flatten_cons] at h
    obtain ⟨hc, hL⟩ := List.forall_mem_cons.mp hf
    rw [List.length_cons]
    rcases List.append_eq_append_iff.mp h with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
    · subst a
      have hi := ih hL t b ht'
      have := price_append x c t
      have := hc.price_le
      omega
    · subst c
      have ht₁ := (hc.infix (List.prefix_append _ _).isInfix).price_le
      have ht₂ := (hc.infix (List.suffix_append _ _).isInfix).price_le
      have ht₃ : price x L.flatten ≤ L.length := Budget.price_le ⟨L, le_rfl, hL, rfl⟩
      subst b
      have := price_append x t L.flatten
      omega

-- The same for distances.
private theorem dist_split (x : Env r) (w : Line r) (hi : i ≤ j) (hj : j ≤ k) :
    dist x w i j + dist x w j k ≤ dist x w i k + 1 := by
  unfold dist
  rw [← seg_join _ hi hj]
  exact price_split _ _ _

/-! ### Patterns around a boundary -/

-- A pattern: a word on the left and a word on the right of a center.
private abbrev Patch (r : ℕ) := Line r × Line r

variable {p q : Patch r} {P : List (Patch r)} {L M : Gaps r}

-- A part of a part.
private theorem seg_inside (w : Line r) (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) :
    seg (seg w i l) (j - i) (k - i) = seg w j k := by
  unfold seg
  rw [List.drop_take, List.drop_drop, Nat.add_sub_of_le a, List.take_take,
    show k - i - (j - i) = k - j by omega, min_eq_left (by omega)]

-- The pattern of the inverse word.
private def flipPatch (p : Patch r) : Patch r := (invRev p.2, invRev p.1)

-- Both sides of the pattern have price `n`.
private def Radius (x : Env r) (n : ℕ) (p : Patch r) : Prop :=
  price x p.1 = n ∧ price x p.2 = n

-- The pattern occurs in `w` with its center at the boundary `i`.
private def Occ (p : Patch r) (w : Line r) (i : ℕ) : Prop :=
  ∃ a b, a ≤ i ∧ i ≤ b ∧ b ≤ w.length ∧ seg w a i = p.1 ∧ seg w i b = p.2

-- The part of `w` between the boundaries `i` and `j`, in whichever order they come, has price at
-- most one.
private def CloseTo (x : Env r) (w : Line r) (i j : ℕ) : Prop :=
  dist x w i j ≤ 1 ∧ dist x w j i ≤ 1

-- Some pattern of the list `P` occurs at the boundary `i`.
private def Mark (P : List (Patch r)) (w : Line r) (i : ℕ) : Prop := ∃ p ∈ P, Occ p w i

-- The boundaries `i < j` are marked, and none strictly between them is.
private def Consecutive (P : List (Patch r)) (w : Line r) (i j : ℕ) : Prop :=
  i < j ∧ Mark P w i ∧ Mark P w j ∧ ∀ t, i < t → t < j → ¬ Mark P w t

-- The center of an occurrence is a boundary of the word.
private theorem Occ.le (h : Occ p w i) : i ≤ w.length := by
  obtain ⟨a, b, -, hi, hb, -⟩ := h
  exact hi.trans hb

-- The place of the whole pattern.
private theorem Occ.whole (hi : Occ p w i) :
    p.1.length ≤ i ∧ i + p.2.length ≤ w.length ∧
      seg w (i - p.1.length) (i + p.2.length) = p.1 ++ p.2 := by
  obtain ⟨a, b, ha, h, hb, h₁, h₂⟩ := hi
  have hl : p.1.length = i - a := by rw [← h₁, seg_len _ (h.trans hb)]
  have hr : p.2.length = b - i := by rw [← h₂, seg_len _ hb]
  rw [hl, hr, show i - (i - a) = a by omega, show i + (b - i) = b by omega,
    ← seg_join w ha h, h₁, h₂]
  exact ⟨by omega, hb, rfl⟩

private theorem occ_of_whole (lo : p.1.length ≤ i) (hi : i + p.2.length ≤ w.length)
    (he : seg w (i - p.1.length) (i + p.2.length) = p.1 ++ p.2) : Occ p w i := by
  rw [← seg_join w (show i - p.1.length ≤ i by omega) (show i ≤ i + p.2.length by omega)] at he
  exact ⟨_, _, by omega, by omega, hi, List.append_inj he
    (by rw [seg_len _ (by omega)]; omega)⟩

private theorem seg_index (w : Line r) {a b t : ℕ} (ht : t < b - a) :
    (seg w a b)[t]? = w[a + t]? := by
  rw [seg, List.getElem?_take_of_lt ht, List.getElem?_drop]

private theorem Occ.letter (hi : Occ p w i) (t : ℕ) (ht : t < p.1.length + p.2.length) :
    w[i - p.1.length + t]? = (p.1 ++ p.2)[t]? := by
  obtain ⟨h, -, he⟩ := hi.whole
  rw [← he, seg_index _ (by omega)]

-- If a pattern occurs at `i < j < k`, and `k - i` is at most its length, then it also occurs at
-- `i + (k - j)`.
private theorem Occ.reflect (hi : Occ p w i) (hj : Occ p w j) (hk : Occ p w k)
    (hij : i < j) (hjk : j < k) (hshort : k - i ≤ p.1.length + p.2.length) :
    Occ p w (i + (k - j)) := by
  have hlo := hi.whole.1
  have hhi := hk.whole.2.1
  apply occ_of_whole (by omega) (by omega)
  apply List.ext_getElem?
  intro t
  by_cases ht : t < p.1.length + p.2.length
  · rw [seg_index _ (by omega)]
    by_cases ht' : k - j + t < p.1.length + p.2.length
    · rw [show i + (k - j) - p.1.length + t = i - p.1.length + (k - j + t) by omega,
        hi.letter _ ht', ← hj.letter _ ht', ← hk.letter _ ht]
      congr 1
      omega
    · have h : t - (j - i) < p.1.length + p.2.length := by omega
      rw [show i + (k - j) - p.1.length + t = k - p.1.length + (t - (j - i)) by omega,
        hk.letter _ h, ← hj.letter _ h, ← hi.letter _ ht]
      congr 1
      omega
  · rw [List.getElem?_eq_none (by rw [seg_len _ (by omega)]; omega),
      List.getElem?_eq_none (by rw [List.length_append]; omega)]

-- If the sides of a pattern have price more than one, then the part from its center to a boundary
-- further right at distance at most one is read from its right side.
private theorem Occ.right (hi : Occ p w i) (hp : Radius x n p) (hn : 1 < n)
    (hij : i ≤ j) (hnear : dist x w i j ≤ 1) :
    j - i ≤ p.2.length ∧ seg w i j = p.2.take (j - i) := by
  obtain ⟨a, b, _, h, hb, _, he⟩ := hi
  have hj : j ≤ b := by
    by_contra h'
    have hh := (dist_sub x w le_rfl h (le_of_not_ge h')).trans hnear
    rw [dist, he, hp.2] at hh
    omega
  constructor
  · rw [← he, seg_len _ hb]; omega
  · rw [← he, ← seg_join w hij hj, List.take_append_of_le_length (by
      rw [seg_len _ (hj.trans hb)]), List.take_of_length_le (by rw [seg_len _ (hj.trans hb)])]

-- An occurrence in a word is an occurrence of the flipped pattern in the inverse word.
private theorem Occ.reverse (hi : Occ p w i) : Occ (flipPatch p) (invRev w) (w.length - i) := by
  obtain ⟨a, b, ha, h, hb, h₁, h₂⟩ := hi
  refine ⟨w.length - b, w.length - a, by omega, by omega, by rw [invRev_length]; omega, ?_, ?_⟩
  · rw [seg_inv _ h hb, h₂]; rfl
  · rw [seg_inv _ ha (h.trans hb), h₁]; rfl

-- Flipping keeps the prices of the sides.
private theorem Radius.flip (h : Radius x n p) : Radius x n (flipPatch p) :=
  ⟨(price_inv _ _).trans h.2, (price_inv _ _).trans h.1⟩

-- Flipping twice changes nothing.
@[simp] private theorem flip_twice (p : Patch r) : flipPatch (flipPatch p) = p := by
  simp [flipPatch]

-- In a reduced word, if the sides of a pattern have price more than one, then the flipped pattern
-- does not occur at distance at most one to the right of the pattern.
private theorem Occ.not_flip (hr : IsReduced w) (hp : Radius x n p) (hn : 1 < n)
    (hi : Occ p w i) (hj : Occ (flipPatch p) w j) (hij : i < j) (hnear : dist x w i j ≤ 1) :
    False := by
  have hlen := hj.le
  have h := hj.reverse
  rw [flip_twice] at h
  have hnear' : dist x (invRev w) (w.length - j) (w.length - i) ≤ 1 := by
    rw [dist, seg_inv _ hij.le hlen, price_inv]
    exact hnear
  have he := (h.right hp hn (by omega) hnear').2
  rw [seg_inv _ hij.le hlen, show w.length - i - (w.length - j) = j - i by omega,
    ← (hi.right hp hn hij.le hnear).2] at he
  have hinv : (mk (seg w i j))⁻¹ = mk (seg w i j) := by rw [inv_mk, he]
  have hnil := congrArg FreeGroup.toWord (_root_.inv_eq_self.mp hinv)
  rw [toWord_one, toWord_mk, (hr.infix (seg_part w hij.le)).reduce_eq] at hnil
  have := seg_len (i := i) w hlen
  rw [hnil, List.length_nil] at this
  omega

/-! ### Choosing the patterns -/

-- A list of patterns that is closed under flipping, whose patterns have two sides of equal price
-- between `2` and `n`, and in which patterns occurring at different boundaries of a reduced word at
-- distance at most one are equal.
private structure Palette (x : Env r) (n : ℕ) (P : List (Patch r)) : Prop where
  flip : ∀ p ∈ P, flipPatch p ∈ P
  rad : ∀ p ∈ P, ∃ k, Radius x k p ∧ 1 < k ∧ k ≤ n
  unique : ∀ {p q}, p ∈ P → q ∈ P → ∀ {w i j}, IsReduced w → Occ p w i → Occ q w j →
    i < j → dist x w i j ≤ 1 → p = q

-- Some marked boundary is close to `i`.
private def Seen (x : Env r) (P : List (Patch r)) (w : Line r) (i : ℕ) : Prop :=
  ∃ j, CloseTo x w i j ∧ Mark P w j

-- The parts of `w` before and after the boundary `i` have price at least `n`.
private def Room (x : Env r) (n : ℕ) (w : Line r) (i : ℕ) : Prop :=
  i ≤ w.length ∧ n ≤ dist x w 0 i ∧ n ≤ dist x w i w.length

-- An occurrence in a part of `w` is an occurrence in `w`.
private theorem Occ.extend (hi : Occ p (seg w a b) i) (ha : a ≤ b) (hb : b ≤ w.length) :
    Occ p w (a + i) := by
  obtain ⟨l, t, hl, ht, hlen, he, hf⟩ := hi
  rw [seg_len _ hb] at hlen
  refine ⟨a + l, a + t, by omega, by omega, by omega, ?_, ?_⟩
  · rw [← seg_inside w (show a ≤ a + l by omega) (show a + l ≤ a + i by omega)
      (show a + i ≤ b by omega)]
    simpa using he
  · rw [← seg_inside w (show a ≤ a + i by omega) (show a + i ≤ a + t by omega)
      (show a + t ≤ b by omega)]
    simpa using hf

private theorem near_inside (h : CloseTo x w i j) (hi : a ≤ i) (hi' : i ≤ b)
    (hl : 1 < dist x w a i) (hr : 1 < dist x w i b) :
    a ≤ j ∧ j ≤ b ∧ dist x w a i ≤ dist x w a j + 1 ∧
      dist x w i b ≤ dist x w j b + 1 := by
  have ha : a ≤ j := by
    by_contra h'
    exact hl.not_ge ((dist_sub x w (le_of_not_ge h') hi le_rfl).trans h.2)
  have hb : j ≤ b := by
    by_contra h'
    exact hr.not_ge ((dist_sub x w le_rfl hi' (le_of_not_ge h')).trans h.1)
  refine ⟨ha, hb, ?_, ?_⟩
  · rcases le_total i j with he | he
    · exact (dist_sub x w le_rfl hi he).trans (Nat.le_succ _)
    · exact (dist_triangle x w ha he).trans (Nat.add_le_add_left h.2 _)
  · rcases le_total i j with he | he
    · exact (dist_triangle x w he hb).trans (by have := h.1; omega)
    · exact (dist_sub x w he hi' le_rfl).trans (Nat.le_succ _)

-- An occurrence in `w` is an occurrence in a part of `w` that has price more than `n` on either
-- side of the center, if the sides of the pattern have price `n`.
private theorem Occ.restrict (hi : Occ p w i) (h : Radius x n p)
    (ha : a ≤ i) (hb : i ≤ b) (hb' : b ≤ w.length)
    (hl : n < dist x w a i) (hr : n < dist x w i b) : Occ p (seg w a b) (i - a) := by
  obtain ⟨l, t, h₁, h₂, _, h₃, h₄⟩ := hi
  have hla : a ≤ l := by
    by_contra he
    have hh := dist_sub x w (le_of_not_ge he) ha le_rfl
    exact hl.not_ge (hh.trans (show dist x w l i ≤ n by rw [dist, h₃, h.1]))
  have htb : t ≤ b := by
    by_contra he
    have hh := dist_sub x w le_rfl hb (le_of_not_ge he)
    exact hr.not_ge (hh.trans (show dist x w i t ≤ n by rw [dist, h₄, h.2]))
  refine ⟨l - a, t - a, by omega, by omega, by rw [seg_len _ hb']; omega, ?_, ?_⟩
  · rwa [seg_inside _ hla h₁ hb]
  · rwa [seg_inside _ ha h₂ htb]

private theorem dist_inside (x : Env r) (w : Line r) (hi : a ≤ i) (hj : a ≤ j) (hj' : j ≤ b) :
    dist x (seg w a b) (i - a) (j - a) = dist x w i j := by
  rcases le_total i j with h | h
  · rw [dist, seg_inside _ hi h hj']; rfl
  · rw [dist_nil _ _ (by omega), dist_nil _ _ h]

private theorem transport (h : Occ p w i) (h' : Occ p u k) (hp : Radius x n p)
    (hq : Radius x m q) (hm : m + 1 < n) (hn : CloseTo x w i j) (ho : Occ q w j) :
    ∃ t, CloseTo x u k t ∧ Occ q u t := by
  obtain ⟨l, b, h₁, h₂, hb, hl, hr⟩ := h
  have dl : dist x w l i = n := by rw [dist, hl, hp.1]
  have dr : dist x w i b = n := by rw [dist, hr, hp.2]
  obtain ⟨hj, hj', hleft, hright⟩ := near_inside hn h₁ h₂ (by omega) (by omega)
  have hseg := ho.restrict hq hj hj' hb (by omega) (by omega)
  have hc : CloseTo x (seg w l b) (i - l) (j - l) := by
    rw [CloseTo, dist_inside _ _ h₁ hj hj', dist_inside _ _ hj h₁ h₂]
    exact hn
  have hs : seg w l b = seg u (k - p.1.length) (k + p.2.length) := by
    rw [h'.whole.2.2, ← seg_join _ h₁ h₂, hl, hr]
  have he : i - l = p.1.length := by rw [← hl, seg_len _ (h₂.trans hb)]
  rw [hs] at hseg hc
  rw [he] at hc
  obtain ⟨hl', hr', -⟩ := h'.whole
  let v := k - p.1.length + (j - l)
  have hv : v ≤ k + p.2.length := by
    have := hseg.le
    rw [seg_len _ hr'] at this
    unfold v
    omega
  refine ⟨v, ?_, hseg.extend (by omega) hr'⟩
  have hv' : k - p.1.length ≤ v := Nat.le_add_right _ _
  have hk : k - p.1.length ≤ k := Nat.sub_le _ _
  have hk' : k ≤ k + p.2.length := Nat.le_add_right _ _
  have hk₂ : k - (k - p.1.length) = p.1.length := by omega
  have he' : v - (k - p.1.length) = j - l := by unfold v; omega
  exact ⟨by rw [← dist_inside _ _ hk hv' hv, hk₂, he']; exact hc.1,
    by rw [← dist_inside _ _ hv' hk hk', hk₂, he']; exact hc.2⟩

-- A boundary with room `n` is the center of a pattern whose sides have price `n`.
private theorem patch_at (hr : Room x n w i) : ∃ p, Radius x n p ∧ Occ p w i := by
  obtain ⟨hi, hl, ht⟩ := hr
  rw [dist, seg_initial, ← price_inv] at hl
  rw [dist, seg_final] at ht
  obtain ⟨a, ha, he⟩ := exists_price _ _ hl
  obtain ⟨b, hb, hf⟩ := exists_price _ _ ht
  rw [invRev_length, List.length_take, min_eq_left hi] at ha
  rw [List.length_drop] at hb
  have he' : dist x w (i - a) i = n := by
    rw [dist, ← price_inv, ← seg_inv _ (by omega) hi, seg,
      show w.length - (i - a) - (w.length - i) = a by omega,
      show (invRev w).drop (w.length - i) = invRev (w.take i) by
        rw [invRev, invRev, List.drop_reverse, List.length_map, show w.length - (w.length - i) = i
          by omega, List.map_take]]
    exact he
  refine ⟨(seg w (i - a) i, seg w i (i + b)), ⟨he', ?_⟩,
    i - a, i + b, by omega, by omega, by omega, rfl, rfl⟩
  change price x (seg w i (i + b)) = _
  rwa [seg, Nat.add_sub_cancel_left]

-- Close boundaries stay close in the inverse word.
private theorem CloseTo.reverse (h : CloseTo x w i j) (hi : i ≤ w.length) (hj : j ≤ w.length) :
    CloseTo x (invRev w) (w.length - i) (w.length - j) := by
  rcases le_total i j with he | he
  · exact ⟨by rw [dist_nil _ _ (by omega)]; decide,
      by rw [dist, seg_inv _ he hj, price_inv]; exact h.1⟩
  · exact ⟨by rw [dist, seg_inv _ he hi, price_inv]; exact h.2,
      by rw [dist_nil _ _ (by omega)]; decide⟩

private theorem conflict (h : Palette x n P) (hp : Radius x (n + 2) p)
    (ho : Occ p w i) (hv : ¬ Seen x P w i) (ha : q ∈ P)
    (hb : Occ q u j) (hc : CloseTo x u k j) (h₁ : Occ p u k ∨ Occ (flipPatch p) u k) : False := by
  obtain ⟨m, hq, -, hm⟩ := h.rad q ha
  apply hv
  rcases h₁ with hp' | hp'
  · obtain ⟨t, ht, h'⟩ := transport hp' ho hp hq (by omega) hc hb
    exact ⟨t, ht, q, ha, h'⟩
  · have h' := hp'.reverse
    rw [flip_twice] at h'
    obtain ⟨t, ht, he⟩ := transport h' ho hp hq.flip (by omega)
      (hc.reverse hp'.le hb.le) hb.reverse
    exact ⟨t, ht, flipPatch q, h.flip _ ha, he⟩

-- A pattern of radius `n + 2` that occurs at a boundary not close to a marked one can be added to
-- the list, together with its flipped pattern.
private theorem augment (h : Palette x n P) (hp : Radius x (n + 2) p) (ho : Occ p w i)
    (hv : ¬ Seen x P w i) : Palette x (n + 2) (p :: flipPatch p :: P) := by
  constructor
  · intro q hq
    simp only [List.mem_cons] at hq ⊢
    rcases hq with rfl | rfl | hq
    · exact .inr (.inl rfl)
    · exact .inl (flip_twice _)
    · exact .inr (.inr (h.flip _ hq))
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact ⟨_, hp, by omega, le_rfl⟩
    · exact ⟨_, hp.flip, by omega, le_rfl⟩
    · obtain ⟨m, hm, hl, hu⟩ := h.rad q hq
      exact ⟨m, hm, hl, by omega⟩
  · intro s t hs ht u j k hr h₁ h₂ hjk hd
    have hc : CloseTo x u j k := ⟨hd, by rw [dist_nil _ _ hjk.le]; decide⟩
    simp only [List.mem_cons] at hs ht
    rcases hs with rfl | rfl | hs <;> rcases ht with rfl | rfl | ht
    · rfl
    · exact (Occ.not_flip hr hp (by omega) h₁ h₂ hjk hd).elim
    · exact (conflict h hp ho hv ht h₂ hc (.inl h₁)).elim
    · have e := h₂
      rw [← flip_twice t] at e
      exact (Occ.not_flip hr hp.flip (by omega) h₁ e hjk hd).elim
    · rfl
    · exact (conflict h hp ho hv ht h₂ hc (.inr h₁)).elim
    · exact (conflict h hp ho hv hs h₁ ⟨hc.2, hc.1⟩ (.inl h₂)).elim
    · exact (conflict h hp ho hv hs h₁ ⟨hc.2, hc.1⟩ (.inr h₂)).elim
    · exact h.unique hs ht hr h₁ h₂ hjk hd

-- **Choice of the patterns.** For finitely many words with a chosen boundary in each, there is a
-- `Palette` for which every chosen boundary with enough room is close to a marked one.
private theorem select_palette (x : Env r) (ts : List (Line r × ℕ)) :
    ∃ P, Palette x (2 * ts.length) P ∧
      ∀ t ∈ ts, Room x (2 * ts.length) t.1 t.2 → Seen x P t.1 t.2 := by
  induction ts with
  | nil => exact ⟨[], ⟨by simp, by simp, by simp⟩, by simp⟩
  | cons a ts ih =>
    simp only [List.length_cons, Nat.mul_succ, List.forall_mem_cons]
    obtain ⟨P, h, he⟩ := ih
    have old (t : Line r × ℕ) (ht : t ∈ ts) (hr : Room x (2 * ts.length + 2) t.1 t.2) :
        Seen x P t.1 t.2 := he t ht ⟨hr.1, (Nat.le_add_right _ _).trans hr.2.1,
          (Nat.le_add_right _ _).trans hr.2.2⟩
    by_cases ha : Room x (2 * ts.length + 2) a.1 a.2 → Seen x P a.1 a.2
    · refine ⟨P, ⟨h.flip, ?_, h.unique⟩, ha, old⟩
      intro q hq
      obtain ⟨n, hn, hl, hu⟩ := h.rad q hq
      exact ⟨n, hn, hl, by omega⟩
    · obtain ⟨hr, hv⟩ := not_imp.mp ha
      obtain ⟨p, hp, ho⟩ := patch_at hr
      refine ⟨p :: flipPatch p :: P, augment h hp ho hv, fun _ => ?_, ?_⟩
      · have hd : dist x a.1 a.2 a.2 ≤ 1 := by rw [dist_nil _ _ le_rfl]; decide
        exact ⟨a.2, ⟨hd, hd⟩, p, .head _, ho⟩
      · intro t ht hroom
        obtain ⟨j, hj, q, hq, h₁⟩ := old t ht hroom
        exact ⟨j, hj, q, .tail _ (.tail _ hq), h₁⟩

-- If the part of a reduced word between the first and the last of three consecutive marked
-- boundaries has price at most one, then its two gaps are equal.
private theorem Palette.periodic (h : Palette x n P) (hr : IsReduced w)
    (h₁ : Consecutive P w i j) (h₂ : Consecutive P w j k) (h₃ : dist x w i k ≤ 1) :
    seg w i j = seg w j k := by
  obtain ⟨hi, ⟨p, hp, hu⟩, ⟨q, hq, hv⟩, hn⟩ := h₁
  obtain ⟨hj, -, ⟨t, ht, hw⟩, hm⟩ := h₂
  have d₁ := (dist_sub x w le_rfl hi.le hj.le).trans h₃
  have d₂ := (dist_sub x w hi.le hj.le le_rfl).trans h₃
  obtain rfl := h.unique hp hq hr hu hv hi d₁
  obtain rfl := h.unique hp ht hr hu hw (hi.trans hj) h₃
  obtain ⟨m, hrad, hl, -⟩ := h.rad p hp
  have hlen := (hu.right hrad hl (hi.trans hj).le h₃).1
  have occ := hu.reflect hv hw hi hj (by omega)
  have he : i + (k - j) = j := by
    rcases lt_trichotomy (i + (k - j)) j with e | e | e
    · exact (hn _ (by omega) e ⟨p, hp, occ⟩).elim
    · exact e
    · exact (hm _ e (by omega) ⟨p, hp, occ⟩).elim
  rw [(hu.right hrad hl hi.le d₁).2, (hv.right hrad hl hj.le d₂).2,
    show j - i = k - j by omega]

/-! ### Gaps between marked boundaries -/

-- The value of a gap as a signed element, chosen so that a nonempty reduced word and its inverse
-- get the same element with opposite signs.
private noncomputable def token (w : Line r) : F r × Bool :=
  if Encodable.encode w < Encodable.encode (invRev w) then (mk w, true) else (mk (invRev w), false)

-- The value of the token is the value of the word.
private theorem actual_token (w : Line r) : actualGap (token w) = mk w := by
  unfold token
  split
  · rfl
  · change (mk (invRev w))⁻¹ = _
    rw [← inv_mk, inv_inv]

private theorem token_inv (hr : IsReduced w) (hne : w ≠ []) :
    token (invRev w) = ((token w).1, !(token w).2) := by
  have hn : Encodable.encode w ≠ Encodable.encode (invRev w) := by
    intro he
    have h : mk w = (mk w)⁻¹ := by rw [inv_mk]; exact congrArg mk (Encodable.encode_injective he)
    have hh := congrArg FreeGroup.toWord (_root_.self_eq_inv.mp h)
    rw [toWord_one, toWord_mk, hr.reduce_eq] at hh
    exact hne hh
  rcases hn.lt_or_gt with h | h <;> simp [token, h, h.not_gt]

-- No boundary strictly between `i` and `j` is marked.
private def Clear (P : List (Patch r)) (w : Line r) (i j : ℕ) : Prop :=
  ∀ t, i < t → t < j → ¬ Mark P w t

-- The tokens of the gaps between successive marked boundaries from `i` to `j`. The ends `i` and `j`
-- need not be marked.
private inductive Trace (P : List (Patch r)) (w : Line r) : ℕ → ℕ → Gaps r → Prop
  | nil (i : ℕ) : Trace P w i i []
  | step {i a j : ℕ} {L : Gaps r} (hlt : i < a) (hclear : Clear P w i a)
      (hm : a < j → Mark P w a)
      (ht : Trace P w a j L) : Trace P w i j (token (seg w i a) :: L)

-- A trace goes from left to right.
private theorem Trace.le (h : Trace P w i j L) : i ≤ j := by
  induction h with
  | nil => exact le_rfl
  | step he _ _ _ ih => exact he.le.trans ih

-- Traces that meet at a marked boundary, or at an end, concatenate.
private theorem Trace.append (hl : Trace P w i a L) (hr : Trace P w a j M)
    (h : i < a → a < j → Mark P w a) : Trace P w i j (L ++ M) := by
  induction hl with
  | nil => exact hr
  | @step i c a L he hc hm ht ih =>
    rw [List.cons_append]
    refine .step he hc ?_ (ih hr (fun _ h' => h (he.trans_le ht.le) h'))
    intro h'
    rcases ht.le.eq_or_lt with rfl | h₁
    · exact h he h'
    · exact hm h₁

-- Every part of a word has a trace.
private theorem trace_exists (P : List (Patch r)) (w : Line r) {i j : ℕ} (hi : i ≤ j) :
    ∃ L, Trace P w i j L := by
  classical
  rcases hi.eq_or_lt with rfl | hi
  · exact ⟨[], .nil _⟩
  have h : ∃ a, i < a ∧ a ≤ j ∧ (a < j → Mark P w a) :=
    ⟨j, hi, le_rfl, fun h' => (lt_irrefl _ h').elim⟩
  obtain ⟨ha, hb, hm⟩ := Nat.find_spec h
  obtain ⟨L, ht⟩ := trace_exists P w hb
  exact ⟨_, .step ha (fun t h₁ h₂ hm => Nat.find_min h h₂
    ⟨h₁, h₂.le.trans hb, fun _ => hm⟩) hm ht⟩
termination_by j - i

-- A part of a word has only one trace.
private theorem Trace.unique (h : Trace P w i j L) (h' : Trace P w i j M) : L = M := by
  induction h generalizing M with
  | nil =>
    cases h' with
    | nil => rfl
    | step he _ _ ht => exact (he.not_ge ht.le).elim
  | @step i a j L he hc hm ht ih =>
    cases h' with
    | nil => exact (he.not_ge ht.le).elim
    | @step _ b _ M he' hc' hm' ht' =>
      rcases lt_trichotomy a b with hlt | rfl | hlt
      · exact (hc' _ he hlt (hm (hlt.trans_le ht'.le))).elim
      · rw [ih ht']
      · exact (hc _ he' hlt (hm' (hlt.trans_le ht.le))).elim

-- The value of the trace is the value of the part.
private theorem Trace.read (h : Trace P w i j L) : readGaps L = mk (seg w i j) := by
  induction h with
  | nil => rw [seg_nil _ le_rfl]; rfl
  | step he _ _ ht ih =>
    rw [readGaps, List.map_cons, List.prod_cons, ← readGaps, ih, actual_token, mul_mk,
      seg_join _ he.le ht.le]

-- Marked boundaries stay marked in the inverse word.
private theorem Palette.reverse_mark (hp : Palette x n P) (h : Mark P w i) :
    Mark P (invRev w) (w.length - i) := by
  obtain ⟨p, hm, ho⟩ := h
  exact ⟨_, hp.flip p hm, ho.reverse⟩

-- The trace of the inverse of a reduced word is the inverse of the trace.
private theorem Trace.reverse (h : Trace P w i j L) (hp : Palette x n P) (hr : IsReduced w)
    (hj : j ≤ w.length) : Trace P (invRev w) (w.length - j) (w.length - i) (invRev L) := by
  induction h with
  | nil => exact .nil _
  | @step i a j L he hc hm ht ih =>
    have ha := ht.le.trans hj
    rw [invRev_cons]
    apply (ih hj).append
    · have hne : seg w i a ≠ [] := by
        rw [← List.length_pos_iff, seg_len _ ha]; omega
      have hre := hr.infix (seg_part w he.le)
      rw [show invRev [token (seg w i a)] = [token (invRev (seg w i a))] by
        rw [token_inv hre hne]; rfl, ← seg_inv _ he.le ha]
      refine .step (by omega) ?_ (fun h => (lt_irrefl _ h).elim) (.nil _)
      intro t h₁ h₂ hmark
      have hh := hp.reverse_mark hmark
      rw [invRev_invRev, invRev_length] at hh
      exact hc _ (by omega) (by omega) hh
    · intro h₁ _
      exact hp.reverse_mark (hm (by omega))

private theorem Trace.split (h : Trace P w i j (L ++ M)) :
    ∃ a, Trace P w i a L ∧ Trace P w a j M := by
  induction L generalizing i with
  | nil => exact ⟨_, .nil _, h⟩
  | cons t L ih =>
    rw [List.cons_append] at h
    cases h with
    | step he hc hm ht =>
      obtain ⟨a, hl, hr⟩ := ih ht
      exact ⟨a, .step he hc (fun h => hm (h.trans_le hr.le)) hl, hr⟩

-- A segment of a trace is the trace of a smaller part.
private theorem Trace.factor (h : Trace P w i j L) (he : M <:+: L) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ Trace P w a b M := by
  obtain ⟨u, v, rfl⟩ := he
  obtain ⟨b, hu, hv⟩ := h.split
  obtain ⟨a, hl, ht⟩ := hu.split
  exact ⟨a, b, hl.le, hv.le, ht⟩

private theorem rle_cons (g t : F r × Bool) (l : Gaps r) :
    (rle (g :: t :: l)).length ≤ (rle (t :: l)).length + 1 ∧
      (g = t → (rle (g :: t :: l)).length = (rle (t :: l)).length) := by
  obtain ⟨n, w, h⟩ := SignedWordSystem.Run.head t l
  change (SignedWordSystem.Run.push g (rle (t :: l))).length ≤ _ ∧
    (g = t → (SignedWordSystem.Run.push g (rle (t :: l))).length = _)
  rw [h, SignedWordSystem.Run.push_tok]
  split <;> simp_all

private theorem Trace.bound_aux (h : Trace P w i j L) (hp : Palette x n P) (hr : IsReduced w) :
    ∀ a t, L = token (seg w i a) :: t → i < a → Clear P w i a →
      (a < j → Mark P w a) → Trace P w a j t → Mark P w i →
      (rle L).length ≤ dist x w i j + dist x w a j + 2 := by
  induction h with
  | nil => simp
  | @step i a j l hi hc hm ht ih =>
    intro a' t he ha' hc' hm' ht' hmark
    have heq : a' = a := by
      rcases lt_trichotomy a' a with h | h | h
      · exact (hc _ ha' h (hm' (h.trans_le ht.le))).elim
      · exact h
      · exact (hc' _ hi h (hm (h.trans_le ht'.le))).elim
    subst a'
    clear he ha' hc' hm' ht'
    cases ht with
    | nil => exact (SignedWordSystem.Run.length_le _).trans (by simp)
    | @step _ b _ l' h₁ h₂ h₃ h₄ =>
      have hl := h₁.trans_le h₄.le
      have ih' := ih b l' rfl h₁ h₂ h₃ h₄ (hm hl)
      have hstep := rle_cons (token (seg w i a)) (token (seg w a b)) l'
      have hs := dist_sub x w hi.le hl.le le_rfl
      have hs' := dist_sub x w h₁.le h₄.le le_rfl
      by_cases hbj : b = j
      · subst b
        cases h₄ with
        | nil => exact (SignedWordSystem.Run.length_le _).trans (by simp)
        | step he _ _ ht => exact (he.not_ge ht.le).elim
      by_cases hshort : dist x w i b ≤ 1
      · have same := hp.periodic hr ⟨hi, hmark, hm hl, hc⟩
          ⟨h₁, hm hl, h₃ (lt_of_le_of_ne h₄.le hbj), h₂⟩ hshort
        rw [hstep.2 (congrArg token same)]
        omega
      · have hsplit := dist_split x w (hi.trans h₁).le h₄.le
        omega

-- The number of runs in the trace of a part of a reduced word is at most twice the price of the
-- part, plus three.
private theorem Trace.runs (h : Trace P w i j L) (hp : Palette x n P) (hr : IsReduced w) :
    (rle L).length ≤ 2 * dist x w i j + 3 := by
  cases h with
  | nil => exact Nat.zero_le _
  | @step _ a _ t hi hc hm ht =>
    have hh := ht.bound_aux hp hr
    cases ht with
    | nil => exact (SignedWordSystem.Run.length_le _).trans (by simp)
    | @step _ b _ l h₁ h₂ h₃ h₄ =>
      have hl := h₁.trans_le h₄.le
      have ih := hh b l rfl h₁ h₂ h₃ h₄ (hm hl)
      have hs := dist_sub x w hi.le hl.le le_rfl
      have hs' := dist_sub x w h₁.le h₄.le le_rfl
      have := (rle_cons (token (seg w i a)) (token (seg w a b)) l).1
      omega

-- A run, written out letter by letter.
private def repeatToken (t : (F r × ℕ) × Bool) : Gaps r :=
  List.replicate t.1.2 (t.1.1, t.2)

private theorem decode_rle (L : Gaps r) : (rle L).flatMap repeatToken = L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    change (SignedWordSystem.Run.push g (rle L)).flatMap repeatToken = g :: L
    conv => rhs; rw [← ih]
    cases rle L with
    | nil => rfl
    | cons t l =>
      obtain ⟨⟨a, n⟩, e⟩ := t
      rw [SignedWordSystem.Run.push]
      split
      · rename_i he
        subst g
        simp [repeatToken, tok, List.replicate_succ]
      · simp [repeatToken, tok]

private theorem run_occurs (L : Gaps r) {t : (F r × ℕ) × Bool} (ht : t ∈ rle L) :
    List.replicate t.1.2 (t.1.1, t.2) <:+: L := by
  obtain ⟨a, b, he⟩ := List.append_of_mem ht
  refine ⟨a.flatMap repeatToken, b.flatMap repeatToken, ?_⟩
  have h := decode_rle L
  rw [he, List.flatMap_append, List.flatMap_cons, ← List.append_assoc] at h
  exact h

-- The trace of a part of small price of a reduced word is near.
private theorem Trace.near (h : Trace P w i j L) (hp : Palette x n P) (hr : IsReduced w)
    (hb : 2 * dist x w i j + 3 ≤ k) : Near x k L := by
  refine ⟨(h.runs hp hr).trans hb, ?_⟩
  intro t ht m hm
  have hs := run_occurs L ht
  have he : List.replicate m (t.1.1, t.2) <:+: L := by
    have hpre := List.take_prefix m (List.replicate t.1.2 (t.1.1, t.2))
    rw [List.take_replicate, min_eq_left hm] at hpre
    exact hpre.isInfix.trans hs
  obtain ⟨a, b, ha, hbj, ht'⟩ := h.factor he
  have hl := (dist_sub x w ha ht'.le hbj).trans (by omega : dist x w i j ≤ k)
  have hu := (cost_price x (seg w a b)).mono hl
  rw [← ht'.read, readGaps, List.map_replicate, List.prod_replicate] at hu
  cases hs : t.2
  · rw [hs, actualGap, Bool.cond_false, inv_pow] at hu
    simpa using hu.inv
  · rw [hs] at hu; exact hu

/-! ### Gaps of a product without cancellation -/

-- A marked boundary of `u` is marked in `u v`.
private theorem mark_left (v : Line r) (h : Mark P u i) : Mark P (u ++ v) i := by
  obtain ⟨p, hp, l, t, h₁, h₂, h₃, hl, hr⟩ := h
  refine ⟨p, hp, l, t, h₁, h₂, by rw [List.length_append]; omega, ?_, ?_⟩
  · rwa [seg_left _ h₁ (h₂.trans h₃)]
  · rwa [seg_left _ h₂ h₃]

-- A boundary of `u` that is marked in `u v` and has distance more than `n` to the end of `u` is
-- marked in `u`.
private theorem old_marker (hp : Palette x n P) (hm : Mark P (u ++ v) i)
    (hi : i ≤ u.length) (hbig : n < dist x u i u.length) : Mark P u i := by
  obtain ⟨p, h, l, t, h₁, h₂, _, hl, hr⟩ := hm
  obtain ⟨m, hrad, -, hmn⟩ := hp.rad p h
  have ht : t ≤ u.length := by
    by_contra ht
    have h₀ := dist_sub x (u ++ v) le_rfl hi (le_of_not_ge ht)
    unfold dist at h₀
    rw [seg_left v hi le_rfl, hr, hrad.2] at h₀
    exact hbig.not_ge (h₀.trans hmn)
  rw [seg_left v h₁ hi] at hl
  rw [seg_left v h₂ ht] at hr
  exact ⟨p, h, l, t, h₁, h₂, ht, hl, hr⟩

-- A trace in `u` that ends at distance more than `n` from the end of `u` is a trace in `u v`.
private theorem stable (hp : Palette x n P) (v : Line r) (ht : Trace P u i j L)
    (hj : j ≤ u.length) (hbig : n < dist x u j u.length) : Trace P (u ++ v) i j L := by
  induction ht with
  | nil => exact .nil _
  | @step i a j L he hc hm ht ih =>
    rw [← seg_left v he.le (ht.le.trans hj)]
    refine .step he ?_ (fun h => mark_left v (hm h)) (ih hj hbig)
    intro t ht₁ ht₂ h
    have htj := ht₂.le.trans ht.le
    exact hc _ ht₁ ht₂ (old_marker hp h (htj.trans hj)
      (hbig.trans_le (dist_sub _ _ htj hj le_rfl)))

-- The trace of a whole word.
private noncomputable def trace (P : List (Patch r)) (w : Line r) : Gaps r :=
  (trace_exists P w (Nat.zero_le w.length)).choose

private theorem traced (P : List (Patch r)) (w : Line r) : Trace P w 0 w.length (trace P w) :=
  (trace_exists P w (Nat.zero_le w.length)).choose_spec

-- Some boundary of `u` has distance at most `2 n + 4` to the end of `u`, and it is the start of `u`
-- or it is marked and has distance more than `n` to the end.
private def Guard (x : Env r) (n : ℕ) (P : List (Patch r)) (u : Line r) : Prop :=
  ∃ i, i ≤ u.length ∧ dist x u i u.length ≤ 2 * n + 4 ∧
    (i ≠ 0 → Mark P u i ∧ n < dist x u i u.length)

-- Every word has a boundary such that a list of patterns guards the word if this boundary is close
-- to a marked one, or has no room.
private theorem target (x : Env r) (n : ℕ) (u : Line r) :
    ∃ i, ∀ P, (Room x n u i → Seen x P u i) → Guard x n P u := by
  by_cases h : price x u ≤ 2 * n + 4
  · exact ⟨0, fun P _ => ⟨0, Nat.zero_le _, by rw [dist, seg_all]; exact h,
      fun he => (he rfl).elim⟩⟩
  obtain ⟨j, hj, he⟩ := exists_price x (invRev u) (k := n + 2) (by rw [price_inv]; omega)
  rw [invRev_length] at hj
  let i := u.length - j
  have hi : i ≤ u.length := Nat.sub_le _ _
  have hright : dist x u i u.length = n + 2 := by
    rw [dist, ← price_inv, ← seg_inv _ hi le_rfl, Nat.sub_self, show u.length - i = j by
      unfold i; omega, seg_initial, he]
  have hleft : n ≤ dist x u 0 i := by
    have h₁ := dist_triangle x u (Nat.zero_le i) hi
    rw [show dist x u 0 u.length = price x u by rw [dist, seg_all]] at h₁
    omega
  refine ⟨i, fun P hp => ?_⟩
  obtain ⟨t, ⟨hil, hir⟩, hm⟩ := hp ⟨hi, hleft, by omega⟩
  have ht : t ≤ u.length := by obtain ⟨_, _, h'⟩ := hm; exact h'.le
  have hl : n < dist x u t u.length ∧ dist x u t u.length ≤ 2 * n + 4 := by
    rcases le_total i t with h' | h'
    · have := dist_triangle x u h' ht
      have := dist_sub x u h' ht le_rfl
      omega
    · have := dist_triangle x u h' hi
      have := dist_sub x u h' hi le_rfl
      omega
  exact ⟨t, ht, hl.2, fun _ => ⟨hm, hl.1⟩⟩

-- Under a guard, `u` and `u v` have the same trace up to a boundary near the end of `u`.
private theorem left_core (hp : Palette x n P) (hu : Guard x n P u) (v : Line r) :
    ∃ (i : ℕ) (U : Gaps r), i ≤ u.length ∧ dist x u i u.length ≤ 2 * n + 4 ∧
      Trace P u 0 i U ∧ Trace P (u ++ v) 0 i U ∧ (0 < i → Mark P u i) := by
  obtain ⟨i, hi, hd, hm⟩ := hu
  by_cases h : i = 0
  · subst i
    exact ⟨0, [], hi, hd, .nil _, .nil _, fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨U, hU⟩ := trace_exists P u (Nat.zero_le i)
  exact ⟨i, U, hi, hd, hU, stable hp v hU hi (hm h).2, fun _ => (hm h).1⟩

private theorem inv_reduced {w : Line r} (h : IsReduced w) : IsReduced (invRev w) := by
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

-- Under a guard for the inverse of `v`, the words `v` and `u v` have the same trace from a boundary
-- near the start of `v` on.
private theorem right_core (hp : Palette x n P) (hv : Guard x n P (invRev v))
    (hr : IsReduced (u ++ v)) :
    ∃ (i : ℕ) (V : Gaps r), i ≤ v.length ∧ dist x v 0 i ≤ 2 * n + 4 ∧
      Trace P v i v.length V ∧ Trace P (u ++ v) (u.length + i) (u ++ v).length V ∧
      (i < v.length → Mark P v i ∧ Mark P (u ++ v) (u.length + i)) := by
  obtain ⟨j, V, hj, hd, h₁, h₂, hm⟩ := left_core hp hv (invRev u)
  have h₃ := h₁.reverse hp (inv_reduced hr.right_of_append) hj
  rw [← invRev_append] at h₂
  have h' : j ≤ v.length := by rwa [invRev_length] at hj
  have h₄ := h₂.reverse hp (inv_reduced hr) (by rw [invRev_length, List.length_append]; omega)
  let i := v.length - j
  have hi : i ≤ v.length := Nat.sub_le _ _
  have hi' : (u ++ v).length - j = u.length + i := by
    unfold i; rw [List.length_append]; omega
  rw [invRev_invRev, invRev_length, Nat.sub_zero] at h₃ h₄
  rw [hi'] at h₄
  have hv' : v.length - i = j := by unfold i; omega
  have he : dist x v 0 i = dist x (invRev v) j (invRev v).length := by
    rw [dist, dist, invRev_length, ← price_inv _ (seg v 0 i), ← seg_inv _ (Nat.zero_le i) hi,
      Nat.sub_zero, hv']
  refine ⟨i, invRev V, hi, he.le.trans hd, h₃, h₄, fun h => ?_⟩
  have hj' : 0 < j := by omega
  have hm₁ := hp.reverse_mark (hm hj')
  rw [invRev_invRev, invRev_length] at hm₁
  have hm₂ := mark_left (invRev u) (hm hj')
  rw [← invRev_append] at hm₂
  have hm₃ := hp.reverse_mark hm₂
  rw [invRev_invRev, invRev_length, hi'] at hm₃
  exact ⟨hm₁, hm₃⟩

-- Under both guards, the traces of `u`, `v` and the reduced word `u v` are aligned.
private theorem aligned (hp : Palette x n P) (hu : Guard x n P u) (hv : Guard x n P (invRev v))
    (hr : IsReduced (u ++ v)) :
    Aligned x (8 * n + 19) (trace P u) (trace P v) (trace P (u ++ v)) := by
  obtain ⟨i, U, hi, hi', hu₁, hu₂, hmu⟩ := left_core hp hu v
  obtain ⟨j, V, hj, hj', hv₁, hv₂, hmv⟩ := right_core hp hv hr
  obtain ⟨B, hB⟩ := trace_exists P u hi
  obtain ⟨C, hC⟩ := trace_exists P v (Nat.zero_le j)
  obtain ⟨Q, hQ⟩ := trace_exists P (u ++ v) (show i ≤ u.length + j by omega)
  have hu' := hu₁.append hB (fun h _ => hmu h)
  have hv' := hC.append hv₁ (fun _ h => (hmv h).1)
  have hw' := (hu₂.append hQ (fun h _ => mark_left v (hmu h))).append hv₂
    (fun _ h => (hmv (by rw [List.length_append] at h; omega)).2)
  have eq : seg (u ++ v) i (u.length + j) = seg u i u.length ++ seg v 0 j := by
    have h := seg_right u v 0 j
    rw [Nat.add_zero] at h
    rw [← seg_join (u ++ v) hi (Nat.le_add_right u.length j), seg_left _ hi le_rfl, h]
  have hdist : dist x (u ++ v) i (u.length + j) ≤ 4 * n + 8 := by
    rw [dist, eq]
    exact (price_append _ _ _).trans ((Nat.add_le_add hi' hj').trans (by omega))
  have hempty : Near x (8 * n + 19) [] := by
    exact (Trace.nil (P := P) (w := u) 0).near hp hr.left_of_append
      (by rw [dist_nil _ _ le_rfl]; omega)
  have hb := hB.near hp hr.left_of_append (k := 8 * n + 19) (by omega)
  have hc := hC.near hp hr.right_of_append (k := 8 * n + 19) (by omega)
  have hq := hQ.near hp hr (k := 8 * n + 19) (by omega)
  refine ⟨[], B, C, [], [], Q, [], U, V, (traced P u).unique hu', ?_, ?_, ?_, rfl, ?_, rfl⟩
  · rw [List.append_nil]
    exact (traced P v).unique hv'
  · rw [List.append_nil]
    exact (traced P _).unique hw'
  · simp only [List.forall_mem_cons]
    exact ⟨hempty, hb, hc, hempty, hempty, hq, hempty, by simp⟩
  · rw [hB.read, hC.read, hQ.read, eq, mul_mk]

-- Finitely many words have a common list of patterns that guards each of them.
private theorem palette_for (x : Env r) (ws : List (Line r)) :
    ∃ P, Palette x (2 * ws.length) P ∧ ∀ w ∈ ws, Guard x (2 * ws.length) P w := by
  choose f hf using target x (2 * ws.length)
  let ts := ws.map fun w => (w, f w)
  obtain ⟨P, hp, hh⟩ := select_palette x ts
  rw [show ts.length = ws.length from List.length_map _] at hp hh
  exact ⟨P, hp, fun w hw => hf w P (hh (w, f w) (List.mem_map.mpr ⟨w, hw, rfl⟩))⟩

private theorem price_piece {a : F r} (h : Piece x a) : price x a.toWord ≤ 1 :=
  Fragment.price_le h

private theorem aligned_mono {W : Gaps r} (h : Aligned x n L M W) (h' : n ≤ m) :
    Aligned x m L M W := by
  obtain ⟨a, b, c, d, p, q, s, U, V, e₁, e₂, e₃, hl, hr⟩ := h
  refine ⟨a, b, c, d, p, q, s, U, V, e₁, e₂, e₃, fun l h => ?_, hr⟩
  have hn := hl l h
  exact ⟨hn.1.trans h', fun t ht j hj => (hn.2 t ht j hj).mono h'⟩

-- **Uniform markings exist.**
private theorem markers (r : ℕ) : Markers r := by
  intro n
  refine ⟨8 * (4 * n) + 19, ?_⟩
  intro x D hd hr
  let ws := (D.map fun p => p.1.toWord) ++ D.map fun p => invRev p.2.toWord
  have he : ws.length = 2 * D.length := by simp [ws]; omega
  obtain ⟨P, hp, hg⟩ := palette_for x ws
  let g (a : F r) := trace P a.toWord
  refine ⟨g, fun a ha => ?_, fun a => ?_, fun p h => ?_⟩
  · have ht := traced P a.toWord
    refine ⟨ht.near hp isReduced_toWord ?_, ?_⟩
    · rw [dist, seg_all]
      have := price_piece ha
      omega
    · rw [ht.read, seg_all, mk_toWord]
  · have ht := (traced P a.toWord).reverse hp isReduced_toWord le_rfl
    rw [Nat.sub_self, Nat.sub_zero] at ht
    unfold g
    rw [toWord_inv]
    apply (traced _ _).unique
    rwa [invRev_length]
  · have hu := hg p.1.toWord (List.mem_append_left _ (List.mem_map.mpr ⟨p, h, rfl⟩))
    have hv := hg (invRev p.2.toWord) (List.mem_append_right _ (List.mem_map.mpr ⟨p, h, rfl⟩))
    have hred : IsReduced (p.1.toWord ++ p.2.toWord) := by rw [← hr p h]; exact isReduced_toWord
    unfold g
    rw [hr p h]
    exact aligned_mono (aligned hp hu hv hred) (by omega)

-- **Solutions of bounded size relative to the parameters.** If for all parameters satisfying `P`
-- the equation `T = 1` has a solution, then it has solutions made of boundedly many pieces.
public theorem relative_bound (P : Env r → Prop) (T : Equation r)
    (h : ∀ x, P x → ∃ y : Env r, value (join x y) T = 1) : RelativeBound P T :=
  relative_of_markers (markers r) P T h

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.Fragments
