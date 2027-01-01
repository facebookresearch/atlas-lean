/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CLICKOMANIA belongs to NP

`clickomania_mem_NP`: the decision problem `clickomaniaDec` is in `Cslib.Complexity.NP`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Clickomania

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

-- The certificate gives the removed group of each move of a solution, as a list of blocks that
-- starts at the clicked block and in which every other block is adjacent to an earlier one of the
-- same color. The verifier plays the moves and tests that the last board is empty.

/-! ### The verifier -/

-- The color of the block `p` plus one, `0` if there is no block there.
private def code (B : Board) (p : ℕ × ℕ) : ℕ := ((B.getD p.1 []).map (· + 1)).getD p.2 0

-- `p` and `q` are blocks of the same color that share an edge.
private def adj (B : Board) (p q : ℕ × ℕ) : Bool :=
  !decide (code B p = 0) && decide (code B p = code B q) &&
    (decide (q ∈ [(p.1 + 1, p.2), (p.1, p.2 + 1)]) ||
      decide (p ∈ [(q.1 + 1, q.2), (q.1, q.2 + 1)]))

-- The clicked block of a move.
private def root (G : List (ℕ × ℕ)) : ℕ × ℕ := G.getD 0 (0, 0)

-- Every entry of `G` after the first is adjacent to an earlier one of the same color.
private def linked (B : Board) (G : List (ℕ × ℕ)) : Bool :=
  (List.range G.length).all fun k =>
    decide (k = 0) || (G.take k).any fun p => adj B p (G.getD k (0, 0))

-- `G` contains every block that is adjacent to one of its blocks and has the same color.
private def closed (B : Board) (G : List (ℕ × ℕ)) : Bool :=
  G.all fun p => [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)].all fun q =>
    !adj B p q || decide (q ∈ G)

-- `G` lists the group of its first block, and this group has another block.
private def isGroup (B : Board) (G : List (ℕ × ℕ)) : Bool :=
  !decide (code B (root G) = 0) && linked B G && closed B G && G.any fun q => !decide (q = root G)

-- The board after the blocks of `G` are removed.
private def remove (B : Board) (G : List (ℕ × ℕ)) : Board :=
  ((List.range B.length).map fun c =>
    ((List.range (B.getD c []).length).filter fun r => !decide ((c, r) ∈ G)).map
      fun r => (B.getD c []).getD r 0).filter fun col => !col.isEmpty

-- The board after the move `G`, unchanged if `G` is not a group of at least two blocks.
private def play (B : Board) (G : List (ℕ × ℕ)) : Board := if isGroup B G then remove B G else B

-- The board is a full rectangle with a block, and the moves of `Gs` remove all blocks.
private def verify (z : Board × List (List (ℕ × ℕ))) : Bool :=
  !z.1.isEmpty &&
    (z.1.all fun col => !col.isEmpty && decide (col.length = (z.1.headD []).length)) &&
    (z.2.foldl play z.1).isEmpty

/-! ### Soundness -/

private theorem code_eq (B : Board) (p : ℕ × ℕ) : code B p = (colorAt B p).elim 0 (· + 1) := by
  rw [code, colorAt, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (B.getD p.1 [])[p.2]? <;> rfl

private theorem code_ne_zero {B : Board} {p : ℕ × ℕ} : code B p ≠ 0 ↔ (colorAt B p).isSome := by
  rw [code_eq]
  cases colorAt B p <;> simp

private theorem adj_iff {B : Board} {p q : ℕ × ℕ} : adj B p q = true ↔ SameColorAdj B p q := by
  have h : code B p = code B q ↔ colorAt B p = colorAt B q := by
    rw [code_eq, code_eq]
    cases colorAt B p <;> cases colorAt B q <;> simp
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [adj, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
    decide_eq_true_eq, h, ← ne_eq, code_ne_zero, SameColorAdj, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

private theorem closed_iff {B : Board} {G : List (ℕ × ℕ)} :
    closed B G = true ↔ ∀ p ∈ G, ∀ q, SameColorAdj B p q → q ∈ G := by
  simp only [closed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    adj_iff, decide_eq_true_eq, ← imp_iff_not_or]
  refine forall₂_congr fun p _ => ⟨fun h q hq => h q ?_ hq, fun h q _ => h q⟩
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have := hq.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this ⊢
  omega

private theorem linked_iff {B : Board} {G : List (ℕ × ℕ)} : linked B G = true ↔
    ∀ k < G.length, k = 0 ∨ ∃ p ∈ G.take k, SameColorAdj B p (G.getD k (0, 0)) := by
  simp [linked, adj_iff]

private theorem inGroup_of_linked {B : Board} {G : List (ℕ × ℕ)} (h : linked B G = true)
    {q : ℕ × ℕ} (hq : q ∈ G) : InGroup B (root G) q := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases linked_iff.1 h k hk with rfl | ⟨p, hp, ha⟩
    · rw [root, List.getD_eq_getElem _ _ hk]
      exact .refl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [List.getD_eq_getElem _ _ hk] at ha
      rw [List.length_take] at hj
      rw [List.getElem_take] at ha
      exact (ih j (by omega) (by omega) (List.getElem_mem _)).tail ha

private theorem mem_iff_inGroup {B : Board} {G : List (ℕ × ℕ)} (hl : linked B G = true)
    (hc : closed B G = true) (h0 : root G ∈ G) (q : ℕ × ℕ) : q ∈ G ↔ InGroup B (root G) q := by
  refine ⟨inGroup_of_linked hl, fun h => ?_⟩
  induction h with
  | refl => exact h0
  | tail _ hab ih => exact closed_iff.1 hc _ ih _ hab

private theorem remove_eq_click {B : Board} {G : List (ℕ × ℕ)} {o : ℕ × ℕ}
    (h : ∀ q, q ∈ G ↔ InGroup B o q) : remove B G = click B o := by
  rw [remove, click]
  exact congrArg _ (List.map_congr_left fun c _ => congrArg _ (List.filter_congr fun r _ => by
    simp [h]))

private theorem root_mem {G : List (ℕ × ℕ)} {q : ℕ × ℕ} (h : q ∈ G) : root G ∈ G := by
  cases G <;> simp_all [root]

private theorem move_of_isGroup {B : Board} {G : List (ℕ × ℕ)} (h : isGroup B G = true) :
    (colorAt B (root G)).isSome ∧ play B G = click B (root G) ∧ Move B (play B G) := by
  have h' := h
  simp only [isGroup, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, ← ne_eq, code_ne_zero] at h'
  obtain ⟨⟨⟨hr, hl⟩, hc⟩, q, hq, hne⟩ := h'
  have hG := mem_iff_inGroup hl hc (root_mem hq)
  have he : play B G = click B (root G) := by simp [play, h, remove_eq_click hG]
  exact ⟨hr, he, root G, hr, ⟨q, hne, (hG q).1 hq⟩, he⟩

private theorem reach_foldl (Gs : List (List (ℕ × ℕ))) (B : Board) :
    Relation.ReflTransGen Move B (Gs.foldl play B) := by
  induction Gs generalizing B with
  | nil => exact .refl
  | cons G Gs ih =>
    by_cases h : isGroup B G = true
    · exact .head (move_of_isGroup h).2.2 (ih _)
    · simpa [play, h] using ih B

private theorem verify_iff {B : Board} {Gs : List (List (ℕ × ℕ))} :
    verify (B, Gs) = true ↔ WellFormed B ∧ Gs.foldl play B = [] := by
  simp [verify, WellFormed]

/-! ### Boards get shorter -/

-- Dropping indices of `L` and replacing entries by ones with encodings that are no longer does not
-- lengthen the encoding of a list, and shortens it if an index is dropped or an entry gets shorter.
private theorem length_filter_map {α : Type} [BitstringEncoding α] (p : ℕ → Bool) {f g : ℕ → α}
    (L : List ℕ) (h : ∀ i ∈ L, (bitEncode (f i)).length ≤ (bitEncode (g i)).length) :
    (bitEncode ((L.filter p).map f)).length ≤ (bitEncode (L.map g)).length ∧
      ((∃ i ∈ L, p i = false ∨ (bitEncode (f i)).length < (bitEncode (g i)).length) →
        (bitEncode ((L.filter p).map f)).length < (bitEncode (L.map g)).length) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj => h j (by simp [hj])
    have h₃ := h i (by simp)
    simp only [List.mem_cons, exists_eq_or_imp, List.filter_cons]
    cases hp : p i <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons,
      PolyRaw.encode_cons, List.length_append, length_delimit]
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun h => h.elim (fun h => by simp at h; omega) fun h => by
        have := h₂ h; omega⟩

private theorem map_getD_range {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l :=
  List.ext_getElem (by simp) fun i _ h => by simp [h]

private theorem lt_of_block {B : Board} {q : ℕ × ℕ} (h : (colorAt B q).isSome) :
    q.1 < B.length ∧ q.2 < (B.getD q.1 []).length := by
  have hr : q.2 < (B.getD q.1 []).length := by simpa [colorAt] using h
  refine ⟨not_le.1 fun hc => ?_, hr⟩
  simp [List.getElem?_eq_none hc] at hr

open Classical in
private theorem length_click_lt {B : Board} {o : ℕ × ℕ} (ho : (colorAt B o).isSome) :
    (bitEncode (click B o)).length < (bitEncode B).length := by
  have hcol (c : ℕ) := length_filter_map (fun r => decide (¬ InGroup B o (c, r)))
    (f := fun r => (B.getD c []).getD r 0) (List.range (B.getD c []).length) fun _ _ => le_rfl
  simp only [map_getD_range] at hcol
  obtain ⟨hc, hr⟩ := lt_of_block ho
  have h (p : ℕ → Bool) := (length_filter_map p (g := fun c => B.getD c []) (List.range B.length)
    fun c _ => (hcol c).1).2 ⟨o.1, List.mem_range.2 hc, .inr ((hcol o.1).2
      ⟨o.2, List.mem_range.2 hr, .inl (by simp [show InGroup B o o from .refl])⟩)⟩
  simp only [map_getD_range] at h
  rw [click, List.filter_map]
  exact h _

private theorem length_play_le (B : Board) (G : List (ℕ × ℕ)) :
    (bitEncode (play B G)).length ≤ (bitEncode B).length := by
  by_cases h : isGroup B G = true
  · obtain ⟨ho, he, -⟩ := move_of_isGroup h
    exact he ▸ (length_click_lt ho).le
  · simp [play, h]

private theorem length_foldl_le (Gs : List (List (ℕ × ℕ))) (B : Board) :
    (bitEncode (Gs.foldl play B)).length ≤ (bitEncode B).length := by
  induction Gs generalizing B with
  | nil => exact le_rfl
  | cons G Gs ih => exact (ih _).trans (length_play_le B G)

/-! ### Completeness -/

-- A block lies below the length of the encoding of its board in both coordinates.
private theorem lt_length_encode {B : Board} {q : ℕ × ℕ} (h : (colorAt B q).isSome) :
    q.1 < (bitEncode B).length ∧ q.2 < (bitEncode B).length := by
  obtain ⟨hc, hr⟩ := lt_of_block h
  rw [List.getD_eq_getElem _ _ hc] at hr
  exact ⟨hc.trans_le (PolyRaw.length_le_encode_list B), hr.trans_le
    ((PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_mem_le (List.getElem_mem hc)))⟩

-- The group of a block `o` can be listed from `o` on, each other block after an adjacent one, with
-- at most as many entries as the square of the length of the encoding of the board.
private theorem exists_group {B : Board} {o : ℕ × ℕ} (ho : (colorAt B o).isSome) :
    ∃ G, root G = o ∧ root G ∈ G ∧ linked B G = true ∧ closed B G = true ∧
      G.length ≤ (bitEncode B).length * (bitEncode B).length ∧
      ∀ q ∈ G, (colorAt B q).isSome := by
  set N := (bitEncode B).length
  have hcard {G : List (ℕ × ℕ)} (hd : G.Nodup) (hb : ∀ q ∈ G, (colorAt B q).isSome) :
      G.length ≤ N * N := by
    have h : G.toFinset ⊆ Finset.range N ×ˢ Finset.range N := fun q hq => by
      simpa using lt_length_encode (hb q (List.mem_toFinset.1 hq))
    simpa [List.toFinset_card_of_nodup hd] using Finset.card_le_card h
  -- A linked list that is not closed can be extended.
  have key (n : ℕ) : ∃ G, root G = o ∧ root G ∈ G ∧ linked B G = true ∧ G.Nodup ∧
      (∀ q ∈ G, (colorAt B q).isSome) ∧ (closed B G = true ∨ n < G.length) := by
    induction n with
    | zero => exact ⟨[o], by simp [root], by simp [root], by simp [linked], by simp, by simpa,
        .inr (by simp)⟩
    | succ n ih =>
      obtain ⟨G, hr, hm, hl, hd, hb, h⟩ := ih
      by_cases hc : closed B G = true
      · exact ⟨G, hr, hm, hl, hd, hb, .inl hc⟩
      obtain ⟨p, hp, q, ha, hq⟩ : ∃ p ∈ G, ∃ q, SameColorAdj B p q ∧ q ∉ G := by
        simpa [closed_iff] using hc
      have hG := List.length_pos_of_mem hp
      have hr' : root (G ++ [q]) = root G := List.getD_append _ _ _ _ hG
      refine ⟨G ++ [q], hr'.trans hr, hr' ▸ List.mem_append_left _ hm, linked_iff.2 fun k hk => ?_,
        List.nodup_append.2 ⟨hd, by simp, by rintro a ha' b hb' rfl; simp_all⟩, ?_, .inr ?_⟩
      · rcases Nat.lt_or_ge k G.length with h | h
        · rw [List.take_append_of_le_length h.le, List.getD_append _ _ _ _ h]
          exact linked_iff.1 hl k h
        · obtain rfl : k = G.length := by simp at hk; omega
          exact .inr ⟨p, by simpa using hp, by simpa using ha⟩
      · intro a ha'
        rcases List.mem_append.1 ha' with h | h
        · exact hb a h
        · rw [List.mem_singleton.1 h, ← ha.2.1]
          exact ha.1
      · have := h.resolve_left hc
        simp
        omega
  obtain ⟨G, hr, hm, hl, hd, hb, h⟩ := key (N * N)
  have hle := hcard hd hb
  exact ⟨G, hr, hm, hl, h.resolve_right (by omega), hle, hb⟩

private theorem exists_play {B : Board} {o : ℕ × ℕ} (ho : (colorAt B o).isSome)
    (hq : ∃ q, q ≠ o ∧ InGroup B o q) : ∃ G, play B G = click B o ∧
      (bitEncode G).length ≤ (bitEncode B).length * (bitEncode B).length *
        (2 * (3 * (bitEncode B).length + 1) + 1) := by
  obtain ⟨G, rfl, hm, hl, hc, hlen, hb⟩ := exists_group ho
  obtain ⟨q, hne, hq⟩ := hq
  have hG := mem_iff_inGroup hl hc hm
  have h : isGroup B G = true := by
    simp only [isGroup, hl, hc, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, ← ne_eq, code_ne_zero]
    exact ⟨ho, q, (hG q).2 hq, hne⟩
  refine ⟨G, (move_of_isGroup h).2.1, (PolyRaw.length_encode_list_le _ _ fun q hq => ?_).trans
    (Nat.mul_le_mul_right _ hlen)⟩
  have hs {v : ℕ} (hv : v < (bitEncode B).length) : (bitEncode v).length ≤ (bitEncode B).length :=
    (BinaryNatEncoding.length_bitEncode v).trans_le
      ((Nat.size_le.2 Nat.lt_two_pow_self).trans hv.le)
  have h₁ := hs (lt_length_encode (hb q hq)).1
  have h₂ := hs (lt_length_encode (hb q hq)).2
  rw [PolyRaw.length_encode_prod]
  omega

-- A board that can be emptied, with an encoding of length at most `N`, has a list of moves that
-- empties it, with at most as many moves as this encoding is long and each of length polynomial in
-- `N`.
private theorem exists_moves {N : ℕ} {B : Board} (h : Relation.ReflTransGen Move B [])
    (hN : (bitEncode B).length ≤ N) : ∃ Gs : List (List (ℕ × ℕ)), Gs.foldl play B = [] ∧
      Gs.length ≤ (bitEncode B).length ∧
      ∀ G ∈ Gs, (bitEncode G).length ≤ N * N * (2 * (3 * N + 1) + 1) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl, by simp, by simp⟩
  | head hmove _ ih =>
    obtain ⟨o, ho, hq, rfl⟩ := hmove
    have hlt := length_click_lt ho
    obtain ⟨G, hG, hle⟩ := exists_play ho hq
    obtain ⟨Gs, hs, hlen, hall⟩ := ih (hlt.le.trans hN)
    refine ⟨G :: Gs, by rw [List.foldl_cons, hG, hs], by rw [List.length_cons]; omega, ?_⟩
    rintro G' (_ | ⟨_, h⟩)
    · exact hle.trans (by gcongr)
    · exact hall G' h

/-! ### Membership -/

private theorem polyPlay : PolyRaw fun p : Board × List (ℕ × ℕ) => play p.1 p.2 := by
  unfold play isGroup remove linked closed adj code root
  fun_prop

private theorem polyVerify : PolyRaw verify := by
  have h : PolyRaw fun z : Board × List (List (ℕ × ℕ)) => z.2.foldl play z.1 :=
    PolyRaw.foldl polyPlay Polynomial.X fun B Gs => by
      have := length_foldl_le Gs B
      rw [Polynomial.eval_X, PolyRaw.length_encode_prod]
      exact this.trans (by simp only; omega)
  unfold verify
  fun_prop

/-- **CLICKOMANIA (SAMEGAME) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem clickomania_mem_NP :
    clickomaniaDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_list (polyCanonical_list hn))
    (polyDecodable_list (polyDecodable_list dn))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod hn hn)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn)))
    (P := fun B => WellFormed B ∧ ClickomaniaFeasible B) (fun x => ?_) polyVerify
    (fun B Gs h => ?_)
    (.X * (2 * (.X * .X * (2 * (3 * .X + 1) + 1)) + 1)) fun B h => ?_
  · cases h : bitDecode (α := Board) x <;> simp [clickomaniaDec, h]
  · obtain ⟨hw, he⟩ := verify_iff.1 h
    exact ⟨hw, by simpa [he, ClickomaniaFeasible] using reach_foldl Gs B⟩
  · obtain ⟨Gs, hs, hlen, hall⟩ := exists_moves h.2 le_rfl
    refine ⟨Gs, verify_iff.2 ⟨h.1, hs⟩, (PolyRaw.length_encode_list_le _ _ hall).trans ?_⟩
    exact (Nat.mul_le_mul_right _ hlen).trans_eq (by simp)

end MetaMathlibExt.Complexity.NPComplete.Clickomania
