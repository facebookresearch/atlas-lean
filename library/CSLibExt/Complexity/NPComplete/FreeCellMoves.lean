/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDefs

/-!
# GENERALIZED FREECELL: moves between tableau positions

Moves of GENERALIZED FREECELL on a tableau without free cell cards, written with `List.set` and
`List.eraseIdx`, or with a tableau listed as the piles `f a` for the names `a` of a list; and the
fact that a tableau of nonempty piles with weakly decreasing values from bottom to top and no
occupied free cells can be cleared by foundation moves alone.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open Relation
open scoped List

/- Card `x` may lie on card `y`. -/
def MatchPair (x y : Card) : Prop := (IsRed x ↔ ¬ IsRed y) ∧ x.2 + 1 = y.2

instance instDecidableMatchPair (x y : Card) : Decidable (MatchPair x y) := by
  unfold MatchPair IsRed; infer_instance

theorem list_eq_take_cons_drop {α : Type*} (T : List α) {a : ℕ} (ha : a < T.length) :
    T = T.take a ++ T[a] :: T.drop (a + 1) := by
  conv_lhs => rw [← List.take_append_drop a T, List.drop_eq_getElem_cons ha]

private theorem move_onto {i : FreeCellInstance} {T : List (List Card)} {a b : ℕ}
    (ha : a < T.length)
    (hb : b < T.length) (hab : a ≠ b) {p : List Card} {x : Card} (hpa : T[a] = p ++ [x])
    (hp : p ≠ []) (hm : Matches x T[b]) :
    Move i (T, []) ((T.set a p).set b (T[b] ++ [x]), []) := by
  have hb' : b < (T.set a p).length := by simpa using hb
  have hget : (T.set a p)[b] = T[b] := List.getElem_set_ne hab hb'
  refine ⟨x, (T.set a p, []), Or.inr (Or.inr ⟨T.take a, T.drop (a + 1), p, hp, ?_, ?_⟩),
    Or.inr (Or.inr (Or.inl ⟨(T.set a p).take b, (T.set a p).drop (b + 1), T[b], ?_, hm, ?_⟩))⟩
  · rw [← hpa]; exact list_eq_take_cons_drop T ha
  · simp [List.set_eq_take_cons_drop _ ha]
  · conv_lhs => rw [list_eq_take_cons_drop (T.set a p) hb', hget]
  · simp [List.set_eq_take_cons_drop _ hb']

private theorem move_found {i : FreeCellInstance} {T : List (List Card)} {a : ℕ} (ha : a < T.length)
    {p : List Card} {x : Card} (hpa : T[a] = p ++ [x]) (hp : p ≠ [])
    (hf : ∀ y ∈ (T.set a p).flatten, y.1 = x.1 → ¬ y.2 < x.2) :
    Move i (T, []) (T.set a p, []) := by
  refine ⟨x, (T.set a p, []), Or.inr (Or.inr ⟨T.take a, T.drop (a + 1), p, hp, ?_, ?_⟩),
    Or.inr (Or.inr (Or.inr ⟨by simpa using hf, rfl⟩))⟩
  · rw [← hpa]; exact list_eq_take_cons_drop T ha
  · simp [List.set_eq_take_cons_drop _ ha]

private theorem move_found_single {i : FreeCellInstance} {T : List (List Card)} {a : ℕ}
    (ha : a < T.length) {x : Card} (hpa : T[a] = [x])
    (hf : ∀ y ∈ (T.eraseIdx a).flatten, y.1 = x.1 → ¬ y.2 < x.2) :
    Move i (T, []) (T.eraseIdx a, []) := by
  refine ⟨x, (T.eraseIdx a, []), Or.inr (Or.inl ⟨T.take a, T.drop (a + 1), ?_, ?_⟩),
    Or.inr (Or.inr (Or.inr ⟨by simpa using hf, rfl⟩))⟩
  · rw [← hpa]; exact list_eq_take_cons_drop T ha
  · simp [List.eraseIdx_eq_take_drop_succ]

/-! ### Tableaux listed by names -/

section Named

variable {ι : Type*} [DecidableEq ι]

private theorem map_set_update {ids : List ι} (hnd : ids.Nodup) (f : ι → List Card) {a : ι}
    (ha : a ∈ ids) (p : List Card) :
    (ids.map f).set (ids.idxOf a) p = ids.map (Function.update f a p) := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.length_set, List.length_map] at h₁
  rw [List.getElem_set, List.getElem_map, List.getElem_map]
  by_cases hk : ids.idxOf a = k
  · subst hk
    simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)]
  · rw [ite_eq_right hk, Function.update_of_ne]
    intro he
    apply hk
    rw [← he, hnd.idxOf_getElem]

private theorem getElem_map_idxOf {ids : List ι} (f : ι → List Card) {a : ι} (ha : a ∈ ids) :
    (ids.map f)[ids.idxOf a]'(by simpa using List.idxOf_lt_length_of_mem ha) = f a := by
  simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)]

theorem move_onto_map {i : FreeCellInstance} {ids : List ι} (hnd : ids.Nodup) {f : ι → List Card}
    {a b : ι} (ha : a ∈ ids) (hb : b ∈ ids) (hab : a ≠ b) {p : List Card} {x : Card}
    (hfa : f a = p ++ [x]) (hp : p ≠ []) (hm : Matches x (f b)) :
    Move i (ids.map f, [])
      (ids.map (Function.update (Function.update f a p) b (f b ++ [x])), []) := by
  have ha' : ids.idxOf a < (ids.map f).length := by simpa using List.idxOf_lt_length_of_mem ha
  have hb' : ids.idxOf b < (ids.map f).length := by simpa using List.idxOf_lt_length_of_mem hb
  have hne : ids.idxOf a ≠ ids.idxOf b := fun h => hab ((List.idxOf_inj ha).1 h)
  have h := move_onto (i := i) ha' hb' hne (p := p) (x := x)
    (by rw [getElem_map_idxOf f ha, hfa]) hp (by rw [getElem_map_idxOf f hb]; exact hm)
  rw [map_set_update hnd f ha, getElem_map_idxOf f hb,
    map_set_update hnd (Function.update f a p) hb] at h
  exact h

theorem move_found_map {i : FreeCellInstance} {ids : List ι} (hnd : ids.Nodup) {f : ι → List Card}
    {a : ι} (ha : a ∈ ids) {p : List Card} {x : Card} (hfa : f a = p ++ [x]) (hp : p ≠ [])
    (hf : ∀ y ∈ (ids.map (Function.update f a p)).flatten, y.1 = x.1 → ¬ y.2 < x.2) :
    Move i (ids.map f, []) (ids.map (Function.update f a p), []) := by
  have ha' : ids.idxOf a < (ids.map f).length := by simpa using List.idxOf_lt_length_of_mem ha
  have h := move_found (i := i) ha' (p := p) (x := x) (by rw [getElem_map_idxOf f ha, hfa]) hp
    (by rwa [map_set_update hnd f ha])
  rwa [map_set_update hnd f ha] at h

theorem perm_map_erase {ids : List ι} (f : ι → List Card) {a : ι}
    (ha : a ∈ ids) : ids.map f ~ f a :: (ids.erase a).map f := by
  have h := (List.perm_cons_erase ha).map f
  simpa using h

private theorem map_update_erase {ids : List ι} (hnd : ids.Nodup) (f : ι → List Card) {a : ι}
    (p : List Card) : (ids.erase a).map (Function.update f a p) = (ids.erase a).map f := by
  refine List.map_congr_left fun b hb => Function.update_of_ne ?_ _ _
  rintro rfl
  exact (hnd.mem_erase_iff.1 hb).1 rfl

/- In a tableau indexed up to order by distinct names, a selected pile has a name whose entry
can be updated to replace that pile, up to tableau order. -/
theorem pick_named {ids : List ι} (hnd : ids.Nodup) {f : ι → List Card} {T P Q : List (List Card)}
    {p : List Card} (hT : T ~ ids.map f) (hTe : T = P ++ p :: Q) :
    ∃ a ∈ ids, f a = p ∧ ∀ p', P ++ p' :: Q ~ ids.map (Function.update f a p') := by
  have hp : p ∈ ids.map f := hT.mem_iff.1 (by rw [hTe]; simp)
  obtain ⟨a, ha, hfa⟩ := List.mem_map.1 hp
  refine ⟨a, ha, hfa, fun p' => ?_⟩
  have h₁ : P ++ Q ~ (ids.erase a).map f := by
    have := (List.perm_middle.symm.trans (hTe ▸ hT)).trans (perm_map_erase f ha)
    rw [hfa] at this
    exact this.cons_inv
  have h₂ := perm_map_erase (Function.update f a p') ha
  rw [Function.update_self, map_update_erase hnd] at h₂
  exact List.perm_middle.trans ((h₁.cons p').trans h₂.symm)

/- In a tableau indexed up to order by a list of names, removing a selected pile corresponds to
erasing one occurrence of some name for that pile. -/
theorem pick_named_erase {ids : List ι} {f : ι → List Card} {T P Q : List (List Card)}
    {p : List Card} (hT : T ~ ids.map f) (hTe : T = P ++ p :: Q) :
    ∃ a ∈ ids, f a = p ∧ P ++ Q ~ (ids.erase a).map f := by
  have hp : p ∈ ids.map f := hT.mem_iff.1 (by rw [hTe]; simp)
  obtain ⟨a, ha, hfa⟩ := List.mem_map.1 hp
  refine ⟨a, ha, hfa, ?_⟩
  have := (List.perm_middle.symm.trans (hTe ▸ hT)).trans (perm_map_erase f ha)
  rw [hfa] at this
  exact this.cons_inv

/- With distinct pile names, moving a top card between two different listed piles preserves the
multiset of cards. -/
theorem flatten_move_perm {ids : List ι} (hnd : ids.Nodup) {f : ι → List Card} {a b : ι}
    (ha : a ∈ ids) (hb : b ∈ ids) (hab : a ≠ b) {p : List Card} {x : Card}
    (hfa : f a = p ++ [x]) :
    (ids.map (Function.update (Function.update f a p) b (f b ++ [x]))).flatten ~
      (ids.map f).flatten := by
  have h₁ := perm_map_erase (Function.update (Function.update f a p) b (f b ++ [x])) hb
  have h₂ := perm_map_erase f hb
  have ha' : a ∈ ids.erase b := (List.mem_erase_of_ne hab).2 ha
  have h₃ := perm_map_erase (Function.update (Function.update f a p) b (f b ++ [x])) ha'
  have h₄ := perm_map_erase f ha'
  rw [Function.update_self] at h₁
  rw [Function.update_of_ne hab, Function.update_self] at h₃
  have hrest : ((ids.erase b).erase a).map (Function.update (Function.update f a p) b
      (f b ++ [x])) = ((ids.erase b).erase a).map f := by
    refine List.map_congr_left fun c hc => ?_
    have hcb : c ≠ b := fun h => by
      subst h; exact (hnd.mem_erase_iff.1 (List.mem_of_mem_erase hc)).1 rfl
    have hca : c ≠ a := fun h => by
      subst h; exact ((hnd.erase b).mem_erase_iff.1 hc).1 rfl
    rw [Function.update_of_ne hcb, Function.update_of_ne hca]
  rw [hrest] at h₃
  rw [List.perm_iff_count]
  intro c
  have e₁ := (List.Perm.flatten h₁).count_eq c
  have e₂ := (List.Perm.flatten h₂).count_eq c
  have e₃ := (List.Perm.flatten h₃).count_eq c
  have e₄ := (List.Perm.flatten h₄).count_eq c
  simp only [List.flatten_cons, List.count_append, hfa] at e₁ e₂ e₃ e₄ ⊢
  omega

/- With distinct pile names, removing the top card of a listed pile removes one copy of that
card from the flattened tableau, up to order. -/
theorem flatten_found_perm {ids : List ι} (hnd : ids.Nodup) {f : ι → List Card} {a : ι}
    (ha : a ∈ ids) {p : List Card} {x : Card} (hfa : f a = p ++ [x]) :
    (ids.map f).flatten ~ x :: (ids.map (Function.update f a p)).flatten := by
  have h₁ := perm_map_erase f ha
  have h₂ := perm_map_erase (Function.update f a p) ha
  rw [Function.update_self, map_update_erase hnd] at h₂
  refine (List.Perm.flatten h₁).trans ?_
  refine List.Perm.trans ?_ (List.Perm.cons x (List.Perm.flatten h₂).symm)
  simp only [List.flatten_cons, hfa, List.append_assoc]
  exact List.perm_middle

omit [DecidableEq ι] in
/- A card lies in at most one pile of a tableau without repeated cards. -/
theorem mem_unique_of_nodup {ids : List ι} {f : ι → List Card}
    (hnd : (ids.map f).flatten.Nodup) {c : Card} {a b : ι} (ha : a ∈ ids)
    (hb : b ∈ ids) (hca : c ∈ f a) (hcb : c ∈ f b) : a = b := by
  rw [List.nodup_flatten] at hnd
  obtain ⟨-, hpw⟩ := hnd
  by_contra hne
  have hpw' := List.pairwise_map.1 hpw
  rcases List.mem_iff_getElem.1 ha with ⟨ia, hia, rfl⟩
  rcases List.mem_iff_getElem.1 hb with ⟨ib, hib, rfl⟩
  have hne' : ia ≠ ib := fun h => hne (by subst h; rfl)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact List.disjoint_left.1 (List.pairwise_iff_getElem.1 hpw' ia ib hia hib hlt) hca hcb
  · exact List.disjoint_left.1 (List.pairwise_iff_getElem.1 hpw' ib ia hib hia hlt) hcb hca

end Named

/-! ### Clearing sorted tableaux -/

/- A pile whose values never increase from the bottom card to the top card. -/
def SortedPile (p : List Card) : Prop := p.Pairwise fun x y => y.2 ≤ x.2

private theorem le_last_of_sorted {p : List Card} (hs : SortedPile p) (hne : p ≠ []) :
    ∀ y ∈ p, (p.getLast hne).2 ≤ y.2 := by
  intro y hy
  have hp : p = p.dropLast ++ [p.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hs' := hs
  unfold SortedPile at hs'
  rw [hp] at hs' hy
  rcases List.mem_append.1 hy with hy | hy
  · exact (List.pairwise_append.1 hs').2.2 y hy _ (by simp)
  · rw [List.mem_singleton] at hy; subst hy; exact le_rfl

private theorem length_flatten_take_drop (T : List (List Card)) {a : ℕ} (ha : a < T.length)
    (p : List Card) :
    (T.take a ++ p :: T.drop (a + 1)).flatten.length + T[a].length =
      T.flatten.length + p.length := by
  conv_rhs => rw [list_eq_take_cons_drop T ha]
  simp only [List.flatten_append, List.flatten_cons, List.length_append]
  omega

/- A tableau of nonempty value-sorted piles, with no free cell card, is cleared by foundation
moves. -/
theorem sorted_reach_goal {i : FreeCellInstance} :
    ∀ (N : ℕ) (T : List (List Card)), T.flatten.length ≤ N → (∀ p ∈ T, p ≠ []) →
      (∀ p ∈ T, SortedPile p) → ReflTransGen (Move i) (T, []) ([], [])
  | 0, T, hN, hne, _ => by
    have : T = [] := by
      cases T with
      | nil => rfl
      | cons p T =>
        exfalso
        have hp := hne p (by simp)
        simp only [List.flatten_cons, List.length_append] at hN
        exact hp (List.length_eq_zero_iff.1 (by omega))
    subst this; exact .refl
  | N + 1, T, hN, hne, hs => by
    rcases Nat.eq_zero_or_pos T.length with hT | hlen
    · rw [List.length_eq_zero_iff.1 hT]
    obtain ⟨a, ha, hmin⟩ : ∃ a, ∃ ha : a < T.length, ∀ b, ∀ hb : b < T.length,
        (T[a].getLast (hne _ (List.getElem_mem ha))).2 ≤
          (T[b].getLast (hne _ (List.getElem_mem hb))).2 := by
      classical
      let f : Fin T.length → ℕ := fun b => (T[b].getLast (hne _ (List.getElem_mem b.2))).2
      obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ f ⟨⟨0, hlen⟩, Finset.mem_univ _⟩
      exact ⟨a, a.2, fun b hb => ha ⟨b, hb⟩ (Finset.mem_univ _)⟩
    set x := T[a].getLast (hne _ (List.getElem_mem ha)) with hx
    have hall : ∀ q ∈ T, ∀ y ∈ q, x.2 ≤ y.2 := by
      intro q hq y hy
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hq
      exact (hmin b hb).trans (le_last_of_sorted (hs _ (List.getElem_mem hb)) _ y hy)
    have hpa : T[a] = T[a].dropLast ++ [x] := (List.dropLast_append_getLast _).symm
    set p := T[a].dropLast with hpdef
    have hsub : ∀ y ∈ p, y ∈ T[a] := fun y hy => by rw [hpa]; exact List.mem_append_left _ hy
    have hlow : ∀ (U : List (List Card)), (∀ q ∈ U, q ∈ T ∨ q = p) →
        ∀ y ∈ U.flatten, y.1 = x.1 → ¬ y.2 < x.2 := by
      intro U hU y hy _ hlt
      obtain ⟨q, hq, hyq⟩ := List.mem_flatten.1 hy
      rcases hU q hq with hq | rfl
      · exact absurd (hall q hq y hyq) (by omega)
      · exact absurd (hall _ (List.getElem_mem ha) y (hsub y hyq)) (by omega)
    have hpl : T[a].length = p.length + 1 := by
      conv_lhs => rw [hpa]
      simp
    by_cases hp : p = []
    · have hxa : T[a] = [x] := by rw [hpa, hp]; rfl
      have hmove : Move i (T, []) (T.eraseIdx a, []) :=
        move_found_single ha hxa (hlow _ fun q hq => .inl (List.mem_of_mem_eraseIdx hq))
      refine .head hmove (sorted_reach_goal N _ ?_ ?_ ?_)
      · have h := length_flatten_take_drop T ha []
        rw [List.eraseIdx_eq_take_drop_succ]
        have : (T.take a ++ T.drop (a + 1)).flatten.length =
            (T.take a ++ [] :: T.drop (a + 1)).flatten.length := by simp
        rw [hp] at hpl
        omega
      · exact fun q hq => hne q (List.mem_of_mem_eraseIdx hq)
      · exact fun q hq => hs q (List.mem_of_mem_eraseIdx hq)
    · have hmove : Move i (T, []) (T.set a p, []) := by
        refine move_found ha hpa hp (hlow _ fun q hq => ?_)
        rw [List.set_eq_take_cons_drop _ ha] at hq
        rcases List.mem_append.1 hq with hq | hq
        · exact .inl (List.mem_of_mem_take hq)
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact .inr rfl
          · exact .inl (List.mem_of_mem_drop hq)
      have hmem : ∀ q ∈ T.set a p, q ∈ T ∨ q = p := by
        intro q hq
        rw [List.set_eq_take_cons_drop _ ha] at hq
        rcases List.mem_append.1 hq with hq | hq
        · exact .inl (List.mem_of_mem_take hq)
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact .inr rfl
          · exact .inl (List.mem_of_mem_drop hq)
      refine .head hmove (sorted_reach_goal N _ ?_ ?_ ?_)
      · have h := length_flatten_take_drop T ha p
        rw [List.set_eq_take_cons_drop _ ha]
        omega
      · intro q hq
        rcases hmem q hq with hq | rfl
        · exact hne q hq
        · exact hp
      · intro q hq
        rcases hmem q hq with hq | rfl
        · exact hs q hq
        · have := hs _ (List.getElem_mem ha)
          unfold SortedPile at this ⊢
          rw [hpa] at this
          exact (List.pairwise_append.1 this).1

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
