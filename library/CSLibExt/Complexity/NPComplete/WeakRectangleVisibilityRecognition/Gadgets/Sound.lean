/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets
import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Spine
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Reading an assignment from the formula graph

In each colour, mark the incidences whose unguarded endpoint has positive spine rank.
Two edges of the same colour at an unguarded vertex are necessarily marked. At a guarded
vertex at most two edges per colour are marked. The pins use up one of those two places at
a limited vertex, and both places at the dummy of a connector.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
open Internal.Gadget

namespace Sound

variable {X Y : Type}

structure Paint (X Y : Type) where
  graph : Bool → SimpleGraph (Y ⊕ X)
  rank : Bool → Y ⊕ X → ℕ
  spine : ∀ k, SpineRanks (graph k) (rank k)
  bound : ∀ k (u : X) (s : Finset (Y ⊕ X)), (∀ v ∈ s, (graph k).Adj (.inr u) v) → s.card ≤ 2

namespace Paint

variable (P : Paint X Y)

def Edge (k : Bool) (u : X) (a : Y) := (P.graph k).Adj (.inr u) (.inl a)

def Live (k : Bool) (u : X) (a : Y) := P.Edge k u a ∧ 0 < P.rank k (.inr u)

theorem pair {k : Bool} {u : X} {a b : Y} (hab : a ≠ b)
    (ha : P.Edge k u a) (hb : P.Edge k u b) : P.Live k u a ∧ P.Live k u b := by
  have hp : 0 < P.rank k (.inr u) := by
    by_contra! hz
    have h := P.spine k
    exact hab (Sum.inl.inj (h.up ha hb
      (lt_of_le_of_ne (hz.trans (Nat.zero_le _)) (h.ne ha))
      (lt_of_le_of_ne (hz.trans (Nat.zero_le _)) (h.ne hb))))
  exact ⟨⟨ha, hp⟩, ⟨hb, hp⟩⟩

theorem row {k : Bool} {u : X} {a b c : Y}
    (ha : P.Edge k u a) (hb : P.Edge k u b) (hc : P.Edge k u c) :
    a = b ∨ a = c ∨ b = c := by
  classical
  by_contra! h
  have hh := P.bound k u {Sum.inl a, Sum.inl b, Sum.inl c} (by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc)
  simp [Finset.card_insert_of_notMem, h.1, h.2.1, h.2.2] at hh

theorem column {k : Bool} {x y z : X} {a : Y}
    (hx : P.Live k x a) (hy : P.Live k y a) (hz : P.Live k z a) :
    x = y ∨ x = z ∨ y = z := by
  have s := P.spine k
  have two {i j : X} (hi : P.Live k i a) (hj : P.Live k j a)
      (h : (P.rank k (.inr i) < P.rank k (.inl a) ∧ P.rank k (.inr j) < P.rank k (.inl a)) ∨
        (P.rank k (.inl a) < P.rank k (.inr i) ∧ P.rank k (.inl a) < P.rank k (.inr j))) :
      i = j := by
    rcases h with h | h
    · exact Sum.inr.inj (s.down hi.1.symm hj.1.symm hi.2 hj.2 h.1 h.2)
    · exact Sum.inr.inj (s.up hi.1.symm hj.1.symm h.1 h.2)
  have h₁ := two hx hy
  have h₂ := two hx hz
  have h₃ := two hy hz
  have e₁ := s.ne hx.1
  have e₂ := s.ne hy.1
  have e₃ := s.ne hz.1
  grind

-- A row of three has a pair of live incidences of the same colour.
theorem majority {u : X} {a b c : Y} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : ∃ k, P.Edge k u a) (hb : ∃ k, P.Edge k u b) (hc : ∃ k, P.Edge k u c) :
    ∃ k, (P.Live k u a ∧ P.Live k u b) ∨ (P.Live k u a ∧ P.Live k u c) ∨
      (P.Live k u b ∧ P.Live k u c) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  by_cases e : i = j
  · subst j; exact ⟨i, .inl (P.pair ab hi hj)⟩
  by_cases f : i = k
  · subst k; exact ⟨i, .inr (.inl (P.pair ac hi hk))⟩
  have g : j = k := by cases i <;> cases j <;> cases k <;> simp_all
  subst k
  exact ⟨j, .inr (.inr (P.pair bc hj hk))⟩

end Paint

-- Four distinct positions covered by two colours, with at most two in the other colour.
theorem four {α : Type} (R : Bool → α → Prop) (f : Fin 4 → α) (hf : Function.Injective f)
    (cover : ∀ i, ∃ k, R k (f i)) (k : Bool)
    (cap : ∀ ⦃a b c⦄, R (!k) a → R (!k) b → R (!k) c → a = b ∨ a = c ∨ b = c) :
    ∃ a b, a ≠ b ∧ R k a ∧ R k b := by
  by_contra! hn
  have single : ∃ i, ∀ j, R k (f j) → j = i := by
    by_cases h : ∃ i, R k (f i)
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj => Classical.byContradiction fun e => hn _ _ (hf.ne e) hj hi⟩
    · exact ⟨0, fun j hj => (h ⟨j, hj⟩).elim⟩
  obtain ⟨i, hi⟩ := single
  have other (j) (hne : j ≠ i) : R (!k) (f j) := by
    obtain ⟨t, ht⟩ := cover j
    have h : t ≠ k := fun e => hne (hi j (e ▸ ht))
    cases k <;> cases t <;> simp_all
  have three : ∀ i : Fin 4, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i := by
    decide +kernel
  obtain ⟨a, b, c, ab, ac, bc, ha, hb, hc⟩ := three i
  have h := cap (other a ha) (other b hb) (other c hc)
  simp [hf.eq_iff, ab, ac, bc] at h

-- A rank count: every row chooses a lower column. Those choices are injective, and a row
-- of maximum rank has a second neighbour which cannot have been chosen by any row.
theorem all_columns (P : Paint X Y) (k : Bool) (x : Fin 23 → X) (y : Fin 24 → Y)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (pairs : ∀ i, ∃ a b, a ≠ b ∧ P.Edge k (x i) (y a) ∧ P.Edge k (x i) (y b)) :
    ∀ j, ∃ i, P.Live k (x i) (y j) := by
  have s := P.spine k
  let r (i) := P.rank k (.inr (x i))
  let t (j) := P.rank k (.inl (y j))
  have pick (i) : ∃ a b, a ≠ b ∧ P.Live k (x i) (y a) ∧ P.Live k (x i) (y b) ∧ t a < r i := by
    obtain ⟨a, b, ne, ha, hb⟩ := pairs i
    obtain ⟨la, lb⟩ := P.pair (hy.ne ne) ha hb
    rcases (s.ne ha).lt_or_gt with h | h
    · rcases (s.ne hb).lt_or_gt with g | g
      · exact (ne (hy (Sum.inl.inj (s.up ha hb h g)))).elim
      · exact ⟨b, a, ne.symm, lb, la, g⟩
    · exact ⟨a, b, ne, la, lb, h⟩
  choose f g H using pick
  have up {i j a} (hi : P.Live k (x i) (y a)) (hj : P.Live k (x j) (y a))
      (li : t a < r i) (lj : t a < r j) : i = j :=
    hx (Sum.inr.inj (s.up hi.1.symm hj.1.symm li lj))
  have inj : Function.Injective f := by
    intro i j e
    exact up (H i).2.1 (by rw [e]; exact (H j).2.1) (H i).2.2.2
      (by rw [e]; exact (H j).2.2.2)
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image r Finset.univ_nonempty
  have hn : g i ∉ Finset.univ.image f := by
    intro he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have hle : t (g i) < r j := hj ▸ (H j).2.2.2
    have hji := up (a := g i) (j := i) (i := j) (hj ▸ (H j).2.1) (H i).2.2.1
      hle (hle.trans_le (hi j (Finset.mem_univ _)))
    subst j
    exact (H i).1 hj
  have heq : insert (g i) (Finset.univ.image f) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ inj]
    simp
  intro j
  have hj : j ∈ insert (g i) (Finset.univ.image f) := heq.symm ▸ Finset.mem_univ j
  rcases Finset.mem_insert.mp hj with rfl | hf
  · exact ⟨i, (H i).2.2.1⟩
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hf
  exact ⟨v, (H v).2.1⟩

variable {m : ℕ}

abbrev sw (j : Switch m) : U m := .inl j
abbrev cn (z : Connector m) : U m := .inr (.inl z)
abbrev row (p : Pin m) (i : Fin 23) : U m := .inr (.inr (p, i))
abbrev lim (l : Limited m) : A m := .inl l
abbrev guard (j : Switch m) : A m := lim (.inl j)
abbrev link (o : Occ m) (i : Fin 2) : A m := lim (.inr (o, i))

def Cover (lit : Occ m → ℕ × Bool) (P : Paint (U m) (A m)) : Prop :=
  ∀ u, ∀ a ∈ neighbors lit u, ∃ k, P.Edge k u a

variable {lit : Occ m → ℕ × Bool} {P : Paint (U m) (A m)}

def positions (i : Fin 23) : Fin 4 → Fin 24 :=
  ![i.castSucc, pinEnd (i + 1), (i + 4).castSucc, pinEnd (i + 10)]

theorem positions_inj : ∀ i : Fin 23, ∀ a b : Fin 4, positions i a = positions i b → a = b := by
  decide +kernel

theorem pin_pairs (C : Cover lit P) (p : Pin m) (i : Fin 23) (k : Bool) :
    ∃ a b, a ≠ b ∧ P.Edge k (row p i) (pinVertex p a) ∧ P.Edge k (row p i) (pinVertex p b) := by
  apply four (fun c a => P.Edge c (row p i) (pinVertex p a)) (positions i)
    (fun _ _ => positions_inj i _ _) _ k
  · intro a b d ha hb hd
    exact (P.row ha hb hd).imp (fun e => pin_inj p e)
      (Or.imp (fun e => pin_inj p e) (fun e => pin_inj p e))
  · intro j
    apply C
    fin_cases j <;> simp [neighbors, positions, pinNeighbors]

theorem pin_hits (C : Cover lit P) (p : Pin m) (k : Bool) (j : Fin 24) :
    ∃ i, P.Live k (row p i) (pinVertex p j) :=
  all_columns P k (row p) (pinVertex p) (by intro i i' h; simpa [row] using h)
    (pin_inj p) (fun i => pin_pairs C p i k) j

theorem dummy_full (C : Cover lit P) (z : Connector m) (k : Bool) :
    ¬ P.Live k (cn z) (pinVertex (.inr z) 1) := by
  let p : Pin m := .inr z
  let f : Fin 4 → Fin 23 := ![1, 0, 20, 14]
  have inj : Function.Injective f := by
    change ∀ ⦃i j : Fin 4⦄, f i = f j → i = j
    decide
  have hits (a : Fin 4) : ∃ c, P.Live c (row p (f a)) (pinVertex p 1) := by
    have hm : pinVertex p 1 ∈ neighbors lit (row p (f a)) := by
      change pinVertex p 1 ∈ pinNeighbors p (f a)
      fin_cases a
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨c, hc⟩ := C _ _ hm
    obtain ⟨a, b, ne, ha, hb⟩ := pin_pairs C p (f a) c
    exact ⟨c, hc, (P.pair ((pin_inj p).ne ne) ha hb).1.2⟩
  have cap (c : Bool) {i j l : Fin 23} (hi : P.Live c (row p i) (pinVertex p 1))
      (hj : P.Live c (row p j) (pinVertex p 1)) (hl : P.Live c (row p l) (pinVertex p 1)) :
      i = j ∨ i = l ∨ j = l := by simpa [row] using P.column hi hj hl
  obtain ⟨a, b, ne, ha, hb⟩ := four (fun c i => P.Live c (row p i) (pinVertex p 1))
    f inj hits k (fun _ _ _ => cap _)
  intro h
  simpa [cn, row, ne] using P.column h ha hb

theorem limited (C : Cover lit P) (l : Limited m) (k : Bool) {u v : U m}
    (hu : P.Live k u (lim l)) (hv : P.Live k v (lim l))
    (nu : ∀ i, u ≠ row (.inl l) i) (nv : ∀ i, v ≠ row (.inl l) i) : u = v := by
  obtain ⟨i, hi⟩ := pin_hits C (.inl l) k 0
  exact ((P.column hu hv hi).resolve_right (not_or.mpr ⟨nu i, nv i⟩))

-- Connectors can use only the pair of vertices outside their dummy pin.
theorem forced (C : Cover lit P) (z : Connector m) {a b : A m}
    (h : connectorNeighbors z = {a, b, pinVertex (.inr z) 1})
    (ab : a ≠ b) (ad : a ≠ pinVertex (.inr z) 1) (bd : b ≠ pinVertex (.inr z) 1) :
    ∃ k, P.Live k (cn z) a ∧ P.Live k (cn z) b := by
  have H (v : A m) (hv : v ∈ ({a, b, pinVertex (.inr z) 1} : Finset (A m))) :=
    C (cn z) v (show v ∈ connectorNeighbors z from h.symm ▸ hv)
  obtain ⟨k, hk⟩ := P.majority ab ad bd (H a (by simp)) (H b (by simp))
    (H (pinVertex (.inr z) 1) (by simp))
  rcases hk with h₁ | h₂ | h₃
  · exact ⟨k, h₁⟩
  · exact (dummy_full C z k h₂.2).elim
  · exact (dummy_full C z k h₃.2).elim

def next (o : Occ m) : Occ m := (o.1, o.2 + 1)

abbrev wire (o : Occ m) (i : Fin 2) : Connector m := .inl (o, i)

theorem wire_zero (C : Cover lit P) (o : Occ m) :
    ∃ k, P.Live k (cn (wire o 0)) (link o 0) ∧ P.Live k (cn (wire o 0)) (link o 1) := by
  apply forced C _ rfl <;> simp [link, lim, pinVertex]

theorem wire_one (C : Cover lit P) (o : Occ m) :
    ∃ k, P.Live k (cn (wire o 1)) (link o 1) ∧
      P.Live k (cn (wire o 1)) (guard (next o, 0)) := by
  apply forced C _ rfl <;> simp [link, guard, lim, pinVertex]

theorem anchor (C : Cover lit P) (j : Switch m) :
    ∃ z k, P.Live k (cn z) (guard j) := by
  obtain ⟨o, i⟩ := j
  cases i using Fin.cases with
  | zero =>
    let a : Occ m := (o.1, o.2 - 1)
    have he : next a = o := by
      have e : ∀ t : Fin 3, t - 1 + 1 = t := by decide
      simp [next, a, e]
    obtain ⟨k, _, h⟩ := wire_one C a
    rw [he] at h
    exact ⟨_, k, h⟩
  | succ i =>
    let z : Connector m := .inr (o, i)
    let b : A m := .inr (.inr (.inl (o, i)))
    obtain ⟨k, h, _⟩ := forced C z (a := guard (o, i.succ)) (b := b) rfl
      (by simp [guard, lim, b]) (by simp [guard, lim, pinVertex]) (by simp [b, pinVertex])
    exact ⟨z, k, h⟩

theorem opposite (C : Cover lit P) {j : Switch m} {z : Connector m} {k d : Bool}
    {l : Limited m} (hs : P.Live k (sw j) (lim l)) (hc : P.Live d (cn z) (lim l)) : k ≠ d := by
  rintro rfl
  have h := limited C l _ hs hc (by intros; simp [sw, row]) (by intros; simp [cn, row])
  cases h

theorem same_bool {a b c : Bool} (h : a ≠ c) (g : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

-- The connector at a guarded switch rules out its colour, so two live switch rows there
-- must have the same colour and hence be the same row.
theorem exclusive (C : Cover lit P) {j i t : Switch m} {k d : Bool}
    (hj : P.Live k (sw j) (guard t)) (hi : P.Live d (sw i) (guard t)) : j = i := by
  obtain ⟨z, c, hc⟩ := anchor C t
  obtain rfl := same_bool (opposite C hj hc) (opposite C hi hc)
  exact Sum.inl.inj (limited C _ _ hj hi (by intros; simp [row]) (by intros; simp [row]))

def pick (lit : Occ m → ℕ × Bool) (j : Switch m) (b : Bool) : Switch m :=
  if b then prevSwitch lit j else j

theorem switch_pair (C : Cover lit P) (j : Switch m) :
    ∃ k t, P.Live k (sw j) (guard (pick lit j t)) ∧
      (P.Live k (sw j) (switchPort lit j) ∨
        (P.Live k (sw j) (guard j) ∧ P.Live k (sw j) (guard (prevSwitch lit j)))) := by
  have h (i : Switch m) : guard i ≠ switchPort lit j := (switchPort_ne_switch j i).symm
  have hp : guard j ≠ guard (prevSwitch lit j) := by
    simpa [guard, lim] using (prev_ne lit j).symm
  obtain ⟨k, hk⟩ := P.majority (u := sw j) hp (h j) (h (prevSwitch lit j))
    (C _ _ (by simp [neighbors, guard, lim]))
    (C _ _ (by simp [neighbors, guard, lim]))
    (C _ _ (by simp [neighbors]))
  rcases hk with h₁ | h₂ | h₃
  · exact ⟨k, false, h₁.1, .inr h₁⟩
  · exact ⟨k, false, h₂.1, .inl h₂.2⟩
  · exact ⟨k, true, h₃.1, .inl h₃.2⟩

-- Select one live cycle edge at each unguarded switch. The resulting injection of the
-- finite index set into itself is onto; no switch can use a second live cycle edge.
theorem matching (C : Cover lit P) :
    ∃ c t : Switch m → Bool, (∀ j, P.Live (c j) (sw j) (guard (pick lit j (t j)))) ∧
      (∀ j, P.Live (c j) (sw j) (switchPort lit j)) ∧
      ∀ j, t j = true → t (prevSwitch lit j) = true := by
  choose c t h using switch_pair C
  let f (j) := pick lit j (t j)
  have hf (j) : P.Live (c j) (sw j) (guard (f j)) := (h j).1
  have hinj : Function.Injective f := by
    intro i j e
    apply exclusive C (hf i) (d := c j)
    rw [e]
    exact hf j
  have uniq {i j : Switch m} (hi : P.Live (c i) (sw i) (guard j)) : f i = j := by
    obtain ⟨v, hv⟩ := Finite.surjective_of_injective hinj j
    have ht := hf v
    rw [hv] at ht
    exact (congrArg f (exclusive C hi ht)).trans hv
  refine ⟨c, t, hf, ?_, ?_⟩
  · intro j
    rcases (h j).2 with hp | ⟨h₁, h₂⟩
    · exact hp
    · exact (prev_ne lit j ((uniq h₂).symm.trans (uniq h₁))).elim
  · intro j hj
    by_contra! he
    have hh : t (prevSwitch lit j) = false := Bool.eq_false_iff.mpr he
    exact prev_ne lit j (hinj (by simp [f, pick, hj, hh]))

-- One traversal of a variable cycle propagates a choice to every occurrence.
theorem propagate {α : Type} [DecidableEq α] {l : List α} (hd : l.Nodup)
    (Q : α → Prop) (step : ∀ a ∈ l, Q (l.formPerm a) → Q a)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (h : Q x) : Q y := by
  have back (n : ℕ) (a : α) (ha : a ∈ l) : Q ((l.formPerm ^ n) a) → Q a := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact fun he => step a ha (ih _ (List.formPerm_apply_mem_of_mem ha) he)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  apply back (l.length + i - j) _ (List.getElem_mem hj)
  rw [List.formPerm_pow_apply_getElem _ hd]
  have e : (j + (l.length + i - j)) % l.length = i := by
    rw [show j + (l.length + i - j) = i + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  simpa only [e] using h

theorem occ_nodup (lit : Occ m → ℕ × Bool) (x : ℕ) : (occurrences lit x).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => by simp, (List.nodup_finRange m).imp ?_⟩
  intro i j hij a ha hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  grind

theorem occ_mem (lit : Occ m → ℕ × Bool) (x : ℕ) (o : Occ m) :
    o ∈ occurrences lit x ↔ (lit o).1 = x := by
  unfold occurrences
  rw [List.mem_filter, beq_iff_eq, and_iff_right_iff_imp]
  intro _
  apply List.mem_flatMap.mpr
  refine ⟨o.1, List.mem_finRange _, ?_⟩
  obtain ⟨i, j⟩ := o
  fin_cases j <;> simp

theorem variable_choice (t : Switch m → Bool)
    (step : ∀ j, t j = true → t (prevSwitch lit j) = true) :
    ∃ v : ℕ → Bool, ∀ o, t (o, 0) = v (lit o).1 ∧ t (o, 1) = v (lit o).1 := by
  classical
  let v (x : ℕ) := decide (∃ o, (lit o).1 = x ∧ t (o, 2) = true)
  have one (o) : t (o, 1) = true → t (o, 0) = true := step (o, 1)
  have two (o) : t (o, 2) = true → t (o, 1) = true := step (o, 2)
  have zero (x) (o) (hx : (lit o).1 = x) (ht : t (o, 0) = true) :
      t ((occurrences lit x).formPerm.symm o, 2) = true := by
    simpa [prevSwitch, hx] using step (o, 0) ht
  have go (x) (o) (ho : o ∈ occurrences lit x)
      (hh : t ((occurrences lit x).formPerm o, 2) = true) : t (o, 2) = true := by
    have hn := (occ_mem lit x _).mp (List.formPerm_apply_mem_of_mem ho)
    simpa using zero x _ hn (one _ (two _ hh))
  refine ⟨v, fun o => ?_⟩
  let x := (lit o).1
  have ho := (occ_mem lit x o).mpr rfl
  have e : t (o, 0) = true → v x = true := by
    intro h
    have hm : (occurrences lit x).formPerm.symm o ∈ occurrences lit x := by
      rw [← List.formPerm_mem_iff_mem]
      simpa using ho
    exact decide_eq_true ⟨_, (occ_mem lit x _).mp hm, zero x o rfl h⟩
  have g : v x = true → t (o, 1) = true := by
    intro h
    obtain ⟨a, ha, ht⟩ := of_decide_eq_true h
    exact two o (propagate (occ_nodup lit x) (fun u => t (u, 2) = true) (go x)
      ((occ_mem lit x a).mpr ha) ho ht)
  change t (o, 0) = v x ∧ t (o, 1) = v x
  exact ⟨Bool.eq_iff_iff.mpr ⟨e, fun h => one o (g h)⟩,
    Bool.eq_iff_iff.mpr ⟨fun h => e (one o h), g⟩⟩

def designated (lit : Occ m → ℕ × Bool) (o : Occ m) : Switch m :=
  (o, if (lit o).2 then 0 else 1)

-- Two successive changes of colour transmit the switch colour to the next clause port.
theorem transmit (C : Cover lit P) (o : Occ m) (k : Bool)
    (h : P.Live k (sw (designated lit o)) (switchPort lit (designated lit o))) :
    P.Live k (cn (wire o 1)) (guard (next o, 0)) := by
  have he : switchPort lit (designated lit o) = link o 0 := by
    cases hs : (lit o).2 <;> simp [switchPort, designated, hs, link, lim]
  rw [he] at h
  obtain ⟨a, ha, hb⟩ := wire_zero C o
  obtain ⟨b, hc, hd⟩ := wire_one C o
  have hne : b ≠ a := by
    rintro rfl
    have e := limited C _ _ hc hb (by intros; simp [cn, row]) (by intros; simp [cn, row])
    simp [cn, wire] at e
  rwa [same_bool (opposite C h ha) hne]

theorem read_assignment (C : Cover lit P) :
    ∃ v : ℕ → Bool, ∀ i : Fin m, ∃ j : Fin 3, v (lit (i, j)).1 = (lit (i, j)).2 := by
  obtain ⟨c, t, hcycle, hport, hstep⟩ := matching C
  obtain ⟨v, hv⟩ := variable_choice t hstep
  refine ⟨v, fun i => ?_⟩
  by_contra! h
  let col (j : Fin 3) := c (designated lit (i, j))
  have ring (j : Fin 3) : col (j + 1) ≠ col j := by
    let o : Occ m := (i, j)
    let o' := next o
    have bad : v (lit o').1 ≠ (lit o').2 := h (j + 1)
    have own : pick lit (designated lit o') (t (designated lit o')) = (o', 0) := by
      obtain ⟨h₀, h₁⟩ := hv o'
      cases hs : (lit o').2 <;> cases ht : v (lit o').1
      · exact (bad (ht.trans hs.symm)).elim
      · have hd : designated lit o' = (o', 1) := by simp [designated, hs]
        rw [hd, h₁, ht]
        rfl
      · have hd : designated lit o' = (o', 0) := by simp [designated, hs]
        rw [hd, h₀, ht]
        rfl
      · exact (bad (ht.trans hs.symm)).elim
    have hc := hcycle (designated lit o')
    rw [own] at hc
    exact opposite C hc (transmit C o _ (hport _))
  have e : col 0 = col 1 := same_bool (ring 2) (ring 1).symm
  exact ring 0 e.symm

theorem of_admissible (φ : CNF) (h : Admissible (Bphi φ) (guardedPhi φ)) :
    ∃ P, Cover (literal φ) P := by
  obtain ⟨G, H, he, _, hg, hh, hb⟩ := h
  obtain ⟨r, hr, _⟩ := hg.exists_spineRanks
  obtain ⟨s, hs, _⟩ := hh.exists_spineRanks
  let P : Paint (U (clauses φ).length) (A (clauses φ).length) := {
    graph := fun k => if k then G else H
    rank := fun k => if k then r else s
    spine := by
      intro k
      cases k
      · exact hs
      · exact hr
    bound := by
      intro k u t
      cases k
      · exact (hb (.inr u) (fun h => h) t).2
      · exact (hb (.inr u) (fun h => h) t).1 }
  refine ⟨P, fun u a ha => ?_⟩
  have adj : (Bphi φ).Adj (.inr u) (.inl a) := ha
  rw [← he] at adj
  rcases adj with e | e
  · exact ⟨true, e⟩
  · exact ⟨false, e⟩

theorem of_assignment (φ : CNF) (h : ∃ v : ℕ → Bool, ∀ i : Fin (clauses φ).length,
    ∃ j : Fin 3, v (literal φ (i, j)).1 = (literal φ (i, j)).2) : CNFSat φ := by
  obtain ⟨v, hv⟩ := h
  have hn : [] ∉ clauses φ := by unfold clauses; split <;> simp_all
  have hs : CNFSat (clauses φ) := by
    refine ⟨v, fun d hd => ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hd
    obtain ⟨j, hj⟩ := hv i
    refine ⟨_, _, ?_, hj⟩
    change literal φ (i, j) ∈ (clauses φ).get i
    have ne : (clauses φ).get i ≠ [] := by
      intro e
      exact hn (e ▸ List.get_mem (clauses φ) i)
    unfold literal
    dsimp only
    by_cases hj' : j.val < ((clauses φ).get i).length
    · rw [List.getD_eq_getElem _ _ hj']
      exact List.getElem_mem hj'
    · rw [List.getD_eq_default _ _ (le_of_not_gt hj')]
      cases hd' : (clauses φ).get i with
      | nil => exact (ne hd').elim
      | cons => simp
  unfold clauses at hs
  split at hs
  · obtain ⟨w, hw⟩ := hs
    have ht := hw [(0, true)] (by simp)
    have hf := hw [(0, false)] (by simp)
    simp at ht hf
    grind
  · exact hs

end Sound

/-- Any admissible colouring of the formula graph yields a satisfying assignment. This
implication also holds for long clauses: it finds a true literal among the first three. -/
public theorem cnfSat_of_admissible (φ : CNF) (h : Admissible (Bphi φ) (guardedPhi φ)) :
    CNFSat φ := by
  obtain ⟨P, hp⟩ := Sound.of_admissible φ h
  exact Sound.of_assignment φ (Sound.read_assignment hp)

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
