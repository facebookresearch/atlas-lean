/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellShortPlans
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# Twin names in reversible FreeCell play

Two cards of the same colour and value (the twins `(0, v), (1, v)` or `(2, v), (3, v)`) behave
alike in every move that keeps the potential: such moves only test colours and values. Exchanging
the names of chosen twin pairs everywhere in a state therefore maps moves that keep the potential to
moves that keep the potential (`rev_flip`). From a fitting start, if every reachable state is
reached within `D` such moves up to twin exchanges and order, `twin_lift` gives a bound of
`D + 2n(2D + 1)` up to order alone. Starting with the identity, we adjoin exchanges reachable by
short paths and close under composition. Each strict adjunction doubles the size of the set, so
at most `2n` are needed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation

/- At values `1, …, n`, toggle the suit's low bit if the mask selects the colour and value.
On deck suits this exchanges `0 ↔ 1` or `2 ↔ 3`. -/
def flipCard (n : ℕ) (g : Bool × Fin n → Bool) (x : Card) : Card :=
  if h : 1 ≤ x.2 ∧ x.2 ≤ n then
    if g (decide (x.1 < 2), ⟨x.2 - 1, by omega⟩) then (x.1 ^^^ 1, x.2) else x
  else x

/- Exchange the selected twin names everywhere in a state. -/
def flipState (n : ℕ) (g : Bool × Fin n → Bool) (s : State) : State :=
  (s.1.map (List.map (flipCard n g)), s.2.map (flipCard n g))

/- At most `k` steps of `R` lead from `x` to a state equivalent to `y`. -/
def RWithin (R : State → State → Prop) (k : ℕ) (x y : State) : Prop :=
  ∃ l : List State, ∃ y', l.head? = some x ∧ l.getLast? = some y' ∧ Equiv y y' ∧
    l.IsChain R ∧ l.length ≤ k + 1

/- At most `k` moves that keep the potential lead from `x` to a state equivalent to `y`
(as a list of at most `k + 1` states). -/
private def RevWithin (i : FreeCellInstance) (k : ℕ) (x y : State) : Prop :=
  RWithin (Rev i) k x y

private theorem xor_one_lt_two (a : ℕ) : a ^^^ 1 < 2 ↔ a < 2 := by
  have aux (x : ℕ) (h : x < 2) : x ^^^ 1 < 2 := Nat.xor_lt_two_pow (n := 1) h (by decide)
  exact ⟨fun h => by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using aux _ h, aux a⟩

private theorem flipCard_twice (n : ℕ) (g h : Bool × Fin n → Bool) (x : Card) :
    flipCard n g (flipCard n h x) = flipCard n (fun a => xor (g a) (h a)) x := by
  obtain ⟨a, v⟩ := x
  by_cases hv : 1 ≤ v ∧ v ≤ n
  · cases hg : g (decide (a < 2), ⟨v - 1, by omega⟩) <;>
      cases hh : h (decide (a < 2), ⟨v - 1, by omega⟩) <;>
      simp [flipCard, hv, hh, hg, xor_one_lt_two, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · simp [flipCard, hv]

private theorem flipState_zero (n : ℕ) (s : State) : flipState n (fun _ => false) s = s := by
  have hz : flipCard n (fun _ => false) = id := by funext x; simp [flipCard]
  simp [flipState, hz, map_id_fun]

private theorem flipState_flipState (n : ℕ) (g h : Bool × Fin n → Bool) (s : State) :
    flipState n g (flipState n h s) = flipState n (fun a => xor (g a) (h a)) s := by
  simp [flipState, Function.comp_def, flipCard_twice]

theorem equiv_flip {n : ℕ} (g : Bool × Fin n → Bool) {s t : State} (h : Equiv s t) :
    Equiv (flipState n g s) (flipState n g t) :=
  ⟨h.1.map _, h.2.map _⟩

private theorem fits_flip {i : FreeCellInstance} (g : Bool × Fin i.1 → Bool) {s : State}
    (h : Fits i s) : Fits i (flipState i.1 g s) := by
  simpa only [Fits, flipState, length_map] using h

private theorem pair_flip {n : ℕ} (g : Bool × Fin n → Bool) (x y : Card) :
    MatchPair (flipCard n g x) (flipCard n g y) ↔ MatchPair x y := by
  have red (z : Card) : IsRed (flipCard n g z) ↔ IsRed z := by
    unfold IsRed flipCard; split_ifs <;> simp [xor_one_lt_two]
  have val (z : Card) : (flipCard n g z).2 = z.2 := by unfold flipCard; split_ifs <;> rfl
  simp only [MatchPair, red, val]

private theorem nm_flip {n : ℕ} (g : Bool × Fin n → Bool) :
    ∀ l : List Card, nm (l.map (flipCard n g)) = nm l
  | [] => rfl
  | [_] => rfl
  | y :: x :: l => by
    simp only [map_cons, nm, pair_flip]
    exact congrArg (_ + ·) (nm_flip g (x :: l))

private theorem pot_flip {n : ℕ} (g : Bool × Fin n → Bool) (s : State) :
    pot (flipState n g s) = pot s := by
  simp only [pot, flipState, ← map_flatten, length_map, List.map_map, Function.comp_def, nm_flip]

theorem rev_flip {i : FreeCellInstance} (g : Bool × Fin i.1 → Bool) {s s' : State}
    (h : Rev i s s') : Rev i (flipState i.1 g s) (flipState i.1 g s') := by
  obtain ⟨⟨x, t, hp, hd⟩, hpot⟩ := h
  have hne : s' ≠ t := by
    have := pot_pickup hp
    rintro rfl; omega
  let f := flipCard i.1 g
  refine ⟨⟨f x, flipState i.1 g t, ?_, ?_⟩, by rwa [pot_flip, pot_flip]⟩
  · rcases hp with ⟨A, B, hs, rfl⟩ | ⟨P, Q, hs, rfl⟩ | ⟨P, Q, b, hb, hs, rfl⟩
    · exact .inl ⟨A.map f, B.map f, by simp [flipState, hs, f], by simp [flipState, f]⟩
    · exact .inr (.inl ⟨P.map (map f), Q.map (map f), by simp [flipState, hs, f],
        by simp [flipState, f]⟩)
    · exact .inr (.inr ⟨P.map (map f), Q.map (map f), b.map f, by simpa using hb,
        by simp [flipState, hs, f], by simp [flipState, f]⟩)
  · rcases hd with ⟨A, B, ht, hl, rfl⟩ | ⟨P, Q, ht, hl, rfl⟩ | ⟨P, Q, q, ht, hm, rfl⟩ |
        ⟨-, he⟩
    · exact .inl ⟨A.map f, B.map f, by simp [flipState, ht, f],
        by simpa only [flipState, length_map] using hl, by simp [flipState, f]⟩
    · exact .inr (.inl ⟨P.map (map f), Q.map (map f), by simp [flipState, ht, f],
        by simpa only [flipState, length_map] using hl, by simp [flipState, f]⟩)
    · refine .inr (.inr (.inl ⟨P.map (map f), Q.map (map f), q.map f,
        by simp [flipState, ht, f], ?_, by simp [flipState, f]⟩))
      obtain ⟨b, y, rfl, hc, hv⟩ := hm
      exact ⟨b.map f, f y, by simp, (pair_flip g x y).2 ⟨hc, hv⟩⟩
    · exact (hne he).elim

/-! ### Paths up to the order of piles and cells -/

section Lift

variable {i : FreeCellInstance} {R : State → State → Prop}
  (hsym : ∀ {x y}, Fits i x → R x y → R y x)
  (hfits : ∀ {x y}, Fits i x → R x y → Fits i y)
  (hflip : ∀ (g : Bool × Fin i.1 → Bool) {x y}, R x y → R (flipState i.1 g x) (flipState i.1 g y))
  (hequiv : ∀ {x x' y}, Equiv x x' → R x y → ∃ y', R x' y' ∧ Equiv y y')

section Paths

variable {k m : ℕ} {x y z : State}

theorem RWithin.here (h : Equiv y x) : RWithin R k x y :=
  ⟨[x], x, rfl, rfl, h, by simp, by simp⟩

theorem RWithin.cons (h : R x y) (p : RWithin R k y z) :
    RWithin R (k + 1) x z := by
  obtain ⟨_ | ⟨a, l⟩, v, hh, hl, he, hc, hb⟩ := p
  · simp at hh
  · simp only [head?_cons, Option.some.injEq] at hh
    subst a
    exact ⟨x :: y :: l, v, rfl, getLast?_cons_cons.trans hl, he,
      isChain_cons_cons.2 ⟨h, hc⟩, Nat.succ_le_succ hb⟩

theorem RWithin.induction {motive : ℕ → State → State → Prop}
    (h : RWithin R k x y) (here : ∀ k x y, Equiv y x → motive k x y)
    (cons : ∀ k x y z, R x y → motive k y z → motive (k + 1) x z) : motive k x y := by
  obtain ⟨_ | ⟨a, l⟩, v, hh, hl, he, hc, hb⟩ := h
  · simp at hh
  · simp only [head?_cons, Option.some.injEq] at hh
    subst a
    induction l generalizing x k with
    | nil =>
      simp only [getLast?_singleton, Option.some.injEq] at hl
      subst v
      exact here k x y he
    | cons a l ih =>
      obtain ⟨ha, ht⟩ := isChain_cons_cons.1 hc
      rw [getLast?_cons_cons] at hl
      cases k with
      | zero => simp at hb
      | succ k => exact cons k x a y ha (ih hl ht (Nat.le_of_succ_le_succ hb))

theorem RWithin.mono (h : RWithin R k x y) (hle : k ≤ m) : RWithin R m x y := by
  obtain ⟨l, v, hh, hl, he, hc, hb⟩ := h
  exact ⟨l, v, hh, hl, he, hc, hb.trans (Nat.succ_le_succ hle)⟩

include hequiv in
theorem RWithin.start (h : RWithin R k x y) (e : Equiv x z) : RWithin R k z y := by
  refine h.induction (motive := fun k x y => ∀ z, Equiv x z → RWithin R k z y) ?_ ?_ z e
  · exact fun _ _ _ he _ hz => .here (he.trans hz)
  · intro _ _ _ _ hm ih _ hz
    obtain ⟨v, hm', hv⟩ := hequiv hz hm
    exact .cons hm' (ih v hv)

include hequiv in
theorem RWithin.trans (h : RWithin R k x y) (p : RWithin R m y z) :
    RWithin R (k + m) x z := by
  refine h.induction (motive := fun k x y => RWithin R m y z → RWithin R (k + m) x z) ?_ ?_ p
  · exact fun _ _ _ e q => (q.start hequiv e).mono (Nat.le_add_left _ _)
  · intro _ _ _ _ hm ih q
    rw [Nat.succ_add]
    exact .cons hm (ih q)

theorem RWithin.single (h : R x y) : RWithin R 1 x y :=
  .cons h (.here ⟨.refl _, .refl _⟩)

include hsym hfits hequiv in
theorem RWithin.symm (h : RWithin R k x y) (hx : Fits i x) : RWithin R k y x := by
  refine h.induction (motive := fun k x y => Fits i x → RWithin R k y x) ?_ ?_ hx
  · exact fun _ _ _ e _ => .here e.symm
  · exact fun _ _ _ _ hm ih hf => (ih (hfits hf hm)).trans hequiv (.single (hsym hf hm))

include hflip in
theorem RWithin.flip (h : RWithin R k x y) (g : Bool × Fin i.1 → Bool) :
    RWithin R k (flipState i.1 g x) (flipState i.1 g y) := by
  refine h.induction (motive := fun k x y =>
    RWithin R k (flipState i.1 g x) (flipState i.1 g y)) ?_ ?_
  · exact fun _ _ _ e => .here (equiv_flip g e)
  · exact fun _ _ _ _ hm ih => .cons (hflip g hm) ih

end Paths

/-! ### Closing the short returns under composition -/

private abbrev Mask (n : ℕ) := Bool × Fin n → Bool

private def combine {n : ℕ} (a b : Mask n) : Mask n := fun j => xor (a j) (b j)

private theorem combine_left {n : ℕ} (a b : Mask n) : combine a (combine a b) = b := by
  funext j
  simp only [combine, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem combine_right {n : ℕ} (a b : Mask n) : combine (combine a b) b = a := by
  funext j
  simp only [combine, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private def ClosedMasks {n : ℕ} (H : Finset (Mask n)) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, combine a b ∈ H

-- Adjoining one mask adds a disjoint translated copy of the old set.
private theorem double_masks {n : ℕ} {H : Finset (Mask n)} (hc : ClosedMasks H)
    {a : Mask n} (ha : a ∉ H) :
    ClosedMasks (H ∪ H.image (combine a)) ∧
      (H ∪ H.image (combine a)).card = H.card + H.card := by
  constructor
  · intro x hx y hy
    simp only [Finset.mem_union, Finset.mem_image] at hx hy ⊢
    rcases hx with hx | ⟨x, hx, rfl⟩ <;> rcases hy with hy | ⟨y, hy, rfl⟩
    · exact .inl (hc x hx y hy)
    · refine .inr ⟨_, hc x hx y hy, ?_⟩
      funext j; exact Bool.xor_left_comm _ _ _
    · refine .inr ⟨_, hc x hx y hy, ?_⟩
      funext j; exact (Bool.xor_assoc _ _ _).symm
    · have h : combine (combine a x) (combine a y) = combine x y := by
        funext j
        simp only [combine, Bool.xor_assoc, Bool.xor_left_comm (x j) (a j)]
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      exact .inl (h.symm ▸ hc x hx y hy)
  · have hinj : Function.Injective (combine a) :=
      Function.LeftInverse.injective (g := combine a) (combine_left a)
    have hd : Disjoint H (H.image (combine a)) := by
      refine Finset.disjoint_left.2 ?_
      intro x hx hym
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hym
      exact ha (combine_right a y ▸ hc _ hx y hy)
    rw [Finset.card_union_eq_card_add_card.2 hd, Finset.card_image_of_injective _ hinj]

-- After k adjunctions the return cost is at most kB. At k = 2n even the whole mask
-- space has only 2^k elements, so every short return is included by then.
include hflip hequiv in
private theorem short_returns (s : State) (B : ℕ) :
    ∃ H : Finset (Mask i.1), (fun _ => false) ∈ H ∧ ClosedMasks H ∧
      (∀ a ∈ H, RWithin R (2 * i.1 * B) s (flipState i.1 a s)) ∧
      ∀ a, RWithin R B s (flipState i.1 a s) → a ∈ H := by
  classical
  let doneAt (H : Finset (Mask i.1)) := ∀ a, RWithin R B s (flipState i.1 a s) → a ∈ H
  have grow (k : ℕ) : ∃ H : Finset (Mask i.1), (fun _ => false) ∈ H ∧ ClosedMasks H ∧
      (∀ a ∈ H, RWithin R (k * B) s (flipState i.1 a s)) ∧ (doneAt H ∨ H.card = 2 ^ k) := by
    induction k with
    | zero =>
      refine ⟨{fun _ => false}, Finset.mem_singleton_self _, ?_, ?_, .inr (by simp)⟩
      · intro x hx y hy
        rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
        exact Finset.mem_singleton.2 (by funext j; rfl)
      · intro a ha
        rw [Finset.mem_singleton.1 ha, flipState_zero]
        exact .here ⟨.refl _, .refl _⟩
    | succ k ih =>
      obtain ⟨H, hz, hc, hp, hsize⟩ := ih
      have up (a) (ha : a ∈ H) := (hp a ha).mono (Nat.mul_le_mul_right B (Nat.le_succ k))
      by_cases h : doneAt H
      · exact ⟨H, hz, hc, up, .inl h⟩
      obtain ⟨a, ha⟩ := not_forall.mp h
      obtain ⟨pa, hna⟩ := not_imp.mp ha
      obtain ⟨hc', hcard⟩ := double_masks hc hna
      refine ⟨H ∪ H.image (combine a), Finset.mem_union_left _ hz, hc', ?_, .inr ?_⟩
      · intro b hb
        rcases Finset.mem_union.1 hb with h | h
        · exact up b h
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
        have p := pa.trans hequiv ((hp g hg).flip (i := i) hflip a)
        rw [flipState_flipState] at p
        rw [Nat.succ_mul, Nat.add_comm]
        exact p
      · rw [hcard, hsize.resolve_left h, Nat.pow_succ, Nat.mul_two]
  obtain ⟨H, hz, hc, hp, hsize⟩ := grow (2 * i.1)
  refine ⟨H, hz, hc, hp, ?_⟩
  rcases hsize with h | h
  · exact h
  · have hall : H = Finset.univ := (Finset.card_eq_iff_eq_univ H).1 (by
      rw [h]; simp only [Mask, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin])
    exact fun a _ => hall.symm ▸ Finset.mem_univ a

include hsym hfits hflip hequiv in
/- For steps that respect twin flips and list orders and are reversible and preserve `Fits` on
fitting states, a bound `D` from a fitting start up to flips gives `D + 2n(2D + 1)` up to order. -/
theorem twin_lift_gen {s : State} (hs : Fits i s) (D : ℕ)
    (hQ : ∀ y, ReflTransGen R s y →
      ∃ g : Bool × Fin i.1 → Bool, RWithin R D s (flipState i.1 g y)) :
    ∀ x, ReflTransGen R s x → RWithin R (D + 2 * i.1 * (2 * D + 1)) s x := by
  obtain ⟨H, hz, hc, hp, hall⟩ := short_returns (i := i) hflip hequiv s (2 * D + 1)
  -- The difference of the masks on the ends of one edge is a short return at s.
  have lift (x) (h : ReflTransGen R s x) :
      ∃ a ∈ H, RWithin R D s (flipState i.1 a x) := by
    induction h with
    | refl =>
      refine ⟨_, hz, ?_⟩
      rw [flipState_zero]
      exact .here ⟨.refl _, .refl _⟩
    | tail h hm ih =>
      obtain ⟨a, ha, pa⟩ := ih
      obtain ⟨b, pb⟩ := hQ _ (h.tail hm)
      have back := (pb.flip (i := i) hflip (combine a b)).symm hsym hfits hequiv (fits_flip _ hs)
      rw [flipState_flipState] at back
      change RWithin R D (flipState i.1 (combine (combine a b) b) _) _ at back
      rw [combine_right] at back
      have ret := (pa.trans hequiv (.single (hflip a hm))).trans hequiv back
      have hab := hall (combine a b) (ret.mono (by omega))
      have hb := hc _ ha _ hab
      rw [combine_left] at hb
      exact ⟨b, hb, pb⟩
  intro x h
  obtain ⟨a, ha, p⟩ := lift x h
  have path := (hp a ha).trans hequiv (p.flip (i := i) hflip a)
  rw [flipState_flipState] at path
  simpa only [Bool.xor_self, flipState_zero, Nat.add_comm D] using path

end Lift

/- **Twin lift.** If from a state that fits the task every state reached by moves that keep the
potential is reached within `D` such moves up to some exchange of twin names, then every such state
is reached within `D + 2n(2D + 1)` such moves up to the order of the piles and cells. -/
private theorem twin_lift {i : FreeCellInstance} {s : State} (hs : Fits i s) (D : ℕ)
    (hQ : ∀ y, ReflTransGen (Rev i) s y →
      ∃ g : Bool × Fin i.1 → Bool, RevWithin i D s (flipState i.1 g y)) :
    ∀ x, ReflTransGen (Rev i) s x → RevWithin i (D + 2 * i.1 * (2 * D + 1)) s x := by
  refine twin_lift_gen (R := Rev i) rev_symm (fun h hm => fits_move h hm.1) rev_flip ?_ hs D hQ
  intro x x' y e hm
  obtain ⟨v, hv, hm'⟩ := move_equiv e hm.1
  exact ⟨v, ⟨hm', (pot_equiv hv).symm.trans (hm.2.trans (pot_equiv e))⟩, hv⟩

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
