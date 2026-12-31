/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellGadgetFacts
public import CSLibExt.Complexity.NPComplete.FreeCellMoves

/-!
# GENERALIZED FREECELL: soundness for formulas satisfying `FormulaOK`

The empty formula is satisfiable. Otherwise the initial state satisfies the clause-phase
invariant. In a state satisfying it, a literal pile missing its original top has that top on its
sink. If a blocker is off the clock, some literal of that clause has such a pile. Each move
preserves the invariant or gives a satisfying assignment: in the case where the last `z` goes
to the foundations, the sink piles determine the assignment. The goal cannot satisfy the
invariant, so feasibility implies satisfiability.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget

open List
open scoped List

/-! ### Shapes of the piles during the clause phase -/

/- The positions of the occurrences of the literal `(i, σ)`, latest clause first. -/
def occL (φ : List (List (ℕ × Bool))) (i : ℕ) (σ : Bool) : List (ℕ × ℕ) :=
  (occ φ.length).filter fun o => decide (litAt φ o = (i, σ))

/- The designated pairs of moving and supporting roles. -/
private def Designed : Role → Role → Prop
  | .b j, r' => r' = .r1 j ∨ r' = .y j
  | .g j, r' => r' = .r2 j ∨ r' = .r3 j
  | .p i, r' => r' = .s i ∨ r' = .st i
  | .q i, r' => r' = .s i ∨ r' = .st i
  | .r1 j, r' => r' = .d1 j
  | .y j, r' => r' = .d1 j
  | .r2 j, r' => r' = .d2 j ∨ r' = .d3 j
  | .r3 j, r' => r' = .d2 j ∨ r' = .d3 j
  | _, _ => False

/- `x` and `y` are the cards of valid roles forming a designated pair. -/
private def DesignedC (k m : ℕ) (x y : Card) : Prop :=
  ∃ r r', r.Valid k m ∧ r'.Valid k m ∧ x = r.card k m ∧ y = r'.card k m ∧ Designed r r'

/- Consecutive cards form designated pairs, starting with `base` as support. -/
private def Chain (k m : ℕ) : Card → List Card → Prop
  | _, [] => True
  | base, v :: V => DesignedC k m v base ∧ Chain k m v V

/- The allowed piles while `t < m` cards `z` are on the foundations: a nonempty prefix of the
initial pile with a chain of matching cards on it; the twin of a sink keeps its two cards, and
the clock pile keeps its unnamed cards and the cards `z t, …, z (m - 1)`. -/
private def PileOK (k : ℕ) (φ : List (List (ℕ × Bool))) (t : ℕ) (id : PileId) (l : List Card) :
    Prop :=
  ∃ ℓ V, ∃ h : 1 ≤ ℓ ∧ ℓ ≤ (pile0 k φ id).length,
    l = (pile0 k φ id).take ℓ ++ V ∧ Chain k φ.length ((pile0 k φ id)[ℓ - 1]'(by omega)) V ∧
    (∀ i, id = .twin i → ℓ = 2) ∧
    (id = .clock → V = [] ∧ (fillers k φ.length).length + 2 * (φ.length - t) ≤ ℓ + 1 ∧
      ℓ ≤ (fillers k φ.length).length + 2 * (φ.length - t))

/- The literal pile of the literal at a position has lost its top. -/
private def Dug (k : ℕ) (φ : List (List (ℕ × Bool))) (f : PileId → List Card) (o : ℕ × ℕ) : Prop :=
  topC k φ.length (litAt φ o).1 (litAt φ o).2 ∉ f (.lit (litAt φ o).1 (litAt φ o).2)

/- A missing literal top is on its sink. A blocker off the clock implies a dug literal pile in
its clause; a missing `g j` implies the second or third literal pile of that clause is dug. -/
private def Hist (k : ℕ) (φ : List (List (ℕ × Bool))) (f : PileId → List Card) : Prop :=
  (∀ i < k, ∀ σ, topC k φ.length i σ ∉ f (.lit i σ) →
      f (.sink i) = [sC k φ.length i, topC k φ.length i σ]) ∧
    (∀ j < φ.length, bC k φ.length j ∉ f .clock → ∃ pos < 3, Dug k φ f (j, pos)) ∧
    (∀ j < φ.length, gC k φ.length j ∉ f (.gp j) → Dug k φ f (j, 1) ∨ Dug k φ f (j, 2))

/- The invariant of the clause phase. -/
private def Inv (k : ℕ) (φ : List (List (ℕ × Bool))) (s : State) : Prop :=
  s.2 = [] ∧ ∃ (f : PileId → List Card) (t : ℕ), t < φ.length ∧
    s.1 ~ (ids k φ.length).map f ∧ (∀ id ∈ ids k φ.length, PileOK k φ t id (f id)) ∧
    ((ids k φ.length).map f).flatten ++ (List.range t).map zC ~
      ((ids k φ.length).map (pile0 k φ)).flatten ∧
    Hist k φ f

theorem matches_iff {x : Card} {q : List Card} :
    Matches x q ↔ ∃ c y, q = c ++ [y] ∧ MatchPair x y := by
  simp only [Matches, MatchPair]

/- Matching cards of valid roles form a designated pair. -/
private theorem designed_of_match {k m : ℕ} {r r' : Role} (hr : r.Valid k m) (hr' : r'.Valid k m)
    (h : MatchPair (r.card k m) (r'.card k m)) : Designed r r' := by
  cases r <;> cases r' <;>
    simp only [MatchPair, IsRed, Role.card, Role.Valid, Designed, zC, bC, r1C, yC, d1C, gC, r2C,
      r3C, d2C, d3C, guardC, pC, qC, sC, stC, inertC, cv, wv, iv, Role.r1.injEq, Role.y.injEq,
      Role.r2.injEq, Role.r3.injEq, Role.d1.injEq, Role.d2.injEq, Role.d3.injEq, Role.s.injEq,
      Role.st.injEq, reduceCtorEq, or_false, false_or] at h hr hr' ⊢ <;> omega

/-! ### The literal piles -/

variable {k : ℕ} {φ : List (List (ℕ × Bool))}

theorem pile0_lit (i : ℕ) (σ : Bool) :
    pile0 k φ (.lit i σ) = inertC k φ.length (2 * i + if σ then 0 else 1) ::
      ((occL φ i σ).map fun o => (resRole o).card k φ.length) ++ [topC k φ.length i σ] := by
  simp only [pile0, resList_eq, occL, map_map, Function.comp_def]

private theorem length_pile0_lit (i : ℕ) (σ : Bool) :
    (pile0 k φ (.lit i σ)).length = (occL φ i σ).length + 2 := by
  rw [pile0_lit]; simp

private theorem getElem_pile0_lit_res (i : ℕ) (σ : Bool) {ℓ : ℕ} (h2 : 2 ≤ ℓ)
    (h : ℓ - 2 < (occL φ i σ).length) :
    (pile0 k φ (.lit i σ))[ℓ - 1]'(by rw [length_pile0_lit]; omega) =
      (resRole ((occL φ i σ)[ℓ - 2])).card k φ.length := by
  simp only [pile0_lit]
  rw [List.getElem_append_left (by simp; omega), List.getElem_cons, dite_eq_right (by omega)]
  simp only [getElem_map]
  congr 2

private theorem getElem_pile0_lit_top (i : ℕ) (σ : Bool) :
    (pile0 k φ (.lit i σ))[(occL φ i σ).length + 1]'(by rw [length_pile0_lit]; omega) =
      topC k φ.length i σ := by
  simp only [pile0_lit]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem getElem_pile0_lit_zero (i : ℕ) (σ : Bool) :
    (pile0 k φ (.lit i σ))[0]'(by rw [length_pile0_lit]; omega) =
      inertC k φ.length (2 * i + if σ then 0 else 1) := by
  simp [pile0_lit]

private theorem take_succ_eq {α : Type*} (l : List α) {ℓ : ℕ} (h : ℓ < l.length) :
    l.take (ℓ + 1) = l.take ℓ ++ [l[ℓ]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

/-! ### Chains of matching cards -/

private theorem chain_append {k m : ℕ} {base : Card} {V : List Card} {x : Card}
    (hV : Chain k m base V) (hx : DesignedC k m x ((base :: V).getLast (by simp))) :
    Chain k m base (V ++ [x]) := by
  induction V generalizing base with
  | nil => exact ⟨hx, trivial⟩
  | cons v V ih =>
    refine ⟨hV.1, ih hV.2 ?_⟩
    simpa [List.getLast_cons] using hx

private theorem chain_dropLast {k m : ℕ} {base : Card} {V : List Card} (hV : Chain k m base V) :
    Chain k m base V.dropLast := by
  induction V generalizing base with
  | nil => exact trivial
  | cons v V ih =>
    cases V with
    | nil => exact trivial
    | cons w W => exact ⟨hV.1, ih hV.2⟩

/- The possible supporting roles in `Designed`. -/
private def Role.IsBase : Role → Prop
  | .r1 _ | .y _ | .r2 _ | .r3 _ | .s _ | .st _ | .d1 _ | .d2 _ | .d3 _ => True
  | _ => False

/- The possible moving roles in `Designed`, excluding the cards `z`. -/
private def Role.IsMover : Role → Prop
  | .b _ | .g _ | .p _ | .q _ | .r1 _ | .y _ | .r2 _ | .r3 _ => True
  | _ => False

private theorem Designed.isBase {r r' : Role} (h : Designed r r') : r'.IsBase := by
  cases r <;> simp only [Designed] at h <;> rcases h with rfl | rfl <;> trivial

private theorem Designed.isMover {r r' : Role} (h : Designed r r') : r.IsMover := by
  cases r <;> simp only [Designed] at h <;> trivial

/- In a chain, every card is a named card that may move. -/
private theorem chain_mem_mover {k m : ℕ} {base : Card} {V : List Card} (hV : Chain k m base V)
    {c : Card} (hc : c ∈ V) : ∃ r : Role, r.Valid k m ∧ c = r.card k m ∧ r.IsMover := by
  induction V generalizing base with
  | nil => simp at hc
  | cons v V ih =>
    rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨r, r', hr, -, rfl, -, hd⟩ := hV.1
      exact ⟨r, hr, rfl, hd.isMover⟩
    · exact ih hV.2 hc

/- A chain is empty if no valid supporting role names its base. -/
private theorem chain_eq_nil {k m : ℕ} {base : Card} {V : List Card} (hV : Chain k m base V)
    (hb : ∀ r' : Role, r'.Valid k m → base = r'.card k m → ¬ r'.IsBase) : V = [] := by
  cases V with
  | nil => rfl
  | cons v V =>
    obtain ⟨r, r', -, hr', -, rfl, hd⟩ := hV.1
    exact absurd hd.isBase (hb r' hr' rfl)

/-! ### The roles of the initial piles -/

/- The roles of the cards of each initial pile; for the clock pile, of the cards above its
unnamed cards. -/
private def rolesOf (k : ℕ) (φ : List (List (ℕ × Bool))) : PileId → List Role
  | .lit i σ => .inert (2 * i + if σ then 0 else 1) :: (occL φ i σ).map resRole ++
      [if σ then .p i else .q i]
  | .gp j => [.inert (2 * k + j), .y j, .g j]
  | .dump j pos => [if pos = 0 then .d1 j else if pos = 1 then .d2 j else .d3 j]
  | .sink i => [.s i]
  | .twin i => [.st i, .guard i]
  | .clock => (List.range φ.length).reverse.flatMap fun j => [.z j, .b j]

private theorem pile0_eq_map {id : PileId} (h : id ≠ .clock) :
    pile0 k φ id = (rolesOf k φ id).map (Role.card k φ.length) := by
  cases id with
  | lit i σ => rw [pile0_lit]; cases σ <;> simp [rolesOf, Role.card, topC]
  | gp j => simp [pile0, rolesOf, Role.card]
  | dump j pos => simp only [pile0, rolesOf, dumpC]; split_ifs <;> simp [Role.card]
  | sink i => simp [pile0, rolesOf, Role.card]
  | twin i => simp [pile0, rolesOf, Role.card]
  | clock => exact absurd rfl h

private theorem pile0_clock_eq :
    pile0 k φ .clock = fillers k φ.length ++ (rolesOf k φ .clock).map (Role.card k φ.length) := by
  simp [pile0, rolesOf, map_flatMap, Role.card]

theorem mem_occL {i : ℕ} {σ : Bool} {o : ℕ × ℕ} (h : o ∈ occL φ i σ) : o ∈ occ φ.length :=
  (mem_filter.1 h).1

theorem occ_lt {m : ℕ} {o : ℕ × ℕ} (h : o ∈ occ m) : o.1 < m ∧ o.2 < 3 := by
  obtain ⟨j, pos⟩ := o
  simp only [occ, mem_flatMap, mem_reverse, mem_range, mem_cons, Prod.mk.injEq, not_mem_nil,
    or_false] at h
  obtain ⟨j', hj', h⟩ := h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega

theorem mem_ids {m : ℕ} {id : PileId} :
    id ∈ ids k m ↔ match id with
      | .lit i _ => i < k | .gp j => j < m | .dump j pos => j < m ∧ pos < 3
      | .sink i => i < k | .twin i => i < k | .clock => True := by
  cases id with
  | lit i σ =>
    simp only [ids, mem_append, mem_flatMap, mem_range, mem_cons, mem_map, not_mem_nil,
      or_false, reduceCtorEq, and_false, exists_false, PileId.lit.injEq, or_false]
    constructor
    · rintro ⟨i', hi', h⟩; rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hi'
    · intro h; exact ⟨i, h, by cases σ <;> simp⟩
  | gp j => simp [ids]
  | dump j pos =>
    simp only [ids, mem_append, mem_flatMap, mem_range, mem_cons, mem_map, not_mem_nil,
      or_false, reduceCtorEq, and_false, exists_false, false_or, PileId.dump.injEq]
    constructor
    · rintro ⟨j', hj', h⟩; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · rintro ⟨hj, hp⟩; exact ⟨j, hj, by omega⟩
  | sink i => simp [ids]
  | twin i => simp [ids]
  | clock => simp [ids]

private theorem rolesOf_valid {id : PileId} (hid : id ∈ ids k φ.length) {r : Role}
    (hr : r ∈ rolesOf k φ id) : r.Valid k φ.length := by
  rw [mem_ids] at hid
  cases id with
  | lit i σ =>
    simp only [rolesOf, mem_cons, mem_append, mem_map, not_mem_nil, or_false] at hr
    rcases hr with (rfl | ⟨o, ho, rfl⟩) | rfl
    · simp only [Role.Valid]; split_ifs <;> omega
    · have := occ_lt (mem_occL ho)
      simp only [resRole]; split_ifs <;> simp only [Role.Valid] <;> omega
    · split_ifs <;> simp only [Role.Valid] <;> omega
  | gp j =>
    simp only [rolesOf, mem_cons, not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only [Role.Valid] <;> omega
  | dump j pos =>
    simp only [rolesOf, mem_singleton] at hr
    subst hr
    split_ifs <;> simp only [Role.Valid] <;> omega
  | sink i =>
    simp only [rolesOf, mem_singleton] at hr
    subst hr; simp only [Role.Valid]; omega
  | twin i =>
    simp only [rolesOf, mem_cons, not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [Role.Valid] <;> omega
  | clock =>
    simp only [rolesOf, mem_flatMap, mem_reverse, mem_range, mem_cons, not_mem_nil,
      or_false] at hr
    obtain ⟨j, hj, rfl | rfl⟩ := hr <;> simp only [Role.Valid] <;> omega

/-! ### The clock pile -/

/- The clock part from clause `t` on: for `j = m - 1, …, t`, the card `z j` under `b j`. -/
def clockFrom (k m t : ℕ) : List Card :=
  (List.range' t (m - t)).reverse.flatMap fun j => [zC j, bC k m j]

private theorem length_clockFrom (k m t : ℕ) : (clockFrom k m t).length = 2 * (m - t) := by
  simp only [clockFrom, length_flatMap, length_cons, length_nil]
  rw [List.map_const', List.sum_replicate, length_reverse, length_range']
  simp only [smul_eq_mul]
  omega

theorem clockFrom_succ {k m t : ℕ} (ht : t < m) :
    clockFrom k m t = clockFrom k m (t + 1) ++ [zC t, bC k m t] := by
  simp only [clockFrom]
  rw [show m - t = (m - (t + 1)) + 1 by omega, List.range'_succ, List.reverse_cons,
    List.flatMap_append]
  simp

theorem pile0_clock_split {t : ℕ} (ht : t ≤ φ.length) :
    pile0 k φ .clock = fillers k φ.length ++ clockFrom k φ.length t ++
      (List.range t).reverse.flatMap fun j => [zC j, bC k φ.length j] := by
  have hr : List.range φ.length = List.range t ++ List.range' t (φ.length - t) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := List.range'_append_1 (s := 0) (m := t) (n := φ.length - t)
    rw [Nat.zero_add, show t + (φ.length - t) = φ.length by omega] at this
    exact this.symm
  simp only [pile0, clockFrom, hr, reverse_append, flatMap_append, append_assoc]

private theorem take_clock {t : ℕ} (ht : t < φ.length) :
    (pile0 k φ .clock).take ((fillers k φ.length).length + 2 * (φ.length - t)) =
      fillers k φ.length ++ clockFrom k φ.length t := by
  rw [pile0_clock_split ht.le, append_assoc, take_length_add_append, ← length_clockFrom k,
    take_append_of_le_length le_rfl, take_length]

private theorem take_clock_pred {t : ℕ} (ht : t < φ.length) :
    (pile0 k φ .clock).take ((fillers k φ.length).length + 2 * (φ.length - t) - 1) =
      fillers k φ.length ++ clockFrom k φ.length (t + 1) ++ [zC t] := by
  have h := take_clock (k := k) ht
  rw [clockFrom_succ ht] at h
  have hN := length_clockFrom k φ.length (t + 1)
  rw [← min_eq_left (Nat.sub_le ((fillers k φ.length).length + 2 * (φ.length - t)) 1),
    ← take_take, h]
  rw [show (fillers k φ.length).length + 2 * (φ.length - t) - 1 =
      (fillers k φ.length ++ clockFrom k φ.length (t + 1)).length + 1 by simp [hN]; omega]
  rw [← append_assoc, take_length_add_append]
  rfl

private theorem mem_clockFrom_b {t j : ℕ} :
    bC k φ.length j ∈ clockFrom k φ.length t ↔ t ≤ j ∧ j < φ.length := by
  simp only [clockFrom, mem_flatMap, mem_reverse, mem_range'_1, mem_cons, not_mem_nil, or_false]
  constructor
  · rintro ⟨j', ⟨hj1, hj2⟩, h⟩
    rcases h with h | h <;> simp only [zC, bC, cv, Prod.mk.injEq] at h <;> omega
  · rintro ⟨h1, h2⟩; exact ⟨j, ⟨h1, by omega⟩, .inr rfl⟩

/-! ### The top card of an allowed pile -/

private theorem take_eq_take_pred {α : Type*} (L : List α) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (h2 : ℓ ≤ L.length) :
    L.take ℓ = L.take (ℓ - 1) ++ [L[ℓ - 1]] := by
  have := take_succ_eq L (ℓ := ℓ - 1) (by omega)
  rwa [Nat.sub_add_cancel h1] at this

theorem fillers_length_pos : 0 < (fillers k φ.length).length :=
  List.length_pos_of_mem diamond_ace_mem_fillers

/- The card at a position of an initial pile is named, except the unnamed cards at the bottom of
the clock pile. -/
private theorem pile0_getElem_role {id : PileId} {n : ℕ} (hn : n < (pile0 k φ id).length)
    (hcl : id = .clock → (fillers k φ.length).length ≤ n) :
    ∃ r ∈ rolesOf k φ id, (pile0 k φ id)[n] = r.card k φ.length := by
  by_cases h : id = .clock
  · subst h
    have hF := hcl rfl
    have hn' : n - (fillers k φ.length).length <
        ((rolesOf k φ .clock).map (Role.card k φ.length)).length := by
      have := hn; rw [pile0_clock_eq, length_append] at this; omega
    refine ⟨(rolesOf k φ .clock)[n - (fillers k φ.length).length]'(by simpa using hn'),
      getElem_mem _, ?_⟩
    simp only [pile0_clock_eq]
    rw [List.getElem_append_right hF]
    simp
  · have hn' : n < (rolesOf k φ id).length := by
      have := hn; rw [pile0_eq_map h, length_map] at this; exact this
    refine ⟨(rolesOf k φ id)[n], getElem_mem _, ?_⟩
    simp only [pile0_eq_map h, getElem_map]

private theorem twin_top {i : ℕ} :
    (pile0 k φ (.twin i))[1]'(by simp [pile0]) = guardC φ.length i := by
  simp [pile0]

private theorem bottom_role {id : PileId} (h : id ≠ .clock) (hlen : 0 < (pile0 k φ id).length) :
    ∃ r ∈ rolesOf k φ id, (pile0 k φ id)[0] = Role.card k φ.length r ∧ ¬ r.IsMover := by
  cases id with
  | lit i σ => exact ⟨.inert _, by simp [rolesOf], getElem_pile0_lit_zero i σ,
      by simp [Role.IsMover]⟩
  | gp j => exact ⟨.inert (2 * k + j), by simp [rolesOf], by simp [pile0, Role.card],
      by simp [Role.IsMover]⟩
  | dump j pos =>
    refine ⟨if pos = 0 then .d1 j else if pos = 1 then .d2 j else .d3 j, by simp [rolesOf],
      ?_, ?_⟩
    · simp only [pile0, dumpC]; split_ifs <;> simp [Role.card]
    · split_ifs <;> simp [Role.IsMover]
  | sink i => exact ⟨.s i, by simp [rolesOf], by simp [pile0, Role.card], by simp [Role.IsMover]⟩
  | twin i => exact ⟨.st i, by simp [rolesOf], by simp [pile0, Role.card],
      by simp [Role.IsMover]⟩
  | clock => exact absurd rfl h

private theorem clock_top {t : ℕ} (ht : t < φ.length) {ℓ : ℕ}
    (hℓ : (fillers k φ.length).length + 2 * (φ.length - t) ≤ ℓ + 1)
    (hℓ' : ℓ ≤ (fillers k φ.length).length + 2 * (φ.length - t)) {c : List Card} {y : Card}
    (he : (pile0 k φ .clock).take ℓ = c ++ [y]) :
    (y = bC k φ.length t ∧ ℓ = (fillers k φ.length).length + 2 * (φ.length - t)) ∨
      (y = zC t ∧ ℓ = (fillers k φ.length).length + 2 * (φ.length - t) - 1) := by
  rcases Nat.lt_or_ge ℓ ((fillers k φ.length).length + 2 * (φ.length - t)) with hlt | hge
  · right
    have hℓe : ℓ = (fillers k φ.length).length + 2 * (φ.length - t) - 1 := by omega
    rw [hℓe, take_clock_pred ht] at he
    exact ⟨(List.append_singleton_inj.1 he).2.symm, hℓe⟩
  · left
    have hℓe : ℓ = (fillers k φ.length).length + 2 * (φ.length - t) := by omega
    rw [hℓe, take_clock ht, clockFrom_succ ht, ← append_assoc,
      show [zC t, bC k φ.length t] = [zC t] ++ [bC k φ.length t] from rfl,
      ← append_assoc] at he
    exact ⟨(List.append_singleton_inj.1 he).2.symm, hℓe⟩

private theorem st_mem_rolesOf {id : PileId} {i : ℕ} (h : Role.st i ∈ rolesOf k φ id) :
    id = .twin i := by
  cases id with
  | lit i' σ =>
    simp only [rolesOf, mem_cons, mem_append, mem_map, not_mem_nil, or_false] at h
    rcases h with (h | ⟨o, -, h⟩) | h
    · cases h
    · simp only [resRole] at h; split_ifs at h
    · split_ifs at h
  | gp j => simp [rolesOf] at h
  | dump j pos => simp only [rolesOf, mem_singleton] at h; split_ifs at h
  | sink i' => simp [rolesOf] at h
  | twin i' => simp only [rolesOf, mem_cons, not_mem_nil, or_false] at h; rcases h with h | h <;>
      cases h; rfl
  | clock =>
    simp only [rolesOf, mem_flatMap, mem_cons, not_mem_nil, or_false] at h
    obtain ⟨j, -, h | h⟩ := h <;> cases h

/- For `t < φ.length`, the top of an allowed listed pile is named, never a sink twin, and is
the guard on a twin pile or `z t` or `b t` on the clock pile. -/
private theorem top_role {t : ℕ} (ht : t < φ.length) {id : PileId} (hid : id ∈ ids k φ.length)
    {l c : List Card} {y : Card} (hl : PileOK k φ t id l) (hlc : l = c ++ [y]) :
    ∃ r : Role, r.Valid k φ.length ∧ y = r.card k φ.length ∧ (∀ i, r ≠ .st i) ∧
      (∀ i, id = .twin i → r = .guard i) ∧ (id = .clock → r = .z t ∨ r = .b t) ∧
      (id ≠ .clock → r ∈ rolesOf k φ id ∨ r.IsMover) := by
  obtain ⟨ℓ, V, ⟨h1, h2⟩, rfl, hV, htw, hcl⟩ := hl
  rcases List.eq_nil_or_concat V with rfl | ⟨V', v, rfl⟩
  · rw [append_nil] at hlc
    by_cases hc : id = .clock
    · subst hc
      obtain ⟨-, hb1, hb2⟩ := hcl rfl
      rcases clock_top ht hb1 hb2 hlc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨.b t, ht, rfl, by simp, by simp, fun _ => .inr rfl, fun h => absurd rfl h⟩
      · exact ⟨.z t, ht, rfl, by simp, by simp, fun _ => .inl rfl, fun h => absurd rfl h⟩
    · have hy : y = (pile0 k φ id)[ℓ - 1] := by
        rw [take_eq_take_pred _ h1 h2] at hlc
        exact (List.append_singleton_inj.1 hlc).2.symm
      by_cases htwin : ∃ i, id = .twin i
      · obtain ⟨i, rfl⟩ := htwin
        have hℓ := htw i rfl
        subst hℓ
        refine ⟨.guard i, ?_, by rw [hy]; exact twin_top, by simp, fun i' h => ?_, fun h => ?_,
          fun _ => .inl (by simp [rolesOf])⟩
        · have := (mem_ids.1 hid); simpa [Role.Valid] using this
        · cases h; rfl
        · cases h
      · obtain ⟨r, hr, he⟩ := pile0_getElem_role (k := k) (φ := φ) (id := id) (n := ℓ - 1)
          (by omega) (fun h => absurd h hc)
        refine ⟨r, rolesOf_valid hid hr, hy.trans he, fun i hri => ?_,
          fun i h => absurd ⟨i, h⟩ htwin, fun h => absurd h hc, fun _ => .inl hr⟩
        subst hri
        exact htwin ⟨i, st_mem_rolesOf hr⟩
  · simp only [List.concat_eq_append] at hlc hV ⊢
    have hv : y = v := by
      rw [← append_assoc] at hlc
      exact (List.append_singleton_inj.1 hlc).2.symm
    obtain ⟨r, hr, hvr, hm⟩ := chain_mem_mover hV (show v ∈ V' ++ [v] by simp)
    refine ⟨r, hr, hv.trans hvr, fun i h => by subst h; exact hm, fun i h => ?_, fun h => ?_,
      fun _ => .inr hm⟩
    · subst h
      have hℓ := htw i rfl
      subst hℓ
      have := chain_eq_nil hV fun r' hr' he hb => by
        simp only [pile0, Nat.reduceSub, getElem_cons_succ, getElem_cons_zero] at he
        have := Role.card_inj k φ.length (r := .guard i) (by simpa [Role.Valid] using
          (mem_ids.1 hid)) hr' he
        subst this
        exact hb
      simp at this
    · exact absurd (hcl h).1 (by simp)

/- For `t < φ.length`, removing the top card of a valid moving role from an allowed listed
pile leaves it allowed. -/
private theorem pileOK_pop {t : ℕ} (ht : t < φ.length) {id : PileId} (hid : id ∈ ids k φ.length)
    {b' : List Card} {x : Card} (hl : PileOK k φ t id (b' ++ [x])) {r : Role}
    (hr : r.Valid k φ.length) (hx : x = r.card k φ.length) (hm : r.IsMover) :
    PileOK k φ t id b' := by
  obtain ⟨ℓ, V, ⟨h1, h2⟩, he, hV, htw, hcl⟩ := hl
  rcases List.eq_nil_or_concat V with rfl | ⟨V', v, rfl⟩
  · rw [append_nil] at he
    have hsplit := take_eq_take_pred _ h1 h2
    rw [hsplit] at he
    obtain ⟨rfl, hxe⟩ := List.append_singleton_inj.1 he
    have hxr : (pile0 k φ id)[ℓ - 1] = r.card k φ.length := hxe.symm.trans hx
    -- the moved card is neither the bottom card nor a guard
    have hnot : ∀ r0 ∈ rolesOf k φ id, (pile0 k φ id)[ℓ - 1] = r0.card k φ.length →
        ¬ r0.IsMover → False := fun r0 h0 he0 hm0 => by
      have := Role.card_inj k φ.length hr (rolesOf_valid hid h0) (hxr.symm.trans he0)
      subst this; exact hm0 hm
    have hℓ : 2 ≤ ℓ := by
      by_contra hlt
      have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      by_cases hc : id = .clock
      · subst hc
        obtain ⟨-, hb1, -⟩ := hcl rfl
        have := fillers_length_pos (k := k) (φ := φ)
        omega
      · obtain ⟨r0, h0, he0, hm0⟩ := bottom_role (k := k) (φ := φ) hc (by omega)
        exact hnot r0 h0 he0 hm0
    refine ⟨ℓ - 1, [], ⟨by omega, by omega⟩, by simp, trivial, fun i hi => ?_, fun hc => ?_⟩
    · subst hi
      have hℓ2 := htw i rfl
      subst hℓ2
      exact (hnot (.guard i) (by simp [rolesOf]) (by simp [pile0, Role.card])
        (by simp [Role.IsMover])).elim
    · subst hc
      obtain ⟨-, hb1, hb2⟩ := hcl rfl
      refine ⟨rfl, ?_, by omega⟩
      rcases clock_top ht hb1 hb2 (c := (pile0 k φ .clock).take (ℓ - 1)) (y := x)
        (by rw [hsplit, ← hxe]) with ⟨-, hℓe⟩ | ⟨hz, -⟩
      · omega
      · exfalso
        rw [hx] at hz
        have := Role.card_inj k φ.length hr (r' := .z t) ht hz
        subst this; exact hm
  · simp only [List.concat_eq_append] at he hV
    rw [← append_assoc] at he
    obtain ⟨rfl, -⟩ := List.append_singleton_inj.1 he
    refine ⟨ℓ, V', ⟨h1, h2⟩, rfl, ?_, htw, fun hc => absurd (hcl hc).1 (by simp)⟩
    simpa using chain_dropLast hV

/- For `t < φ.length`, adding a card to an allowed listed pile preserves its shape when the
card and the current top form a designated pair. -/
private theorem pileOK_push {t : ℕ} (ht : t < φ.length) {id : PileId} (hid : id ∈ ids k φ.length)
    {q c : List Card} {y x : Card} (hl : PileOK k φ t id q) (hq : q = c ++ [y])
    (hd : DesignedC k φ.length x y) : PileOK k φ t id (q ++ [x]) := by
  obtain ⟨ry, hry, hyr, -, htwr, hclr, -⟩ := top_role ht hid hl hq
  obtain ⟨r, r', hrv, hr', hxr, hy', hdes⟩ := hd
  have hrr : ry = r' := Role.card_inj k φ.length hry hr' (hyr.symm.trans hy')
  subst hrr
  have hb := hdes.isBase
  obtain ⟨ℓ, V, ⟨h1, h2⟩, rfl, hV, htw, hcl⟩ := hl
  refine ⟨ℓ, V ++ [x], ⟨h1, h2⟩, by simp, chain_append hV ?_, htw, fun hc => ?_⟩
  · have hlast : ((pile0 k φ id)[ℓ - 1] :: V).getLast (by simp) = y := by
      rcases List.eq_nil_or_concat V with rfl | ⟨V', v, rfl⟩
      · rw [append_nil, take_eq_take_pred _ h1 h2] at hq
        simpa using (List.append_singleton_inj.1 hq).2
      · simp only [List.concat_eq_append] at hq ⊢
        rw [← append_assoc] at hq
        simp [(List.append_singleton_inj.1 hq).2]
    rw [hlast]
    exact ⟨r, ry, hrv, hry, hxr, hyr, hdes⟩
  · rcases hclr hc with rfl | rfl <;> exact hb.elim

/-! ### The cards of an allowed pile -/

private theorem nodup_pile0 (hφ : FormulaOK k φ) {id : PileId} (hid : id ∈ ids k φ.length) :
    (pile0 k φ id).Nodup :=
  (List.nodup_flatten.1 (nodup_flatten_pile0 hφ)).1 _ (List.mem_map_of_mem hid)

/- A card of an allowed pile lies in the initial pile or is a card that may move. -/
private theorem mem_pileOK {t : ℕ} {id : PileId} {l : List Card} (hl : PileOK k φ t id l) {c : Card}
    (hc : c ∈ l) : c ∈ pile0 k φ id ∨
      ∃ r : Role, r.Valid k φ.length ∧ c = r.card k φ.length ∧ r.IsMover := by
  obtain ⟨ℓ, V, hℓ, rfl, hV, -, -⟩ := hl
  rcases mem_append.1 hc with hc | hc
  · exact .inl (List.mem_of_mem_take hc)
  · exact .inr (chain_mem_mover hV hc)

private theorem designed_base_role {k m : ℕ} {v base : Card} (hd : DesignedC k m v base)
    {r0 : Role} (hr0 : r0.Valid k m) (hb0 : base = r0.card k m) :
    ∃ r, r.Valid k m ∧ v = r.card k m ∧ Designed r r0 := by
  obtain ⟨r, rb, hr, hrb, rfl, hb, hd⟩ := hd
  have : rb = r0 := Role.card_inj k m hrb hr0 (hb.symm.trans hb0)
  subst this
  exact ⟨r, hr, rfl, hd⟩

private theorem designed_res {r : Role} {o : ℕ × ℕ} (h : Designed r (resRole o)) :
    r = .b o.1 ∨ r = .g o.1 := by
  simp only [resRole] at h
  split_ifs at h <;> cases r <;> simp only [Designed] at h <;> rcases h with h | h <;>
    cases h <;> simp

/- An allowed listed literal pile is a nonempty initial prefix, possibly with one blocker or
card `g` added to a proper prefix. -/
private theorem lit_forms {t : ℕ} {i : ℕ} {σ : Bool}
    (hid : PileId.lit i σ ∈ ids k φ.length) {l : List Card}
    (hl : PileOK k φ t (.lit i σ) l) :
    ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ (pile0 k φ (.lit i σ)).length ∧
      (l = (pile0 k φ (.lit i σ)).take ℓ ∨ ∃ j, ℓ < (pile0 k φ (.lit i σ)).length ∧
        (l = (pile0 k φ (.lit i σ)).take ℓ ++ [bC k φ.length j] ∨
          l = (pile0 k φ (.lit i σ)).take ℓ ++ [gC k φ.length j])) := by
  obtain ⟨ℓ, V, ⟨h1, h2⟩, rfl, hV, -, -⟩ := hl
  refine ⟨ℓ, h1, h2, ?_⟩
  rcases V with _ | ⟨v, V⟩
  · exact .inl (by simp)
  · right
    obtain ⟨r0, hr0, he0⟩ := pile0_getElem_role (k := k) (φ := φ) (id := .lit i σ)
      (n := ℓ - 1) (by omega) (by simp)
    obtain ⟨r, hr, rfl, hd⟩ := designed_base_role hV.1 (rolesOf_valid hid hr0) he0
    simp only [rolesOf, mem_cons, mem_append, mem_map, not_mem_nil, or_false] at hr0
    rcases hr0 with (rfl | ⟨o, -, rfl⟩) | rfl
    · cases r <;> simp [Designed] at hd
    · have hrbg := designed_res hd
      have hnil : V = [] := chain_eq_nil hV.2 fun r' hr' he hb => by
        have := Role.card_inj k φ.length hr hr' he
        subst this
        rcases hrbg with rfl | rfl <;> exact hb
      subst hnil
      have hlt : ℓ < (pile0 k φ (.lit i σ)).length := by
        by_contra hge
        have hℓ : ℓ - 1 = (occL φ i σ).length + 1 := by rw [length_pile0_lit] at h2 hge; omega
        have htop := getElem_pile0_lit_top (k := k) (φ := φ) i σ
        have : (pile0 k φ (.lit i σ))[ℓ - 1] = topC k φ.length i σ := by
          simp only [hℓ]; exact htop
        rw [this] at he0
        simp only [resRole] at he0; split_ifs at he0 <;>
          cases σ <;> simp [topC, pC, qC, Role.card, r1C, r2C, r3C, cv, wv] at he0 <;> omega
      refine ⟨o.1, hlt, ?_⟩
      rcases hrbg with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · cases σ <;> cases r <;> simp [Designed] at hd

/- An allowed listed clause pile has its inert card, optionally `y`, then optionally `g` or the
blocker when `y` is present. -/
private theorem gp_forms {t j : ℕ} (hid : PileId.gp j ∈ ids k φ.length) {l : List Card}
    (hl : PileOK k φ t (.gp j) l) :
    l = [inertC k φ.length (2 * k + j)] ∨
      l = [inertC k φ.length (2 * k + j), yC k φ.length j] ∨
      l = [inertC k φ.length (2 * k + j), yC k φ.length j, gC k φ.length j] ∨
      l = [inertC k φ.length (2 * k + j), yC k φ.length j, bC k φ.length j] := by
  obtain ⟨ℓ, V, ⟨h1, h2⟩, rfl, hV, -, -⟩ := hl
  have hlen : (pile0 k φ (.gp j)).length = 3 := by simp [pile0]
  have hj : j < φ.length := by simpa using (mem_ids.1 hid)
  rcases V with _ | ⟨v, V⟩
  · have : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp [pile0]
  · obtain ⟨r0, hr0, he0⟩ := pile0_getElem_role (k := k) (φ := φ) (id := .gp j)
      (n := ℓ - 1) (by omega) (by simp)
    obtain ⟨r, hr, rfl, hd⟩ := designed_base_role hV.1 (rolesOf_valid hid hr0) he0
    simp only [rolesOf, mem_cons, not_mem_nil, or_false] at hr0
    rcases hr0 with rfl | rfl | rfl
    · cases r <;> simp [Designed] at hd
    · cases r <;> simp only [Designed] at hd <;> rcases hd with h | h <;> cases h
      have hnil : V = [] := chain_eq_nil hV.2 fun r' hr' he hb => by
        have := Role.card_inj k φ.length hr hr' he
        subst this
        exact hb
      subst hnil
      -- the blocker on `y j`, at position 2
      have hℓ : ℓ = 2 := by
        by_contra hne
        have : ℓ = 1 ∨ ℓ = 3 := by omega
        rcases this with rfl | rfl <;>
          simp [pile0, Role.card, yC, inertC, gC, cv, iv] at he0
      subst hℓ
      right; right; right
      simp [pile0, Role.card]
    · cases r <;> simp [Designed] at hd

/- An allowed listed sink pile holds its sink card and possibly one top of its variable. -/
private theorem sink_forms {t i : ℕ} (hid : PileId.sink i ∈ ids k φ.length) {l : List Card}
    (hl : PileOK k φ t (.sink i) l) :
    l = [sC k φ.length i] ∨ l = [sC k φ.length i, pC k φ.length i] ∨
      l = [sC k φ.length i, qC k φ.length i] := by
  obtain ⟨ℓ, V, ⟨h1, h2⟩, rfl, hV, -, -⟩ := hl
  have hlen : (pile0 k φ (.sink i)).length = 1 := by simp [pile0]
  have hℓ : ℓ = 1 := by omega
  subst hℓ
  rcases V with _ | ⟨v, V⟩
  · simp [pile0]
  · obtain ⟨r, hr, rfl, hd⟩ := designed_base_role hV.1 (r0 := .s i)
      (by simpa [Role.Valid] using (mem_ids.1 hid)) (by simp [pile0, Role.card])
    cases r <;> simp only [Designed] at hd <;> rcases hd with h | h <;> cases h <;>
    · have hnil : V = [] := chain_eq_nil hV.2 fun r' hr' he hb => by
        have := Role.card_inj k φ.length hr hr' he
        subst this
        exact hb
      subst hnil
      simp [pile0, Role.card]

/- Under `FormulaOK k φ`, an allowed listed literal pile containing its original top is intact. -/
private theorem topC_full (hφ : FormulaOK k φ) {t i : ℕ} {σ : Bool}
    (hid : PileId.lit i σ ∈ ids k φ.length) {l : List Card}
    (hl : PileOK k φ t (.lit i σ) l) (hc : topC k φ.length i σ ∈ l) :
    l = pile0 k φ (.lit i σ) := by
  obtain ⟨ℓ, h1, h2, hform⟩ := lit_forms hid hl
  have hne : ∀ j, topC k φ.length i σ ≠ bC k φ.length j ∧ topC k φ.length i σ ≠ gC k φ.length j :=
    fun j => by cases σ <;> simp [topC, pC, qC, bC, gC]
  have hmem : topC k φ.length i σ ∈ (pile0 k φ (.lit i σ)).take ℓ := by
    rcases hform with rfl | ⟨j, -, rfl | rfl⟩
    · exact hc
    · rcases mem_append.1 hc with h | h
      · exact h
      · exact absurd (mem_singleton.1 h) (hne j).1
    · rcases mem_append.1 hc with h | h
      · exact h
      · exact absurd (mem_singleton.1 h) (hne j).2
  obtain ⟨n, hn, he⟩ := List.mem_take_iff_getElem.1 hmem
  have htop := getElem_pile0_lit_top (k := k) (φ := φ) i σ
  have hlen := length_pile0_lit (k := k) (φ := φ) i σ
  have hnn : n = (occL φ i σ).length + 1 :=
    (nodup_pile0 hφ hid).getElem_inj_iff.1 (he.trans htop.symm)
  have hℓ : ℓ = (pile0 k φ (.lit i σ)).length := by omega
  rcases hform with rfl | ⟨j, hlt, -⟩
  · rw [hℓ, take_length]
  · omega

/- An allowed listed clause pile still holding `g j` is intact. -/
private theorem g_full {t j : ℕ} (hid : PileId.gp j ∈ ids k φ.length) {l : List Card}
    (hl : PileOK k φ t (.gp j) l) (hc : gC k φ.length j ∈ l) :
    l = [inertC k φ.length (2 * k + j), yC k φ.length j, gC k φ.length j] := by
  rcases gp_forms hid hl with rfl | rfl | rfl | rfl <;>
    simp [gC, bC, yC, inertC, cv, iv] at hc ⊢

/- The aces of diamonds, hearts and clubs are unnamed. -/
private theorem ace_mem_fillers {m s : ℕ} (hs : s < 3) : ((s : ℕ), (1 : ℕ)) ∈ fillers k m := by
  refine mem_fillers.2 ⟨⟨by omega, le_rfl, by simp [suitLen, iv]; omega⟩, fun h => ?_⟩
  obtain ⟨r, hr, he⟩ := mem_map.1 h
  cases r <;>
    simp only [Role.card, zC, bC, r1C, yC, d1C, gC, r2C, r3C, d2C, d3C, guardC, pC, qC, sC, stC,
      inertC, cv, wv, iv, Prod.mk.injEq] at he <;> omega

/- For `m > 0`, a valid named role other than a `z` or a sink twin has a lower card of its suit
among the unnamed cards or `z (m - 1)`. -/
private theorem lower_card {m : ℕ} {r : Role} (hr : r.Valid k m) (hm : 0 < m) (hz : ∀ j, r ≠ .z j)
    (hst : ∀ i, r ≠ .st i) :
    ∃ y ∈ fillers k m ++ [zC (m - 1)], y.1 = (r.card k m).1 ∧ y.2 < (r.card k m).2 := by
  have ace : ∀ s < 3, ((s : ℕ), (1 : ℕ)) ∈ fillers k m ++ [zC (m - 1)] :=
    fun s hs => mem_append_left _ (ace_mem_fillers hs)
  have zt : zC (m - 1) ∈ fillers k m ++ [zC (m - 1)] := by simp
  cases r with
  | z j => exact absurd rfl (hz j)
  | st i => exact absurd rfl (hst i)
  | guard i => exact ⟨_, zt, by simp [zC, guardC, Role.card], by
      simp [zC, guardC, Role.card]; omega⟩
  | d3 j => exact ⟨_, zt, by simp [zC, d3C, Role.card], by
      simp [zC, d3C, Role.card, cv]; omega⟩
  | _ =>
    refine ⟨_, ace _ (by simp [Role.card, bC, r1C, yC, d1C, gC, r2C, r3C, d2C, pC, qC, sC,
      inertC]), rfl, ?_⟩
    simp only [Role.card, bC, r1C, yC, d1C, gC, r2C, r3C, d2C, pC, qC, sC, inertC, cv, wv, iv]
    omega

private theorem z_last_mem_clockFrom {m t : ℕ} (ht : t < m) : zC (m - 1) ∈ clockFrom k m t := by
  simp only [clockFrom, mem_flatMap, mem_reverse, mem_range'_1, mem_cons, not_mem_nil, or_false]
  exact ⟨m - 1, ⟨by omega, by omega⟩, .inl rfl⟩

/-! ### What the clause phase remembers -/

private theorem res_mem_pile0 {o : ℕ × ℕ} (ho : o ∈ occ φ.length) :
    (resRole o).card k φ.length ∈ pile0 k φ (.lit (litAt φ o).1 (litAt φ o).2) := by
  rw [pile0_lit]
  refine mem_append_left _ (mem_cons_of_mem _ (mem_map.2 ⟨o, ?_, rfl⟩))
  exact mem_filter.2 ⟨ho, by simp⟩

theorem lit_mem_ids (hφ : FormulaOK k φ) {o : ℕ × ℕ} (ho : o ∈ occ φ.length) :
    PileId.lit (litAt φ o).1 (litAt φ o).2 ∈ ids k φ.length := by
  have h := litAt_mem hφ ho
  simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at h
  obtain ⟨i, hi, h | h⟩ := h <;> rw [mem_ids] <;> simp [h, hi]

theorem occ_mem {m j pos : ℕ} (hj : j < m) (hpos : pos < 3) : (j, pos) ∈ occ m := by
  simp only [occ, mem_flatMap, mem_reverse, mem_range, mem_cons, Prod.mk.injEq, not_mem_nil,
    or_false]
  exact ⟨j, hj, by omega⟩

section Move

variable {t : ℕ} {f : PileId → List Card}

private theorem mem_update_update {a a' : PileId} {b' q : List Card} {id : PileId} {c : Card}
    (h : c ∈ Function.update (Function.update f a b') a' q id) :
    (id = a' ∧ c ∈ q) ∨ (id ≠ a' ∧ id = a ∧ c ∈ b') ∨ (id ≠ a' ∧ id ≠ a ∧ c ∈ f id) := by
  by_cases h1 : id = a'
  · subst h1
    simp only [Function.update_self] at h
    exact .inl ⟨rfl, h⟩
  · rw [Function.update_of_ne h1] at h
    by_cases h2 : id = a
    · subst h2
      simp only [Function.update_self] at h
      exact .inr (.inl ⟨h1, rfl, h⟩)
    · rw [Function.update_of_ne h2] at h; exact .inr (.inr ⟨h1, h2, h⟩)

/- For `FormulaOK k φ` and a duplicate-free tableau of allowed piles satisfying `Hist`, moving
a top card between distinct listed piles preserves `Hist` when the two tops have valid designated
roles and the receiving role is not a sink twin. -/
private theorem hist_move (hφ : FormulaOK k φ)
    (hshape : ∀ id ∈ ids k φ.length, PileOK k φ t id (f id))
    (hnd : ((ids k φ.length).map f).flatten.Nodup) (hhist : Hist k φ f)
    {a a' : PileId} (ha : a ∈ ids k φ.length) (ha' : a' ∈ ids k φ.length) (haa : a ≠ a')
    {b' : List Card} {x : Card} (hfa : f a = b' ++ [x]) {c : List Card} {y' : Card}
    (hfa' : f a' = c ++ [y']) {r r' : Role} (hr : r.Valid k φ.length)
    (hr' : r'.Valid k φ.length) (hx : x = r.card k φ.length) (hy : y' = r'.card k φ.length)
    (hd : Designed r r') (hst : ∀ i, r' ≠ .st i) :
    Hist k φ (Function.update (Function.update f a b') a' (f a' ++ [x])) := by
  set f' := Function.update (Function.update f a b') a' (f a' ++ [x]) with hf'
  have huniq : ∀ {c : Card} {u v : PileId}, u ∈ ids k φ.length → v ∈ ids k φ.length →
      c ∈ f u → c ∈ f v → u = v := fun hu hv hcu hcv => mem_unique_of_nodup hnd hu hv hcu hcv
  have hb'x : ∀ {c : Card}, c ∈ f a → c ∉ b' → c = x := fun hc hcb => by
    rw [hfa] at hc
    rcases mem_append.1 hc with h | h
    · exact absurd h hcb
    · exact mem_singleton.1 h
  have hy'mem : y' ∈ f a' := by rw [hfa']; simp
  -- a card removed from a pile is the moved card
  have hremoved : ∀ {id : PileId} {c : Card}, c ∈ f id → c ∉ f' id → id = a ∧ c = x := by
    intro id c hc hc'
    by_cases h1 : id = a'
    · subst h1; exact absurd (by rw [hf', Function.update_self]; exact mem_append_left _ hc) hc'
    · by_cases h2 : id = a
      · subst h2
        refine ⟨rfl, hb'x hc fun hb => hc' ?_⟩
        rw [hf', Function.update_of_ne h1, Function.update_self]; exact hb
      · exact absurd (by rw [hf', Function.update_of_ne h1, Function.update_of_ne h2]; exact hc) hc'
  -- the moved card is a top of a variable only when it goes onto that variable's sink
  have hx_top : ∀ {i : ℕ} {σ : Bool}, i < k → x = topC k φ.length i σ → r' = .s i := by
    intro i σ hi hxe
    have hrr : r = (if σ then .p i else .q i) := by
      refine Role.card_inj k φ.length hr (by split_ifs <;> simpa [Role.Valid] using hi) ?_
      rw [← hx, hxe]; cases σ <;> simp [topC, Role.card]
    subst hrr
    cases σ <;> simp only [Designed, Bool.false_eq_true, ↓reduceIte] at hd <;>
      rcases hd with rfl | rfl <;> first | rfl | exact absurd rfl (hst i)
  have hs_mem : ∀ {i : ℕ}, i < k → sC k φ.length i ∈ f (.sink i) := by
    intro i hi
    have hid : PileId.sink i ∈ ids k φ.length := by rw [mem_ids]; exact hi
    rcases sink_forms hid (hshape _ hid) with h | h | h <;> rw [h] <;> simp
  have hs_home : ∀ {i : ℕ} {u : PileId}, i < k → u ∈ ids k φ.length →
      sC k φ.length i ∈ f u → u = .sink i := fun hi hu hc =>
    huniq hu (by rw [mem_ids]; exact hi) hc (hs_mem hi)
  -- a literal pile only loses cards, and never gains its top
  have hdug : ∀ o ∈ occ φ.length, Dug k φ f o → Dug k φ f' o := by
    intro o ho hdo hin
    unfold Dug at hdo
    have hlid := lit_mem_ids hφ ho
    have hik : (litAt φ o).1 < k := by simpa using (mem_ids.1 hlid)
    rcases mem_update_update hin with ⟨he, hc⟩ | ⟨-, he, hc⟩ | ⟨-, -, hc⟩
    · rcases mem_append.1 hc with hc | hc
      · rw [← he] at hc; exact hdo hc
      · have := hx_top hik (mem_singleton.1 hc).symm
        subst this
        have hsy : sC k φ.length (litAt φ o).1 ∈ f a' := by
          rw [hy] at hy'mem; simpa [Role.card] using hy'mem
        have := hs_home hik ha' hsy
        rw [← he] at this; cases this
    · rw [he, hfa] at hdo; exact hdo (mem_append_left _ hc)
    · exact hdo hc
  -- a resource on top of a pile was uncovered: its literal pile has lost its top
  have hres : ∀ o ∈ occ φ.length, r' = resRole o → (∀ i σ, x ≠ topC k φ.length i σ) →
      Dug k φ f' o := by
    intro o ho hr'o hxt hin
    have hlid := lit_mem_ids hφ ho
    have hik : (litAt φ o).1 < k := by simpa using (mem_ids.1 hlid)
    have hne_top : y' ≠ topC k φ.length (litAt φ o).1 (litAt φ o).2 := by
      intro he
      rw [hy, hr'o] at he
      have := Role.card_inj k φ.length (r := resRole o)
        (r' := if (litAt φ o).2 then .p (litAt φ o).1 else .q (litAt φ o).1)
        (by subst hr'o; exact hr') (by split_ifs <;> simpa [Role.Valid] using hik)
        (by rw [he]; split_ifs <;> simp [topC, Role.card, *])
      simp only [resRole] at this; split_ifs at this
    have hlast : ∀ {l : List Card}, l = pile0 k φ (.lit (litAt φ o).1 (litAt φ o).2) →
        ∀ {d : List Card} {z : Card}, l = d ++ [z] →
          z = topC k φ.length (litAt φ o).1 (litAt φ o).2 := by
      intro l hl d z hdz
      rw [hl, pile0_lit] at hdz
      exact (List.append_singleton_inj.1 hdz).2.symm
    rcases mem_update_update hin with ⟨he, hc⟩ | ⟨-, he, hc⟩ | ⟨hne', -, hc⟩
    · rcases mem_append.1 hc with hc | hc
      · rw [← he] at hc
        have hfull := topC_full hφ hlid (hshape _ hlid) hc
        rw [← he] at hfa'
        exact hne_top (hlast hfull hfa')
      · exact hxt _ _ (mem_singleton.1 hc).symm
    · have hc' : topC k φ.length (litAt φ o).1 (litAt φ o).2 ∈ f a := by
        rw [hfa]; exact mem_append_left _ hc
      rw [← he] at hc'
      have hfull := topC_full hφ hlid (hshape _ hlid) hc'
      rw [← he] at hfa
      exact hxt _ _ (hlast hfull hfa)
    · have hfull := topC_full hφ hlid (hshape _ hlid) hc
      have hy'' : y' ∈ f (.lit (litAt φ o).1 (litAt φ o).2) := by
        rw [hfull, hy, hr'o]; exact res_mem_pile0 ho
      exact hne' (huniq hlid ha' hy'' hy'mem)
  refine ⟨fun i hi σ hnot => ?_, fun j hj hnot => ?_, fun j hj hnot => ?_⟩
  · -- the sinks
    have hlid : PileId.lit i σ ∈ ids k φ.length := by rw [mem_ids]; exact hi
    have hsid : PileId.sink i ∈ ids k φ.length := by rw [mem_ids]; exact hi
    by_cases hin : topC k φ.length i σ ∈ f (.lit i σ)
    · obtain ⟨rfl, hxe⟩ := hremoved hin hnot
      have hrs := hx_top hi hxe.symm
      subst hrs
      have hsy : sC k φ.length i ∈ f a' := by
        rw [hy] at hy'mem; simpa [Role.card] using hy'mem
      have ha's := hs_home hi ha' hsy
      subst ha's
      have hsink : f (.sink i) = [sC k φ.length i] := by
        rcases sink_forms hsid (hshape _ hsid) with h | h | h
        · exact h
        · rw [h] at hfa'
          have := (List.append_singleton_inj.1 (show [sC k φ.length i] ++ [pC k φ.length i] =
            c ++ [y'] from hfa')).2
          rw [hy] at this; simp [Role.card, sC, pC] at this
        · rw [h] at hfa'
          have := (List.append_singleton_inj.1 (show [sC k φ.length i] ++ [qC k φ.length i] =
            c ++ [y'] from hfa')).2
          rw [hy] at this; simp [Role.card, sC, qC] at this
      rw [hf', Function.update_self, hsink, hxe]
      rfl
    · have hold := hhist.1 i hi σ hin
      have hna' : PileId.sink i ≠ a' := by
        intro he
        rw [← he, hold] at hfa'
        have hy2 : y' = topC k φ.length i σ :=
          (List.append_singleton_inj.1 (show [sC k φ.length i] ++ [topC k φ.length i σ] =
            c ++ [y'] from hfa')).2.symm
        have := Role.card_inj k φ.length hr'
          (r' := if σ then .p i else .q i) (by split_ifs <;> simpa [Role.Valid] using hi)
          (by rw [← hy, hy2]; cases σ <;> simp [topC, Role.card])
        subst this
        cases σ <;> cases r <;> simp [Designed] at hd
      have hna : PileId.sink i ≠ a := by
        intro he
        rw [← he, hold] at hfa
        have hxe : x = topC k φ.length i σ :=
          (List.append_singleton_inj.1 (show [sC k φ.length i] ++ [topC k φ.length i σ] =
            b' ++ [x] from hfa)).2.symm
        have hrs := hx_top hi hxe
        subst hrs
        have hsy : sC k φ.length i ∈ f a' := by
          rw [hy] at hy'mem; simpa [Role.card] using hy'mem
        exact haa (he ▸ (hs_home hi ha' hsy).symm)
      rw [hf', Function.update_of_ne hna', Function.update_of_ne hna, hold]
  · -- the blockers
    by_cases hin : bC k φ.length j ∈ f .clock
    · obtain ⟨rfl, hxe⟩ := hremoved hin hnot
      have hrb : r = .b j := Role.card_inj k φ.length hr hj (by rw [← hx, ← hxe]; rfl)
      subst hrb
      have hxt : ∀ i σ, x ≠ topC k φ.length i σ := fun i σ he => by
        rw [← hxe] at he; cases σ <;> simp [topC, bC, pC, qC] at he
      rcases hd with rfl | rfl
      · exact ⟨0, by omega, hres (j, 0) (occ_mem hj (by omega)) (by simp [resRole]) hxt⟩
      · -- `y j` is uncovered, so `g j` has left its pile
        have hgid : PileId.gp j ∈ ids k φ.length := by rw [mem_ids]; exact hj
        have hg : gC k φ.length j ∉ f (.gp j) := by
          intro hg
          have hfull := g_full hgid (hshape _ hgid) hg
          have hyy : y' ∈ f (.gp j) := by rw [hfull, hy]; simp [Role.card]
          have ha'g := huniq ha' hgid hy'mem hyy
          subst ha'g
          rw [hfull] at hfa'
          have := (List.append_singleton_inj.1 (show [inertC k φ.length (2 * k + j),
            yC k φ.length j] ++ [gC k φ.length j] = c ++ [y'] from hfa')).2
          rw [hy] at this
          simp [Role.card, gC, yC, cv] at this
        rcases hhist.2.2 j hj hg with h | h
        · exact ⟨1, by omega, hdug _ (occ_mem hj (by omega)) h⟩
        · exact ⟨2, by omega, hdug _ (occ_mem hj (by omega)) h⟩
    · obtain ⟨pos, hpos, h⟩ := hhist.2.1 j hj hin
      exact ⟨pos, hpos, hdug _ (occ_mem hj hpos) h⟩
  · -- the cards `g`
    by_cases hin : gC k φ.length j ∈ f (.gp j)
    · obtain ⟨rfl, hxe⟩ := hremoved hin hnot
      have hrg : r = .g j := Role.card_inj k φ.length hr hj (by rw [← hx, ← hxe]; rfl)
      subst hrg
      have hxt : ∀ i σ, x ≠ topC k φ.length i σ := fun i σ he => by
        rw [← hxe] at he; cases σ <;> simp [topC, gC, pC, qC] at he
      rcases hd with rfl | rfl
      · exact .inl (hres (j, 1) (occ_mem hj (by omega)) (by simp [resRole]) hxt)
      · exact .inr (hres (j, 2) (occ_mem hj (by omega)) (by simp [resRole]) hxt)
    · rcases hhist.2.2 j hj hin with h | h
      · exact .inl (hdug _ (occ_mem hj (by omega)) h)
      · exact .inr (hdug _ (occ_mem hj (by omega)) h)

end Move

/-! ### One move of the clause phase -/

private theorem z_mem_rolesOf {id : PileId} {j : ℕ} (h : Role.z j ∈ rolesOf k φ id) :
    id = .clock := by
  cases id with
  | lit i' σ =>
    simp only [rolesOf, mem_cons, mem_append, mem_map, not_mem_nil, or_false] at h
    rcases h with (h | ⟨o, -, h⟩) | h
    · cases h
    · simp only [resRole] at h; split_ifs at h
    · split_ifs at h
  | gp j' => simp [rolesOf] at h
  | dump j' pos => simp only [rolesOf, mem_singleton] at h; split_ifs at h
  | sink i' => simp [rolesOf] at h
  | twin i' => simp [rolesOf] at h
  | clock => rfl

private theorem pileOK_mono {t t' : ℕ} {id : PileId} (h : id ≠ .clock) {l : List Card}
    (hl : PileOK k φ t id l) : PileOK k φ t' id l := by
  obtain ⟨ℓ, V, hℓ, rfl, hV, htw, -⟩ := hl
  exact ⟨ℓ, V, hℓ, rfl, hV, htw, fun hc => absurd hc h⟩

private theorem clock_forms {t : ℕ} (ht : t < φ.length) {l : List Card}
    (hl : PileOK k φ t .clock l) :
    l = fillers k φ.length ++ clockFrom k φ.length t ∨
      l = fillers k φ.length ++ clockFrom k φ.length (t + 1) ++ [zC t] := by
  obtain ⟨ℓ, V, hℓ, rfl, -, -, hcl⟩ := hl
  obtain ⟨rfl, hb1, hb2⟩ := hcl rfl
  rw [append_nil]
  rcases Nat.lt_or_ge ℓ ((fillers k φ.length).length + 2 * (φ.length - t)) with hlt | hge
  · right
    rw [show ℓ = (fillers k φ.length).length + 2 * (φ.length - t) - 1 by omega]
    exact take_clock_pred ht
  · left
    rw [show ℓ = (fillers k φ.length).length + 2 * (φ.length - t) by omega]
    exact take_clock ht

private theorem clock_contains {t : ℕ} (ht : t < φ.length) {l : List Card}
    (hl : PileOK k φ t .clock l) {y : Card} (hy : y ∈ fillers k φ.length ++ [zC (φ.length - 1)]) :
    y ∈ l := by
  rcases mem_append.1 hy with hy | hy
  · rcases clock_forms ht hl with rfl | rfl <;> simp [hy]
  · rw [mem_singleton] at hy
    subst hy
    rcases clock_forms ht hl with rfl | rfl
    · exact mem_append_right _ (z_last_mem_clockFrom ht)
    · by_cases h : t + 1 < φ.length
      · exact mem_append_left _ (mem_append_right _ (z_last_mem_clockFrom h))
      · rw [show φ.length - 1 = t by omega]; simp

private theorem bC_not_mem_fillers {m j : ℕ} (hj : j < m) : bC k m j ∉ fillers k m := fun h =>
  (mem_fillers.1 h).2 (mem_map.2 ⟨.b j, by
    simp only [allRoles, mem_append, mem_flatMap, mem_reverse, mem_range, mem_cons,
      not_mem_nil, or_false]
    exact .inl (.inr ⟨j, hj, .inr rfl⟩), rfl⟩)

/- Some assignment satisfies every clause of the formula. -/
def Sat (φ : List (List (ℕ × Bool))) : Prop := ∃ a : ℕ → Bool, ∀ c ∈ φ, ∃ l ∈ c, a l.1 = l.2

/- **One move of the clause phase.** For `FormulaOK k φ`, a move from a state satisfying `Inv`
leads to another such state or the formula is satisfiable. -/
private theorem inv_step (hφ : FormulaOK k φ) {s s' : State} (hs : Inv k φ s)
    (hmv : Move (task k φ) s s') : Inv k φ s' ∨ Sat φ := by
  obtain ⟨hs2, f, t, ht, hperm, hshape, hcons, hhist⟩ := hs
  have hnd : ((ids k φ.length).map f).flatten.Nodup :=
    (List.nodup_append.1 (hcons.nodup_iff.2 (nodup_flatten_pile0 hφ))).1
  have hids : (ids k φ.length).Nodup := nodup_ids
  have hclock : PileId.clock ∈ ids k φ.length := by rw [mem_ids]; trivial
  have hm : 0 < φ.length := by omega
  obtain ⟨x, u, hpick, hdrop⟩ := hmv
  rcases hpick with ⟨A, B, hA, -⟩ | ⟨P, Q, hPQ, rfl⟩ | ⟨P, Q, b', hb', hPQ, rfl⟩
  · rw [hs2] at hA; simp at hA
  · -- a pile of one card: its card is a bottom card, which cannot move
    obtain ⟨a, ha, hfa, hrest⟩ := pick_named_erase hperm hPQ
    obtain ⟨r, hr, hx, hrst, -, hrcl, hrro⟩ := top_role ht ha (hshape a ha)
      (c := []) (y := x) (by rw [hfa]; rfl)
    have hnm : ¬ r.IsMover := fun hmv => by
      obtain ⟨ℓ, V, ⟨h1, h2⟩, he, -, -, -⟩ := pileOK_pop ht ha
        (show PileOK k φ t a ([] ++ [x]) by rw [← hfa]; exact hshape a ha) hr hx hmv
      have h0 : (pile0 k φ a).take ℓ = [] := by
        have := congrArg List.length he
        simp only [length_nil, length_append] at this
        exact List.length_eq_zero_iff.1 (by omega)
      rw [List.take_eq_nil_iff] at h0
      rcases h0 with h0 | h0
      · omega
      · rw [h0] at h2; simp at h2; omega
    have hac : a ≠ .clock := by
      rintro rfl
      have hF := fillers_length_pos (k := k) (φ := φ)
      rcases clock_forms ht (hshape _ hclock) with h | h <;> rw [h] at hfa <;>
        have := congrArg List.length hfa <;>
        simp only [length_append, length_clockFrom, length_singleton] at this <;> omega
    have hnz : ∀ j, r ≠ .z j := fun j hrz => by
      subst hrz
      rcases hrro hac with h | h
      · exact hac (z_mem_rolesOf h)
      · exact h
    rcases hdrop with ⟨-, -, -, hc, -⟩ | ⟨P', Q', hPQ', -, rfl⟩ | ⟨P', Q', q, hq, hmq, -⟩ |
      ⟨hf, rfl⟩
    · simp [task] at hc
    · -- dropped back as a new pile: the same tableau up to order
      left
      refine ⟨hs2, f, t, ht, ?_, hshape, hcons, hhist⟩
      refine List.perm_middle.trans ?_
      rw [← hPQ']
      exact ((hrest.cons [x]).trans (by rw [← hfa]; exact (perm_map_erase f ha).symm))
    · -- no top card is a place for a bottom card
      exfalso
      have hqm : q ∈ ((ids k φ.length).erase a).map f :=
        hrest.mem_iff.1 (by simp only at hq; rw [hq]; simp)
      obtain ⟨a', ha'e, rfl⟩ := mem_map.1 hqm
      have ha' := List.mem_of_mem_erase ha'e
      obtain ⟨c, y', hcy, hmc⟩ := matches_iff.1 hmq
      obtain ⟨r', hr', hy, -⟩ := top_role ht ha' (hshape a' ha') hcy
      rw [hx, hy] at hmc
      exact hnm (designed_of_match hr hr' hmc).isMover
    · -- no bottom card can go to the foundations
      exfalso
      obtain ⟨y, hy, hys, hyv⟩ := lower_card hr hm hnz hrst
      have hyc := clock_contains ht (hshape _ hclock) hy
      have hcl' : PileId.clock ∈ (ids k φ.length).erase a :=
        (List.mem_erase_of_ne (Ne.symm hac)).2 hclock
      have hyu : y ∈ (P ++ Q).flatten :=
        hrest.symm.flatten.mem_iff.1 (List.mem_flatten.2 ⟨f .clock, List.mem_map_of_mem hcl', hyc⟩)
      exact hf y (by simp only; exact List.mem_append_left _ hyu) (by rw [hx]; exact hys)
        (by rw [hx]; exact hyv)
  · -- the top card of a pile
    obtain ⟨a, ha, hfa, hrepl⟩ := pick_named hids hperm hPQ
    obtain ⟨r, hr, hx, hrst, -, hrcl, hrro⟩ := top_role ht ha (hshape a ha) hfa
    have hu : P ++ b' :: Q ~ (ids k φ.length).map (Function.update f a b') := hrepl b'
    rcases hdrop with ⟨-, -, -, hc, -⟩ | ⟨P', Q', -, hlt, -⟩ | ⟨P', Q', q, hq, hmq, rfl⟩ |
      ⟨hf, rfl⟩
    · simp [task] at hc
    · -- no room for a new pile
      exfalso
      have := hu.length_eq
      simp only [length_map] at this hlt
      simp only [task] at hlt
      omega
    · -- onto a matching pile
      obtain ⟨a', ha', hqa', hrepl'⟩ := pick_named hids hu hq
      by_cases haa : a = a'
      · subst haa
        rw [Function.update_self] at hqa'
        subst hqa'
        left
        refine ⟨hs2, f, t, ht, ?_, hshape, hcons, hhist⟩
        have h2 : Function.update f a (b' ++ [x]) = f := by rw [← hfa, Function.update_eq_self]
        have := hrepl' (b' ++ [x])
        rwa [Function.update_idem, h2] at this
      · rw [Function.update_of_ne (Ne.symm haa)] at hqa'
        subst hqa'
        obtain ⟨c, y', hcy, hmc⟩ := matches_iff.1 hmq
        obtain ⟨r', hr', hy, hr'st, -⟩ := top_role ht ha' (hshape a' ha') hcy
        have hd := designed_of_match hr hr' (by rw [← hx, ← hy]; exact hmc)
        left
        refine ⟨hs2, Function.update (Function.update f a b') a' (f a' ++ [x]), t, ht,
          hrepl' _, fun id hid => ?_, ?_, ?_⟩
        · by_cases h1 : id = a'
          · subst h1
            rw [Function.update_self]
            exact pileOK_push ht hid (hshape _ hid) hcy ⟨r, r', hr, hr', hx, hy, hd⟩
          · rw [Function.update_of_ne h1]
            by_cases h2 : id = a
            · subst h2
              rw [Function.update_self]
              exact pileOK_pop ht hid (hfa ▸ hshape _ hid) hr hx hd.isMover
            · rw [Function.update_of_ne h2]; exact hshape id hid
        · exact ((flatten_move_perm hids ha ha' haa hfa).append_right _).trans hcons
        · exact hist_move hφ hshape hnd hhist ha ha' haa hfa hcy hr hr' hx hy hd hr'st
    · -- to the foundations: only `z t` can go there
      by_cases hrz : ∃ j, r = .z j
      · obtain ⟨j, rfl⟩ := hrz
        have hac : a = .clock := by
          by_contra hac
          rcases hrro hac with h | h
          · exact hac (z_mem_rolesOf h)
          · exact h
        subst hac
        have hjt : j = t := by
          rcases hrcl rfl with h | h <;> cases h; rfl
        subst hjt
        have hxz : x = zC j := by rw [hx]; rfl
        have hb'e : b' = fillers k φ.length ++ clockFrom k φ.length (j + 1) := by
          rcases clock_forms ht (hshape _ hclock) with h | h <;> rw [h] at hfa
          · exfalso
            rw [clockFrom_succ ht, show [zC j, bC k φ.length j] = [zC j] ++ [bC k φ.length j]
              from rfl, ← append_assoc, ← append_assoc] at hfa
            have := (List.append_singleton_inj.1 hfa).2
            rw [hxz] at this; simp [zC, bC] at this
          · exact (List.append_singleton_inj.1 hfa).1.symm
        have hcons' : ((ids k φ.length).map (Function.update f .clock b')).flatten ++
            (List.range (j + 1)).map zC ~ ((ids k φ.length).map (pile0 k φ)).flatten := by
          have h := flatten_found_perm hids hclock hfa
          refine Perm.trans ?_ hcons
          rw [List.perm_iff_count]
          intro c
          have := h.count_eq c
          rw [hxz] at this
          simp only [List.range_succ, List.map_append, List.map_singleton, List.count_append,
            List.count_cons, List.count_nil] at this ⊢
          omega
        have hlit : ∀ i σ, Function.update f .clock b' (.lit i σ) = f (.lit i σ) :=
          fun i σ => Function.update_of_ne (by simp) _ _
        have hdug : ∀ o, Dug k φ (Function.update f .clock b') o ↔ Dug k φ f o := fun o => by
          unfold Dug; rw [hlit]
        have hhist' : Hist k φ (Function.update f .clock b') := by
          refine ⟨fun i hi σ h => ?_, fun j' hj' h => ?_, fun j' hj' h => ?_⟩
          · rw [hlit] at h; rw [Function.update_of_ne (by simp)]; exact hhist.1 i hi σ h
          · rw [Function.update_self] at h
            have hn : bC k φ.length j' ∉ f .clock := by
              rw [hfa, mem_append, mem_singleton, hxz]
              rintro (h' | h')
              · exact h h'
              · simp [zC, bC] at h'
            obtain ⟨pos, hpos, hd⟩ := hhist.2.1 j' hj' hn
            exact ⟨pos, hpos, (hdug _).2 hd⟩
          · rw [Function.update_of_ne (by simp)] at h
            rcases hhist.2.2 j' hj' h with hd | hd
            · exact .inl ((hdug _).2 hd)
            · exact .inr ((hdug _).2 hd)
        by_cases hend : j + 1 < φ.length
        · left
          refine ⟨hs2, Function.update f .clock b', j + 1, hend, hu, fun id hid => ?_, hcons',
            hhist'⟩
          by_cases h : id = .clock
          · subst h
            rw [Function.update_self, hb'e]
            have hF := fillers_length_pos (k := k) (φ := φ)
            have hlen : (pile0 k φ .clock).length = (fillers k φ.length).length + 2 * φ.length := by
              rw [pile0_clock_split (k := k) (le_refl φ.length)]
              simp only [length_append, length_clockFrom, Nat.sub_self, Nat.mul_zero,
                Nat.add_zero, length_flatMap, length_cons, length_nil]
              rw [List.map_const', List.sum_replicate, length_reverse, length_range]
              simp only [smul_eq_mul]; omega
            refine ⟨(fillers k φ.length).length + 2 * (φ.length - (j + 1)), [],
              ⟨by omega, by omega⟩, ?_⟩
            refine ⟨by rw [take_clock hend, append_nil], trivial, ?_, ?_⟩
            · intro i hi; cases hi
            · intro _; exact ⟨rfl, by omega, le_rfl⟩
          · rw [Function.update_of_ne h]; exact pileOK_mono h (hshape id hid)
        · right
          have hnob : ∀ j' < φ.length, bC k φ.length j' ∉ f .clock := by
            intro j' hj' hin
            rw [hfa, hb'e] at hin
            simp only [mem_append, mem_singleton] at hin
            rcases hin with (hin | hin) | hin
            · exact bC_not_mem_fillers hj' hin
            · rw [mem_clockFrom_b] at hin; omega
            · rw [hxz] at hin; simp [zC, bC] at hin
          refine ⟨fun i => decide (f (.sink i) = [sC k φ.length i, pC k φ.length i]),
            fun c hc => ?_⟩
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hc
          obtain ⟨pos, hpos, hdg⟩ := hhist.2.1 j' hj' (hnob j' hj')
          have hc3 := (hφ _ hc).1
          have hlitAt : litAt φ (j', pos) = φ[j'][pos]'(by omega) := by
            simp only [litAt]
            rw [getD_eq_getElem _ _ hj', getD_eq_getElem _ _ (by omega)]
          refine ⟨φ[j'][pos]'(by omega), getElem_mem _, ?_⟩
          have hik : (φ[j'][pos]'(by omega)).1 < k := (hφ _ hc).2 _ (getElem_mem _)
          unfold Dug at hdg
          rw [hlitAt] at hdg
          have hsk := hhist.1 _ hik _ hdg
          generalize φ[j'][pos]'(by omega) = l at hsk ⊢
          obtain ⟨v, b⟩ := l
          cases b <;> simp [hsk, topC, pC, qC]
      · exfalso
        have hclock' : PileOK k φ t .clock (Function.update f a b' .clock) := by
          by_cases hac : a = .clock
          · subst hac
            rw [Function.update_self]
            rcases hrcl rfl with rfl | rfl
            · exact (hrz ⟨t, rfl⟩).elim
            · exact pileOK_pop ht hclock (hfa ▸ hshape _ hclock) hr hx trivial
          · rw [Function.update_of_ne (Ne.symm hac)]; exact hshape _ hclock
        obtain ⟨y, hy, hys, hyv⟩ := lower_card hr hm (fun j h => hrz ⟨j, h⟩) hrst
        have hyc := clock_contains ht hclock' hy
        have hyu : y ∈ (P ++ b' :: Q).flatten :=
          hu.symm.flatten.mem_iff.1 (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hclock, hyc⟩)
        exact hf y (by simp only; exact List.mem_append_left _ hyu) (by rw [hx]; exact hys)
          (by rw [hx]; exact hyv)

/-! ### The clause phase -/

private theorem length_pile0_clock :
    (pile0 k φ .clock).length = (fillers k φ.length).length + 2 * φ.length := by
  rw [pile0_clock_split (k := k) (le_refl φ.length)]
  simp only [length_append, length_clockFrom, Nat.sub_self, Nat.mul_zero, Nat.add_zero,
    length_flatMap, length_cons, length_nil]
  rw [List.map_const', List.sum_replicate, length_reverse, length_range]
  simp only [smul_eq_mul]; omega

/- When the formula has at least one clause, the initial state is in the clause phase. -/
private theorem inv_init (hm : 0 < φ.length) :
    Inv k φ ((task k φ).2.2.2, []) := by
  refine ⟨rfl, pile0 k φ, 0, hm, Perm.refl _, fun id hid => ?_, by simp, ?_⟩
  · have hlen : 1 ≤ (pile0 k φ id).length := List.length_pos_of_ne_nil (pile0_ne_nil φ id)
    refine ⟨(pile0 k φ id).length, [], ⟨hlen, le_rfl⟩, by simp, trivial, ?_, ?_⟩
    · intro i hi; subst hi; simp [pile0]
    · intro hc; subst hc
      refine ⟨rfl, ?_, ?_⟩ <;> rw [length_pile0_clock] <;> omega
  · refine ⟨fun i hi σ h => absurd ?_ h, fun j hj h => absurd ?_ h, fun j hj h => absurd ?_ h⟩
    · rw [pile0_lit]; simp
    · rw [pile0_clock_split (k := k) (Nat.zero_le _)]
      exact mem_append_left _ (mem_append_right _ (mem_clockFrom_b.2 ⟨Nat.zero_le _, hj⟩))
    · simp [pile0]

/- **Soundness of the reduction.** If `FormulaOK k φ` and `task k φ` is feasible, then `φ` is
satisfiable. -/
theorem sat_of_feasible (hφ : FormulaOK k φ) (h : FreeCellFeasible (task k φ)) : Sat φ := by
  rcases Nat.eq_zero_or_pos φ.length with hm | hm
  · exact ⟨fun _ => false, fun c hc => absurd (List.length_eq_zero_iff.1 hm ▸ hc) (by simp)⟩
  have key : ∀ s, Relation.ReflTransGen (Move (task k φ)) ((task k φ).2.2.2, []) s →
      Inv k φ s ∨ Sat φ := by
    intro s hs
    induction hs with
    | refl => exact .inl (inv_init hm)
    | tail _ hmv ih =>
      rcases ih with hi | hsat
      · exact inv_step hφ hi hmv
      · exact .inr hsat
  rcases key _ h with ⟨-, f, t, -, hperm, -⟩ | hsat
  · exfalso
    have hclock : PileId.clock ∈ ids k φ.length := by rw [mem_ids]; trivial
    have := hperm.symm.mem_iff.1 (List.mem_map_of_mem hclock)
    simp at this
  · exact hsat

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget
