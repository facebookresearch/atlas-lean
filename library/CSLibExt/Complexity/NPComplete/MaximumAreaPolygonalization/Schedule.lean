/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Positions

/-!
# Schedule of clause disks

Inside a cell the disk permutations consist of fourteen triples,
twenty-eight transpositions and a fixed point. At a seam there are
two transpositions between neighboring cells. The west and east pins
are fixed points. Transport these actions to the selected switches
and identify every orbit by its literals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Schedule

open Positions Clauses Equiv Equiv.Perm

/-- Counterclockwise successor among the internal occurrences. Each
block of seven entries has a triple and two pairs. -/
def turn (i : Fin 99) : Fin 99 :=
  [ 2, 0, 1, 4, 3, 6, 5, 9, 7, 8, 11, 10, 13, 12,
    15, 16, 14, 18, 17, 20, 19, 23, 21, 22, 25, 24, 27, 26,
    29, 30, 28, 32, 31, 34, 33, 36, 37, 35, 39, 38, 41, 40,
    44, 42, 43, 46, 45, 48, 47, 50, 51, 49, 53, 52, 55, 54,
    58, 56, 57, 60, 59, 62, 61, 65, 63, 64, 67, 66, 69, 68,
    71, 72, 70, 74, 73, 76, 75, 79, 77, 78, 81, 80, 83, 82,
    86, 84, 85, 88, 87, 90, 89, 93, 91, 92, 95, 94, 97, 96,
    98 ].getD i 0

/-- Occurrences of each internal clause in literal order. -/
def groups : List (List (Fin 99)) :=
  [ [0, 1, 2], [3, 4], [5, 6], [7, 8, 9], [10, 11], [12, 13],
    [14, 15, 16], [17, 18], [19, 20], [21, 22, 23], [24, 25], [26, 27],
    [28, 29, 30], [31, 32], [33, 34], [35, 36, 37], [38, 39], [40, 41],
    [42, 43, 44], [45, 46], [47, 48], [49, 50, 51], [52, 53], [54, 55],
    [56, 57, 58], [59, 60], [61, 62], [63, 64, 65], [66, 67], [68, 69],
    [70, 71, 72], [73, 74], [75, 76], [77, 78, 79], [80, 81], [82, 83],
    [84, 85, 86], [87, 88], [89, 90], [91, 92, 93], [94, 95], [96, 97],
    [98] ]

/-- Three visits starting at the given occurrence, possibly with repetition. -/
def tour {α : Type} (f : α → α) (x : α) : List α := [x, f x, f (f x)]

private theorem turns : ∀ i, turn (turn i) = i ∨ turn (turn (turn i)) = i := by
  decide +kernel

private theorem groups_cover : groups.flatten = List.finRange 99 := by decide +kernel

private theorem visits : ∀ d ∈ groups,
    (∀ i ∈ d, i ∈ tour turn (d.headD 0)) ∧ (∀ i ∈ tour turn (d.headD 0), i ∈ d) := by
  decide +kernel

/-- A local incidence or one end of a seam clause indexed by the
sign on its east or south variable. -/
inductive Slot
  | body (i : Fin 99)
  | west (t : Bool)
  | east (t : Bool)
  | north (t : Bool)
  | south (t : Bool)
  deriving DecidableEq

open Slot

/-- Slots use the occurrence numbering of the switch table. -/
def code : Slot → Fin 107
  | body i => ⟨i, by omega⟩
  | west t => if t then 100 else 99
  | east t => if t then 102 else 101
  | north t => if t then 103 else 104
  | south t => if t then 105 else 106

/-- Inverse of the occurrence numbering. -/
def decode (i : Fin 107) : Slot :=
  if h : i.val < 99 then body ⟨i, h⟩ else
  if i.val < 101 then west (i.val == 100) else
  if i.val < 103 then east (i.val == 102) else
  if i.val < 105 then north (i.val == 103) else south (i.val == 105)

/-- Every occurrence has exactly one slot. -/
def numbering : Slot ≃ Fin 107 where
  toFun := code
  invFun := decode
  left_inv := by
    rintro (i | t | t | t | t)
    · simp [decode, code, i.isLt]
    all_goals cases t <;> rfl
  right_inv := by intro i; revert i; decide +kernel

private theorem signed (live neg : Bool) :
    (groups.map fun d => d.map fun i => literal (seat live neg (code (body i)))) =
      localList live neg := by
  cases live <;> cases neg <;> decide +kernel

private theorem ends (live neg t : Bool) :
    literal (seat live neg (code (west t))) = (.w, !t) ∧
    literal (seat live neg (code (east t))) = (.e, t) ∧
    literal (seat live neg (code (north t))) = (.n, !t) ∧
    literal (seat live neg (code (south t))) = (.s, t) := by
  cases live <;> cases neg <;> cases t <;> decide +kernel

variable {m k : ℕ} (b : List Bool)

/-- A cell with an occurrence slot, before the boundary restrictions. -/
abbrev Entry (m k : ℕ) := Box m k × Slot

/-- The boundary rule for slots. -/
def Used : Entry m k → Prop
  | (_, body _) => True
  | ((_, j), west t) => j.val ≠ 0 ∨ t = true
  | ((_, j), east t) => j.val + 1 < k ∨ t = true
  | ((i, _), north _) => i.val ≠ 0
  | ((i, _), south _) => i.val + 1 < m

/-- Advance at the local clause or exchange the two ends of a seam,
fixing slots facing outwards. -/
def step : Entry m k → Entry m k
  | (u, body i) => (u, body (turn i))
  | ((i, j), west t) => if h : j.val ≠ 0 then
      ((i, ⟨j.val - 1, by omega⟩), east t) else ((i, j), west t)
  | ((i, j), east t) => if h : j.val + 1 < k then
      ((i, ⟨j.val + 1, h⟩), west t) else ((i, j), east t)
  | ((i, j), north t) => if h : i.val ≠ 0 then
      ((⟨i.val - 1, by omega⟩, j), south t) else ((i, j), north t)
  | ((i, j), south t) => if h : i.val + 1 < m then
      ((⟨i.val + 1, h⟩, j), north t) else ((i, j), south t)

/-- Each step preserves the set of occurrences used in the rectangle. -/
theorem used_step (a : Entry m k) (h : Used a) : Used (step a) := by
  rcases a with ⟨⟨i, j⟩, l | t | t | t | t⟩
  · trivial
  all_goals
    simp only [step]; split
    · simp only [Used]; omega
    · exact h

/-- Each step closes up after two or three applications. -/
theorem period (a : Entry m k) : step (step a) = a ∨ step (step (step a)) = a := by
  rcases a with ⟨⟨i, j⟩, l | t | t | t | t⟩
  · simpa only [step, Prod.mk.injEq, true_and, Slot.body.injEq] using turns l
  all_goals
    left
    simp only [step]
    split_ifs <;> simp only <;> split_ifs <;>
      simp [Fin.ext_iff] <;> omega

/-- An occurrence that survives the boundary rule. -/
abbrev Occ (m k : ℕ) := {a : Entry m k // Used a}

/-- Successor on the surviving occurrences. -/
def move (a : Occ m k) : Occ m k := ⟨step a, used_step _ a.property⟩

private theorem move_period (a : Occ m k) : move (move a) = a ∨ move (move (move a)) = a := by
  simpa only [Subtype.ext_iff, move] using period a.val

/-- The permutation defined by the clause steps. -/
def action : Perm (Occ m k) where
  toFun := move
  invFun a := move (move (move (move (move a))))
  left_inv a := by
    dsimp only
    rcases move_period a with h | h
    · rw [h, h, h]
    · rw [h, h]
  right_inv a := by
    dsimp only
    rcases move_period a with h | h
    · rw [h, h, h]
    · rw [h, h]

/-- The physical switch selected for an entry. -/
def atEntry (x : Entry m k) := select b x.1 (code x.2)

/-- At a selected switch, activity is equivalent to the slot boundary rule. -/
theorem atEntry_iff (x : Entry m k) : active b (atEntry b x) ↔ Used x := by
  rw [atEntry, active_select]
  rcases x with ⟨⟨i, j⟩, l | t | t | t | t⟩
  · simp [Used, code, enabled, l.isLt]
  all_goals cases t <;> simp [Used, code, enabled, Layout.mode]

/-- The surviving occurrences enumerate the live positions without repetition. -/
noncomputable def seatEquiv : Occ m k ≃ {x : Index m k // active b x} :=
  Equiv.ofBijective (fun a => ⟨atEntry b a, (atEntry_iff b _).mpr a.property⟩) (by
    constructor
    · intro a a' h
      obtain ⟨h₁, h₂⟩ := select_inj (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext h₁ (numbering.injective h₂))
    · rintro ⟨x, hx⟩
      have ha := hx
      rw [active, decide_eq_true_eq] at hx
      obtain ⟨i, _, hi⟩ := hx
      let a : Entry m k := (x.1, numbering.symm i)
      have he : atEntry b a = x := by
        change select b x.1 (numbering (numbering.symm i)) = x
        rwa [numbering.apply_symm_apply]
      exact ⟨⟨a, (atEntry_iff b _).mp (by rw [he]; exact ha)⟩, Subtype.ext he⟩)

/-- The clause permutation transported to the active switches. -/
noncomputable def disks : Perm {x : Index m k // active b x} :=
  ((seatEquiv b).symm.trans action).trans (seatEquiv b)

/-- The action at a live switch advances by its occurrence step. -/
theorem disks_apply (a : Occ m k) :
    disks b (seatEquiv b a) = seatEquiv b (move a) := by
  simp [disks]
  rfl

private theorem orbit (a : Occ m k) (y : {x : Index m k // active b x}) :
    (disks b).SameCycle (seatEquiv b a) y ↔ y ∈ (tour move a).map (seatEquiv b) := by
  simp only [tour, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h | h <;> rw [h, disks_apply]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      rcases move_period a with he | he
      · exact Or.inr (Or.inl (by rw [he]))
      · exact Or.inl (by rw [he])
  · rintro (rfl | rfl | rfl)
    · exact .refl _ _
    · rw [← disks_apply, sameCycle_apply_right]
    · rw [← disks_apply, ← disks_apply, sameCycle_apply_right, sameCycle_apply_right]

private def lit (x : Entry m k) := label (atEntry b x)

private theorem reads (a : Occ m k) (l : Clause Clauses.Name) :
    Reads (disks b) label (seatEquiv b a) l ↔
      ∀ x, x ∈ l ↔ x ∈ (tour step a.val).map (lit b) := by
  simp only [Reads, orbit, tour, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, or_and_right, exists_or, exists_eq_left]
  simp only [eq_comm]
  rfl

private def localSign (u : Box m k) (i : Fin 99) : Bit × Bool :=
  literal (atEntry b (u, body i)).2

private theorem local_eq (u : Box m k) :
    localAt k b u.1 u.2 = groups.map fun d => d.map (localSign b u) :=
  (signed ((Layout.mode m k b u.1 u.2).pos || (Layout.mode m k b u.1 u.2).neg)
    (Layout.mode m k b u.1 u.2).neg).symm

private def internal (u : Box m k) (i : Fin 99) : Occ m k := ⟨(u, body i), trivial⟩

private theorem local_reads (u : Box m k) {d : List (Fin 99)} (hd : d ∈ groups)
    {i : Fin 99} (hi : i ∈ d) :
    Reads (disks b) label (seatEquiv b (internal u i))
      (lift u.1 u.2 (d.map (localSign b u))) := by
  have he : (disks b).SameCycle (seatEquiv b (internal u (d.headD 0)))
      (seatEquiv b (internal u i)) := by
    apply (orbit b _ _).mpr
    exact List.mem_map_of_mem (show internal u i ∈ _ from
      List.mem_map_of_mem (f := internal u) ((visits d hd).1 _ hi))
  have ht : Reads (disks b) label (seatEquiv b (internal u (d.headD 0)))
      (lift u.1 u.2 (d.map (localSign b u))) := by
    rw [reads]
    intro x
    let f := fun i => lit b (u, body i)
    rw [lift, List.map_map]
    change x ∈ d.map f ↔ x ∈ (tour turn (d.headD 0)).map f
    constructor
    · exact fun hx => List.map_subset f (fun {_} h => (visits d hd).1 _ h) hx
    · exact fun hx => List.map_subset f (fun {_} h => (visits d hd).2 _ h) hx
  intro x
  rw [ht]
  exact exists_congr fun y => and_congr_left' ⟨he.symm.trans, he.trans⟩

private theorem sides (u : Box m k) (t : Bool) :
    lit b (u, west t) = ((u.1.val, u.2.val, Bit.w), !t) ∧
    lit b (u, east t) = ((u.1.val, u.2.val, Bit.e), t) ∧
    lit b (u, north t) = ((u.1.val, u.2.val, Bit.n), !t) ∧
    lit b (u, south t) = ((u.1.val, u.2.val, Bit.s), t) := by
  let a := Layout.mode m k b u.1 u.2
  let f := fun p : Bit × Bool => (((u.1, u.2, p.1) : Clauses.Name), p.2)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ends (a.pos || a.neg) a.neg t
  exact ⟨congrArg f h₁, congrArg f h₂, congrArg f h₃, congrArg f h₄⟩

private abbrev readAt (a : Entry m k) (h : Used a) (l : Clause Clauses.Name) :=
  Reads (disks b) label (seatEquiv b ⟨a, h⟩) l

private theorem pin_read {a : Entry m k} (ha : Used a) (h : step a = a) :
    readAt b a ha [lit b a] := by
  simp [readAt, reads, tour, h]

private theorem link_read {a c : Entry m k} (ha : Used a) (hc : Used c)
    (h : step a = c) (h' : step c = a) :
    readAt b a ha [lit b a, lit b c] ∧ readAt b c hc [lit b a, lit b c] := by
  have h₁ : tour step a = [a, c, a] := by rw [tour, h, h']
  have h₂ : tour step c = [c, a, c] := by rw [tour, h', h]
  simp [readAt, reads, h₁, h₂]
  grind

private theorem left_read (i : Fin m) (j : Fin k) (hj : j.val = 0) :
    readAt b ((i, j), west true) (.inr rfl) [((i, 0, .w), false)] := by
  have h := pin_read b (a := ((i, j), west true)) (.inr rfl) (by simp [step, hj])
  simpa only [(sides b _ _).1, hj, Bool.not_true] using h

private theorem right_read (i : Fin m) (j : Fin k) (hj : j.val + 1 = k) :
    readAt b ((i, j), east true) (.inr rfl) [((i, j, .e), true)] := by
  have h := pin_read b (a := ((i, j), east true)) (.inr rfl) (by simp [step, hj])
  simpa only [(sides b _ _).2.1] using h

private theorem hor (i : Fin m) (j j' : Fin k) (hj : j.val + 1 = j'.val) (t : Bool) :
    let l := link (i, j, .e) (i, j', .w) t
    readAt b ((i, j), east t) (.inl (by omega)) l ∧
      readAt b ((i, j'), west t) (.inl (by omega)) l := by
  have h := link_read b (a := ((i, j), east t)) (c := ((i, j'), west t))
    (.inl (by omega)) (.inl (by omega))
    (by simp [step, hj])
    (by simp [step, ← hj])
  simpa only [link, (sides b _ _).1, (sides b _ _).2.1] using h

private theorem ver (i i' : Fin m) (j : Fin k) (hi : i.val + 1 = i'.val) (t : Bool) :
    let l := link (i, j, .s) (i', j, .n) t
    readAt b ((i, j), south t) (by simpa only [Used, hi] using i'.isLt) l ∧
      readAt b ((i', j), north t) (by simp only [Used]; omega) l := by
  have h := link_read b (a := ((i, j), south t)) (c := ((i', j), north t))
    (by simp only [Used]; omega) (by simp only [Used]; omega)
    (by simp [step, hi])
    (by simp [step, ← hi])
  simpa only [link, (sides b _ _).2.2.1, (sides b _ _).2.2.2] using h

private theorem every_occ (a : Occ m k) :
    ∃ l, Sheet m k b l ∧ Reads (disks b) label (seatEquiv b a) l := by
  rcases a with ⟨⟨⟨i, j⟩, l | t | t | t | t⟩, h⟩
  · have hl : l ∈ groups.flatten := by rw [groups_cover]; simp
    obtain ⟨d, hd, hl⟩ := List.mem_flatten.mp hl
    refine ⟨_, .body i j i.isLt j.isLt (d.map (localSign b (i, j))) ?_,
      local_reads b (i, j) hd hl⟩
    rw [local_eq b (i, j)]
    exact List.mem_map_of_mem hd
  · change j.val ≠ 0 ∨ t = true at h
    by_cases hj : j.val = 0
    · obtain rfl := h.resolve_left (not_not.mpr hj)
      exact ⟨_, .west i i.isLt, left_read b i j hj⟩
    let j' : Fin k := ⟨j.val - 1, by omega⟩
    have h' : j'.val + 1 = j.val := by simp [j']; omega
    refine ⟨_, .horizontal i j' i.isLt (by omega) t, ?_⟩
    rw [h']
    exact (hor b i j' j h' t).2
  · change j.val + 1 < k ∨ t = true at h
    by_cases hj : j.val + 1 < k
    · exact ⟨_, .horizontal i j i.isLt hj t, (hor b i j ⟨_, hj⟩ rfl t).1⟩
    obtain rfl := h.resolve_left hj
    exact ⟨_, .east i j i.isLt (by omega), right_read b i j (by omega)⟩
  · change i.val ≠ 0 at h
    let i' : Fin m := ⟨i.val - 1, by omega⟩
    have h' : i'.val + 1 = i.val := by simp [i']; omega
    refine ⟨_, .vertical i' j (by omega) j.isLt t, ?_⟩
    rw [h']
    exact (ver b i' i j h' t).2
  · exact ⟨_, .vertical i j h j.isLt t, (ver b i ⟨_, h⟩ j rfl t).1⟩

/-- At positive width these rotations label exactly the clauses
of the rectangle, and each step on a variable flips its sign. -/
theorem labels (hk : 0 < k) :
    Labels m k b (@Positions.next m k) (disks b) label where
  bounds x := ⟨x.1.1.isLt, x.1.2.isLt⟩
  orbit := cycle_iff
  step := alternate
  clause y := by
    obtain ⟨a, rfl⟩ := (seatEquiv b).surjective y
    exact every_occ b a
  cover l hl := by
    cases hl with
    | body i j hi hj l h =>
      let u : Box m k := (⟨i, hi⟩, ⟨j, hj⟩)
      change l ∈ localAt k b u.1 u.2 at h
      rw [local_eq b u] at h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact ⟨_, local_reads b u hd ((visits d hd).2 _ List.mem_cons_self)⟩
    | west i hi => exact ⟨_, left_read b ⟨_, hi⟩ ⟨_, hk⟩ rfl⟩
    | east i j hi hj => exact ⟨_, right_read b ⟨_, hi⟩ ⟨j, by omega⟩ hj⟩
    | horizontal i j hi hj t =>
      exact ⟨_, (hor b ⟨_, hi⟩ ⟨j, by omega⟩ ⟨_, hj⟩ rfl t).1⟩
    | vertical i j hi hj t =>
      exact ⟨_, (ver b ⟨i, by omega⟩ ⟨_, hi⟩ ⟨_, hj⟩ rfl t).1⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Schedule
