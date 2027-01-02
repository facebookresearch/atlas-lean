/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Orbit

/-!
# Certificates for ORIENTAL HOUSE

A certificate gives the dimensions, the length of the walk, a list of indices
and a list of coordinate pairs. All three claimed lengths are checked. The
index list contains those lengths and is closed under predecessors, so a
scan of this list can quantify over the rows, columns and path positions.
No loop bound is obtained by expanding a binary label or coordinate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Certificate

/-- Dimensions, walk size, index supply and coordinates in order. -/
abbrev Data := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

/-- Every positive index in the list has its predecessor in the list. -/
def Closed (ix : List ℕ) : Prop := ∀ a ∈ ix, a = 0 ∨ ∃ b ∈ ix, b + 1 = a

/-- A bounded universal scan of the supplied indices. -/
def All (ix : List ℕ) (n : ℕ) (p : ℕ → Prop) := ∀ j ∈ ix, j < n → p j

/-- A bounded existential scan of the supplied indices. -/
def SomeAt (ix : List ℕ) (n : ℕ) (p : ℕ → Prop) := ∃ j ∈ ix, j < n ∧ p j

/-- Coordinates and the corresponding entry, read with defaults. -/
def point (q : List (ℕ × ℕ)) (t : ℕ) := q.getD t (0, 0)

def ink (i : OrientalHouseInstance) (p : ℕ × ℕ) := (i.2.2.getD p.1 []).getD p.2 (0, 0)

/-- A unit step in direction `d`, using ordinary natural coordinates. -/
def Move (p q : ℕ × ℕ) (d : ℕ) : Prop :=
  (d = 1 ∧ q.1 + 1 = p.1 ∧ q.2 = p.2) ∨ (d = 2 ∧ p.1 + 1 = q.1 ∧ q.2 = p.2) ∨
  (d = 3 ∧ q.1 = p.1 ∧ q.2 + 1 = p.2) ∨ (d = 4 ∧ q.1 = p.1 ∧ p.2 + 1 = q.2)

/-- Check a marked position against candidate visit boundaries and a witnessing neighbor
among the supplied indices below `n`. For the maximal-visit interpretation, `n` must be the path
length, `t < n`, and the indices must cover all positions. -/
def VisitOK (i : OrientalHouseInstance) (ix : List ℕ) (n : ℕ) (q : List (ℕ × ℕ)) (t : ℕ) :=
  let e := ink i (point q t)
  e.2 ≠ 0 → SomeAt ix n fun a => SomeAt ix n fun b =>
    a ≤ t ∧ t ≤ b ∧
    (All ix n fun j =>
      (a ≤ j ∧ j ≤ b → (ink i (point q j)).1 = e.1) ∧
      (j + 1 = a ∨ b + 1 = j → (ink i (point q j)).1 ≠ e.1)) ∧
    SomeAt ix n fun j =>
      (j + 1 = a ∧ Move (point q j) (point q a) e.2) ∨
      (b + 1 = j ∧ Move (point q b) (point q j) e.2)

/-- Check the board dimensions, arrows and endpoint coordinates. Test singleton endpoint
labels on listed cells and require coverage for each in-bounds pair of supplied indices. -/
def BoardOK (i : OrientalHouseInstance) (m w : ℕ) (ix : List ℕ) (q : List (ℕ × ℕ)) :=
  i.2.2.length = m ∧ 0 < m ∧ 0 < w ∧
  (∀ row ∈ i.2.2, row.length = w ∧ ∀ e ∈ row, e.2 ≤ 4) ∧
  i.1.1 < m ∧ i.1.2 < w ∧ i.2.1.1 < m ∧ i.2.1.2 < w ∧ i.1 ≠ i.2.1 ∧
  (∀ p ∈ q, p.1 < m ∧ p.2 < w ∧
    ((ink i p).1 = (ink i i.1).1 → p = i.1) ∧
    ((ink i p).1 = (ink i i.2.1).1 → p = i.2.1)) ∧
  All ix m fun r => All ix w fun c => ∃ p ∈ q, p.1 = r ∧ p.2 = c

/-- Check the nonempty path length and start. Test finish, uniqueness, adjacency and
visits over the supplied indices below `n`. -/
def PathOK (i : OrientalHouseInstance) (ix : List ℕ) (n : ℕ) (q : List (ℕ × ℕ)) :=
  q.length = n ∧ 0 < n ∧ point q 0 = i.1 ∧ All ix n fun t =>
    (t + 1 = n → point q t = i.2.1) ∧ VisitOK i ix n q t ∧
    All ix n fun j => (point q t = point q j → t = j) ∧
      (t + 1 = j → ∃ d ∈ [1, 2, 3, 4], Move (point q t) (point q j) d)

/-- All checks on a decoded certificate. -/
def Accept (i : OrientalHouseInstance) (c : Data) :=
  let ix := c.2.2.2.1
  let q := c.2.2.2.2
  Closed ix ∧ c.1 ∈ ix ∧ c.2.1 ∈ ix ∧ c.2.2.1 ∈ ix ∧
    BoardOK i c.1 c.2.1 ix q ∧ PathOK i ix c.2.2.1 q

variable {i : OrientalHouseInstance} {ix : List ℕ} {m w n : ℕ} {p : ℕ → Prop}
  {q : List (Cell i)}

private lemma below (h : Closed ix) (hn : n ∈ ix) {j} (hj : j < n) : j ∈ ix := by
  have le := hj.le
  clear hj
  induction le using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k _ ih =>
    obtain ⟨l, hl, e⟩ := (h _ ih).resolve_left (Nat.succ_ne_zero k)
    exact Nat.succ.inj e ▸ hl

private lemma all_iff (h : Closed ix) (hn : n ∈ ix) : All ix n p ↔ ∀ j, j < n → p j := by
  exact ⟨fun a j hj => a j (below h hn hj) hj, fun a j _ => a j⟩

private lemma some_iff (h : Closed ix) (hn : n ∈ ix) : SomeAt ix n p ↔ ∃ j, j < n ∧ p j := by
  exact ⟨fun ⟨j, _, hj, e⟩ => ⟨j, hj, e⟩, fun ⟨j, hj, e⟩ => ⟨j, below h hn hj, hj, e⟩⟩

private lemma coords_inj : Function.Injective (@coords i) := by
  exact fun _ _ e => Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))

private lemma at_pos {j} (hj : j < q.length) : point (q.map coords) j = coords q[j] := by
  rw [point, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

private lemma move_iff {x y : Cell i} {d : ℕ} :
    Move (coords x) (coords y) d ↔ MovesInDirection x y d := by
  simp only [Move, coords, MovesInDirection, Fin.ext_iff]

private lemma visits (h : Closed ix) (hn : q.length ∈ ix) :
    (∀ t, t < q.length → VisitOK i ix q.length (q.map coords) t) ↔ ArrowRule i q := by
  have same {j r} (hj : j < q.length) :
      (q[j]?).map (fun y => (entry i y).1) = some r ↔
        (ink i (point (q.map coords) j)).1 = r := by
    rw [List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq, at_pos hj]
    rfl
  have step {j k d} (hj : j < q.length) (hk : k < q.length) : StepInDirection q j k d ↔
      Move (point (q.map coords) j) (point (q.map coords) k) d := by
    simp only [StepInDirection, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk,
      Option.some.injEq, at_pos hj, at_pos hk, move_iff]
    simp
  simp only [VisitOK, some_iff h hn, all_iff h hn]
  constructor
  · intro pass t x ht hd
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp ht
    have test := pass t hlt
    rw [at_pos hlt] at test
    obtain ⟨a, ha, b, hb, hat, htb, labels, j, hj, edge⟩ := test hd
    refine ⟨a, b, hat, htb, hb, ?_, ?_, ?_, ?_⟩
    · intro k hk hl
      exact (same (lt_of_le_of_lt hl hb)).mpr ((labels k (by omega)).1 ⟨hk, hl⟩)
    · refine or_iff_not_imp_left.mpr fun hy eq => ?_
      exact (labels (a - 1) (by omega)).2 (.inl (by omega)) ((same (by omega)).mp eq)
    · by_cases hk : b + 1 < q.length
      · exact fun eq => (labels _ hk).2 (.inr rfl) ((same hk).mp eq)
      · simp [List.getElem?_eq_none (le_of_not_gt hk)]
    · rcases edge with ⟨e, m⟩ | ⟨rfl, m⟩
      · refine .inl ⟨by omega, ?_⟩
        rw [show a - 1 = j by omega]
        exact (step hj ha).mpr m
      · exact .inr ((step hb hj).mpr m)
  intro hr t ht
  rw [at_pos ht]
  intro hd
  obtain ⟨a, b, ha, hb, hl, labels, left, right, edge⟩ := hr t _ (List.getElem?_eq_getElem ht) hd
  refine ⟨a, by omega, b, hl, ha, hb, ?_, ?_⟩
  · intro j hj
    refine ⟨fun ⟨h₁, h₂⟩ => (same hj).mp (labels j h₁ h₂), fun h' eq => ?_⟩
    have he := (same hj).mpr eq
    rcases h' with rfl | rfl
    · exact (left.resolve_left (by omega)) he
    · exact right he
  · rcases edge with ⟨h₀, hstep⟩ | hstep
    · exact ⟨a - 1, by omega, .inl ⟨by omega, (step (by omega) (by omega)).mp hstep⟩⟩
    · have hj : b + 1 < q.length := by
        obtain ⟨_, _, _, eq, _⟩ := hstep
        exact (List.getElem?_eq_some_iff.mp eq).choose
      exact ⟨b + 1, hj, .inr ⟨rfl, (step hl hj).mp hstep⟩⟩

private lemma path_iff (h : Closed ix) (hn : q.length ∈ ix) (ne : q ≠ []) :
    PathOK i ix q.length (q.map coords) ↔
      coords (q.head ne) = i.1 ∧ coords (q.getLast ne) = i.2.1 ∧
      q.Nodup ∧ q.IsChain (Grid i).Adj ∧ ArrowRule i q := by
  have hl := List.length_pos_iff.mpr ne
  simp only [PathOK, List.length_map, all_iff h hn, List.head_eq_getElem,
    List.getLast_eq_getElem, at_pos hl]
  constructor
  · rintro ⟨-, -, start, check⟩
    refine ⟨start, ?_, ?_, ?_, (visits h hn).mp (fun t ht => (check t ht).2.1)⟩
    · rw [← at_pos (by omega : q.length - 1 < q.length)]
      exact (check _ (by omega)).1 (by omega)
    · rw [List.nodup_iff_injective_getElem]
      intro a b he
      apply Fin.ext
      apply ((check _ a.isLt).2.2 _ b.isLt).1
      rw [at_pos a.isLt, at_pos b.isLt]
      exact congrArg coords he
    · rw [List.isChain_iff_getElem]
      intro a ha
      obtain ⟨d, -, he⟩ := ((check a (by omega)).2.2 _ ha).2 rfl
      rw [at_pos (by omega : a < q.length), at_pos ha, move_iff] at he
      exact (grid_adj_iff _ _).mpr ⟨d, he⟩
  rintro ⟨start, stop, nd, chain, rule⟩
  refine ⟨trivial, hl, start, fun t ht => ⟨?_, (visits h hn).mpr rule _ ht, fun j hj => ?_⟩⟩
  · intro e
    rw [at_pos ht]
    simpa only [show q.length - 1 = t by omega] using stop
  rw [at_pos ht, at_pos hj]
  refine ⟨fun e => nd.getElem_inj_iff.mp (coords_inj e), ?_⟩
  rintro rfl
  obtain ⟨d, hd⟩ := (grid_adj_iff _ _).mp (List.isChain_iff_getElem.mp chain t hj)
  refine ⟨d, ?_, move_iff.mpr hd⟩
  have := hd.bounds
  simp only [List.mem_cons, List.not_mem_nil]
  omega

private lemma board_iff (h : Closed ix) (hm : m ∈ ix) (hw : w ∈ ix) :
    BoardOK i m w ix (q.map coords) ↔
      rows i = m ∧ cols i = w ∧ WellFormed i ∧ ∀ x, x ∈ q := by
  simp only [BoardOK, all_iff h hm, all_iff h hw]
  constructor
  · rintro ⟨rfl, hr, hc, shape, sr, sc, zr, zc, ne, unique, cover⟩
    have he : cols i = w := by
      unfold cols
      have hh : i.2.2.headD [] ∈ i.2.2 := by
        generalize i.2.2 = rs at hr ⊢
        cases rs <;> simp_all only [List.length_nil, lt_self_iff_false, List.headD_cons,
          List.mem_cons, true_or]
      exact (shape _ hh).1
    have all (x : Cell i) : x ∈ q := by
      obtain ⟨p, hp, hx, hy⟩ := cover x.1 x.1.isLt x.2 (lt_of_lt_of_eq x.2.isLt he)
      obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hp
      have e : y = x := coords_inj (Prod.ext hx hy)
      exact e ▸ hy'
    refine ⟨rfl, he, ?_, all⟩
    unfold WellFormed
    rw [he]
    refine ⟨hr, hc, fun row hrow => (shape row hrow).1, fun row hrow => (shape row hrow).2,
      sr, sc, zr, zc, ne, ?_⟩
    intro x y e
    obtain ⟨-, -, a, b⟩ := unique (coords y) (List.mem_map_of_mem (all y))
    change (ink i (coords x)).1 = (ink i (coords y)).1 at e
    exact ⟨fun hx => a (e.symm.trans (congrArg (fun p => (ink i p).1) hx)),
      fun hx => b (e.symm.trans (congrArg (fun p => (ink i p).1) hx))⟩
  rintro ⟨rfl, rfl, ⟨hr, hc, shape, valid, sr, sc, zr, zc, ne, unique⟩, all⟩
  refine ⟨rfl, hr, hc, fun row hrow => ⟨shape row hrow, valid row hrow⟩, sr, sc, zr, zc,
    ne, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨x.1.isLt, x.2.isLt,
      fun e => (unique (⟨_, sr⟩, ⟨_, sc⟩) x e.symm).1 rfl,
      fun e => (unique (⟨_, zr⟩, ⟨_, zc⟩) x e.symm).2 rfl⟩
  · intro a ha b hb
    exact ⟨(a, b), List.mem_map_of_mem (f := coords) (all (⟨a, ha⟩, ⟨b, hb⟩)), rfl, rfl⟩

/-- A passing coordinate sequence gives a solution of the well-formed board. -/
theorem sound {c : Data} (h : Accept i c) : WellFormed i ∧ OrientalHouseFeasible i := by
  obtain ⟨m, w, n, ix, ps⟩ := c
  obtain ⟨cl, hm, hw, hn, board, path⟩ := h
  change BoardOK i m w ix ps at board
  change PathOK i ix n ps at path
  have shape := board.2.2.2.1
  have bounds := board.2.2.2.2.2.2.2.2.2.1
  have width : cols i = w := by
    unfold cols
    apply fun h => (shape (i.2.2.headD []) h).1
    have hne : i.2.2 ≠ [] := List.ne_nil_of_length_pos (board.1.symm ▸ board.2.1)
    generalize i.2.2 = rs at hne ⊢
    cases rs <;> simp_all only [ne_eq, not_true_eq_false, List.headD_cons, List.mem_cons, true_or]
  let q : List (Cell i) := ps.attach.map fun p =>
    (⟨p.val.1, lt_of_lt_of_eq (bounds _ p.property).1 board.1.symm⟩,
      ⟨p.val.2, lt_of_lt_of_eq (bounds _ p.property).2.1 width.symm⟩)
  have eq : q.map coords = ps := by
    unfold q
    rw [List.map_map]
    exact (List.attach_map_val (l := ps) (f := id)).trans (List.map_id _)
  rw [← eq] at board path
  have en : q.length = n := by simpa using path.1
  have hne : q ≠ [] := List.ne_nil_of_length_pos (en.symm ▸ path.2.1)
  obtain ⟨-, -, wf, all⟩ := (board_iff cl hm hw).mp board
  subst n
  obtain ⟨hs, hz, nd, chain, rule⟩ := (path_iff cl hn hne).mp path
  refine ⟨wf, _, _, hs, hz, SimpleGraph.Walk.ofSupport q hne chain, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support,
      SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
    exact ⟨nd, all⟩
  · rwa [SimpleGraph.Walk.support_ofSupport]

/-- Write the dimensions, indices through `k`, and ordered coordinates. -/
def ofPath (q : List (Cell i)) (k : ℕ) : Data :=
  (rows i, cols i, q.length, List.range (k + 1), q.map coords)

/-- On a well-formed board the support of a solution passes the verifier when `k`
bounds the height, width and support length. -/
theorem complete (hw : WellFormed i) {s z : Cell i} (hs : coords s = i.1) (hz : coords z = i.2.1)
    (u : (Grid i).Walk s z) (hu : u.IsHamiltonian) (ha : ArrowRule i u.support)
    {k : ℕ} (hr : rows i ≤ k) (hc : cols i ≤ k) (hn : u.support.length ≤ k) :
    Accept i (ofPath u.support k) := by
  have cl : Closed (List.range (k + 1)) := by
    intro a h
    rw [List.mem_range] at h
    by_cases hz : a = 0
    · exact .inl hz
    exact .inr ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩
  have member (j) (h : j ≤ k) := List.mem_range.mpr (Nat.lt_succ_of_le h)
  refine ⟨cl, member _ hr, member _ hc, member _ hn, ?_, ?_⟩
  · exact (board_iff cl (member _ hr) (member _ hc)).mpr ⟨rfl, rfl, hw, hu.mem_support⟩
  · apply (path_iff cl (member _ hn) u.support_ne_nil).mpr
    exact ⟨by rwa [u.head_support], by rwa [u.getLast_support], hu.isPath.support_nodup,
      u.isChain_adj_support, ha⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Certificate
