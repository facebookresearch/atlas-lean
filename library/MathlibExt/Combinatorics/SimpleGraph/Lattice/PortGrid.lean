/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortRows
public import Mathlib.Data.List.GetD

/-!
# Realizing port rows as a rectangular lattice labeling

The four ports of a cell are read in the order south, west, north, east. The north
port of one row is the south port of the next, and similarly in the horizontal
direction. At unmarked sites two incidences with the same label are allowed, or none.
-/

@[expose] public section

namespace StatMech.Lattice

variable {α : Type*} {I : Site 2 → List α → Prop}

/-- Local incidence rule for an ordered grid cell, with unused ports omitted. -/
def PortCell (I : Site 2 → List α → Prop) (x : Option (Site 2)) (s w n e : Option α) : Prop :=
  let t := [s, w, n, e].filterMap id
  match x with
  | some y => I y t
  | none => t = [] ∨ ∃ a, t = [a, a]

/-- An assignment of labels to the edges of the nonnegative quadrant, and a partial
labeling of its vertices by sites of the original lattice. The arguments are the
column and row. `west i j` and `south i j` denote the two incoming edges at `(i,j)`. -/
structure PortGrid (α : Type*) where
  west : ℕ → ℕ → Option α
  south : ℕ → ℕ → Option α
  mark : ℕ → ℕ → Option (Site 2)

/-- A labeling in a rectangle of width `b.length` and height at most `h`, with
bottom ports `b`. The marked cells are in bijection with `S`. -/
structure PortGrid.Valid (g : PortGrid α) (I : Site 2 → List α → Prop) (S : Finset (Site 2))
    (b : List (Option α)) (h : ℕ) : Prop where
  left : ∀ j, g.west 0 j = none
  bottom : ∀ i, g.south i 0 = b.getD i none
  outside : ∀ i j, b.length ≤ i ∨ h ≤ j →
    g.west i j = none ∧ g.south i j = none ∧ g.mark i j = none
  cell : ∀ i j, PortCell I (g.mark i j) (g.south i j) (g.west i j)
    (g.south i (j + 1)) (g.west (i + 1) j)
  labels : ∀ x, x ∈ S ↔ ∃ i j, g.mark i j = some x
  unique : ∀ i j k l x, g.mark i j = some x → g.mark k l = some x → i = k ∧ j = l

private def Band (I : Site 2 → List α → Prop) (x : Option (Site 2))
    (b t : List (Option α)) : Prop :=
  b.length = t.length ∧ ∃ (e : ℕ → Option α) (k : ℕ), e 0 = none ∧
    (∀ i, b.length ≤ i → e i = none ∧ (i = k → x = none)) ∧
    ∀ i, PortCell I (if i = k then x else none) (b.getD i none) (e i)
      (t.getD i none) (e (i + 1))

private lemma straight (a : Option α) : PortCell I none a none a none := by
  cases a with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a, rfl⟩

private lemma band_prefix {x : Option (Site 2)} {b t : List (Option α)} (l : List (Option α))
    (p : Band I x b t) : Band I x (l ++ b) (l ++ t) := by
  induction l with
  | nil => exact p
  | cons a l ih =>
    obtain ⟨hl, e, k, he, hb, hc⟩ := ih
    rw [List.cons_append, List.cons_append]
    refine ⟨congrArg Nat.succ hl, (fun | 0 => none | i + 1 => e i), k + 1, rfl, ?_, ?_⟩
    · rintro (_ | i) hi
      · simp at hi
      · exact ⟨(hb i (Nat.le_of_succ_le_succ hi)).1,
          fun h => (hb i (Nat.le_of_succ_le_succ hi)).2 (Nat.succ.inj h)⟩
    · rintro (_ | i)
      · simpa [he] using (straight (I := I) a)
      · simpa using hc i

private lemma band_swap (a b : Option α) (hg : a = none ∨ b = none) (r : List (Option α)) :
    Band I none (a :: b :: r) (b :: a :: r) := by
  let e := fun i : ℕ => if i = 1 then a.or b else none
  refine ⟨rfl, e, 0, rfl, ?_, ?_⟩
  · intro i hi
    have hn : i ≠ 1 := by simp only [List.length_cons] at hi; omega
    simp [e, hn]
  · rintro (_ | _ | i)
    · rcases hg with rfl | rfl <;> first | cases a | cases b
      all_goals simp [PortCell, e]
    · rcases hg with rfl | rfl <;> first | cases a | cases b
      all_goals simp [PortCell, e]
    · simpa [e] using (straight (I := I) (r.getD i none))

private lemma band_pair (a : α) (r : List (Option α)) (c : Bool) :
    Band I none ((if c then [some a, some a] else [none, none]) ++ r)
      ((if c then [none, none] else [some a, some a]) ++ r) := by
  let e := fun i : ℕ => if i = 1 then some a else none
  refine ⟨by cases c <;> rfl, e, 0, rfl, ?_, ?_⟩
  · intro i hi
    have hn : i ≠ 1 := by cases c <;> simp at hi <;> omega
    simp [e, hn]
  · rintro (_ | _ | i)
    · cases c <;> exact .inr ⟨a, rfl⟩
    · cases c <;> exact .inr ⟨a, rfl⟩
    · cases c <;> simpa [e] using (straight (I := I) (r.getD i none))

private lemma band_site {x : Site 2} {a b c d : Option α} (r : List (Option α))
    (hi : I x ([a, b, c, d].filterMap id)) :
    Band I (some x) (none :: a :: none :: r) (b :: c :: d :: r) := by
  let e := fun i : ℕ => if i = 1 then b else if i = 2 then d else none
  refine ⟨rfl, e, 1, rfl, ?_, ?_⟩
  · intro i hi
    have hn : 2 < i := by simp only [List.length_cons] at hi; omega
    simp [e, show i ≠ 1 by omega, show i ≠ 2 by omega]
  · rintro (_ | _ | _ | i)
    · cases b <;> simp [e, PortCell]
    · exact hi
    · cases d <;> simp [e, PortCell]
    · simpa [e] using (straight (I := I) (r.getD i none))

private def prepend (g : PortGrid α) (b : List (Option α)) (e : ℕ → Option α) (k : ℕ)
    (x : Option (Site 2)) : PortGrid α where
  west i | 0 => e i | j + 1 => g.west i j
  south i | 0 => b.getD i none | j + 1 => g.south i j
  mark i | 0 => if i = k then x else none | j + 1 => g.mark i j

private lemma extend {S T : Finset (Site 2)} {b t : List (Option α)} {h : ℕ}
    {x : Option (Site 2)} (row : Band I x b t)
    (sites : ∀ z, z ∈ T ↔ x = some z ∨ z ∈ S) (hx : ∀ z ∈ S, x ≠ some z)
    (next : ∃ g, PortGrid.Valid g I S t h) : ∃ g, PortGrid.Valid g I T b (h + 1) := by
  obtain ⟨g, hg⟩ := next
  obtain ⟨hl, e, k, he, hb, hc⟩ := row
  have fresh (i j : ℕ) (z : Site 2) (hz : g.mark i j = some z) : x ≠ some z :=
    hx z ((hg.labels z).mpr ⟨i, j, hz⟩)
  refine ⟨prepend g b e k x, ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rintro (_ | j)
    · exact he
    · exact hg.left j
  · rintro i (_ | j) hbound
    · have hi : b.length ≤ i := hbound.resolve_right (by omega)
      refine ⟨(hb i hi).1, List.getD_eq_default b none hi, ?_⟩
      exact ite_eq_right_iff.mpr (hb i hi).2
    · exact hg.outside i j (by omega)
  · rintro i (_ | j)
    · simpa [prepend, hg.bottom] using hc i
    · exact hg.cell i j
  · intro z
    rw [sites, hg.labels]
    constructor
    · rintro (hz | ⟨i, j, hz⟩)
      · exact ⟨k, 0, by simp [prepend, hz]⟩
      · exact ⟨i, j + 1, hz⟩
    · rintro ⟨i, _ | j, hz⟩
      · by_cases hi : i = k
        · exact .inl (by simpa [prepend, hi] using hz)
        · simp [prepend, hi] at hz
      · exact .inr ⟨i, j, hz⟩
  · have hzero (i : ℕ) (z : Site 2) :
        (prepend g b e k x).mark i 0 = some z → i = k ∧ x = some z := by simp [prepend]
    rintro i (_ | j) l (_ | m) z h₁ h₂
    · exact ⟨(hzero i z h₁).1.trans (hzero l z h₂).1.symm, rfl⟩
    · exact (fresh l m z h₂ (hzero i z h₁).2).elim
    · exact (fresh i j z h₁ (hzero l z h₂).2).elim
    · obtain ⟨a, c⟩ := hg.unique i j l m z h₁ h₂
      exact ⟨a, congrArg Nat.succ c⟩

/-- Every row routing gives a rectangular labeling with matching ports on neighboring cells. -/
theorem PortRows.realize {S : Finset (Site 2)} {b : List (Option α)} {h : ℕ}
    (p : PortRows I S b h) : ∃ g, PortGrid.Valid g I S b h := by
  induction p with
  | empty w h =>
    refine ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, fun _ => rfl, ?_,
      fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => .inl rfl, by simp, by simp⟩
    intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_getD_replicate_default_eq]
  | slack hle _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨g, { hg with outside := fun i j h => hg.outside i j (by omega) }⟩
  | swap l r a b hg _ ih =>
    exact extend (band_prefix l (band_swap a b hg r)) (by simp) (by simp) ih
  | cap l r a _ ih =>
    exact extend (band_prefix l (band_pair a r true)) (by simp) (by simp) ih
  | cup a _ ih => exact extend (band_pair a _ false) (by simp) (by simp) ih
  | site l r a b c d hx hi _ ih =>
    apply extend (band_prefix l (band_site r hi)) _ _ ih
    · simp [eq_comm]
    · intro z hz he
      exact hx (Option.some.inj he ▸ hz)

/-- A finite edge labeling of the square lattice can be redrawn with width linear
and height quadratic in the number of marked sites, preserving their incident labels.
Each used unmarked site must carry just two copies of one label. The new unmarked
sites obey the same rule; a label need not form a connected subgraph. -/
theorem exists_portGrid {C : Dart → Option α} {M : Finset (Site 2)}
    (U : Finset (Site 2)) (hM : M ⊆ U) (hC : ∀ e : Dart, C e.rev = C e)
    (hs : ∀ e : Dart, C e ≠ none → e.tail ∈ U)
    (hu : ∀ x ∉ M, ∀ a t, IncidentPorts C x (a :: t) → t = [a]) :
    let w := 6 * M.card + 4
    ∃ g, PortGrid.Valid g (IncidentPorts C) M (List.replicate w none)
      ((5 * w + 4) * (6 * M.card)) := by
  let w := 6 * M.card + 4
  have p := portPlan_of_lattice U hM hC hs hu
  simpa [w] using (p.rows w (by simp [w])).realize

end StatMech.Lattice
