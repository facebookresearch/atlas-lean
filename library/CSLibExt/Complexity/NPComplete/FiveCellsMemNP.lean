/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FiveCellsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# FIVE CELLS belongs to NP

A certificate supplies an index list and a matrix of block labels. The index list covers all
row and column indices, so two loops over it suffice to quantify over all cells. Repetitions
do not matter: `testCard` counts distinct cells by removing one witness at a time, for a fixed
number of steps. A shortest path between any two cells of a connected five-cell block has at
most four edges. Thus only a fixed nesting of frame loops is needed.

The label lookup is total even on malformed certificates. For completeness, number the blocks
consecutively so that every label is smaller than the number of cells.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveCells

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded

private abbrev Pos (i : FiveCellsInstance) := Fin (rows i) × Fin (cols i)
private abbrev Cert := List ℕ × List (List ℕ)
private abbrev Board := FiveCellsInstance × Cert

private def lookup (w : List (List ℕ)) {i : FiveCellsInstance} (p : Pos i) : ℕ :=
  (w.getD p.1 []).getD p.2 0

/-! ### Restricting a decoded test to a checked domain -/

-- An assignment uses exactly the encoding of its data. We check the guard separately
-- before using a test that assumes a valid board or in-bounds coordinates.
open Classical in
noncomputable local instance instAssignmentEncoding {α : Type} [BitstringEncoding α]
    {P : α → Prop} : BitstringEncoding (Subtype P) where
  encode x := bitEncode x.val
  decode s := (bitDecode s).bind fun x => if h : P x then some ⟨x, h⟩ else none
  decode_encode x := by simp [x.property]

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {P : α → Prop}

private theorem decodeAssignment {s : List Bool} (x : Subtype P) :
    bitDecode s = some x ↔ bitDecode s = some x.val := by
  classical
  change ((bitDecode s).bind fun a => if h : P a then some (⟨a, h⟩ : Subtype P) else none) =
    some x ↔ _
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp h
    split at he
    · exact ha.trans (congrArg (Option.map Subtype.val) he)
    · contradiction
  · intro h
    simp [h, x.property]

private theorem restrictRead {f : α → β} (h : Readable f) :
    Readable fun x : Subtype P => f x.val := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun s x hs => he s _ ((decodeAssignment x).mp hs)⟩

private theorem guarded {Q : Subtype P → Prop} (hp : Test P) (hq : Test Q) :
    Test fun x => ∃ h : P x, Q ⟨x, h⟩ := by
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨g, hg, hk⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.and hf hg, fun s x hs => ?_⟩
  rw [Bool.and_eq_true, he s x hs]
  by_cases h : P x
  · simp [h, hk s ⟨x, h⟩ ((decodeAssignment _).mpr hs)]
  · simp [h]

private theorem testCongr {Q : α → Prop} (h : Test P) (e : ∀ a, P a ↔ Q a) : Test Q :=
  (show P = Q from funext fun a => propext (e a)) ▸ h

end

/-! ### Checking the rectangle and the index list -/

private def Valid (b : Board) : Prop :=
  0 < rows b.1 ∧ 0 < cols b.1 ∧ (∀ row ∈ b.1, row.length = cols b.1) ∧
    (∀ j ≤ rows b.1, j ∈ b.2.1) ∧ ∀ j ≤ cols b.1, j ∈ b.2.1

private theorem readCols {α : Type} [BitstringEncoding α] {i : α → FiveCellsInstance}
    (h : Readable i) : Readable fun a => cols (i a) := by
  simpa only [cols, List.headD_eq_getD] using (h.get (.const 0) []).len

private theorem testValid : Test Valid := by
  have hi : Readable (fun b : Board => b.1) := Readable.input.fst
  have hl : Readable (fun b : Board => b.2.1) := Readable.input.snd.fst
  have hc := readCols hi
  have cover {n : Board → ℕ} (hn : Readable n) : Test fun b => ∀ j ≤ n b, j ∈ b.2.1 := by
    have ht : Test fun _ : Board × ℕ => True := by
      simpa using (Test.eq (Γ := Board × ℕ) (.const 0) (.const 0))
    simpa [Every] using Test.every (P := fun _ _ => True) hl hn ht
  exact (Test.lt (.const 0) hi.len).and ((Test.lt (.const 0) hc).and
    ((Test.all hi (Test.eq Readable.input.snd.len hc.lift)).and ((cover hi.len).and (cover hc))))

/-! ### Polynomial-time predicates with cell variables -/

/-- An assignment of the free variables determines a valid board. -/
private structure Context where
  D : Type
  [enc : BitstringEncoding D]
  board : D → Board
  read : Readable board
  valid : ∀ a, Valid (board a)

attribute [local instance] Context.enc

private abbrev Context.Cell (C : Context) (a : C.D) := Pos (C.board a).1

private noncomputable abbrev initial : Context where
  D := Subtype Valid
  board := Subtype.val
  read := restrictRead Readable.input
  valid := Subtype.property

private def Context.inBounds (C : Context) (p : (C.D × ℕ) × ℕ) : Prop :=
  p.1.2 < rows (C.board p.1.1).1 ∧ p.2 < cols (C.board p.1.1).1

private noncomputable abbrev Context.push (C : Context) : Context where
  D := Subtype C.inBounds
  board p := C.board p.val.1.1
  read := restrictRead C.read.lift.lift
  valid p := C.valid p.val.1.1

private abbrev Context.prev (C : Context) (p : C.push.D) : C.D := p.val.1.1

private abbrev Context.last (C : Context) (p : C.push.D) : C.Cell (C.prev p) :=
  (⟨p.val.1.2, p.property.1⟩, ⟨p.val.2, p.property.2⟩)

private abbrev Context.assign (C : Context) (a : C.D) (x : C.Cell a) : C.push.D :=
  ⟨((a, x.1.val), x.2.val), x.1.isLt, x.2.isLt⟩

private def Var (C : Context) (x : ∀ a, C.Cell a) : Prop :=
  (Readable fun a => (x a).1.val) ∧ Readable fun a => (x a).2.val

variable {C : Context} {x y : ∀ a, C.Cell a}

private theorem lastVar (C : Context) : Var C.push C.last :=
  ⟨restrictRead Readable.input.fst.snd, restrictRead Readable.input.snd⟩

private theorem Var.lift (h : Var C x) : Var C.push fun p => x (C.prev p) :=
  ⟨restrictRead h.1.lift.lift, restrictRead h.2.lift.lift⟩

private theorem Var.eq (h : Var C x) (k : Var C y) : Test fun a => x a = y a := by
  apply testCongr ((Test.eq h.1 k.1).and (Test.eq h.2 k.2))
  intro a
  simp only [Prod.ext_iff, Fin.ext_iff]

private theorem Var.adj (h : Var C x) (k : Var C y) :
    Test fun a => (Grid (C.board a).1).Adj (x a) (y a) := by
  have step {u v : C.D → ℕ} (hu : Readable u) (hv : Readable v) :=
    (Test.eq (hu.add (.const 1)) hv).or (Test.eq (hv.add (.const 1)) hu)
  apply testCongr (((step h.1 k.1).and (Test.eq h.2 k.2)).or
    ((step h.2 k.2).and (Test.eq h.1 k.1)))
  intro a
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem Var.clue (h : Var C x) : Readable fun a => cell (C.board a).1 (x a) :=
  (C.read.fst.get h.1 []).get h.2 0

private theorem Var.label (h : Var C x) : Readable fun a => lookup (C.board a).2.2 (x a) :=
  (C.read.snd.snd.get h.1 []).get h.2 0

/-- If `R` is a polynomial-time test on decoded data, so is the existence of a cell: enumerate the
coordinates independently, testing the bounds before using the cell. -/
private theorem testEx {R : ∀ a, C.Cell a → Prop}
    (h : Test fun p : C.push.D => R (C.prev p) (C.last p)) : Test fun a => ∃ x, R a x := by
  have hi := C.read.fst
  have hg : Test C.inBounds :=
    (Test.lt Readable.input.fst.snd hi.len.lift.lift).and
      (Test.lt Readable.input.snd (readCols hi).lift.lift)
  have hl := C.read.snd.fst
  let F := fun p : (C.D × ℕ) × ℕ => ∃ hb : C.inBounds p, R p.1.1 (C.last ⟨p, hb⟩)
  have hc := Test.ex (R := fun ar c => F (ar, c)) hl.lift (guarded hg h)
  apply testCongr (Test.ex (R := fun a r => ∃ c ∈ (C.board a).2.1, F ((a, r), c)) hl hc)
  intro a
  constructor
  · rintro ⟨r, -, c, -, hb, hr⟩
    exact ⟨C.last ⟨((a, r), c), hb⟩, hr⟩
  · rintro ⟨p, hp⟩
    have hv := (C.valid a).2.2.2
    exact ⟨_, hv.1 _ p.1.isLt.le, _, hv.2 _ p.2.isLt.le, ⟨p.1.isLt, p.2.isLt⟩, hp⟩

private theorem testAll {R : ∀ a, C.Cell a → Prop}
    (h : Test fun p : C.push.D => R (C.prev p) (C.last p)) : Test fun a => ∀ x, R a x := by
  apply testCongr (testEx (C := C) (R := fun a x => ¬R a x) h.not).not
  simp

-- Ignore the penultimate variable, keeping the last variable in scope.
private theorem testSkip {R : ∀ a, C.Cell a → Prop}
    (h : Test fun p : C.push.D => R (C.prev p) (C.last p)) :
    Test fun p : C.push.push.D => R (C.prev (C.push.prev p)) (C.push.last p) := by
  have hp : Readable C.prev := restrictRead Readable.input.fst.fst
  have hv := lastVar C.push
  obtain ⟨_, hg, ht⟩ := ((restrictRead (P := C.push.inBounds) hp.lift.lift).pair hv.1).pair hv.2
  obtain ⟨_, hf, hs⟩ := h
  refine ⟨_, hg.comp hf, fun s p ha => ?_⟩
  exact hs _ (C.assign (C.prev (C.push.prev p)) (C.push.last p))
    ((decodeAssignment _).mpr (ht s p ha))

private theorem testCard {R : ∀ a, C.Cell a → Prop} [∀ a, DecidablePred (R a)]
    (h : Test fun p : C.push.D => R (C.prev p) (C.last p)) (n : ℕ) :
    Test fun a => (Finset.univ.filter (R a)).card = n := by
  induction n generalizing C with
  | zero =>
    apply testCongr (testEx (C := C) (R := R) h).not
    simp
  | succ n ih =>
    let S : ∀ p : C.push.D, C.push.Cell p → Prop := fun p z => R (C.prev p) z ∧ z ≠ C.last p
    have hk := ih (C := C.push) (R := S) ((testSkip (C := C) (R := R) h).and
      ((lastVar C.push).eq (lastVar C).lift).not)
    apply testCongr (testEx (C := C)
      (R := fun a x => R a x ∧ (Finset.univ.filter (S (C.assign a x))).card = n) (h.and hk))
    intro a
    have e (x : C.Cell a) (hx : R a x) :
        (Finset.univ.filter (S (C.assign a x))).card + 1 = (Finset.univ.filter (R a)).card := by
      have he : Finset.univ.filter (S (C.assign a x)) = (Finset.univ.filter (R a)).erase x := by
        ext z
        simp [S, and_comm, Context.assign, Context.prev, Context.last]
      rw [he, Finset.card_erase_add_one (by simp [hx])]
    constructor
    · rintro ⟨x, hx, hn⟩
      rw [← e x hx, hn]
    · intro hn
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hn.symm ▸ Nat.succ_pos n :
        0 < (Finset.univ.filter (R a)).card)
      have hr := (Finset.mem_filter.mp hx).2
      exact ⟨x, hr, Nat.succ.inj ((e x hr).trans hn)⟩

/-! ### Connectivity and clues -/

private def Within {i : FiveCellsInstance} (b : Pos i → ℕ) : ℕ → Pos i → Pos i → Prop
  | 0, u, v => u = v
  | k + 1, u, v => u = v ∨ ∃ z, (Grid i).Adj u z ∧ b z = b u ∧ Within b k z v

private theorem within_iff {i : FiveCellsInstance} (b : Pos i → ℕ) (j : ℕ) (n : ℕ)
    (u v : {z | b z = j}) : Within b n u.val v.val ↔
      ∃ p : ((Grid i).induce {z | b z = j}).Walk u v, p.length ≤ n := by
  induction n generalizing u with
  | zero =>
    rw [Within]
    constructor
    · intro h
      obtain rfl := Subtype.ext h
      exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ n ih =>
    rw [Within]
    constructor
    · rintro (he | ⟨z, ha, hb, h⟩)
      · obtain rfl := Subtype.ext he
        exact ⟨.nil, Nat.zero_le _⟩
      · obtain ⟨p, hp⟩ := (ih ⟨z, hb.trans u.property⟩).mp h
        have hadj : ((Grid i).induce {z | b z = j}).Adj u ⟨z, hb.trans u.property⟩ := ha
        exact ⟨.cons hadj p, Nat.succ_le_succ hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ z _ ha p =>
        exact Or.inr ⟨z.val, ha, z.property.trans u.property.symm,
          (ih z).mpr ⟨p, Nat.le_of_succ_le_succ hp⟩⟩

private theorem connected_iff {i : FiveCellsInstance} (b : Pos i → ℕ) (u : Pos i)
    (h : (Finset.univ.filter fun z => b z = b u).card = 5) :
    ((Grid i).induce {z | b z = b u}).Connected ↔ ∀ v, b v = b u → Within b 4 u v := by
  let v₀ : {z | b z = b u} := ⟨u, rfl⟩
  constructor
  · intro hc v hv
    apply (within_iff b (b u) 4 v₀ ⟨v, hv⟩).mpr
    apply (hc v₀ ⟨v, hv⟩).elim_path
    intro p
    refine ⟨p.val, ?_⟩
    have hl := p.nodup_support.length_le_card
    have hcard : Fintype.card {z | b z = b u} = 5 :=
      (Fintype.card_subtype (fun z => b z = b u)).trans h
    rw [SimpleGraph.Walk.length_support, hcard] at hl
    exact Nat.le_of_succ_le_succ hl
  · intro hw
    have hr (v : {z | b z = b u}) : ((Grid i).induce {z | b z = b u}).Reachable v₀ v := by
      obtain ⟨p, -⟩ := (within_iff b (b u) 4 v₀ v).mp (hw v.val v.property)
      exact p.reachable
    rw [SimpleGraph.connected_iff]
    exact ⟨fun v z => (hr v).symm.trans (hr z), ⟨v₀⟩⟩

private theorem Var.within (hx : Var C x) (hy : Var C y) (n : ℕ) :
    Test fun a => Within (lookup (C.board a).2.2) n (x a) (y a) := by
  induction n generalizing C with
  | zero => exact hx.eq hy
  | succ n ih =>
    simp only [Within]
    refine (hx.eq hy).or (testEx (C := C) ?_)
    exact (hx.lift.adj (lastVar C)).and ((Test.eq (lastVar C).label hx.lift.label).and
      (ih (lastVar C) hy.lift))

private theorem testBounded {R : C.D → ℕ → Prop} (h : ∀ n, Test fun a => R a n) (k : ℕ) :
    Test fun a => ∃ n ≤ k, R a n := by
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    apply testCongr (ih.or (h (k + 1)))
    intro a
    constructor
    · rintro (⟨n, hn, hr⟩ | hr)
      · exact ⟨n, by omega, hr⟩
      · exact ⟨k + 1, le_rfl, hr⟩
    · rintro ⟨n, hn, hr⟩
      rcases Nat.eq_or_lt_of_le hn with rfl | hl
      · exact Or.inr hr
      · exact Or.inl ⟨n, Nat.le_of_lt_succ hl, hr⟩

open Classical in
private def Fits (i : FiveCellsInstance) (b : Pos i → ℕ) : Prop :=
  (∀ u, (Finset.univ.filter fun z => b z = b u).card = 5) ∧
  (∀ u v, b v = b u → Within b 4 u v) ∧
  ∀ u, cell i u ≠ 0 →
    (Finset.univ.filter fun z => (Grid i).Adj u z ∧ b z = b u).card + (cell i u - 1) = 4

open Classical in
private theorem Var.lines (hx : Var C x) : Test fun a => cell (C.board a).1 (x a) ≠ 0 →
    (Finset.univ.filter fun z => (Grid (C.board a).1).Adj (x a) z ∧
      lookup (C.board a).2.2 z = lookup (C.board a).2.2 (x a)).card +
        (cell (C.board a).1 (x a) - 1) = 4 := by
  let R := fun a (z : C.Cell a) => (Grid (C.board a).1).Adj (x a) z ∧
    lookup (C.board a).2.2 z = lookup (C.board a).2.2 (x a)
  have hc := testCard (C := C) (R := R)
    ((hx.lift.adj (lastVar C)).and (Test.eq (lastVar C).label hx.lift.label))
  have ht := testBounded (C := C) (R := fun a n =>
    (Finset.univ.filter (R a)).card = n ∧ cell (C.board a).1 (x a) = 5 - n)
    (fun n => (hc n).and (Test.eq hx.clue (.const (5 - n)))) 4
  apply testCongr ((Test.eq hx.clue (.const 0)).or ht)
  intro a
  change _ ↔ cell (C.board a).1 (x a) ≠ 0 →
    (Finset.univ.filter (R a)).card + (cell (C.board a).1 (x a) - 1) = 4
  constructor
  · rintro (he | ⟨n, hn, hcard, hnum⟩) <;> omega
  · intro h
    by_cases he : cell (C.board a).1 (x a) = 0
    · exact Or.inl he
    · exact Or.inr ⟨_, by specialize h he; omega, rfl, by specialize h he; omega⟩

private theorem testFits : Test fun b : initial.D => Fits b.val.1 (lookup b.val.2.2) := by
  unfold Fits
  refine Test.and (testAll (C := initial) ?_)
    (Test.and (testAll (C := initial) (testAll (C := initial.push) ?_)) (testAll (C := initial) ?_))
  · exact testCard (C := initial.push) (R := fun p z =>
      lookup (initial.push.board p).2.2 z = lookup (initial.push.board p).2.2 (initial.last p))
      (Test.eq (lastVar initial.push).label (lastVar initial).lift.label) 5
  · have hv := lastVar initial.push
    have hu := (lastVar initial).lift
    exact (Test.eq hv.label hu.label).imp (hu.within hv 4)
  · exact (lastVar initial).lines

/-! ### Correctness and certificate size -/

private theorem sound (a : Board) (ha : Valid a) (h : Fits a.1 (lookup a.2.2)) :
    WellFormed a.1 ∧ FiveCellsFeasible a.1 := by
  classical
  let b : Pos a.1 → ℕ := lookup a.2.2
  have hd : 5 ∣ (Finset.univ : Finset (Pos a.1)).card := by
    rw [Finset.card_eq_sum_card_image b]
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hj
    exact dvd_of_eq (h.1 u).symm
  have hm : 5 ∣ rows a.1 * cols a.1 := by simpa [Pos] using hd
  exact ⟨⟨ha.1, ha.2.1, ha.2.2.1, Nat.mod_eq_zero_of_dvd hm⟩, b, h.1,
    fun u => (connected_iff b u (h.1 u)).mpr (h.2.1 u), h.2.2⟩

private theorem boundedLabels {i : FiveCellsInstance} (h : FiveCellsFeasible i) :
    ∃ b : Pos i → ℕ, Fits i b ∧ ∀ u, b u < rows i * cols i := by
  classical
  obtain ⟨f, hc, hg, hl⟩ := h
  let e := Fintype.equivFin (Set.range f)
  let b := fun u => (e ⟨f u, u, rfl⟩).val
  have he (u v : Pos i) : b u = b v ↔ f u = f v := by
    simp only [b, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
    exact Subtype.ext_iff
  have hcard (u : Pos i) : (Finset.univ.filter fun v => b v = b u).card = 5 := by
    rw [Finset.filter_congr (s := Finset.univ) (fun v _ => he v u)]
    exact hc u
  refine ⟨b, ⟨hcard, fun u => (connected_iff b u (hcard u)).mp ?_, ?_⟩, ?_⟩
  · have hs : {v | b v = b u} = {v | f v = f u} := Set.ext (fun v => he v u)
    rw [hs]
    exact hg u
  · intro u hu
    rw [Finset.filter_congr (s := Finset.univ) (fun v _ => and_congr_right' (he v u))]
    exact hl u hu
  · intro u
    have hm := Fintype.card_range_le f
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hm
    exact (e ⟨f u, u, rfl⟩).isLt.trans_le hm

private def matrix {i : FiveCellsInstance} (b : Pos i → ℕ) : List (List ℕ) :=
  List.ofFn fun r => List.ofFn fun c => b (r, c)

private theorem lookup_matrix {i : FiveCellsInstance} (b : Pos i → ℕ) :
    (lookup (i := i) (matrix b)) = b := by
  funext p
  simp [lookup, matrix, p.1.isLt, p.2.isLt]

private theorem dimensions {i : FiveCellsInstance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) : rows i ≤ x.length ∧ cols i ≤ x.length ∧ rows i * cols i ≤ x.length := by
  have h := sum_le_of_decode (fun row : List ℕ => row.length)
    (fun _ _ hr => decoded_list_length_le hr) hx
  have he : i.map List.length = i.map (fun _ => cols i) := List.map_congr_left hw.2.2.1
  rw [he, List.map_const', List.sum_replicate_nat] at h
  exact ⟨decoded_list_length_le hx, (Nat.le_mul_of_pos_left _ hw.1).trans h, h⟩

private theorem matrix_length {i : FiveCellsInstance} {b : Pos i → ℕ} {n : ℕ}
    (hm : rows i ≤ n) (hn : cols i ≤ n) (hb : ∀ u, b u < n) :
    (bitEncode (matrix b)).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  refine list_bound (a := n * (2 * n + 1)) (by simpa [matrix] using hm) ?_
  intro row hr
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hr
  apply bounded_nat_list_encode_length_le _ n (by simpa using hn)
  intro z hz
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hz
  exact hb (r, c)

/-! ### Membership on bit strings -/

open Polynomial in
/-- **FIVE CELLS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem fiveCells_mem_NP :
    fiveCellsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_list polyDecodable_nat
  have hi := polyDecodable_list hn
  have ht : Test fun b : Board => Valid b ∧ Fits b.1 (lookup b.2.2) := by
    simpa only [exists_prop] using guarded testValid testFits
  obtain ⟨V, hV, hs⟩ := Test.verifier (α := FiveCellsInstance) (β := Cert)
    (R := fun i c => Valid (i, c) ∧ Fits i (lookup c.2)) ht hi (polyDecodable_prod hn hi)
  refine ⟨2 * ((X + 1) * (2 * (X + 1) + 1)) + 1 + X * (2 * (X * (2 * X + 1)) + 1),
    V, hV, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := FiveCellsInstance) x with
    | none => simp [fiveCellsDec, hx] at h
    | some i =>
      simp only [fiveCellsDec, hx, decide_eq_true_eq] at h
      obtain ⟨hw, feas⟩ := h
      obtain ⟨b, hb, hbound⟩ := boundedLabels feas
      obtain ⟨hm, hn, hc⟩ := dimensions hx hw
      let l := List.range (x.length + 1)
      let c := (l, matrix b)
      refine ⟨bitEncode c, ?_, (hs _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, ?_, ?_⟩⟩
      · have hl : (bitEncode l).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) :=
          bounded_nat_list_encode_length_le _ _ (by simp [l]) fun _ hj => List.mem_range.mp hj
        have hw' := matrix_length hm hn (fun u => (hbound u).trans_le hc)
        simpa [pairSize, c] using pair_bound hl hw'
      · exact ⟨hw.1, hw.2.1, hw.2.2.1,
          fun _ hj => List.mem_range.mpr (Nat.lt_succ_of_le (hj.trans hm)),
          fun _ hj => List.mem_range.mpr (Nat.lt_succ_of_le (hj.trans hn))⟩
      · change Fits i (lookup (matrix b))
        rw [lookup_matrix]
        exact hb
  · rintro ⟨w, -, hv⟩
    obtain ⟨i, c, hx, -, hg, ht⟩ := (hs x w).mp hv
    simp only [fiveCellsDec, hx, decide_eq_true_eq]
    exact sound (i, c) hg ht

end MetaMathlibExt.Complexity.NPComplete.FiveCells
