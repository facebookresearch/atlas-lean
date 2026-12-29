/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Perm.Subperm

/-!
# Minimum edge length rectangular partitioning belongs to NP

The certificate lists inclusive opposite corners of nonempty rectangles and ordered pairs of
adjacent cells separated by cuts. Rather than scan a possibly enormous coordinate range, we
start at each lower corner and check closure under right and upward steps within the box.
The cut list need only contain every separated pair: duplicate or extra entries spend budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

private abbrev Cell := ℕ × ℕ
private abbrev Box := Cell × Cell
private abbrev Cert := List Box × List (Cell × Cell)
private abbrev Input := MinimumEdgeLengthRectangularPartitioningInstance

/-! ### A bounded predicate on the certificate -/

private def Inside (b : Box) (c : Cell) : Prop :=
  b.1.1 ≤ c.1 ∧ c.1 ≤ b.2.1 ∧ b.1.2 ≤ c.2 ∧ c.2 ≤ b.2.2

private def East (c d : Cell) : Prop := c.1 + 1 = d.1 ∧ c.2 = d.2
private def North (c d : Cell) : Prop := c.1 = d.1 ∧ c.2 + 1 = d.2

private def ClosedBox (P : List Cell) (b : Box) : Prop :=
  b.1 ∈ P ∧ ∀ c ∈ P, Inside b c →
    (c.1 < b.2.1 → ∃ d ∈ P, East c d) ∧ (c.2 < b.2.2 → ∃ d ∈ P, North c d)

private def Valid (P : List Cell) (bs : List Box) : Prop :=
  (∀ b ∈ bs, ClosedBox P b) ∧
  (∀ c ∈ P, ∃ b ∈ bs, Inside b c) ∧
  (∀ c ∈ P, ∀ b ∈ bs, ∀ d ∈ bs, Inside b c → Inside d c → b = d)

private def Accounted (P : List Cell) (bs cuts : List Box) : Prop :=
  ∀ c ∈ P, ∀ d ∈ P, East c d ∨ North c d →
    (∃ b ∈ bs, Inside b c ∧ Inside b d) ∨ (c, d) ∈ cuts

private def Accept (i : Input) (w : Cert) : Prop :=
  WellFormed i ∧ Valid i.1 w.1 ∧ Accounted i.1 w.1 w.2 ∧ w.2.length ≤ i.2

private theorem corner_iff (P : List Cell) : NoCornerContact P ↔
    ∀ c ∈ P, ∀ d ∈ P, c.1 + 1 = d.1 → c.2 + 1 = d.2 ∨ d.2 + 1 = c.2 →
      (c.1, d.2) ∈ P ∨ (d.1, c.2) ∈ P := by
  constructor
  · rintro h ⟨x, y⟩ hc ⟨u, v⟩ hd hx hy
    dsimp only at hx hy ⊢
    subst u
    rcases hy with rfl | rfl
    · exact ((h x y).1 ⟨hc, hd⟩).symm
    · exact (h x v).2 ⟨hd, hc⟩
  · intro h x y
    constructor
    · exact fun ⟨hc, hd⟩ => (h _ hc _ hd rfl (.inl rfl)).symm
    · exact fun ⟨hd, hc⟩ => h _ hc _ hd rfl (.inr rfl)

section

variable {A : Type} [BitstringEncoding A]

private theorem Checks.eqBox {f g : A → Box} (b : Reads f) (d : Reads g) :
    Checks (fun a => f a = g a) := by
  simpa only [Prod.ext_iff] using
    ((Checks.eq b.fst.fst d.fst.fst).and (Checks.eq b.fst.snd d.fst.snd)).and
      ((Checks.eq b.snd.fst d.snd.fst).and (Checks.eq b.snd.snd d.snd.snd))

private theorem Checks.inside {f : A → Box} {g : A → Cell} (b : Reads f) (c : Reads g) :
    Checks (fun a => Inside (f a) (g a)) :=
  Checks.and (Decoded.Test.le b.fst.fst c.fst) (Checks.and (Decoded.Test.le c.fst b.snd.fst)
    (Checks.and (Decoded.Test.le b.fst.snd c.snd) (Decoded.Test.le c.snd b.snd.snd)))

private theorem Checks.east {f g : A → Cell} (c : Reads f) (d : Reads g) :
    Checks (fun a => East (f a) (g a)) :=
  (Checks.eq (Decoded.Readable.add c.fst (Reads.const 1)) d.fst).and (Checks.eq c.snd d.snd)

private theorem Checks.north {f g : A → Cell} (c : Reads f) (d : Reads g) :
    Checks (fun a => North (f a) (g a)) :=
  (Checks.eq c.fst d.fst).and (Checks.eq (Decoded.Readable.add c.snd (Reads.const 1)) d.snd)

private theorem Checks.corners {p : A → List Cell} (P : Reads p) :
    Checks (fun a => NoCornerContact (p a)) := by
  simp only [corner_iff]
  apply Checks.all P
  apply Checks.all P.lift
  have c := (Reads.self (α := (A × Cell) × Cell)).fst.snd
  have d := (Reads.self (α := (A × Cell) × Cell)).snd
  apply Checks.imp (Checks.eq (Decoded.Readable.add c.fst (Reads.const 1)) d.fst)
  apply Checks.imp ((Checks.eq (Decoded.Readable.add c.snd (Reads.const 1)) d.snd).or
    (Checks.eq (Decoded.Readable.add d.snd (Reads.const 1)) c.snd))
  exact (Checks.edge P.lift.lift c.fst d.snd).or (Checks.edge P.lift.lift d.fst c.snd)

private theorem Checks.closedBox {p : A → List Cell} {f : A → Box} (P : Reads p) (b : Reads f) :
    Checks (fun a => ClosedBox (p a) (f a)) := by
  unfold ClosedBox
  apply Checks.and (Checks.edge P b.fst.fst b.fst.snd)
  apply Checks.all P
  have c := (Reads.self (α := A × Cell)).snd
  apply Checks.imp (Checks.inside b.lift c)
  refine Checks.and ((Checks.lt c.fst b.lift.snd.fst).imp (Checks.any P.lift ?_))
    ((Checks.lt c.snd b.lift.snd.snd).imp (Checks.any P.lift ?_))
  · exact Checks.east c.lift Reads.self.snd
  · exact Checks.north c.lift Reads.self.snd

private theorem Checks.valid {p : A → List Cell} {f : A → List Box} (P : Reads p) (bs : Reads f) :
    Checks (fun a => Valid (p a) (f a)) := by
  unfold Valid
  refine Checks.and ?_ (Checks.and ?_ ?_)
  · apply Checks.all bs
    exact Checks.closedBox P.lift Reads.self.snd
  · apply Checks.all P
    apply Checks.any bs.lift
    exact Checks.inside Reads.self.snd Reads.self.fst.snd
  · apply Checks.all P
    apply Checks.all bs.lift
    apply Checks.all bs.lift.lift
    have z := Reads.self (α := ((A × Cell) × Box) × Box)
    exact (Checks.inside z.fst.snd z.fst.fst.snd).imp ((Checks.inside z.snd z.fst.fst.snd).imp
      (Checks.eqBox z.fst.snd z.snd))

private theorem Checks.accounted {p : A → List Cell} {f g : A → List Box} (P : Reads p)
    (bs : Reads f) (cuts : Reads g) : Checks (fun a => Accounted (p a) (f a) (g a)) := by
  unfold Accounted
  apply Checks.all P
  apply Checks.all P.lift
  have z := Reads.self (α := (A × Cell) × Cell)
  apply Checks.imp ((Checks.east z.fst.snd z.snd).or (Checks.north z.fst.snd z.snd))
  apply Checks.or
  · apply Checks.any bs.lift.lift
    exact (Checks.inside Reads.self.snd z.fst.snd.lift).and
      (Checks.inside Reads.self.snd z.snd.lift)
  · simpa using Checks.any cuts.lift.lift (p := fun a b => (a.1.2, a.2) = b)
      (Checks.eqBox (z.fst.snd.pair z.snd).lift Reads.self.snd)

end

private theorem testAccept : Checks (fun a : Input × Cert => Accept a.1 a.2) := by
  have z := Reads.self (α := Input × Cert)
  have p := z.fst.fst
  refine Checks.and (Checks.and ?_ (Checks.corners p)) ((Checks.valid p z.snd.fst).and
    ((Checks.accounted p z.snd.fst z.snd.snd).and (Checks.lengthLe z.snd.snd z.fst.snd)))
  -- Distinct frames test distinct cells only after canonicalizing both coordinates.
  obtain ⟨_, hp, h⟩ := p
  obtain ⟨_, hC, hc⟩ := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  refine ⟨_, polyDistinctFrames (hp.comp hC), fun hs => ?_⟩
  rw [Function.comp_apply, hc _ _ (h hs), distinctFrames, FrameRows.countCheck_bitEncode,
    decide_eq_true_eq]

/-! ### Geometry of the two representations -/

private abbrev Rect := ℕ × ℕ × ℕ × ℕ

private def rect (b : Box) : Rect :=
  (b.1.1, b.1.2, b.2.1 + 1 - b.1.1, b.2.2 + 1 - b.1.2)

private theorem in_rect (b : Box) (c : Cell) : inRect (rect b) c ↔ Inside b c := by
  unfold rect inRect Inside
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem closed_inside {P : List Cell} {b : Box} (h : ClosedBox P b)
    (c : Cell) (hc : Inside b c) : c ∈ P := by
  obtain ⟨x, y⟩ := c
  simp only [Inside] at hc
  obtain ⟨hx, hx', hy, hy'⟩ := hc
  induction y, hy using Nat.le_induction with
  | base =>
    induction x, hx using Nat.le_induction with
    | base => exact h.1
    | succ x hx ih =>
      obtain ⟨d, hd, he⟩ := (h.2 (x, b.1.2) (ih (by omega))
        (by simp only [Inside]; omega)).1 (by dsimp; omega)
      rwa [show d = (x + 1, b.1.2) from Prod.ext he.1.symm he.2.symm] at hd
  | succ y hy ih =>
    obtain ⟨d, hd, he⟩ := (h.2 (x, y) (ih (by omega))
      (by simp only [Inside]; omega)).2 (by dsimp; omega)
    rwa [show d = (x, y + 1) from Prod.ext he.1.symm he.2.symm] at hd

private theorem valid_partition {P : List Cell} {bs : List Box} (h : Valid P bs) :
    IsRectPartition P (bs.dedup.map rect) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact closed_inside (h.1 b (List.mem_dedup.mp hb)) c ((in_rect _ _).mp hc)
  · rw [List.pairwise_map]
    apply (List.nodup_dedup bs).pairwise_of_forall_ne
    intro b hb d hd hne c hc
    have h₁ := (in_rect _ _).mp hc.1
    have h₂ := (in_rect _ _).mp hc.2
    have hb' := List.mem_dedup.mp hb
    exact hne (h.2.2 c (closed_inside (h.1 b hb') c h₁) b hb' d (List.mem_dedup.mp hd) h₁ h₂)
  · intro c hc
    obtain ⟨b, hb, hi⟩ := h.2.1 c hc
    exact ⟨rect b, List.mem_map_of_mem (List.mem_dedup.mpr hb), (in_rect _ _).mpr hi⟩

private def live (r : Rect) : Bool := decide (0 < r.2.2.1 ∧ 0 < r.2.2.2)

private def bounds (r : Rect) : Box :=
  ((r.1, r.2.1), (r.1 + r.2.2.1 - 1, r.2.1 + r.2.2.2 - 1))

private def boxes (rs : List Rect) : List Box := (rs.filter live).map bounds

private theorem inside_bounds {r : Rect} (h : live r) (c : Cell) :
    Inside (bounds r) c ↔ inRect r c := by
  simp only [Inside, bounds, live, inRect, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem bounds_mem {rs : List Rect} {r : Rect} {c : Cell} (hr : r ∈ rs) (hc : inRect r c) :
    bounds r ∈ boxes rs ∧ Inside (bounds r) c := by
  have hl : live r := by
    simp only [live, inRect, Bool.and_eq_true, decide_eq_true_eq] at *
    omega
  exact ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, hl⟩), (inside_bounds hl c).mpr hc⟩

private theorem corners_mem {P : List Cell} {rs : List Rect} (h : IsRectPartition P rs)
    {b : Box} (hb : b ∈ boxes rs) : b.1 ∈ P ∧ b.2 ∈ P ∧ Inside b b.1 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hm, hl⟩ := List.mem_filter.mp hr
  have hl' := hl
  simp only [live, decide_eq_true_eq] at hl'
  have lo : Inside (bounds r) (bounds r).1 := by simp only [Inside, bounds]; omega
  have hi : Inside (bounds r) (bounds r).2 := by simp only [Inside, bounds]; omega
  exact ⟨h.1 r hm _ ((inside_bounds hl _).mp lo), h.1 r hm _ ((inside_bounds hl _).mp hi), lo⟩

private theorem boxes_valid {P : List Cell} {rs : List Rect} (h : IsRectPartition P rs) :
    Valid P (boxes rs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    refine ⟨(corners_mem h hb).1, ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hm, hl⟩ := List.mem_filter.mp hr
    intro c _ hi
    unfold Inside at hi
    constructor
    · intro hx
      exact ⟨(c.1 + 1, c.2), h.1 r hm _ ((inside_bounds hl _).mp
        (by simp only [Inside]; omega)), rfl, rfl⟩
    · intro hy
      exact ⟨(c.1, c.2 + 1), h.1 r hm _ ((inside_bounds hl _).mp
        (by simp only [Inside]; omega)), rfl, rfl⟩
  · intro c hc
    obtain ⟨r, hr, hi⟩ := h.2.2 c hc
    exact ⟨_, bounds_mem hr hi⟩
  · intro c _ b hb d hd hi hj
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hm, hl⟩ := List.mem_filter.mp hr
    obtain ⟨hn, hk⟩ := List.mem_filter.mp hs
    have : Std.Symm RectDisjoint := ⟨fun _ _ hd c hc => hd c hc.symm⟩
    by_cases he : r = s
    · exact congrArg bounds he
    · exact (h.2.1.forall hm hn he c ⟨(inside_bounds hl _).mp hi,
        (inside_bounds hk _).mp hj⟩).elim

/-! ### Counting the edges that actually need cuts -/

private def separated (P : List Cell) (rs : List Rect) (step : Cell → Cell) : List Box :=
  (P.filter fun c => decide (step c ∈ P) &&
    !rs.any fun r => inRect r c && inRect r (step c)).map fun c => (c, step c)

private def cutsOf (P : List Cell) (rs : List Rect) : List Box :=
  separated P rs (fun c => (c.1 + 1, c.2)) ++ separated P rs (fun c => (c.1, c.2 + 1))

private theorem cuts_length (P : List Cell) (rs : List Rect) :
    (cutsOf P rs).length = edgeLength P rs := by
  simp only [cutsOf, separated, List.length_append, List.length_map, edgeLength]

private theorem mem_separated (P : List Cell) (rs : List Rect) (step : Cell → Cell) (c d : Cell) :
    (c, d) ∈ separated P rs step ↔ step c = d ∧ c ∈ P ∧ d ∈ P ∧
      ¬∃ r ∈ rs, inRect r c ∧ inRect r d := by
  simp only [separated, List.mem_map, List.mem_filter, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨a, ⟨ha, hd, hn⟩, rfl, rfl⟩
    exact ⟨rfl, ha, hd, hn⟩
  · rintro ⟨rfl, hc, hd, hn⟩
    exact ⟨_, ⟨hc, hd, hn⟩, rfl, rfl⟩

private theorem mem_cuts (P : List Cell) (rs : List Rect) (c d : Cell) :
    (c, d) ∈ cutsOf P rs ↔ (East c d ∨ North c d) ∧ c ∈ P ∧ d ∈ P ∧
      ¬∃ r ∈ rs, inRect r c ∧ inRect r d := by
  rw [cutsOf, List.mem_append, mem_separated, mem_separated, ← or_and_right]
  simp only [Prod.ext_iff, East, North]

private theorem cuts_nodup {P : List Cell} (h : P.Nodup) (rs : List Rect) :
    (cutsOf P rs).Nodup := by
  have hs (step : Cell → Cell) : (separated P rs step).Nodup :=
    (h.filter _).map (fun _ _ he => congrArg Prod.fst he)
  refine List.nodup_append'.mpr ⟨hs _, hs _, ?_⟩
  rintro ⟨c, d⟩ he hn
  have he' := congrArg Prod.fst ((mem_separated _ _ _ c d).mp he).1
  have hn' := congrArg Prod.fst ((mem_separated _ _ _ c d).mp hn).1
  dsimp only at he' hn'
  omega

private theorem sound {i : Input} {w : Cert} (h : Accept i w) :
    WellFormed i ∧ MinimumEdgeLengthRectangularPartitioningFeasible i := by
  let rs := w.1.dedup.map rect
  refine ⟨h.1, rs, valid_partition h.2.1, ?_⟩
  rw [← cuts_length]
  refine le_trans ((cuts_nodup h.1.1 rs).subperm (l₂ := w.2) ?_).length_le h.2.2.2
  rintro ⟨c, d⟩ hm
  obtain ⟨hadj, hc, hd, hn⟩ := (mem_cuts _ _ _ _).mp hm
  rcases h.2.2.1 c hc d hd hadj with ⟨b, hb, hi, hj⟩ | he
  · exact (hn ⟨rect b, List.mem_map_of_mem (List.mem_dedup.mpr hb),
      (in_rect _ _).mpr hi, (in_rect _ _).mpr hj⟩).elim
  · exact he

private def witness (P : List Cell) (rs : List Rect) : Cert :=
  ((boxes rs).dedup, cutsOf P rs)

private theorem complete {i : Input} {rs : List Rect} (hw : WellFormed i)
    (hp : IsRectPartition i.1 rs) (hk : edgeLength i.1 rs ≤ i.2) : Accept i (witness i.1 rs) := by
  refine ⟨hw, ?_, ?_, (cuts_length _ _).le.trans hk⟩
  · simpa only [Valid, witness, List.mem_dedup] using boxes_valid hp
  · intro c hc d hd hadj
    by_cases he : ∃ r ∈ rs, inRect r c ∧ inRect r d
    · obtain ⟨r, hr, hi, hj⟩ := he
      exact Or.inl ⟨bounds r, List.mem_dedup.mpr (bounds_mem hr hi).1,
        (bounds_mem hr hi).2, (bounds_mem hr hj).2⟩
    · exact Or.inr ((mem_cuts _ _ _ _).mpr ⟨hadj, hc, hd, he⟩)

/-! ### Bounding the certificate on raw inputs -/

private theorem box_count {P : List Cell} {rs : List Rect} (h : IsRectPartition P rs) :
    (boxes rs).dedup.length ≤ P.length := by
  have hn : ((boxes rs).dedup.map Prod.fst).Nodup := by
    apply (List.nodup_dedup _).map_on
    intro b hb d hd he
    have h₁ := corners_mem h (List.mem_dedup.mp hb)
    have h₂ := corners_mem h (List.mem_dedup.mp hd)
    exact (boxes_valid h).2.2 b.1 h₁.1 b (List.mem_dedup.mp hb) d (List.mem_dedup.mp hd)
      h₁.2.2 (he.symm ▸ h₂.2.2)
  rw [← List.length_map (f := Prod.fst)]
  apply List.Subperm.length_le (hn.subperm _)
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact (corners_mem h (List.mem_dedup.mp hb)).1

private theorem cell_size {s : List Bool} {P : List Cell} (h : bitDecode s = some P) {c : Cell}
    (hc : c ∈ P) : (bitEncode c).length ≤ 4 * s.length := by
  have hl := ListNatPair.projection_length_le h
  have hx := length_bitEncode_le_of_mem (List.mem_map_of_mem (f := Prod.fst) hc)
  have hy := length_bitEncode_le_of_mem (List.mem_map_of_mem (f := Prod.snd) hc)
  rw [length_bitEncode_prod]
  omega

private theorem short_witness {x : List Bool} {i : Input} {rs : List Rect}
    (hx : bitDecode x = some i) (hp : IsRectPartition i.1 rs) :
    (bitEncode (witness i.1 rs)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨s, k, rfl, hs, -⟩ := decoded_pair_parts hx
  let n := (delimit s ++ k).length
  have hl : s.length ≤ n := by simp [n, length_delimit]; omega
  have hP := (decoded_list_length_le hs).trans hl
  have bound (b : Box) (hc : b.1 ∈ i.1 ∧ b.2 ∈ i.1) :
      (bitEncode b).length ≤ 12 * n + 1 := by
    have h₁ := cell_size hs hc.1
    have h₂ := cell_size hs hc.2
    rw [length_bitEncode_prod]
    omega
  have hb := length_bitEncode_list_le (l := (boxes rs).dedup) fun b hm => bound b (by
    obtain ⟨h₁, h₂, -⟩ := corners_mem hp (List.mem_dedup.mp hm)
    exact ⟨h₁, h₂⟩)
  have hc := length_bitEncode_list_le (l := cutsOf i.1 rs) fun b hm => bound b (by
    obtain ⟨-, h₁, h₂, -⟩ := (mem_cuts _ _ b.1 b.2).mp hm
    exact ⟨h₁, h₂⟩)
  have ht : (cutsOf i.1 rs).length ≤ 2 * n := by
    rw [cuts_length, edgeLength, two_mul]
    exact Nat.add_le_add (List.length_filter_le _ _ |>.trans hP)
      (List.length_filter_le _ _ |>.trans hP)
  have h₁ := hb.trans (Nat.mul_le_mul_right _ ((box_count hp).trans hP))
  have h₂ := hc.trans (Nat.mul_le_mul_right _ ht)
  simp only [witness, length_bitEncode_prod]
  nlinarith

/-! ### The polynomial-time verifier and the decision problem -/

/-- **MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumEdgeLengthRectangularPartitioning_mem_NP :
    minimumEdgeLengthRectangularPartitioningDec ∈ Cslib.Complexity.NP := by
  have cell := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have boxesDec := polyDecodable_list (polyDecodable_prod cell cell)
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MinimumEdgeLengthRectangularPartitioningFeasible i)
    (check := Accept) (polyDecodable_prod (polyDecodable_list cell) polyDecodable_nat)
    (polyDecodable_prod boxesDec boxesDec) (Polynomial.C 100 * (Polynomial.X + 1) ^ 2)
    ?_ testAccept (fun _ _ => sound) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [minimumEdgeLengthRectangularPartitioningDec, hx]
  · rintro x i hx ⟨hw, rs, hp, hk⟩
    exact ⟨witness i.1 rs, complete hw hp hk, by simpa using short_witness hx hp⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning
