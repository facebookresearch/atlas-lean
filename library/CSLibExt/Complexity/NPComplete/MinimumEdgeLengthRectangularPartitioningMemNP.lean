/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.Perm.Subperm

/-!
# Minimum edge length rectangular partitioning belongs to NP

The certificate lists inclusive opposite corners of nonempty rectangles and ordered pairs of
adjacent cells separated by cuts. Rather than scan a possibly enormous coordinate range, we
start at each lower corner and check closure under right and upward steps within the box.
The cut list need only contain every separated pair: duplicate or extra entries spend budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Cell := ℕ × ℕ
private abbrev Box := Cell × Cell
private abbrev Cert := List Box × List (Cell × Cell)
private abbrev Input := MinimumEdgeLengthRectangularPartitioningInstance
private abbrev Raw := List Bool

/-! ### Composing tests on decoded data

A term produces a payload, not necessarily canonical. A test only needs to agree on successful
parses; decodability of both the instance and the certificate is checked separately. Extending
the context by a bound variable amounts to packing a pair of raw payloads.
-/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Term (f : A → B) : Prop :=
  ∃ t : Raw → Raw, IsPolyTime t ∧ ∀ s a, bitDecode s = some a → bitDecode (t s) = some (f a)

private def Test (P : A → Prop) : Prop :=
  ∃ t : Raw → Bool, IsPolyTime t ∧ ∀ s a, bitDecode s = some a → (t s = true ↔ P a)

private theorem varTerm : Term (fun a : A => a) :=
  ⟨_, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun _ _ h => h⟩

private theorem Term.fst {f : A → B × C} (h : Term f) : Term (fun a => (f a).1) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨_, ht.comp polyFirstFrame, fun s a hs => (decode_pair_fields (e s a hs)).1⟩

private theorem Term.snd {f : A → B × C} (h : Term f) : Term (fun a => (f a).2) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨_, ht.comp polyAfterFrame, fun s a hs => (decode_pair_fields (e s a hs)).2⟩

private theorem Term.pair {f : A → B} {g : A → C} (h : Term f) (k : Term g) :
    Term (fun a => (f a, g a)) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyPack ht hu, fun s a hs => ?_⟩
  simp [bitDecode_prod_eq, undelimit_delimit, e s a hs, d s a hs]

private theorem Term.lift {f : A → B} (h : Term f) : Term (fun a : A × C => f a.1) := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨_, polyFirstFrame.comp ht, fun s a hs => e _ _ (decode_pair_fields hs).1⟩

private theorem Test.and {P Q : A → Prop} (h : Test P) (k : Test Q) :
    Test (fun a => P a ∧ Q a) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, combine Bool.and ht hu, fun s a hs => ?_⟩
  simp only [Bool.and_eq_true, e s a hs, d s a hs]

private theorem Test.or {P Q : A → Prop} (h : Test P) (k : Test Q) :
    Test (fun a => P a ∨ Q a) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, combine Bool.or ht hu, fun s a hs => ?_⟩
  simp only [Bool.or_eq_true, e s a hs, d s a hs]

private theorem Test.neg {P : A → Prop} (h : Test P) : Test (fun a => ¬P a) := by
  obtain ⟨t, ht, e⟩ := h
  refine ⟨_, polyNotB ht, fun s a hs => ?_⟩
  simp [← e s a hs]

private theorem Test.imp {P Q : A → Prop} (h : Test P) (k : Test Q) :
    Test (fun a => P a → Q a) := by
  simpa only [← imp_iff_not_or] using h.neg.or k

private theorem Term.each {f : A → List B} {P : A → B → Prop} (h : Term f)
    (k : Test (fun z : A × B => P z.1 z.2)) : Test (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  have hi := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  let p := fun s b => u (delimit s ++ b)
  refine ⟨fun s => allF p s (t s), polyAllF (P := p)
    ((polyPack polyFirstFrame polyAfterFrame).comp hu) hi ht, fun s a hs => ?_⟩
  dsimp only
  rw [allF_decode (Q := fun b => decide (P a b)) (e s a hs)]
  · simp
  · intro r b hr
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact d (delimit s ++ r) (a, b) (by simp [bitDecode_prod_eq, undelimit_delimit, hs, hr])

private theorem Term.some {f : A → List B} {P : A → B → Prop} (h : Term f)
    (k : Test (fun z : A × B => P z.1 z.2)) : Test (fun a => ∃ b ∈ f a, P a b) := by
  simpa only [not_forall, exists_prop, not_not] using (h.each (P := fun a b => ¬P a b) k.neg).neg

private theorem Term.eqNat {f g : A → ℕ} (h : Term f) (k : Term g) :
    Test (fun a => f a = g a) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyNatEq ht hu, fun s a hs => ?_⟩
  simp only [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs)]

private theorem Term.lt {f g : A → ℕ} (h : Term f) (k : Term g) :
    Test (fun a => f a < g a) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyNatLt ht hu, fun s a hs => ?_⟩
  simp only [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs)]

private theorem Term.le {f g : A → ℕ} (h : Term f) (k : Term g) :
    Test (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (k.lt h).neg

private theorem Term.next {f g : A → ℕ} (h : Term f) (k : Term g) :
    Test (fun a => f a + 1 = g a) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd ht (polyConst [true]) hu, fun s a hs => ?_⟩
  simp only [decide_eq_true_iff, Option.some.inj (e s a hs), Option.some.inj (d s a hs),
    show decodeNat [true] = 1 from rfl]

private theorem Term.eqCell {f g : A → Cell} (h : Term f) (k : Term g) :
    Test (fun a => f a = g a) := by
  simpa only [Prod.ext_iff] using (h.fst.eqNat k.fst).and (h.snd.eqNat k.snd)

private theorem Term.eqBox {f g : A → Box} (h : Term f) (k : Term g) :
    Test (fun a => f a = g a) := by
  simpa only [Prod.ext_iff] using (h.fst.eqCell k.fst).and (h.snd.eqCell k.snd)

private theorem Term.mem {f : A → Cell} {g : A → List Cell} (h : Term f) (k : Term g) :
    Test (fun a => f a ∈ g a) := by
  simpa using k.some (P := fun a c => f a = c) (h.lift.eqCell varTerm.snd)

private theorem Term.nodup {f : A → List Cell} (h : Term f) : Test (fun a => (f a).Nodup) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  exact ⟨_, ht.comp hu, fun s a hs => d _ _ (e s a hs)⟩

private theorem Term.budget {f : A → List B} {g : A → ℕ} (h : Term f) (k : Term g) :
    Test (fun a => (f a).length ≤ g a) := by
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨u, hu, d⟩ := k
  refine ⟨_, polyNotB (polyFrameLt hu ht), fun s a hs => ?_⟩
  simp [frameLt_decode (e s a hs), Option.some.inj (d s a hs)]

end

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

private theorem Term.inside {f : A → Box} {g : A → Cell} (b : Term f) (c : Term g) :
    Test (fun a => Inside (f a) (g a)) :=
  (b.fst.fst.le c.fst).and ((c.fst.le b.snd.fst).and
    ((b.fst.snd.le c.snd).and (c.snd.le b.snd.snd)))

private theorem Term.east {f g : A → Cell} (c : Term f) (d : Term g) :
    Test (fun a => East (f a) (g a)) :=
  (c.fst.next d.fst).and (c.snd.eqNat d.snd)

private theorem Term.north {f g : A → Cell} (c : Term f) (d : Term g) :
    Test (fun a => North (f a) (g a)) :=
  (c.fst.eqNat d.fst).and (c.snd.next d.snd)

private theorem Term.corners {p : A → List Cell} (P : Term p) :
    Test (fun a => NoCornerContact (p a)) := by
  simp only [corner_iff]
  apply P.each
  apply P.lift.each
  have c := (varTerm (A := (A × Cell) × Cell)).fst.snd
  have d := (varTerm (A := (A × Cell) × Cell)).snd
  exact (c.fst.next d.fst).imp (((c.snd.next d.snd).or (d.snd.next c.snd)).imp
    (((c.fst.pair d.snd).mem P.lift.lift).or ((d.fst.pair c.snd).mem P.lift.lift)))

private theorem Term.closedBox {p : A → List Cell} {f : A → Box} (P : Term p) (b : Term f) :
    Test (fun a => ClosedBox (p a) (f a)) := by
  unfold ClosedBox
  refine (b.fst.mem P).and ?_
  apply P.each
  have c := (varTerm (A := A × Cell)).snd
  refine (b.lift.inside c).imp (Test.and ((c.fst.lt b.lift.snd.fst).imp ?_)
    ((c.snd.lt b.lift.snd.snd).imp ?_))
  · apply P.lift.some
    exact c.lift.east varTerm.snd
  · apply P.lift.some
    exact c.lift.north varTerm.snd

private theorem Term.valid {p : A → List Cell} {f : A → List Box} (P : Term p) (bs : Term f) :
    Test (fun a => Valid (p a) (f a)) := by
  unfold Valid
  refine Test.and ?_ (Test.and ?_ ?_)
  · apply bs.each
    exact P.lift.closedBox varTerm.snd
  · apply P.each
    apply bs.lift.some
    exact varTerm.snd.inside varTerm.fst.snd
  · apply P.each
    apply bs.lift.each
    apply bs.lift.lift.each
    have z := varTerm (A := ((A × Cell) × Box) × Box)
    exact (z.fst.snd.inside z.fst.fst.snd).imp ((z.snd.inside z.fst.fst.snd).imp
      (z.fst.snd.eqBox z.snd))

private theorem Term.accounted {p : A → List Cell} {f g : A → List Box} (P : Term p)
    (bs : Term f) (cuts : Term g) : Test (fun a => Accounted (p a) (f a) (g a)) := by
  unfold Accounted
  apply P.each
  apply P.lift.each
  have z := varTerm (A := (A × Cell) × Cell)
  refine ((z.fst.snd.east z.snd).or (z.fst.snd.north z.snd)).imp (Test.or ?_ ?_)
  · apply bs.lift.lift.some
    exact (varTerm.snd.inside z.fst.snd.lift).and (varTerm.snd.inside z.snd.lift)
  · simpa using cuts.lift.lift.some (P := fun a b => (a.1.2, a.2) = b)
      ((z.fst.snd.pair z.snd).lift.eqBox varTerm.snd)

end

private theorem testAccept : Test (fun a : Input × Cert => Accept a.1 a.2) := by
  have z := varTerm (A := Input × Cert)
  have p := z.fst.fst
  exact (p.nodup.and p.corners).and ((p.valid z.snd.fst).and
    ((p.accounted z.snd.fst z.snd.snd).and (z.snd.snd.budget z.fst.snd)))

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

-- Dividing the canonical length by four absorbs the extra bits of two noncanonical naturals.
private theorem cell_size {s : Raw} {P : List Cell} (h : bitDecode s = some P) {c : Cell}
    (hc : c ∈ P) : (bitEncode c).length ≤ 4 * s.length + 3 := by
  let cost := fun a : Cell => (bitEncode a).length / 4
  have hs : (P.map cost).sum ≤ s.length := by
    apply sum_le_of_decode cost _ h
    intro q a ha
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts ha
    have hx := MinimumEquivalentDigraph.size_decodeNat_le u
    have hy := MinimumEquivalentDigraph.size_decodeNat_le v
    rw [Option.some.inj hu] at hx
    rw [Option.some.inj hv] at hy
    simp only [cost, BinaryNatEncoding.bitEncode_pair_nat_length, List.length_append,
      length_delimit]
    omega
  have hl : cost c ≤ s.length := (List.le_sum_of_mem (List.mem_map_of_mem hc)).trans hs
  unfold cost at hl
  omega

private theorem short_witness {x : Raw} {i : Input} {rs : List Rect}
    (hx : bitDecode x = some i) (hp : IsRectPartition i.1 rs) :
    (bitEncode (witness i.1 rs)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨s, k, rfl, hs, -⟩ := decoded_pair_parts hx
  let n := (delimit s ++ k).length
  have hl : s.length ≤ n := by simp [n, length_delimit]; omega
  have hP := (decoded_list_length_le hs).trans hl
  have bound (b : Box) (hc : b.1 ∈ i.1 ∧ b.2 ∈ i.1) :
      (bitEncode b).length ≤ 12 * n + 10 := by
    have h₁ := cell_size hs hc.1
    have h₂ := cell_size hs hc.2
    change (delimit (bitEncode b.1) ++ bitEncode b.2).length ≤ _
    rw [List.length_append, length_delimit]
    omega
  have hb := MinimumEquivalentDigraph.length_encode_list_le (boxes rs).dedup (12 * n + 10)
    (fun b hm => bound b (by
      obtain ⟨h₁, h₂, -⟩ := corners_mem hp (List.mem_dedup.mp hm)
      exact ⟨h₁, h₂⟩))
  have hc := MinimumEquivalentDigraph.length_encode_list_le (cutsOf i.1 rs) (12 * n + 10)
    (fun b hm => bound b (by
      obtain ⟨-, h₁, h₂, -⟩ := (mem_cuts _ _ b.1 b.2).mp hm
      exact ⟨h₁, h₂⟩))
  have ht : (cutsOf i.1 rs).length ≤ 2 * n := by
    rw [cuts_length, edgeLength, two_mul]
    exact Nat.add_le_add (List.length_filter_le _ _ |>.trans hP)
      (List.length_filter_le _ _ |>.trans hP)
  have h₁ := hb.trans (Nat.mul_le_mul_right _ ((box_count hp).trans hP))
  have h₂ := hc.trans (Nat.mul_le_mul_right _ ht)
  change (delimit (bitEncode (boxes rs).dedup) ++ bitEncode (cutsOf i.1 rs)).length ≤
    100 * (n + 1) ^ 2
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### The polynomial-time verifier and the decision problem -/

private theorem verifier : ∃ v : Raw × Raw → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ (i : Input) (c : Cert), bitDecode x = some i ∧ bitDecode w = some c ∧
      Accept i c := by
  obtain ⟨t, ht, hspec⟩ := testAccept
  have cell := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have boxesDec := polyDecodable_list (polyDecodable_prod cell cell)
  have parse : PolyDecodable (Input × Cert) := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list cell) polyDecodable_nat)
    (polyDecodable_prod boxesDec boxesDec)
  let check := fun s => (bitDecode (α := Input × Cert) s).isSome && t s
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have packed := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨fun q => check (delimit q.1 ++ q.2), polyFromRaw
    (combine Bool.and (parse _ packed) (packed.comp ht)) ?_, fun x w => ?_⟩
  · rintro ⟨x, w⟩
    change check (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
    simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · have hd := bitDecode_prod_eq (α := Input) (β := Cert) (delimit x ++ w)
    rw [undelimit_delimit] at hd
    cases hx : bitDecode (α := Input) x with
    | none => simp [check, hd, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [check, hd, hx, hw]
      | some c =>
        simp only [Option.bind_some, hx, hw, Option.map_some] at hd
        simp [check, hd, hspec _ _ hd]

/-- **MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumEdgeLengthRectangularPartitioning_mem_NP :
    minimumEdgeLengthRectangularPartitioningDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hv, hs⟩ := verifier
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  constructor
  · intro ha
    cases hx : bitDecode (α := Input) x with
    | none => simp [minimumEdgeLengthRectangularPartitioningDec, hx] at ha
    | some i =>
      simp only [minimumEdgeLengthRectangularPartitioningDec, hx, decide_eq_true_eq] at ha
      obtain ⟨hw, rs, hp, hk⟩ := ha
      refine ⟨bitEncode (witness i.1 rs), ?_, (hs _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, complete hw hp hk⟩⟩
      simpa using short_witness hx hp
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, c, hx, -, ha⟩ := (hs x w).mp hw
    simpa only [minimumEdgeLengthRectangularPartitioningDec, hx, decide_eq_true_eq] using sound ha

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning
