/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HitoriDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# HITORI belongs to NP

The certificate gives the dimensions and a list of triples `(row, column, level)`. Level zero
marks a shaded cell. A unique cell has level one, and each higher level must have a positive
lower neighbour. Thus paths to the root certify connectivity. Conversely, distances in the
unshaded region, shifted by one, give levels bounded by the number of cells.

Rather than generating indices in the verifier, we require the list to contain the origin and
to be closed under steps down and right within the rectangle. Repeated coordinates must agree.
All tests use frame scans and binary arithmetic, including on noncanonical inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Hitori

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd length_encode_list_le)

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Certificate := ℕ × ℕ × List Entry

private abbrev Same (a b : Entry) := a.1 = b.1 ∧ a.2.1 = b.2.1

private abbrev Near (a b : Entry) :=
  ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2.1 = b.2.1) ∨
  ((a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1) ∧ a.1 = b.1)

private def number (i : HitoriInstance) (e : Entry) : ℕ := (i.getD e.1 []).getD e.2.1 0

-- The last two implications are the uniqueness and separation rules.
private abbrev Compatible (a b : Entry) (u v : ℕ) :=
  (Same a b → a.2.2 = b.2.2) ∧
  (a.2.2 = 1 ∧ b.2.2 = 1 → Same a b) ∧
  (¬Same a b ∧ (a.1 = b.1 ∨ a.2.1 = b.2.1) ∧ u = v → a.2.2 = 0 ∨ b.2.2 = 0) ∧
  (Near a b → ¬(a.2.2 = 0 ∧ b.2.2 = 0))

private def Valid (i : HitoriInstance) (m n : ℕ) (L : List Entry) : Prop :=
  i.length = m ∧ (∀ row ∈ i, row.length = n) ∧
  (∃ e ∈ L, e.1 = 0 ∧ e.2.1 = 0) ∧ (∃ e ∈ L, e.2.2 = 1) ∧
  ∀ e ∈ L, (e.1 < m ∧ e.2.1 < n) ∧
    (e.1 + 1 = m ∨ ∃ f ∈ L, e.1 + 1 = f.1 ∧ e.2.1 = f.2.1) ∧
    (e.2.1 + 1 = n ∨ ∃ f ∈ L, e.2.1 + 1 = f.2.1 ∧ e.1 = f.1) ∧
    (e.2.2 = 0 ∨ e.2.2 = 1 ∨ ∃ f ∈ L, Near e f ∧ 0 < f.2.2 ∧ f.2.2 < e.2.2) ∧
    ∀ f ∈ L, Compatible e f (number i e) (number i f)

private def recordCell {i : HitoriInstance} (x : Cell i) (d : ℕ) : Entry := (x.1, x.2, d)

private theorem near_iff {i : HitoriInstance} {x y : Cell i} {d k : ℕ} :
    Near (recordCell x d) (recordCell y k) ↔ (Grid i).Adj x y := by
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Near, recordCell,
    Fin.ext_iff]

private theorem same_iff {i : HitoriInstance} {x y : Cell i} {d k : ℕ} :
    Same (recordCell x d) (recordCell y k) ↔ x = y := by
  simp only [Same, recordCell, Prod.ext_iff, Fin.ext_iff]

private theorem covers {i : HitoriInstance} {m n : ℕ} {L : List Entry} (h : Valid i m n L)
    (r c : ℕ) (hr : r < m) (hc : c < n) : ∃ d, (r, c, d) ∈ L := by
  obtain ⟨-, -, ⟨⟨a, b, d⟩, he, ha, hb⟩, -, hall⟩ := h
  change a = 0 at ha
  change b = 0 at hb
  subst a b
  induction c with
  | zero =>
    induction r with
    | zero => exact ⟨d, he⟩
    | succ r ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      rcases (hall _ hk).2.1 with hlast | ⟨⟨x, y, z⟩, hf, hx, hy⟩
      · exact absurd hlast (Nat.ne_of_lt hr)
      · exact ⟨z, by simpa only [show r + 1 = x from hx, show 0 = y from hy] using hf⟩
  | succ c ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    rcases (hall _ hk).2.2.1 with hlast | ⟨⟨x, y, z⟩, hf, hy, hx⟩
    · exact absurd hlast (Nat.ne_of_lt hc)
    · exact ⟨z, by simpa only [show r = x from hx, show c + 1 = y from hy] using hf⟩

private theorem sound {i : HitoriInstance} {m n : ℕ} {L : List Entry} (h : Valid i m n L) :
    WellFormed i ∧ HitoriFeasible i := by
  classical
  have hc := covers h
  obtain ⟨hm, hn, -, ⟨a, ha, ha₁⟩, hall⟩ := h
  have hm₀ : 0 < i.length := hm.symm ▸ Nat.zero_lt_of_lt (hall _ ha).1.1
  have hn' : cols i = n := by
    apply hn
    cases i with
    | nil => exact False.elim (Nat.lt_irrefl 0 hm₀)
    | cons => exact List.mem_cons_self
  have hn₀ : 0 < cols i := hn'.symm ▸ Nat.zero_lt_of_lt (hall _ ha).1.2
  subst m n
  have hcover : ∀ x : Cell i, ∃ d, recordCell x d ∈ L :=
    fun x => hc _ _ x.1.isLt x.2.isLt
  choose level hlevel using hcover
  have hpair (x y : Cell i) := (hall _ (hlevel x)).2.2.2.2 _ (hlevel y)
  have liftEntry (e : Entry) (he : e ∈ L) : ∃ x : Cell i, recordCell x (level x) = e := by
    let x : Cell i := (⟨e.1, (hall _ he).1.1⟩, ⟨e.2.1, (hall _ he).1.2⟩)
    have hd : level x = e.2.2 := (hall _ (hlevel x)).2.2.2.2 _ he |>.1 ⟨rfl, rfl⟩
    exact ⟨x, by rw [hd]; rfl⟩
  let s (x : Cell i) := decide (level x = 0)
  refine ⟨⟨hm₀, hn₀, hn⟩, s, ?_, ?_, ?_⟩
  · intro x y hne hline heq
    simp only [s, decide_eq_true_eq]
    exact (hpair x y).2.2.1 ⟨mt same_iff.mp hne, hline.imp (congrArg Fin.val)
      (congrArg Fin.val), heq⟩
  · intro x y hadj
    simp only [s, decide_eq_true_eq]
    exact (hpair x y).2.2.2 (near_iff.mpr hadj)
  · obtain ⟨r, hr⟩ := liftEntry a ha
    have hr₁ : level r = 1 := congrArg (fun e : Entry => e.2.2) hr |>.trans ha₁
    let S := {x : Cell i | s x = false}
    let root : S := ⟨r, by simp [S, s, hr₁]⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨root, ?_⟩
    intro x
    induction x using WellFounded.induction (measure (fun x : S => level x.val)).wf with
    | h x ih =>
      rcases (hall _ (hlevel x.val)).2.2.2.1 with hz | ho | ⟨f, hf, hadj, hp, hl⟩
      · have hx : s x.val = false := x.property
        simp [s, show level x.val = 0 from hz] at hx
      · have hx : x = root := Subtype.ext (same_iff.mp ((hpair x.val r).2.1 ⟨ho, hr₁⟩))
        rw [hx]
      · obtain ⟨y, rfl⟩ := liftEntry f hf
        let z : S := ⟨y, by simp [S, s, Nat.ne_of_gt (show 0 < level y from hp)]⟩
        have hy : ((Grid i).induce S).Adj x z := near_iff.mp hadj
        exact (ih z hl).trans hy.symm.reachable

private theorem complete {i : HitoriInstance} (hw : WellFormed i) {s : Cell i → Bool}
    (hs : Solves i s) : ∃ L, Valid i (rows i) (cols i) L ∧ L.length = rows i * cols i ∧
      ∀ e ∈ L, e.2.2 ≤ rows i * cols i := by
  classical
  let S := {x : Cell i | s x = false}
  let G := (Grid i).induce S
  have conn : G.Connected := hs.2.2
  obtain ⟨r⟩ := conn.nonempty
  let d (x : Cell i) := if h : s x = false then G.dist r ⟨x, h⟩ + 1 else 0
  have hd (x : S) : d x.val = G.dist r x + 1 := by simp [d, show s x.val = false from x.2]
  have hz (x : Cell i) : d x = 0 ↔ s x = true := by simp [d]
  have ho (x : Cell i) (h : d x = 1) : r.val = x := by
    have hx : s x = false := by
      apply Bool.eq_false_iff.mpr
      exact mt (hz x).mpr (by rw [h]; decide)
    rw [hd ⟨x, hx⟩] at h
    exact congrArg Subtype.val (conn.dist_eq_zero_iff.mp (Nat.succ.inj h))
  let E (x : Cell i) := recordCell x (d x)
  let L := (Finset.univ : Finset (Cell i)).toList.map E
  have hmem (x : Cell i) : E x ∈ L := List.mem_map_of_mem (by simp)
  have hex (e : Entry) (he : e ∈ L) : ∃ x, E x = e := by
    obtain ⟨x, -, hx⟩ := List.mem_map.mp he
    exact ⟨x, hx⟩
  refine ⟨L, ⟨rfl, hw.2.2, ⟨_, hmem (⟨0, hw.1⟩, ⟨0, hw.2.1⟩), rfl, rfl⟩,
    ⟨_, hmem r.val, show d r.val = 1 by simp [hd]⟩, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨x, rfl⟩ := hex e he
    refine ⟨⟨x.1.isLt, x.2.isLt⟩, ?_, ?_, ?_, ?_⟩
    · rcases (Nat.succ_le_of_lt x.1.isLt).eq_or_lt with ht | ht
      · exact Or.inl ht
      · exact Or.inr ⟨_, hmem (⟨_, ht⟩, x.2), rfl, rfl⟩
    · rcases (Nat.succ_le_of_lt x.2.isLt).eq_or_lt with ht | ht
      · exact Or.inl ht
      · exact Or.inr ⟨_, hmem (x.1, ⟨_, ht⟩), rfl, rfl⟩
    · by_cases hx : s x = false
      · let v : S := ⟨x, hx⟩
        right
        by_cases hv : v = r
        · left
          change d v.val = 1
          rw [hv, hd, SimpleGraph.dist_self]
        · obtain ⟨p, ha, hp⟩ := SimpleGraph.exists_parent conn hv
          right
          refine ⟨_, hmem p.val, near_iff.mpr ha, ?_⟩
          change 0 < d p.val ∧ d p.val < d v.val
          rw [hd, hd, ← hp]
          omega
      · exact Or.inl ((hz x).mpr (Bool.eq_true_of_not_eq_false hx))
    · intro f hf
      obtain ⟨y, rfl⟩ := hex f hf
      refine ⟨fun h => congrArg d (same_iff.mp h), fun h => ?_, ?_, ?_⟩
      · exact same_iff.mpr ((ho x h.1).symm.trans (ho y h.2))
      · rintro ⟨hne, hl, heq⟩
        exact (hs.1 x y (mt same_iff.mpr hne) (hl.imp Fin.ext Fin.ext) heq).imp
          (hz x).mpr (hz y).mpr
      · exact fun ha h => hs.2.1 x y (near_iff.mp ha) ⟨(hz x).mp h.1, (hz y).mp h.2⟩
  · simp [L, Cell]
  · intro e he
    obtain ⟨x, rfl⟩ := hex e he
    change d x ≤ _
    by_cases hx : s x = false
    · let v : S := ⟨x, hx⟩
      obtain ⟨p, hp, hl⟩ := (conn.preconnected r v).exists_path_of_dist
      have hcard := Fintype.card_le_of_injective (fun z : S => z.val) Subtype.val_injective
      change d v.val ≤ _
      rw [hd, ← hl]
      exact (Nat.succ_le_of_lt hp.length_lt).trans (by simpa [Cell] using hcard)
    · simp [d, hx]

/-! ### Checking arbitrary bit strings -/

private abbrev Bits := List Bool

private def triple (b : Bits) : Entry :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (afterFrame (afterFrame b)))

private def lookup (x b : Bits) : Bits :=
  frameAt (firstFrame (afterFrame b)) (frameAt (firstFrame b) x)

-- The context of the inner loop is the grid followed by one certificate entry.
private def pairTest (c b : Bits) : Bool :=
  decide (Compatible (triple (afterFrame c)) (triple b)
    (decodeNat (lookup (firstFrame c) (afterFrame c))) (decodeNat (lookup (firstFrame c) b)))

private def down (a b : Entry) : Bool := decide (a.1 + 1 = b.1 ∧ a.2.1 = b.2.1)
private def rightward (a b : Entry) : Bool := decide (a.2.1 + 1 = b.2.1 ∧ a.1 = b.1)
private def closer (a b : Entry) : Bool := decide (Near a b ∧ 0 < b.2.2 ∧ b.2.2 < a.2.2)

private def someEntry (p : Entry → Entry → Bool) (a l : Bits) : Bool :=
  anyF (fun u v => p (triple u) (triple v)) a l

-- The outer loop carries the grid and the entire certificate, including its dimensions.
private def entryTest (c a : Bits) : Bool :=
  let e := triple a
  let w := afterFrame c
  let m := decodeNat (firstFrame w)
  let n := decodeNat (firstFrame (afterFrame w))
  let l := afterFrame (afterFrame w)
  decide (e.1 < m ∧ e.2.1 < n) &&
    ((decide (e.1 + 1 = m) || someEntry down a l) &&
    ((decide (e.2.1 + 1 = n) || someEntry rightward a l) &&
    ((decide (e.2.2 = 0) || (decide (e.2.2 = 1) || someEntry closer a l)) &&
      allF pairTest (delimit (firstFrame c) ++ a) l)))

private def originTest (_ b : Bits) : Bool := decide ((triple b).1 = 0 ∧ (triple b).2.1 = 0)
private def rootTest (_ b : Bits) : Bool := decide ((triple b).2.2 = 1)

private def raw (x w : Bits) : Bool :=
  let l := afterFrame (afterFrame w)
  frameCountEq (firstFrame w) x && (allF frameCountEq (firstFrame (afterFrame w)) x &&
    (anyF originTest [] l && (anyF rootTest [] l && allF entryTest (delimit x ++ w) l)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HitoriInstance) q.1).isSome &&
    ((bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2)

private theorem triple_decode {b : Bits} {e : Entry} (h : bitDecode b = some e) : triple b = e := by
  obtain ⟨hr, hrest⟩ := decode_pair_fields h
  obtain ⟨hc, hd⟩ := decode_pair_fields hrest
  exact Prod.ext (Option.some.inj hr) (Prod.ext (Option.some.inj hc) (Option.some.inj hd))

-- Empty strings decode to the required defaults both for rows and for numbers. This
-- lets us read even an out-of-bounds certificate entry before the bounds test rejects it.
private theorem frameAt_getD {α : Type} [BitstringEncoding α] {d : α}
    (hd : bitDecode [] = some d) {x : Bits} {l : List α} (h : bitDecode x = some l) (j : Bits) :
    bitDecode (frameAt j x) = some (l.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    have ht := frameLt_decode h j
    rw [decide_eq_false hj] at ht
    unfold frameAt
    cases hb : undelimitBlocks x with
    | none => exact hd
    | some bs =>
      simp only [frameLt, hb, decide_eq_false_iff_not, not_lt] at ht
      simpa only [List.getD_eq_default _ _ ht] using hd

private theorem lookup_decode {x b : Bits} {i : HitoriInstance} {e : Entry}
    (hx : bitDecode x = some i) (hb : bitDecode b = some e) :
    decodeNat (lookup x b) = number i e := by
  rw [← triple_decode hb]
  have hr := frameAt_getD (d := []) rfl hx (firstFrame b)
  exact Option.some.inj (frameAt_getD (d := 0) rfl hr (firstFrame (afterFrame b)))

private theorem someEntry_decode (p : Entry → Entry → Bool) {a l : Bits} {e : Entry}
    {L : List Entry} (ha : bitDecode a = some e) (hl : bitDecode l = some L) :
    someEntry p a l = L.any (p e) := by
  apply anyF_decode hl
  intro b f hb
  rw [triple_decode ha, triple_decode hb]

private theorem raw_iff {x w : Bits} {i : HitoriInstance} {m n : ℕ} {L : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (m, n, L)) :
    raw x w = true ↔ Valid i m n L := by
  obtain ⟨hm, hrest⟩ := decode_pair_fields hw
  obtain ⟨hn, hl⟩ := decode_pair_fields hrest
  have hrows := allF_decode (P := frameCountEq) (c := firstFrame (afterFrame w))
    (Q := fun row => decide (row.length = n)) hx fun b row hb => by
      rw [frameCountEq_decode hb, Option.some.inj hn]
  have horigin := anyF_decode (P := originTest) (c := [])
    (Q := fun e => decide (e.1 = 0 ∧ e.2.1 = 0)) hl fun b e hb => by
      rw [originTest, triple_decode hb]
  have hroot := anyF_decode (P := rootTest) (c := [])
    (Q := fun e => decide (e.2.2 = 1)) hl fun b e hb => by rw [rootTest, triple_decode hb]
  let test (e : Entry) := decide (e.1 < m ∧ e.2.1 < n) &&
    ((decide (e.1 + 1 = m) || L.any (down e)) &&
    ((decide (e.2.1 + 1 = n) || L.any (rightward e)) &&
    ((decide (e.2.2 = 0) || (decide (e.2.2 = 1) || L.any (closer e))) &&
      L.all fun f => decide (Compatible e f (number i e) (number i f)))))
  have hall : allF entryTest (delimit x ++ w) (afterFrame (afterFrame w)) = L.all test := by
    apply allF_decode hl
    intro a e ha
    have hp := allF_decode (P := pairTest) (c := delimit x ++ a)
      (Q := fun f => decide (Compatible e f (number i e) (number i f))) hl fun b f hb => by
        simp only [pairTest, firstFrame_delimit, afterFrame_delimit, triple_decode ha,
          triple_decode hb, lookup_decode hx ha, lookup_decode hx hb]
    simp only [entryTest, afterFrame_delimit, firstFrame_delimit, triple_decode ha,
      Option.some.inj hm, Option.some.inj hn, someEntry_decode _ ha hl, hp, test]
  simp only [raw, frameCountEq_decode hx, Option.some.inj hm, hrows, horigin, hroot, hall,
    test, down, rightward, closer, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Valid]

/-! ### Polynomial time on the raw encoding -/

private theorem polyStep {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) :=
  polyNatAdd ha (polyConst [true]) hb

private theorem polyNear {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (Near (triple (a s)) (triple (b s))) := by
  have ar := ha.comp polyFirstFrame
  have br := hb.comp polyFirstFrame
  have ac := (ha.comp polyAfterFrame).comp polyFirstFrame
  have bc := (hb.comp polyAfterFrame).comp polyFirstFrame
  simp only [Near, Bool.decide_or, Bool.decide_and]
  exact combine Bool.or
    (combine Bool.and (combine Bool.or (polyStep ar br) (polyStep br ar)) (polyNatEq ac bc))
    (combine Bool.and (combine Bool.or (polyStep ac bc) (polyStep bc ac)) (polyNatEq ar br))

private theorem polyPairTest : IsPolyTime fun s => pairTest (firstFrame s) (afterFrame s) := by
  have x := polyFirstFrame.comp polyFirstFrame
  have a := polyFirstFrame.comp polyAfterFrame
  have b := polyAfterFrame
  have ar := a.comp polyFirstFrame
  have ac := (a.comp polyAfterFrame).comp polyFirstFrame
  have ad := (a.comp polyAfterFrame).comp polyAfterFrame
  have br := b.comp polyFirstFrame
  have bc := (b.comp polyAfterFrame).comp polyFirstFrame
  have bd := (b.comp polyAfterFrame).comp polyAfterFrame
  have er := polyNatEq ar br
  have ec := polyNatEq ac bc
  have same := combine Bool.and er ec
  have value := polyNatEq (polyFrameAt ac (polyFrameAt ar x)) (polyFrameAt bc (polyFrameAt br x))
  have zero := polyConst []
  have one := polyConst [true]
  have hz := polyNatEq ad zero
  have hk := polyNatEq bd zero
  have agree := combine Bool.or (polyNotB same) (polyNatEq ad bd)
  have root := combine Bool.or (polyNotB (combine Bool.and (polyNatEq ad one) (polyNatEq bd one)))
    same
  have uniq := combine Bool.or (polyNotB (combine Bool.and (polyNotB same)
    (combine Bool.and (combine Bool.or er ec) value))) (combine Bool.or hz hk)
  have sep := combine Bool.or (polyNotB (polyNear a b)) (polyNotB (combine Bool.and hz hk))
  simp only [pairTest, Compatible, Same, imp_iff_not_or, Bool.decide_and, Bool.decide_or,
    decide_not]
  exact combine Bool.and agree (combine Bool.and root (combine Bool.and uniq sep))

private theorem polyEntryTest : IsPolyTime fun s => entryTest (firstFrame s) (afterFrame s) := by
  have a := polyFirstFrame
  have b := polyAfterFrame
  have ar := a.comp polyFirstFrame
  have ac := (a.comp polyAfterFrame).comp polyFirstFrame
  have ad := (a.comp polyAfterFrame).comp polyAfterFrame
  have br := b.comp polyFirstFrame
  have bc := (b.comp polyAfterFrame).comp polyFirstFrame
  have bd := (b.comp polyAfterFrame).comp polyAfterFrame
  have hd : IsPolyTime fun s => down (triple (firstFrame s)) (triple (afterFrame s)) := by
    simp only [down, Bool.decide_and]
    exact combine Bool.and (polyStep ar br) (polyNatEq ac bc)
  have hr : IsPolyTime fun s => rightward (triple (firstFrame s)) (triple (afterFrame s)) := by
    simp only [rightward, Bool.decide_and]
    exact combine Bool.and (polyStep ac bc) (polyNatEq ar br)
  have hp : IsPolyTime fun s => closer (triple (firstFrame s)) (triple (afterFrame s)) := by
    simp only [closer, Bool.decide_and]
    exact combine Bool.and (polyNear a b)
      (combine Bool.and (polyNatLt (polyConst []) bd) (polyNatLt bd ad))
  have m := (a.comp polyAfterFrame).comp polyFirstFrame
  have n := ad.comp polyFirstFrame
  have l := ad.comp polyAfterFrame
  have bounds := combine Bool.and (polyNatLt br m) (polyNatLt bc n)
  have below := combine Bool.or (polyStep br m)
    (polyAnyF (P := fun u v => down (triple u) (triple v)) hd b l)
  have next := combine Bool.or (polyStep bc n)
    (polyAnyF (P := fun u v => rightward (triple u) (triple v)) hr b l)
  have parent := combine Bool.or (polyNatEq bd (polyConst []))
    (combine Bool.or (polyNatEq bd (polyConst [true]))
      (polyAnyF (P := fun u v => closer (triple u) (triple v)) hp b l))
  have pairs := polyAllF polyPairTest (polyPack ar b) l
  simp only [entryTest, Bool.decide_and]
  exact combine Bool.and bounds (combine Bool.and below (combine Bool.and next
    (combine Bool.and parent pairs)))

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have o : IsPolyTime fun s => originTest (firstFrame s) (afterFrame s) := by
    simp only [originTest, Bool.decide_and]
    exact combine Bool.and (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyConst []))
      (polyNatEq ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame) (polyConst []))
  have r : IsPolyTime fun s => rootTest (firstFrame s) (afterFrame s) :=
    polyNatEq ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame) (polyConst [true])
  have l := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hm := polyFrameCountEq (hw.comp polyFirstFrame) hx
  have hn := polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame)
    ((hw.comp polyAfterFrame).comp polyFirstFrame) hx
  exact combine Bool.and hm (combine Bool.and hn (combine Bool.and (polyAnyF o (polyConst []) l)
    (combine Bool.and (polyAnyF r (polyConst []) l) (polyAllF polyEntryTest (polyPack hx hw) l))))

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hbits
  have w := polyAfterFrame.comp hbits
  have nums := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list nums))
  have grid := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  apply polyFromRaw (combine Bool.and (grid _ x) (combine Bool.and (cert _ w) (polyRaw x w)))
  rintro ⟨u, v⟩
  have h : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [verify, Function.comp_apply, h, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### Certificate length and membership -/

private theorem certificate_bound {x : Bits} {i : HitoriInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {L : List Entry} (hv : Valid i (rows i) (cols i) L)
    (hlen : L.length = rows i * cols i) (hd : ∀ e ∈ L, e.2.2 ≤ rows i * cols i) :
    (bitEncode (rows i, cols i, L)).length ≤ 4 * x.length + 2 + x.length * (10 * x.length + 5) := by
  -- Each cell consumes at least a frame terminator, even if its value is zero.
  have hcells : rows i * cols i ≤ x.length := by
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    rw [List.map_congr_left (g := fun _ => cols i) hw.2.2] at h
    simpa [rows, smul_eq_mul] using h
  have hm : rows i ≤ x.length := (decoded_list_length_le hx)
  have hn : cols i ≤ x.length := (Nat.le_mul_of_pos_left _ hw.1).trans hcells
  have hs {k : ℕ} (hk : k ≤ x.length) : k.size ≤ x.length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hk
  have hentry : ∀ e ∈ L, (bitEncode e).length ≤ 5 * x.length + 2 := by
    intro e he
    obtain ⟨hr, hc⟩ := (hv.2.2.2.2 e he).1
    have h₁ := hs (hr.le.trans hm)
    have h₂ := hs (hc.le.trans hn)
    have h₃ := hs ((hd e he).trans hcells)
    change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hlist : (bitEncode L).length ≤ x.length * (10 * x.length + 5) :=
    (length_encode_list_le _ L hentry).trans (Nat.mul_le_mul (hlen.le.trans hcells) (by omega))
  change (delimit (bitEncode (rows i)) ++ (delimit (bitEncode (cols i)) ++ bitEncode L)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hs hm
  have := hs hn
  omega

/-- **HITORI belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem hitori_mem_NP : hitoriDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 4 * Polynomial.X + Polynomial.C 2 +
    Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5), verify, polyVerify, ?_⟩
  intro x
  cases hx : bitDecode (α := HitoriInstance) x with
  | none => simp [hitoriDec, hx, verify]
  | some i =>
    simp only [hitoriDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hs⟩
      obtain ⟨L, hv, hlen, hd⟩ := complete hw hs
      refine ⟨bitEncode (rows i, cols i, L), ?_, ?_⟩
      · simpa using certificate_bound hx hw hv hlen hd
      · have h := (raw_iff hx (bitDecode_bitEncode (rows i, cols i, L))).mpr hv
        simp [verify, hx, bitDecode_bitEncode, h]
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some cert =>
        obtain ⟨m, n, L⟩ := cert
        exact sound ((raw_iff hx hw).mp (by simpa [verify, hx, hw] using h))

end MetaMathlibExt.Complexity.NPComplete.Hitori
