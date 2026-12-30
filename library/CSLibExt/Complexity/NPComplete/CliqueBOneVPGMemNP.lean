/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueBOneVPGDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Certifying CLIQUE on one-bend grid intersection graphs

The certificate gives a sorted copy of the edges, a sorted clique, a table of labelled
paths covering the endpoints of the edges, and points distinguishing the paths. Only
vertices on edges need paths: the remaining vertices can have fresh singleton paths.
Compressing the coordinates of the table together with the distinguishing points keeps
both the intersection pattern and the distinctions, with polynomially many ranks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG

open BitstringEncoding Computability BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests
open Decoded.Test renaming le → testLe

abbrev Bits := List Bool

variable {A : Type} [BitstringEncoding A] {f g : A → ℕ}

theorem testIff {P Q : A → Prop} (h : Checks P) (k : Checks Q) :
    Checks fun a => P a ↔ Q a := by
  simpa only [iff_iff_implies_and_implies] using (h.imp k).and (k.imp h)

/-! ### Geometry expressed by coordinate comparisons -/

abbrev Point := ℕ × ℕ

def overlap (a b c d : ℕ) : Prop := min a b ≤ max c d ∧ min c d ≤ max a b

def crosses (a b c d : Point) : Prop :=
  overlap a.1 b.1 c.1 d.1 ∧ overlap a.2 b.2 c.2 d.2

def hit (p q : BendPath) : Prop :=
  (crosses p.1 p.2.1 q.1 q.2.1 ∨ crosses p.1 p.2.1 q.2.1 q.2.2) ∨
  (crosses p.2.1 p.2.2 q.1 q.2.1 ∨ crosses p.2.1 p.2.2 q.2.1 q.2.2)

theorem crosses_iff (a b c d : Point) : crosses a b c d ↔
    (legPoints a b ∩ legPoints c d).Nonempty := by
  simp only [crosses, overlap, Set.Nonempty, Set.mem_inter_iff, legPoints, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨(max (min a.1 b.1) (min c.1 d.1), max (min a.2 b.2) (min c.2 d.2)),
      by dsimp; omega⟩
  · rintro ⟨r, h⟩
    omega

theorem hit_iff (p q : BendPath) : hit p q ↔ (pathPoints p ∩ pathPoints q).Nonempty := by
  simp only [hit, crosses_iff, pathPoints, Set.union_inter_distrib_right,
    Set.inter_union_distrib_left, Set.union_nonempty]
  tauto

variable {a b c d : A → Point} {u v : A → BendPath}

theorem testInLeg (x : Reads a) (y : Reads b) (z : Reads c) :
    Checks fun i => c i ∈ legPoints (a i) (b i) := by
  simp only [legPoints, Set.mem_ofPred_eq, min_le_iff, le_max_iff]
  exact ((testLe x.fst z.fst).or (testLe y.fst z.fst)).and <|
    ((testLe z.fst x.fst).or (testLe z.fst y.fst)).and <|
    ((testLe x.snd z.snd).or (testLe y.snd z.snd)).and <|
    ((testLe z.snd x.snd).or (testLe z.snd y.snd))

theorem testContains (x : Reads u) (z : Reads c) : Checks fun i => c i ∈ pathPoints (u i) :=
  (testInLeg x.fst x.snd.fst z).or (testInLeg x.snd.fst x.snd.snd z)

theorem testBend (x : Reads u) : Checks fun i => IsBendPath (u i) :=
  ((Checks.eq x.fst.fst x.snd.fst.fst).or (Checks.eq x.fst.snd x.snd.fst.snd)).and
    ((Checks.eq x.snd.fst.fst x.snd.snd.fst).or (Checks.eq x.snd.fst.snd x.snd.snd.snd))

theorem testOverlap {w t : A → ℕ} (x : Reads f) (y : Reads g) (z : Reads w) (r : Reads t) :
    Checks fun i => overlap (f i) (g i) (w i) (t i) := by
  simp only [overlap, min_le_iff, le_max_iff]
  exact (((testLe x z).or (testLe y z)).or ((testLe x r).or (testLe y r))).and
    (((testLe z x).or (testLe r x)).or ((testLe z y).or (testLe r y)))

theorem testCross (x : Reads a) (y : Reads b) (z : Reads c) (r : Reads d) :
    Checks fun i => crosses (a i) (b i) (c i) (d i) :=
  (testOverlap x.fst y.fst z.fst r.fst).and (testOverlap x.snd y.snd z.snd r.snd)

theorem testHit (x : Reads u) (y : Reads v) : Checks fun i => hit (u i) (v i) :=
  ((testCross x.fst x.snd.fst y.fst y.snd.fst).or
    (testCross x.fst x.snd.fst y.snd.fst y.snd.snd)).or
    ((testCross x.snd.fst x.snd.snd y.fst y.snd.fst).or
      (testCross x.snd.fst x.snd.snd y.snd.fst y.snd.snd))

/-! ### The certificate predicate -/

abbrev Row := ℕ × BendPath
abbrev Cert := List Point × List ℕ × List Row × List Point
abbrev Input := CliqueBOneVPGInstance × Cert

def linked (es : List Point) (x y : ℕ) : Prop := (x, y) ∈ es ∨ (y, x) ∈ es

def seen (rs : List Row) (x : ℕ) : Prop := ∃ r ∈ rs, r.1 = x

def separated (ps : List Point) (p q : BendPath) : Prop :=
  ∃ t ∈ ps, ¬(t ∈ pathPoints p ↔ t ∈ pathPoints q)

def before (x y : Point) : Prop := toLex x < toLex y

instance instTransBefore : Trans before before before := ⟨fun h k => lt_trans h k⟩
instance instIrreflBefore : Std.Irrefl before := ⟨fun x => lt_irrefl (toLex x)⟩

-- The strictly sorted list must have as many entries as the input edge list, each
-- present in the input. This rules out repeats even for noncanonical encodings. The
-- sentinels enforce the label bound on the clique and finish the adjacent comparisons.
-- A label may occur in several rows: the checks hold for every choice of a row.
def accept (i : CliqueBOneVPGInstance) (w : Cert) : Prop :=
  0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
  w.1.length = i.2.1.length ∧ (w.1 ++ [(i.1, i.1)]).Pairwise before ∧
  (∀ e ∈ w.1, e ∈ i.2.1) ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1 ∧
    seen w.2.2.1 e.1 ∧ seen w.2.2.1 e.2) ∧
  w.2.1.length = i.2.2 ∧ (w.2.1 ++ [i.1]).Pairwise (· < ·) ∧
  (∀ x ∈ w.2.1, ∀ y ∈ w.2.1, x ≠ y → linked i.2.1 x y) ∧
  (∀ r ∈ w.2.2.1, IsBendPath r.2) ∧
  (∀ r ∈ w.2.2.1, ∀ s ∈ w.2.2.1, r.1 ≠ s.1 →
    separated w.2.2.2 r.2 s.2 ∧ (linked i.2.1 r.1 s.1 ↔ hit r.2 s.2))

theorem testLinked {es : A → List Point} (l : Reads es) (x : Reads f) (y : Reads g) :
    Checks fun i => linked (es i) (f i) (g i) :=
  (Checks.edge l x y).or (Checks.edge l y x)

theorem testSeen {rs : A → List Row} (l : Reads rs) (x : Reads f) :
    Checks fun i => seen (rs i) (f i) :=
  Checks.any l (Checks.eq Reads.self.snd.fst x.lift)

theorem testSeparated {ps : A → List Point} (l : Reads ps) (x : Reads u) (y : Reads v) :
    Checks fun i => separated (ps i) (u i) (v i) := by
  apply Checks.any l
  exact (testIff (testContains x.lift Reads.self.snd) (testContains y.lift Reads.self.snd)).not

theorem acceptTest : Checks fun p : Input => accept p.1 p.2 := by
  have ctx := Reads.self (α := Input)
  have n := ctx.fst.fst
  have es := ctx.fst.snd.fst
  have k := ctx.fst.snd.snd
  have copy := ctx.snd.fst
  have clique := ctx.snd.snd.fst
  have rs := ctx.snd.snd.snd.fst
  have ps := ctx.snd.snd.snd.snd
  have lex : Checks fun p : Point × Point => before p.1 p.2 := by
    have t := Reads.self (α := Point × Point)
    simp only [before, Prod.Lex.lt_iff]
    exact (Checks.lt t.fst.fst t.snd.fst).or
      ((Checks.eq t.fst.fst t.snd.fst).and (Checks.lt t.fst.snd t.snd.snd))
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (testLe k n)
  apply Checks.and (Checks.lengthEq copy (Decoded.Readable.len es))
  apply Checks.and (MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := before)
    (BusRouting.Reads.snoc copy (n.pair n)) lex)
  apply Checks.and
  · apply Checks.all copy
    exact Checks.edge es.lift Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.and
  · have e := (Reads.self (α := Input × Point)).snd
    apply Checks.all es
    apply Checks.and (Checks.lt e.fst n.lift)
    apply Checks.and (Checks.lt e.snd n.lift)
    apply Checks.and (Checks.eq e.fst e.snd).not
    apply Checks.and (Checks.edge es.lift e.snd e.fst).not
    exact (testSeen rs.lift e.fst).and (testSeen rs.lift e.snd)
  apply Checks.and (Checks.lengthEq clique k)
  apply Checks.and (MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := (· < ·))
    (BusRouting.Reads.snoc clique n) (Checks.lt Reads.self.fst Reads.self.snd))
  apply Checks.and
  · apply Checks.all clique
    apply Checks.all clique.lift
    apply Checks.imp (Checks.eq Reads.self.fst.snd Reads.self.snd).not
    exact testLinked es.lift.lift Reads.self.fst.snd Reads.self.snd
  apply Checks.and (Checks.all rs (testBend Reads.self.snd.snd))
  have r := (Reads.self (α := (Input × Row) × Row)).fst.snd
  have s := (Reads.self (α := (Input × Row) × Row)).snd
  apply Checks.all rs
  apply Checks.all rs.lift
  apply Checks.imp (Checks.eq r.fst s.fst).not
  exact (testSeparated ps.lift.lift r.snd s.snd).and
    (testIff (testLinked es.lift.lift r.fst s.fst) (testHit r.snd s.snd))

/-! ### Extending the path table to isolated vertices -/

def dot (j : ℕ) : BendPath := ((j, 0), (j, 0), (j, 0))

theorem dot_points (j : ℕ) : pathPoints (dot j) = {(j, 0)} := by
  ext ⟨x, y⟩
  simp only [pathPoints, dot, legPoints, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Prod.mk.injEq]
  omega

theorem inhabited_path (p : BendPath) : (pathPoints p).Nonempty :=
  ⟨p.1, Or.inl ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩⟩

theorem model_of_rows {i : CliqueBOneVPGInstance} {rs : List Row} {ps : List Point}
    (cover : ∀ e ∈ i.2.1, seen rs e.1 ∧ seen rs e.2)
    (valid : ∀ r ∈ rs, IsBendPath r.2)
    (pairs : ∀ r ∈ rs, ∀ s ∈ rs, r.1 ≠ s.1 →
      separated ps r.2 s.2 ∧ (linked i.2.1 r.1 s.1 ↔ hit r.2 s.2)) : IsBOneVPG (Graph i) := by
  classical
  let M := rs.toFinset.sup fun r => max (max r.2.1.1 r.2.2.1.1) r.2.2.2.1
  let idx (x : Fin i.1) := M + 1 + x.val
  have fresh (x : Fin i.1) (r : Row) (hr : r ∈ rs) : (idx x, 0) ∉ pathPoints r.2 := by
    have hb : max (max r.2.1.1 r.2.2.1.1) r.2.2.2.1 ≤ M :=
      Finset.le_sup (f := fun r : Row => max (max r.2.1.1 r.2.2.1.1) r.2.2.2.1)
        (List.mem_toFinset.mpr hr)
    simp only [idx, pathPoints, Set.mem_union, legPoints, Set.mem_ofPred_eq]
    omega
  have choosePath (x : Fin i.1) : ∃ p, IsBendPath p ∧
      ((x.val, p) ∈ rs ∨ (¬seen rs x.val ∧ p = dot (idx x))) := by
    by_cases h : seen rs x.val
    · obtain ⟨⟨j, p⟩, hr, rfl⟩ := h
      exact ⟨p, valid _ hr, .inl hr⟩
    · exact ⟨_, by simp [IsBendPath, dot], .inr ⟨h, rfl⟩⟩
  choose p hp ht using choosePath
  have isolated (x y : Fin i.1) (hne : x ≠ y) (hx : ¬seen rs x.val) (he : p x = dot (idx x)) :
      ¬(Graph i).Adj x y ∧ ¬(pathPoints (p x) ∩ pathPoints (p y)).Nonempty := by
    constructor
    · rintro ⟨_, h | h⟩
      · exact hx (cover _ h).1
      · exact hx (cover _ h).2
    · rw [he, dot_points, Set.singleton_inter_nonempty]
      rcases ht y with h | ⟨_, h⟩
      · exact fresh x _ h
      · rw [h, dot_points, Set.mem_singleton_iff]
        exact fun hxy => hne (Fin.ext (Nat.add_left_cancel (congrArg Prod.fst hxy)))
  have pair (x y : Fin i.1) (hne : x ≠ y) :
      pathPoints (p x) ≠ pathPoints (p y) ∧
      ((Graph i).Adj x y ↔ (pathPoints (p x) ∩ pathPoints (p y)).Nonempty) := by
    have sep {x y : Fin i.1} (h : ¬(pathPoints (p x) ∩ pathPoints (p y)).Nonempty) :
        pathPoints (p x) ≠ pathPoints (p y) := by
      intro he
      rw [he, Set.inter_self] at h
      exact h (inhabited_path _)
    rcases ht x with hx | ⟨hx, he⟩
    · rcases ht y with hy | ⟨hy, he⟩
      · obtain ⟨⟨t, _, hd⟩, h⟩ := pairs _ hx _ hy (fun e => hne (Fin.ext e))
        exact ⟨fun e => hd (Set.ext_iff.mp e t),
          (and_iff_right hne).trans (h.trans (hit_iff _ _))⟩
      · obtain ⟨ha, hb⟩ := isolated y x hne.symm hy he
        rw [Set.inter_comm, SimpleGraph.adj_comm]
        exact ⟨(sep hb).symm, iff_of_false ha hb⟩
    · obtain ⟨ha, hb⟩ := isolated x y hne hx he
      exact ⟨sep hb, iff_of_false ha hb⟩
  exact ⟨p, hp, fun x y e => Classical.byContradiction fun h => (pair x y h).1 e,
    fun x y h => (pair x y h).2⟩

theorem sound {i : CliqueBOneVPGInstance} {w : Cert} (h : accept i w) :
    WellFormed i ∧ CliqueBOneVPGFeasible i := by
  obtain ⟨hk, hkn, hlen, hsort, hsub, he, hc, hs, hcl, hv, hp⟩ := h
  have nd := (List.pairwise_append.mp hsort).1.nodup
  have perm := (nd.subperm (fun _ => hsub _)).perm_of_length_le hlen.ge
  refine ⟨⟨⟨perm.nodup nd, fun e he' => ?_⟩, hk, hkn, model_of_rows ?_ hv hp⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄, _⟩ := he e he'
    exact ⟨h₁, h₂, h₃, h₄⟩
  · exact fun e he' => (he e he').2.2.2.2
  · let S := Finset.univ.filter fun x : Fin i.1 => x.val ∈ w.2.1
    obtain ⟨hs', _, hb⟩ := List.pairwise_append.mp hs
    have eq : S.image Fin.val = w.2.1.toFinset := by
      ext x
      rw [Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.mp ha).2
      · intro hx
        exact ⟨⟨x, hb x hx _ (by simp)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    refine ⟨S, ?_, fun x hx y hy hxy => ⟨hxy, hcl _ (Finset.mem_filter.mp hx).2 _
      (Finset.mem_filter.mp hy).2 (fun e => hxy (Fin.ext e))⟩⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, eq,
      List.toFinset_card_of_nodup hs'.nodup, hc]

/-! ### Coordinate compression

Keeping one distinguishing point for each ordered pair avoids any assumption about
whether the given endpoints are extreme points of the path. In particular a leg may
be degenerate or retrace part of the other leg.
-/

def rank (C : Finset ℕ) (x : ℕ) := (C.filter (· < x)).card

def shrink (C : Finset ℕ) (a : Point) : Point := (rank C a.1, rank C a.2)

def compress (C : Finset ℕ) (p : BendPath) : BendPath :=
  (shrink C p.1, shrink C p.2.1, shrink C p.2.2)

def onGrid (C : Finset ℕ) (a : Point) : Prop := a.1 ∈ C ∧ a.2 ∈ C

def supported (C : Finset ℕ) (p : BendPath) : Prop :=
  onGrid C p.1 ∧ onGrid C p.2.1 ∧ onGrid C p.2.2

variable {C : Finset ℕ}

theorem rank_le_iff {y : ℕ} (hy : y ∈ C) (x : ℕ) : rank C x ≤ rank C y ↔ x ≤ y := by
  have mono {x y : ℕ} (h : x ≤ y) : C.filter (· < x) ⊆ C.filter (· < y) :=
    fun _ ha => Finset.mem_filter.mpr ((Finset.mem_filter.mp ha).imp_right
      (fun hx => lt_of_lt_of_le hx h))
  refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => Finset.card_le_card (mono h)⟩
  apply (not_lt.mpr h) (Finset.card_lt_card ⟨mono hlt.le, ?_⟩)
  intro sub
  exact lt_irrefl y (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hy, hlt⟩))).2

theorem shrink_crosses {a b c d : Point} (ha : onGrid C a) (hb : onGrid C b)
    (hc : onGrid C c) (hd : onGrid C d) :
    crosses (shrink C a) (shrink C b) (shrink C c) (shrink C d) ↔ crosses a b c d := by
  simp only [crosses, overlap, shrink, min_le_iff, le_max_iff, rank_le_iff ha.1,
    rank_le_iff ha.2, rank_le_iff hb.1, rank_le_iff hb.2, rank_le_iff hc.1, rank_le_iff hc.2,
    rank_le_iff hd.1, rank_le_iff hd.2]

theorem compress_hit {p q : BendPath} (hp : supported C p) (hq : supported C q) :
    hit (compress C p) (compress C q) ↔ hit p q := by
  simp only [hit, compress, shrink_crosses hp.1 hp.2.1 hq.1 hq.2.1,
    shrink_crosses hp.1 hp.2.1 hq.2.1 hq.2.2, shrink_crosses hp.2.1 hp.2.2 hq.1 hq.2.1,
    shrink_crosses hp.2.1 hp.2.2 hq.2.1 hq.2.2]

theorem compress_mem {p : BendPath} {t : Point} (hp : supported C p) (ht : onGrid C t) :
    shrink C t ∈ pathPoints (compress C p) ↔ t ∈ pathPoints p := by
  simp only [pathPoints, legPoints, Set.mem_union, Set.mem_ofPred_eq, compress, shrink,
    min_le_iff, le_max_iff, rank_le_iff hp.1.1, rank_le_iff hp.1.2, rank_le_iff hp.2.1.1,
    rank_le_iff hp.2.1.2, rank_le_iff hp.2.2.1, rank_le_iff hp.2.2.2,
    rank_le_iff ht.1, rank_le_iff ht.2]

theorem compress_valid {p : BendPath} (h : IsBendPath p) (C : Finset ℕ) :
    IsBendPath (compress C p) :=
  ⟨h.1.imp (congrArg (rank C)) (congrArg (rank C)),
    h.2.imp (congrArg (rank C)) (congrArg (rank C))⟩

-- A model on a given finite set of vertices only needs the endpoints, corners and
-- separating points of that set.
theorem compression {n : ℕ} (p : Fin n → BendPath)
    (inj : Function.Injective (fun v => pathPoints (p v))) (T : Finset (Fin n)) :
    ∃ (C : Finset ℕ) (W : Finset Point), C.card ≤ 6 * T.card + 2 * (T.card * T.card) ∧
      W.card ≤ T.card * T.card ∧ (∀ x ∈ T, supported C (p x)) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ t ∈ W, onGrid C t ∧
        ¬(t ∈ pathPoints (p x) ↔ t ∈ pathPoints (p y)) := by
  classical
  have sep (xy : Fin n × Fin n) : ∃ t : Point, xy.1 ≠ xy.2 →
      ¬(t ∈ pathPoints (p xy.1) ↔ t ∈ pathPoints (p xy.2)) := by
    by_cases h : xy.1 = xy.2
    · exact ⟨(0, 0), fun ne => (ne h).elim⟩
    obtain ⟨t, ht⟩ := not_forall.mp (mt Set.ext (fun e => h (inj e)))
    exact ⟨t, fun _ => ht⟩
  choose f hf using sep
  let W := (T ×ˢ T).image f
  let pts := T.image (fun x => (p x).1) ∪ T.image (fun x => (p x).2.1) ∪
    T.image (fun x => (p x).2.2) ∪ W
  let C := pts.image Prod.fst ∪ pts.image Prod.snd
  have hW : W.card ≤ T.card * T.card := Finset.card_image_le.trans (Finset.card_product _ _).le
  have hpts : pts.card ≤ T.card + T.card + T.card + W.card := by
    unfold pts
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have mem {t : Point} (h : t ∈ pts) : onGrid C t :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ h),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
  refine ⟨C, W, ?_, hW, fun x hx => ?_, fun x hx y hy hne => ?_⟩
  · have h : C.card ≤ pts.card + pts.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    omega
  · refine ⟨mem ?_, mem ?_, mem ?_⟩ <;> simp only [pts, Finset.mem_union] <;>
      first | exact .inl (.inl (.inl (Finset.mem_image_of_mem _ hx)))
            | exact .inl (.inl (.inr (Finset.mem_image_of_mem _ hx)))
            | exact .inl (.inr (Finset.mem_image_of_mem _ hx))
  · have ht : f (x, y) ∈ W := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx, hy⟩)
    exact ⟨_, ht, mem (Finset.mem_union_right _ ht), hf (x, y) hne⟩

/-! ### Bit budget

For an input of length `l`, take `m = 2*l+1`. There are at most `m` nonisolated
vertices, and even a one-vertex clique fits this bound. Each list length and the
bit length of each number in the certificate fit a common quadratic budget.
-/

def budget (l : ℕ) : ℕ :=
  let m := 2 * l + 1
  6 * m + 2 * (m * m) + l + 1

noncomputable def bound : Polynomial ℕ :=
  let m := Polynomial.C 2 * Polynomial.X + 1
  let b := Polynomial.C 6 * m + Polynomial.C 2 * (m * m) + Polynomial.X + 1
  Polynomial.C 7 * (b * (Polynomial.C 34 * b + Polynomial.C 17)) + Polynomial.C 3

theorem section_cost {l : List A} {b : ℕ} (hl : l.length ≤ b)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ 17 * b + 8) :
    (bitEncode l).length ≤ b * (34 * b + 17) :=
  (length_bitEncode_list_le h).trans (Nat.mul_le_mul hl (by omega))

theorem fits {w : Cert} {l : ℕ} (h₁ : (bitEncode w.1).length ≤ budget l * (34 * budget l + 17))
    (h₂ : (bitEncode w.2.1).length ≤ budget l * (34 * budget l + 17))
    (h₃ : (bitEncode w.2.2.1).length ≤ budget l * (34 * budget l + 17))
    (h₄ : (bitEncode w.2.2.2).length ≤ budget l * (34 * budget l + 17)) :
    (bitEncode w).length ≤ bound.eval l := by
  have e : bound.eval l = 7 * (budget l * (34 * budget l + 17)) + 3 := by
    simp only [bound, budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
  rw [e, length_bitEncode_prod w, length_bitEncode_prod w.2, length_bitEncode_prod w.2.2]
  omega

theorem point_cost {b : ℕ} (h : C.card ≤ b) (p : Point) :
    (bitEncode (shrink C p)).length ≤ 3 * b + 1 := by
  have sm (x : ℕ) : (rank C x).size ≤ b :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Finset.card_filter_le _ _).trans h)
  rw [bitEncode_pair_nat_length]
  simp only [shrink]
  have := sm p.1
  have := sm p.2
  omega

theorem row_cost {b j : ℕ} (hj : j.size ≤ b) (h : C.card ≤ b) (p : BendPath) :
    (bitEncode (j, compress C p)).length ≤ 17 * b + 8 := by
  rw [length_bitEncode_prod, length_bitEncode, length_bitEncode_prod (compress C p),
    length_bitEncode_prod (compress C p).2]
  simp only [compress]
  have := point_cost h p.1
  have := point_cost h p.2.1
  have := point_cost h p.2.2
  omega

theorem input_cost {x : Bits} {i : CliqueBOneVPGInstance} (h : bitDecode x = some i) :
    i.1.size ≤ budget x.length ∧ i.2.1.length ≤ x.length := by
  refine ⟨?_, decoded_middle_list_length_le h⟩
  obtain ⟨s, t, rfl, hs, _⟩ := decoded_pair_parts h
  have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, length_encodeNat,
    Option.some.inj (hs : some (decodeNat _) = _)] at hsize
  rw [List.length_append, length_delimit]
  dsimp only [budget]
  omega

/-! ### Producing a certificate -/

variable {i : CliqueBOneVPGInstance} {x : Bits}

def active (i : CliqueBOneVPGInstance) : Finset (Fin i.1) :=
  Finset.univ.filter fun v => (∃ e ∈ i.2.1, e.1 = v.val ∨ e.2 = v.val)

theorem active_card (i : CliqueBOneVPGInstance) : (active i).card ≤ 2 * i.2.1.length := by
  let E := i.2.1.toFinset
  have sub : (active i).image Fin.val ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e, he, h | h⟩ := (Finset.mem_filter.mp hv).2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, h⟩)
  rw [← Finset.card_image_of_injective (active i) Fin.val_injective, two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (List.toFinset_card_le _))
      (Finset.card_image_le.trans (List.toFinset_card_le _))))

theorem make_clique (hx : bitDecode x = some i) (h : CliqueBOneVPGFeasible i) :
    ∃ l : List ℕ, l.length = i.2.2 ∧ (l ++ [i.1]).Pairwise (· < ·) ∧
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → linked i.2.1 a b) ∧
      (bitEncode l).length ≤ budget x.length * (34 * budget x.length + 17) := by
  obtain ⟨S, hk, hs⟩ := h
  obtain ⟨T, sub, hT⟩ := Finset.exists_subset_card_eq hk
  have hlen : T.card ≤ budget x.length := by
    have hc : T.card ≤ 2 * i.2.1.length + 1 := by
      by_cases hn : 1 < T.card
      · have ht : T ⊆ active i := by
          intro v hv
          obtain ⟨u, hu, ne⟩ := Finset.exists_mem_ne hn v
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases (hs (sub hu) (sub hv) ne).2 with h | h
          · exact ⟨_, h, Or.inr rfl⟩
          · exact ⟨_, h, Or.inl rfl⟩
        exact le_trans ((Finset.card_le_card ht).trans (active_card i)) (Nat.le_succ _)
      · omega
    have := (input_cost hx).2
    dsimp only [budget]
    omega
  let l := (T.image Fin.val).sort
  have len : l.length = T.card := by
    dsimp only [l]
    rw [Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]
  have mem {a : ℕ} (ha : a ∈ l) : ∃ u ∈ T, u.val = a :=
    Finset.mem_image.mp ((Finset.mem_sort _).mp ha)
  refine ⟨l, len.trans hT, List.pairwise_append.mpr ⟨(T.image Fin.val).sortedLT_sort.pairwise,
    List.pairwise_singleton _ _, ?_⟩, ?_, section_cost (len.le.trans hlen) ?_⟩
  · intro a ha b hb
    obtain ⟨u, _, rfl⟩ := mem ha
    rw [List.mem_singleton.mp hb]
    exact u.isLt
  · intro a ha b hb ne
    obtain ⟨u, hu, rfl⟩ := mem ha
    obtain ⟨v, hv, rfl⟩ := mem hb
    exact (hs (sub hu) (sub hv) (fun e => ne (congrArg Fin.val e))).2
  · intro a ha
    obtain ⟨u, _, rfl⟩ := mem ha
    rw [length_bitEncode]
    have := (Nat.size_le_size u.isLt.le).trans (input_cost hx).1
    omega

theorem make_edges (hx : bitDecode x = some i) (h : WellFormed i) :
    ∃ l : List Point, l.length = i.2.1.length ∧ (l ++ [(i.1, i.1)]).Pairwise before ∧
      (∀ e ∈ l, e ∈ i.2.1) ∧
      (bitEncode l).length ≤ budget x.length * (34 * budget x.length + 17) := by
  let E := i.2.1.toFinset.image toLex
  let l := E.sort.map ofLex
  have len : l.length = i.2.1.length := by
    dsimp only [l, E]
    rw [List.length_map, Finset.length_sort, Finset.card_image_of_injective _ toLex.injective,
      List.toFinset_card_of_nodup h.1.1]
  have mem (e : Point) (he : e ∈ l) : e ∈ i.2.1 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp ha)
    exact List.mem_toFinset.mp hb
  refine ⟨l, len, List.pairwise_append.mpr ⟨List.pairwise_map.mpr E.sortedLT_sort.pairwise,
    List.pairwise_singleton _ _, ?_⟩, mem, section_cost ?_ ?_⟩
  · intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact Prod.Lex.lt_iff.mpr (.inl (h.1.2 a (mem _ ha)).1)
  · have := (input_cost hx).2
    dsimp only [budget]
    omega
  · intro a ha
    obtain ⟨ha₁, ha₂, _⟩ := h.1.2 _ (mem _ ha)
    rw [bitEncode_pair_nat_length]
    have := (Nat.size_le_size ha₁.le).trans (input_cost hx).1
    have := (Nat.size_le_size ha₂.le).trans (input_cost hx).1
    omega

theorem complete (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : CliqueBOneVPGFeasible i) : ∃ w : Cert, (bitEncode w).length ≤ bound.eval x.length ∧
      accept i w := by
  obtain ⟨edges, elen, esort, esub, ecost⟩ := make_edges hx hw
  obtain ⟨cl, clen, csort, clique, ccost⟩ := make_clique hx hf
  obtain ⟨⟨_, he⟩, hk, hkn, p, valid, inj, adj⟩ := hw
  let T := active i
  obtain ⟨C, W, hc, hw, supp, sep⟩ := compression p inj T
  let row (v : Fin i.1) : Row := (v.val, compress C (p v))
  let rs := T.toList.map row
  let ps := W.toList.map (shrink C)
  have lookup (v : Fin i.1) (hv : v ∈ T) : seen rs v.val :=
    ⟨row v, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, rfl⟩
  have unpack (r : Row) (hr : r ∈ rs) : ∃ v ∈ T, row v = r := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, Finset.mem_toList.mp hv, rfl⟩
  refine ⟨(edges, cl, rs, ps), ?_, hk, hkn, elen, esort, esub, ?_, clen, csort, clique, ?_, ?_⟩
  · have ht : T.card ≤ 2 * x.length + 1 := by
      have : T.card ≤ 2 * i.2.1.length := active_card i
      have := (input_cost hx).2
      omega
    have sq := Nat.mul_le_mul ht ht
    have hc' : C.card ≤ budget x.length := by dsimp only [budget]; omega
    refine fits ecost ccost (section_cost ?_ ?_) (section_cost ?_ ?_)
    · simp only [rs, List.length_map, Finset.length_toList, budget]
      omega
    · intro r hr
      obtain ⟨v, _, rfl⟩ := unpack r hr
      exact row_cost ((Nat.size_le_size v.isLt.le).trans (input_cost hx).1) hc' _
    · simp only [ps, List.length_map, Finset.length_toList, budget]
      omega
    · intro t ht
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      have := point_cost hc' a
      omega
  · intro e h
    obtain ⟨ha, hb, ne, rev⟩ := he e h
    exact ⟨ha, hb, ne, rev, lookup ⟨_, ha⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, e, h, Or.inl rfl⟩), lookup ⟨_, hb⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, e, h, Or.inr rfl⟩)⟩
  · intro r hr
    obtain ⟨v, _, rfl⟩ := unpack r hr
    exact compress_valid (valid v) C
  · intro r hr s hs hne
    obtain ⟨u, hu, rfl⟩ := unpack r hr
    obtain ⟨v, hv, rfl⟩ := unpack s hs
    have ne : u ≠ v := fun e => hne (congrArg Fin.val e)
    constructor
    · obtain ⟨t, ht, on, diff⟩ := sep u hu v hv ne
      refine ⟨shrink C t, List.mem_map.mpr ⟨_, Finset.mem_toList.mpr ht, rfl⟩, ?_⟩
      simpa only [row, compress_mem (supp u hu) on, compress_mem (supp v hv) on] using diff
    · exact (and_iff_right ne).symm.trans ((adj u v ne).trans
        ((hit_iff _ _).symm.trans (compress_hit (supp u hu) (supp v hv)).symm))

/-- **CLIQUE on `B₁-VPG` graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueBOneVPG_mem_NP :
    cliqueBOneVPGDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hr := polyDecodable_prod hn (polyDecodable_prod hp (polyDecodable_prod hp hp))
  have hi : PolyDecodable CliqueBOneVPGInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hp) hn)
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hp)
    (polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_prod (polyDecodable_list hr) (polyDecodable_list hp)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ CliqueBOneVPGFeasible i)
    hi hc bound (fun x => ?_) acceptTest (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := CliqueBOneVPGInstance) x <;> simp [cliqueBOneVPGDec, hx]
  · obtain ⟨w, hw, ha⟩ := complete hx hg.1 hg.2
    exact ⟨w, ha, hw⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG
