/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeroForcingNumberDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to ZERO FORCING NUMBER

We use the SAT to VERTEX COVER maps and a construction derived here. Two cliques each
hold two copies of the vertices of the input, with three positions per vertex. Cross edges
encode the input graph. A cover gives a forcing set consisting of one whole clique and one
position per selected vertex in each copy on the other side. Conversely one clique must be
almost completely seeded before any force can happen, and in each copy the seeded triples
must meet every input edge. Two copies absorb the possible one-vertex saving.

Each clique thus has `6n` vertices. Call the positions in a triple A, B and C. Between
cliques we join corresponding triples by A-A, A-C, C-A, B-C and C-B. For adjacent input
vertices we join both A and B on one side to both A and B on the other, within each copy.
The budget is `6n + 2k`, where `k` is the desired cover size. The forward direction uses
C to complete a seeded A, B pair. For the converse, two triples corresponding to adjacent
input vertices in one copy on one side form a fort: every outside neighbour sees at least
two vertices of the pair of triples.

We enumerate ordered pairs by nested polynomial-time loops and emit only increasing edges.
Karp's out-of-range sentinel goes to the empty string, rejected by the target decoder.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open GraphColoring (GraphColoringInstance Graph WellFormed)

noncomputable section

/-! ### Concatenating the outputs of a polynomial-time map over a unary range -/

-- The padding pays for the next output block: decreasing the counter by one decreases
-- `m * p(m)` by at least `p(m - 1)`, where `m` is the length of the framed input and counter.
private def loopState (p : Polynomial ℕ) (x u out : Bits) : Bits :=
  delimit x ++ (delimit u ++
    (delimit (List.replicate ((Polynomial.X * p).eval (delimit x ++ u).length) false) ++ out))

private def result (s : Bits) := afterFrame (afterFrame (afterFrame s))

private def nextState (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let u := (firstFrame (afterFrame s)).tail
  loopState p (firstFrame s) u (f (firstFrame s) u.length ++ result s)

-- Guard the length even on strings that do not encode a valid state.
private def step (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if decide ((nextState p f s).length ≤ s.length) then nextState p f s else s

private theorem polyState (p : Polynomial ℕ) {x u out : Bits → Bits}
    (hx : IsPolyTime x) (hu : IsPolyTime u) (ho : IsPolyTime out) :
    IsPolyTime fun s => loopState p (x s) (u s) (out s) :=
  polyPack hx (polyPack hu (polyPack ((polyPack hx hu).comp (polySize (Polynomial.X * p))) ho))

private theorem polyStep (p : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime (step p f) := by
  have hi : IsPolyTime fun s : Bits => s := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hc := polyAfterFrame.comp polyFirstFrame
  have hu := hc.comp polyTail
  have ho : IsPolyTime result := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hw : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame hu).comp hf
  have hn : IsPolyTime (nextState p f) := polyState p polyFirstFrame hu (polyAppend hw ho)
  exact polyIte (hc.comp polyIsEmpty) hi (polyIte ((polyPair hi hn).comp polyLengthLe) hn hi)

private theorem runLoop (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (hp : ∀ x u : Bits, (f x u.length).length ≤ p.eval (delimit x ++ u).length) (x : Bits)
    (u out : Bits) (k : ℕ) (hk : u.length ≤ k) :
    result ((step p f)^[k] (loopState p x u out)) = (List.range u.length).flatMap (f x) ++ out := by
  induction u generalizing k out with
  | nil =>
    have h : step p f (loopState p x [] out) = loopState p x [] out := by
      simp [step, loopState]
    rw [Function.iterate_fixed h]
    simp [result, loopState]
  | cons b u ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hlen : (loopState p x u (f x u.length ++ out)).length ≤
          (loopState p x (b :: u) out).length := by
        have hm : (delimit x ++ b :: u).length = (delimit x ++ u).length + 1 := by
          simp [Nat.add_assoc]
        have h := Nat.mul_le_mul_left (delimit x ++ u).length
          (TM2Composition.eval_mono p (Nat.le_succ (delimit x ++ u).length))
        have he := (hp x u).trans (TM2Composition.eval_mono p (Nat.le_succ (delimit x ++ u).length))
        have hpad : (Polynomial.X * p).eval (delimit x ++ u).length + (f x u.length).length ≤
            (Polynomial.X * p).eval (delimit x ++ b :: u).length := by
          rw [hm, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_X, Nat.add_mul, one_mul]
          exact Nat.add_le_add h he
        simp only [loopState, List.length_append, length_delimit, List.length_replicate,
          List.length_cons] at hpad ⊢
        omega
      have hs : step p f (loopState p x (b :: u) out) =
          loopState p x u (f x u.length ++ out) := by
        simp only [step, nextState, result, loopState, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons, decide_eq_true_eq]
        exact ite_eq_left hlen
      rw [Function.iterate_succ_apply, hs, ih _ k (by simpa using hk)]
      simp [List.range_succ]

private theorem polyFlatMapRange {f : Bits → ℕ → Bits} {g : Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) (hg : IsPolyTime g) :
    IsPolyTime fun x => (List.range (g x).length).flatMap (f x) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hi : IsPolyTime fun s : Bits => s := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ht := (polyStep p hf).iterate 0 (by
    intro s
    simp only [length_bitEncode_bits, step, decide_eq_true_eq]
    split_ifs <;> omega)
  have ho : IsPolyTime result := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have h := ((polyState p hi hg (polyConst [])).comp ht).comp ho
  convert h using 2 with x
  have he (a b : Bits) : (f a b.length).length ≤ p.eval (delimit a ++ b).length := by
    simpa only [firstFrame_delimit, afterFrame_delimit] using hp (delimit a ++ b)
  exact ((runLoop p f he x (g x) [] _ (by
    rw [length_bitEncode_bits]
    simp only [loopState, List.length_append, length_delimit]
    omega)).trans (List.append_nil _)).symm

/-! ### Reading unary sizes and the edge list -/

private def onesStep (q b : Bool) : Bool × Bits := (q && b, if q && b then [true] else [])

private def front := scan onesStep (fun _ => []) true

private def restStep (q b : Bool) : Bool × Bits := (q && b, if q then [] else [b])

private def rest := scan restStep (fun _ => []) true

private theorem unaryFields (k : ℕ) (r : Bits) :
    front (List.replicate k true ++ false :: r) = List.replicate k true ∧
    rest (List.replicate k true ++ false :: r) = r := by
  induction k with
  | zero =>
    simp only [front, rest, List.replicate_zero, List.nil_append, scan, onesStep, restStep,
      Bool.true_and, Bool.false_eq_true, ite_false, ite_true, List.nil_append]
    induction r with
    | nil => exact ⟨rfl, rfl⟩
    | cons b r ih => simpa [scan, onesStep, restStep] using ih
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

/-- Computing the canonical binary encoding of a bit string's length is polynomial-time. -/
public theorem polyLength : IsPolyTime fun s : Bits => encodeNat s.length := by
  have h : IsPolyTime fun s : Bits => List.replicate s.length true := by
    have hr := polyScan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) ()
    convert hr using 2 with s
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, List.replicate_succ, ih]
  -- The third field of the dense graph converter records the input parameter in binary.
  have hc := (polyAppend h (polyConst [false, false])).comp isPolyTime_cliqueToDensest
  convert ((hc.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame using 2 with s
  change encodeNat s.length = firstFrame (afterFrame (afterFrame
    (cliqueToDensest (encodeKG s.length 0 []))))
  rw [cliqueToDensest, decodeKG_encodeKG]
  change _ = firstFrame (afterFrame (afterFrame (delimit (encodeNat 0) ++
    (delimit (bitEncode (edgesOfBits 0 [])) ++
      (delimit (encodeNat s.length) ++ encodeNat (s.length.choose 2))))))
  simp

private theorem polyAffine {g : Bits → Bits} (hg : IsPolyTime g) (a b : ℕ) :
    IsPolyTime fun x => encodeNat (a + b * (g x).length) := by
  convert (hg.comp (polySize (Polynomial.C a + Polynomial.C b * Polynomial.X))).comp
    polyLength using 2 with x
  simp only [Function.comp_apply, List.length_replicate]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_X]

private def matchesPair (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
  decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))

private def hit (es : Bits) (i j : ℕ) : Bool :=
  anyF matchesPair (delimit (encodeNat i) ++ encodeNat j) es

private theorem polyHit {es i j : Bits → Bits} (he : IsPolyTime es) (hi : IsPolyTime i)
    (hj : IsPolyTime j) : IsPolyTime fun x => hit (es x) (i x).length (j x).length := by
  apply polyAnyF (P := matchesPair) _ (polyPack (hi.comp polyLength) (hj.comp polyLength)) he
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem hit_iff (es : List (ℕ × ℕ)) (i j : ℕ) :
    hit (bitEncode es) i j = true ↔ (i, j) ∈ es := by
  unfold hit
  rw [anyF_decode (Q := fun e => decide ((i, j) = e)) (bitDecode_bitEncode es)]
  · simp
  intro b e hb
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
  change some (decodeNat (firstFrame b)) = some e.1 at h₁
  change some (decodeNat (afterFrame b)) = some e.2 at h₂
  simp [matchesPair, Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]

private def linked (es : Bits) (i j : ℕ) : Bool :=
  decide (i ≠ j) && (hit es i j || hit es j i)

private theorem linked_iff {n : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length)
    (i j : Fin n) : linked (bitEncode (edgesOfBits n bs)) i j = true ↔ (toGraph n bs).Adj i j := by
  have edge (u v : Fin n) : (u.val, v.val) ∈ edgesOfBits n bs ↔
      u < v ∧ adjBits n bs u v = true := by
    have h := (KGVerify.all_zip_pairs hl (fun e b => !(decide (e = (u.val, v.val)) && b))).not
    simp only [List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq,
      not_forall, Bool.not_eq_false] at h
    simp only [edgesOfBits, markedEdges, List.mem_filterMap]
    constructor
    · rintro ⟨⟨e, b⟩, he, hb⟩
      cases b with
      | false => contradiction
      | true =>
        obtain rfl : e = (u.val, v.val) := Option.some.inj hb
        obtain ⟨a, b, hab, _, heq, hbit⟩ := h.mp ⟨_, he, rfl, rfl⟩
        cases heq
        exact ⟨hab, hbit⟩
    · rintro ⟨hu, hb⟩
      obtain ⟨⟨e, b⟩, he, heq, hb⟩ := h.mpr ⟨u.val, v.val, hu, v.isLt, rfl, hb⟩
      exact ⟨(e, b), he, by simp_all only [ite_true]⟩
  simp only [linked, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, hit_iff, edge,
    adjBits_comm n bs j.val i.val, toGraph, ne_eq, Fin.val_inj]
  exact ⟨fun h => ⟨h.1, h.2.elim And.right And.right⟩,
    fun h => ⟨h.1, (lt_or_gt_of_ne h.1).imp (fun l => ⟨l, h.2⟩) (fun l => ⟨l, h.2⟩)⟩⟩

/-! ### Numbering the triples and listing the edges -/

private abbrev Tag := Bool × Bool × Fin 3
private abbrev Site := ℕ × Tag
private abbrev Row (n : ℕ) := Bool × Fin n × Fin 3

private def tagNo : Tag ≃ Fin 12 := Fintype.equivFinOfCardEq (by simp [Tag])

private def label (a : Site) := (tagNo a.2).val + 12 * a.1

private theorem label_inj : Function.Injective label := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  change (tagNo t).val + 12 * i = (tagNo u).val + 12 * j at h
  exact Prod.ext (show i = j by omega) (tagNo.injective (Fin.ext (by dsimp; omega)))

private def sites (n : ℕ) := (List.range n).product (Finset.univ.toList : List Tag)

private theorem mem_sites {n : ℕ} {a : Site} : a ∈ sites n ↔ a.1 < n := by
  rcases a with ⟨i, t⟩
  simp [sites]

-- In a single triple the cross edges are A-A, A-C and B-C and their reversals.
private abbrev localEdge (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b ≠ 2) ∨ (a ≠ 2 ∧ b = 2)

private def allow (es : Bits) (a b : Site) : Bool :=
  decide (a.2.1 = b.2.1) || (decide (a.2.2.1 = b.2.2.1) &&
    ((decide (a.1 = b.1) && decide (localEdge a.2.2.2 b.2.2.2)) ||
      (linked es a.1 b.1 && decide (a.2.2.2 ≠ 2 ∧ b.2.2.2 ≠ 2))))

private def keep (es : Bits) (ab : Site × Site) : Bool :=
  decide (label ab.1 < label ab.2) && allow es ab.1 ab.2

private def edges (es : Bits) (n : ℕ) :=
  ((sites n ×ˢ sites n).filter (keep es)).map (Prod.map label label)

private def target (es : Bits) (n k : ℕ) : GraphColoringInstance :=
  (n * 12, edges es n, 6 * n + 2 * k)

private theorem mem_edges {es : Bits} {n i j : ℕ} : (i, j) ∈ edges es n ↔
    ∃ a b : Site, a.1 < n ∧ b.1 < n ∧ label a < label b ∧ allow es a b = true ∧
      label a = i ∧ label b = j := by
  simp only [edges, List.mem_map, List.mem_filter, Prod.exists, List.mem_product, mem_sites,
    keep, Bool.and_eq_true, decide_eq_true_eq, Prod.map_apply, Prod.mk.injEq]
  simp only [and_assoc]

private theorem good (es : Bits) (n k : ℕ) : WellFormed (target es n k) := by
  have hn : (sites n).Nodup := List.nodup_range.product (Finset.nodup_toList _)
  refine ⟨List.Nodup.map (f := Prod.map label label) ?_ ((hn.product hn).filter _), ?_⟩
  · intro a b h
    exact Prod.ext (label_inj (congrArg Prod.fst h)) (label_inj (congrArg Prod.snd h))
  · rintro ⟨i, j⟩ he
    obtain ⟨a, b, ha, hb, lt, _, rfl, rfl⟩ := mem_edges.mp he
    have bd (v : Site) (hv : v.1 < n) : label v < n * 12 := by unfold label; omega
    refine ⟨bd a ha, bd b hb, lt.ne, fun hr => ?_⟩
    obtain ⟨c, d, _, _, h, _, hc, hd⟩ := mem_edges.mp hr
    rw [hc, hd] at h
    exact lt.asymm h

private def slot {n : ℕ} (s : Bool) (x : Row n) : Site := (x.2.1, s, x.1, x.2.2)

private def vtx {n : ℕ} (s : Bool) (x : Row n) : Fin (n * 12) :=
  finProdFinEquiv (x.2.1, tagNo (s, x.1, x.2.2))

private theorem vtx_inj {n : ℕ} {s t : Bool} {x y : Row n} :
    vtx s x = vtx t y ↔ s = t ∧ x = y := by
  simp only [vtx, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  simp [Prod.ext_iff, and_left_comm]

private theorem vtx_surj {n : ℕ} (v : Fin (n * 12)) : ∃ s x, vtx s x = v := by
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨⟨s, c, a⟩, rfl⟩ := tagNo.surjective t
  exact ⟨s, (c, i, a), rfl⟩

private theorem edge_at {n k : ℕ} {es : Bits} {s t : Bool} {x y : Row n} :
    ((vtx s x).val, (vtx t y).val) ∈ (target es n k).2.1 ↔
      vtx s x < vtx t y ∧ allow es (slot s x) (slot t y) = true := by
  change (label (slot s x), label (slot t y)) ∈ edges es n ↔ _
  rw [mem_edges]
  constructor
  · rintro ⟨a, b, _, _, h, h', ha, hb⟩
    rw [label_inj ha, label_inj hb] at h h'
    exact ⟨h, h'⟩
  · exact fun h => ⟨slot s x, slot t y, x.2.1.isLt, y.2.1.isLt, h.1, h.2, rfl, rfl⟩

private def cross {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Row n) : Prop :=
  x.1 = y.1 ∧ ((x.2.1 = y.2.1 ∧ localEdge x.2.2 y.2.2) ∨
    (G.Adj x.2.1 y.2.1 ∧ x.2.2 ≠ 2 ∧ y.2.2 ≠ 2))

private def realizes {n : ℕ} (H : SimpleGraph (Fin (n * 12))) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (s t : Bool) (x y : Row n), H.Adj (vtx s x) (vtx t y) ↔
    (s = t ∧ x ≠ y) ∨ (s ≠ t ∧ cross G x y)

private theorem graph_target {n : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length) (k : ℕ) :
    realizes (Graph (target (bitEncode (edgesOfBits n bs)) n k)) (toGraph n bs) := by
  have ha (s t : Bool) (x y : Row n) :
      allow (bitEncode (edgesOfBits n bs)) (slot s x) (slot t y) = true ↔
        s = t ∨ cross (toGraph n bs) x y := by
    dsimp only [allow, slot]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Fin.val_inj, linked_iff hl, cross]
  intro s t x y
  have hs : cross (toGraph n bs) y x ↔ cross (toGraph n bs) x y := by
    unfold cross localEdge
    rw [SimpleGraph.adj_comm]
    grind
  change (edgeGraph (n * 12) (target _ n k).2.1).Adj _ _ ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj, edge_at, edge_at, ha, ha, hs]
  have hi := @vtx_inj n s t x y
  rcases lt_trichotomy (vtx s x) (vtx t y) with h | h | h <;> grind

/-! ### Polynomial time for the edge enumeration -/

private theorem polyVisit {g : Bits → Bits} (hg : IsPolyTime g) (f : Bits → Site → Bits)
    (hf : ∀ t : Tag, IsPolyTime fun s => f (firstFrame s) ((afterFrame s).length, t)) :
    IsPolyTime fun x => (sites (g x).length).flatMap (f x) := by
  have inner (ts : List Tag) : IsPolyTime fun s =>
      ts.flatMap fun t => f (firstFrame s) ((afterFrame s).length, t) := by
    induction ts with
    | nil => exact polyConst []
    | cons t ts ih => exact polyAppend (hf t) ih
  have h := polyFlatMapRange (f := fun s i => (Finset.univ.toList : List Tag).flatMap
    fun t => f s (i, t)) (inner _) hg
  simpa only [sites, List.product, List.flatMap_assoc, List.flatMap_map] using h

private def block (es : Bits) (a b : Site) : Bits :=
  if keep es (a, b) then delimit (bitEncode (label a, label b)) else []

/-- For a list `vs`, a Boolean test `ok` on ordered pairs and a natural labelling `num`, the
canonical encoding of the labelled pairs passing `ok` in `vs ×ˢ vs` is the concatenation,
in nested traversal order, of one self-delimited encoded pair per successful test. -/
public theorem encodeGraphEdges {α : Type} (vs : List α) (ok : α × α → Bool) (num : α → ℕ) :
    bitEncode ((vs ×ˢ vs).filter ok |>.map (Prod.map num num)) = vs.flatMap fun a =>
      vs.flatMap fun b => if ok (a, b) then delimit (bitEncode (num a, num b)) else [] := by
  have he (l : List (α × α)) :
      bitEncode ((l.filter ok).map (Prod.map num num)) =
        l.flatMap fun p => if ok p then delimit (bitEncode (num p.1, num p.2)) else [] := by
    rw [bitEncode_eq_flatMap, List.flatMap_map]
    induction l with
    | nil => rfl
    | cons p l ih =>
      cases h : ok p <;> simpa [h, Prod.map] using ih
  rw [he]
  change (vs.product vs).flatMap _ = _
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]

private theorem encode_edges (es : Bits) (n : ℕ) : bitEncode (edges es n) =
    (sites n).flatMap fun a => (sites n).flatMap (block es a) :=
  encodeGraphEdges _ (keep es) label

private theorem polyBlock {es i j : Bits → Bits} (he : IsPolyTime es) (hi : IsPolyTime i)
    (hj : IsPolyTime j) (t u : Tag) : IsPolyTime fun x =>
      block (es x) ((i x).length, t) ((j x).length, u) := by
  have hc (b : Bool) : IsPolyTime fun _ : Bits => b := polyHead (polyConst [b])
  have heq : IsPolyTime fun x => decide ((i x).length = (j x).length) := by
    simpa only [Function.comp_def, decode_encodeNat] using
      polyNatEq (hi.comp polyLength) (hj.comp polyLength)
  have hl : IsPolyTime fun x => linked (es x) (i x).length (j x).length := by
    simpa only [linked, decide_not] using combine Bool.and (polyNotB heq)
      (combine Bool.or (polyHit he hi hj) (polyHit he hj hi))
  have ha : IsPolyTime fun x => allow (es x) ((i x).length, t) ((j x).length, u) :=
    combine Bool.or (hc (decide (t.1 = u.1))) (combine Bool.and (hc (decide (t.2.1 = u.2.1)))
      (combine Bool.or (combine Bool.and heq (hc (decide (localEdge t.2.2 u.2.2))))
        (combine Bool.and hl (hc (decide (t.2.2 ≠ 2 ∧ u.2.2 ≠ 2))))))
  have hx := polyAffine hi (tagNo t).val 12
  have hy := polyAffine hj (tagNo u).val 12
  have hlt := polyNatLt hx hy
  simp only [decode_encodeNat] at hlt
  exact polyIte (combine Bool.and hlt ha) ((polyPack hx hy).comp polyDelimit) (polyConst [])

private theorem polyEdges {es g : Bits → Bits} (he : IsPolyTime es) (hg : IsPolyTime g) :
    IsPolyTime fun x => bitEncode (edges (es x) (g x).length) := by
  simp only [encode_edges]
  apply polyVisit hg (fun x a => (sites (g x).length).flatMap (block (es x) a))
  intro t
  apply polyVisit (polyFirstFrame.comp hg)
    (fun s => block (es (firstFrame s)) ((afterFrame s).length, t))
  intro u
  exact polyBlock ((polyFirstFrame.comp polyFirstFrame).comp he)
    (polyFirstFrame.comp polyAfterFrame) polyAfterFrame t u

private def convertGraph (build : Bits → ℕ → ℕ → GraphColoringInstance) (x : Bits) : Bits :=
  let k := (front x).length
  let n := (front (rest x)).length
  let es := firstFrame (afterFrame (cliqueToDensest x))
  if n < k then [] else bitEncode (build es n k)

private theorem polyConvertGraph {build : Bits → ℕ → ℕ → GraphColoringInstance}
    (hb : ∀ {e n k : Bits → Bits}, IsPolyTime e → IsPolyTime n → IsPolyTime k →
      IsPolyTime fun x => bitEncode (build (e x) (n x).length (k x).length)) :
    IsPolyTime (convertGraph build) := by
  have hk : IsPolyTime front := polyScan _ _ _
  have hn : IsPolyTime (fun x => front (rest x)) := (polyScan restStep _ true).comp hk
  have he := (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have ht := polyNatLt (hn.comp polyLength) (hk.comp polyLength)
  simp only [Function.comp_def, decode_encodeNat] at ht
  convert polyIte ht (polyConst []) (hb he hn hk) using 2 with x
  simp only [convertGraph, Function.comp_apply, decide_eq_true_eq]

private theorem polyTarget {e n k : Bits → Bits} (he : IsPolyTime e) (hn : IsPolyTime n)
    (hk : IsPolyTime k) :
    IsPolyTime fun x => bitEncode (target (e x) (n x).length (k x).length) := by
  have hv : IsPolyTime fun x => encodeNat ((n x).length * 12) := by
    simpa only [Nat.zero_add, Nat.mul_comm] using polyAffine hn 0 12
  have hb : IsPolyTime fun x => encodeNat (6 * (n x).length + 2 * (k x).length) := by
    have hp := (polyAppend (hn.comp (polySize (Polynomial.C 6 * Polynomial.X)))
      (hk.comp (polySize (Polynomial.C 2 * Polynomial.X)))).comp polyLength
    convert hp using 2 with x
    simp only [Function.comp_apply, List.length_append, List.length_replicate]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_X]
  exact polyPack hv (polyPack (polyEdges he hn) hb)

/-! ### From a cover to a forcing set -/

section Gadget

variable {n : ℕ} {H : SimpleGraph (Fin (n * 12))} {G : SimpleGraph (Fin n)}
  {S : Finset (Fin (n * 12))}

private theorem across (h : realizes H G) (base : ∀ x, Forced H S (vtx false x))
    (x y : Row n) (hxy : cross G x y)
    (hw : ∀ z, cross G x z → z ≠ y → Forced H S (vtx true z)) :
    Forced H S (vtx true y) := by
  apply Forced.force (base x) ((h _ _ _ _).2 (.inr ⟨by decide, hxy⟩))
  intro w hadj hne
  obtain ⟨s, z, rfl⟩ := vtx_surj w
  cases s with
  | false => exact base _
  | true => exact hw z (by simpa using (h _ _ _ _).mp hadj) (fun e => hne (congrArg _ e))

private theorem cover_forces (h : realizes H G) (C : Finset (Fin n))
    (hc : G.IsVertexCover (C : Set (Fin n))) (base : ∀ x, Forced H S (vtx false x))
    (seed : ∀ (c : Bool) i, i ∈ C → Forced H S (vtx true (c, i, 0))) :
    ∀ v, Forced H S v := by
  let black (c : Bool) (i : Fin n) (a : Fin 3) := Forced H S (vtx true (c, i, a))
  -- C-position on the left sees just A and B on the right.
  have ab (c : Bool) (i : Fin n) (ha : black c i 0) (a : Fin 3) (ha2 : a ≠ 2) :
      black c i a := by
    by_cases hz : a = 0
    · exact hz ▸ ha
    apply across h base (c, i, 2) (c, i, a) ⟨rfl, .inl ⟨rfl, .inr (.inl ⟨rfl, ha2⟩)⟩⟩
    rintro ⟨d, j, b⟩ hx hn
    obtain ⟨rfl, rfl, hb⟩ : c = d ∧ i = j ∧ b ≠ 2 := by simpa [cross, localEdge] using hx
    have : b = 0 := by
      have hba : b ≠ a := fun e => hn (by rw [e])
      omega
    exact this ▸ ha
  -- B-position on the left can make C black once all neighbouring A, B pairs are black.
  have makeC (c : Bool) (i : Fin n)
      (ng : ∀ j, G.Adj i j → ∀ a, a ≠ 2 → black c j a) : black c i 2 := by
    apply across h base (c, i, 1) (c, i, 2) ⟨rfl, .inl ⟨rfl, .inr (.inr ⟨by simp, rfl⟩)⟩⟩
    rintro ⟨d, j, b⟩ hx hn
    obtain ⟨rfl, cases'⟩ : c = d ∧ ((i = j ∧ b = 2) ∨ (G.Adj i j ∧ b ≠ 2)) := by
      simpa [cross, localEdge] using hx
    rcases cases' with ⟨rfl, rfl⟩ | ⟨he, hb⟩
    · exact (hn rfl).elim
    · exact ng j he b hb
  have allAB (c : Bool) (i : Fin n) : ∀ a, a ≠ 2 → black c i a := by
    apply ab c i
    by_cases hi : i ∈ C
    · exact seed c i hi
    have ng (j : Fin n) (he : G.Adj i j) : ∀ a, a ≠ 2 → black c j a :=
      ab c j (seed c j ((hc he).resolve_left hi))
    apply across h base (c, i, 0) (c, i, 0) ⟨rfl, .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
    rintro ⟨d, j, b⟩ hx hn
    obtain ⟨rfl, cases'⟩ : c = d ∧ ((i = j ∧ (b = 0 ∨ b = 2)) ∨ (G.Adj i j ∧ b ≠ 2)) := by
      simpa [cross, localEdge] using hx
    rcases cases' with ⟨rfl, hb⟩ | ⟨he, hb⟩
    · rcases hb with rfl | rfl
      · exact (hn rfl).elim
      · exact makeC c i ng
    · exact ng j he b hb
  intro v
  obtain ⟨s, ⟨c, i, a⟩, rfl⟩ := vtx_surj v
  cases s with
  | false => exact base _
  | true =>
    by_cases ha : a = 2
    · subst a
      exact makeC c i fun j _ => allAB c j
    · exact allAB c i a ha

private theorem upper (h : realizes H G) {k : ℕ} (C : Finset (Fin n)) (hk : C.card = k)
    (hc : G.IsVertexCover (C : Set (Fin n))) :
    ∃ S : Finset (Fin (n * 12)), S.card ≤ 6 * n + 2 * k ∧ ∀ v, Forced H S v := by
  let L := (Finset.univ : Finset (Row n)).image (vtx false)
  let R := ((Finset.univ : Finset Bool) ×ˢ C).image fun p => vtx true (p.1, p.2, 0)
  refine ⟨L ∪ R, ?_, cover_forces h C hc (fun x => .init (Finset.mem_union_left _ ?_))
    (fun c i hi => .init (Finset.mem_union_right _ ?_))⟩
  · apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
    simp [Row, hk]
    omega
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  · exact Finset.mem_image.mpr ⟨(c, i), by simp [hi], rfl⟩

/-! ### Obstructions to forcing -/

-- If every outside vertex that sees a member of a set sees two, the set cannot start
-- entirely white. The two witnesses are allowed to be on either side.
private theorem obstruction (full : ∀ v, Forced H S v) (P : Bool → Row n → Prop)
    (white : ∀ t y, P t y → vtx t y ∉ S)
    (two : ∀ s x t y, ¬P s x → P t y → H.Adj (vtx s x) (vtx t y) →
      ∃ r z w, z ≠ w ∧ P r z ∧ P r w ∧ H.Adj (vtx s x) (vtx r z) ∧ H.Adj (vtx s x) (vtx r w))
    (t : Bool) (y : Row n) : ¬P t y := by
  suffices ∀ v, Forced H S v → ∀ r z, v = vtx r z → ¬P r z from this _ (full _) t y rfl
  intro v hv
  induction hv with
  | init hm => rintro r z rfl hp; exact white _ _ hp hm
  | @force u v _ he _ ihu ih =>
    rintro r z rfl hp
    obtain ⟨s, x, rfl⟩ := vtx_surj u
    obtain ⟨d, a, b, hn, ha, hb, ea, eb⟩ := two s x r z (ihu s x rfl) hp he
    by_cases h : vtx d a = vtx r z
    · exact ih _ eb (fun h' => hn (vtx_inj.mp (h.trans h'.symm)).2) d b rfl hb
    · exact ih _ ea h d a rfl ha

private def initial (S : Finset (Fin (n * 12))) (s : Bool) : Finset (Row n) :=
  Finset.univ.filter fun x => vtx s x ∈ S

private theorem small_side (h : realizes H G) (full : ∀ v, Forced H S v) {k : ℕ}
    (bound : S.card ≤ 6 * n + 2 * k) : ∃ s, (initial S s).card ≤ 2 * k + 1 := by
  have big : ∃ s, (initial S s)ᶜ.card ≤ 1 := by
    by_contra! hn
    have many (s : Bool) : ∃ a b : Row n, a ≠ b ∧ vtx s a ∉ S ∧ vtx s b ∉ S := by
      obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (hn s)
      exact ⟨a, b, ne, by simpa [initial] using ha, by simpa [initial] using hb⟩
    obtain ⟨a, b, _, ha, _⟩ := many false
    apply obstruction full (fun t y => vtx t y ∉ S) (fun _ _ h => h) _ false a ha
    intro s x t y hx _ _
    obtain ⟨z, w, ne, hz, hw⟩ := many s
    refine ⟨s, z, w, ne, hz, hw, (h _ _ _ _).2 (.inl ⟨rfl, ?_⟩), (h _ _ _ _).2 (.inl ⟨rfl, ?_⟩)⟩
    · exact fun e => hx (e ▸ hz)
    · exact fun e => hx (e ▸ hw)
  obtain ⟨s, hs⟩ := big
  have hv (r : Bool) : Function.Injective (@vtx n r) := fun _ _ e => (vtx_inj.mp e).2
  have sub (r : Bool) : (initial S r).image (vtx r) ⊆ S := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hx).2
  have dis : Disjoint ((initial S s).image (vtx s)) ((initial S (!s)).image (vtx (!s))) := by
    rw [Finset.disjoint_left]
    intro v ha hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, eq⟩ := Finset.mem_image.mp hb
    simpa using (vtx_inj.mp eq).1
  have sum := Finset.card_le_card (Finset.union_subset (sub s) (sub (!s)))
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (hv s),
    Finset.card_image_of_injective _ (hv (!s))] at sum
  simp [Finset.card_compl, Row] at hs
  exact ⟨!s, by omega⟩

private def part (S : Finset (Fin (n * 12))) (s c : Bool) : Finset (Row n) :=
  (initial S s).filter fun x => x.1 = c

private theorem projects (h : realizes H G) (full : ∀ v, Forced H S v) (s c : Bool) :
    G.IsVertexCover (↑((part S s c).image fun x => x.2.1) : Set (Fin n)) := by
  intro i j he
  by_contra hn
  let P (t : Bool) (y : Row n) := t = s ∧ y.1 = c ∧ (y.2.1 = i ∨ y.2.1 = j)
  have white : ∀ t y, P t y → vtx t y ∉ S := by
    rintro t y ⟨rfl, hc, hy⟩ hyS
    have hm : y ∈ part S t c := by simp [part, initial, hc, hyS]
    apply hn
    exact hy.imp (fun h => Finset.mem_image.mpr ⟨y, hm, h⟩)
      (fun h => Finset.mem_image.mpr ⟨y, hm, h⟩)
  apply obstruction full P white _ s (c, i, 0) ⟨rfl, rfl, .inl rfl⟩
  rintro t ⟨d, u, a⟩ r ⟨e, v, b⟩ hx ⟨rfl, rfl, hv⟩ hadj
  change v = i ∨ v = j at hv
  rcases (h _ _ _ _).mp hadj with ⟨rfl, _⟩ | ⟨ht, hcross⟩
  · have hn' (p : Fin 3) : (d, u, a) ≠ (e, v, p) := by
      intro eq
      exact hx (eq ▸ show P t (e, v, p) from ⟨rfl, rfl, hv⟩)
    exact ⟨t, (e, v, 0), (e, v, 1), by simp, ⟨rfl, rfl, hv⟩, ⟨rfl, rfl, hv⟩,
      (h _ _ _ _).2 (.inl ⟨rfl, hn' 0⟩), (h _ _ _ _).2 (.inl ⟨rfl, hn' 1⟩)⟩
  · change d = e ∧ ((u = v ∧ localEdge a b) ∨ (G.Adj u v ∧ a ≠ 2 ∧ b ≠ 2)) at hcross
    obtain ⟨rfl, hcross⟩ := hcross
    have pair : ∃ w, (w = i ∨ w = j) ∧
        ∀ p : Fin 3, p ≠ 2 → cross G (d, u, a) (d, w, p) := by
      rcases hcross with ⟨rfl, _⟩ | ⟨hed, ha, _⟩
      · by_cases ha : a = 2
        · exact ⟨u, hv, fun _ hp => ⟨rfl, .inl ⟨rfl, .inr (.inl ⟨ha, hp⟩)⟩⟩⟩
        rcases hv with rfl | rfl
        · exact ⟨j, .inr rfl, fun _ hp => ⟨rfl, .inr ⟨he, ha, hp⟩⟩⟩
        · exact ⟨i, .inl rfl, fun _ hp => ⟨rfl, .inr ⟨he.symm, ha, hp⟩⟩⟩
      · exact ⟨v, hv, fun _ hp => ⟨rfl, .inr ⟨hed, ha, hp⟩⟩⟩
    obtain ⟨w, hw, hp⟩ := pair
    exact ⟨r, (d, w, 0), (d, w, 1), by simp, ⟨rfl, rfl, hw⟩, ⟨rfl, rfl, hw⟩,
      (h _ _ _ _).2 (.inr ⟨ht, hp 0 (by decide)⟩),
      (h _ _ _ _).2 (.inr ⟨ht, hp 1 (by decide)⟩)⟩

private theorem lower (h : realizes H G) (full : ∀ v, Forced H S v) {k : ℕ} (hk : k ≤ n)
    (bound : S.card ≤ 6 * n + 2 * k) :
    ∃ C : Finset (Fin n), C.card = k ∧ G.IsVertexCover (C : Set (Fin n)) := by
  obtain ⟨s, hs⟩ := small_side h full bound
  have sum : (part S s true).card + (part S s false).card = (initial S s).card := by
    simpa [part] using Finset.card_filter_add_card_filter_not (s := initial S s)
      (fun x => x.1 = true)
  have ex : ∃ c, (part S s c).card ≤ k := by
    by_cases hb : (part S s true).card ≤ k
    · exact ⟨true, hb⟩
    exact ⟨false, by omega⟩
  obtain ⟨c, hc⟩ := ex
  have hb : ((part S s c).image fun x => x.2.1).card ≤ k := Finset.card_image_le.trans hc
  obtain ⟨C, hs', he⟩ := Finset.exists_superset_card_eq hb (by simpa using hk)
  exact ⟨C, he, fun _ _ hadj => (projects h full s c hadj).imp (@hs' _) (@hs' _)⟩

end Gadget

/-! ### Correctness on every SAT input -/

private theorem convert_correct {P : DecisionProblem}
    (build : Bits → ℕ → ℕ → GraphColoringInstance) (hno : P [] = false)
    (hc : ∀ {n k : ℕ} {bs : Bits}, bs.length = (pairs n).length → k ≤ n →
      ((∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bs).IsVertexCover ↑C) ↔
        P (bitEncode (build (bitEncode (edgesOfBits n bs)) n k)) = true))
    {n k : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bs) = P (convertGraph build (encodeKG k n bs)) := by
  have hk : front (encodeKG k n bs) = List.replicate k true := (unaryFields k _).1
  have hn : front (rest (encodeKG k n bs)) = List.replicate n true := by
    rw [encodeKG, (unaryFields k _).2, (unaryFields n _).1]
  have hd : firstFrame (afterFrame (cliqueToDensest (encodeKG k n bs))) =
      bitEncode (edgesOfBits n bs) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hl, ite_true]
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode (edgesOfBits n bs)) ++ bitEncode (k, k.choose 2)))) = _
    simp
  apply Bool.eq_iff_iff.mpr
  simp only [vertexCoverDec, kgDec_encodeKG_eq_true, hl, true_and, convertGraph, hk, hn,
    List.length_replicate, hd]
  split
  · rename_i h
    rw [hno]
    constructor
    · rintro ⟨C, hC, _⟩
      have := Finset.card_le_univ C
      simp only [Fintype.card_fin] at this
      omega
    · simp
  · exact hc hl (by omega)

private def fromSAT (x : Bits) := isToVc (flipKG (reduceClique x))

private theorem shape (x : Bits) : ∃ k n bs, fromSAT x = encodeKG k n bs ∧
    bs.length = (pairs n).length := by
  unfold fromSAT reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact ⟨1, 0, [], rfl, rfl⟩
  | some φ =>
    simp only [toClique, flipKG, isToVc, decodeKG_encodeKG]
    split
    · exact ⟨_, _, _, rfl, by simp [cliqueBits]⟩
    · exact ⟨1, 0, [], rfl, rfl⟩

/-- **SAT reduces to `P` via vertex cover.** Suppose `P` rejects the empty string and `build`
produces a graph triple from a bit string and two natural numbers. Its encoded output must be
polynomial-time computable whenever the bit string and the two unary counters (read by length)
are polynomial-time functions of the input. For every `n`-vertex Karp matrix with the right
number of bits and every `k ≤ n`, `P` must accept the encoded output built from the encoded
edge list, `n` and `k` exactly when the graph has a vertex cover of size `k`. Then SAT has a
polynomial-time many-one reduction to `P`. -/
public theorem satDec_of_vertexCover {P : DecisionProblem}
    (build : Bits → ℕ → ℕ → GraphColoringInstance) (hno : P [] = false)
    (hp : ∀ {e n k : Bits → Bits}, IsPolyTime e → IsPolyTime n → IsPolyTime k →
      IsPolyTime fun x => bitEncode (build (e x) (n x).length (k x).length))
    (hc : ∀ {n k : ℕ} {bs : Bits}, bs.length = (pairs n).length → k ≤ n →
      ((∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bs).IsVertexCover ↑C) ↔
        P (bitEncode (build (bitEncode (edgesOfBits n bs)) n k)) = true)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec P := by
  refine ⟨fun x => convertGraph build (fromSAT x),
    ((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc).comp
      (polyConvertGraph hp), fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  change vertexCoverDec (fromSAT x) = P (convertGraph build (fromSAT x))
  obtain ⟨k, n, bs, he, hl⟩ := shape x
  rw [he]
  exact convert_correct build hno hc hl

private theorem target_correct {n k : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length)
    (hk : k ≤ n) : (∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bs).IsVertexCover ↑C) ↔
      zeroForcingNumberDec (bitEncode (target (bitEncode (edgesOfBits n bs)) n k)) = true := by
  simp only [zeroForcingNumberDec, bitDecode_bitEncode, decide_eq_true_eq, good, true_and]
  have hg := graph_target hl k
  exact ⟨fun ⟨C, he, hc⟩ => upper hg C he hc,
    fun ⟨_, hb, hf⟩ => lower hg hf hk hb⟩

/-- **SAT reduces to ZERO FORCING NUMBER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Fallat, Meagher and Yang (2016), Corollary 3.4; Yang
(2013); Aazami (2008). -/
public theorem satDec_polyManyOneRed_zeroForcingNumber :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec zeroForcingNumberDec :=
  satDec_of_vertexCover target rfl polyTarget target_correct

end

end MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber
