/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK4FreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# SAT reduces to partition into cliques on K₄-free graphs

`satDec_polyManyOneRed_partitionIntoCliquesK4Free` uses one even cycle per variable.
A tight budget forces a perfect matching on each cycle. A clause can join a matched
edge precisely when the corresponding variable satisfies it. The two sides of the
cycles and the clause vertices form three independent sets.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
  (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open ComplexityTheory BitstringEncoding Computability Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize)

section Helpers

private abbrev Word := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev count (w : Word) := (decodeCNF w).length
private abbrev width (w : Word) := count w + 2
private abbrev budget (w : Word) := (w.length + 1) * width w

-- Emit a frame per clause containing one frame per slot. The final, incomplete
-- clause always gets a frame of its own, which the graph skips.
private def pack (xs : List Word) := (xs.map delimit).flatten

private def line (c : Clause) := pack (c.map Option.toList)

private def stuff (x : Word) := x.flatMap fun b => [true, b]

private def readPair (q : Option Bool) (b : Bool) : Option Bool × Word :=
  match q with
  | none => (some b, [])
  | some true => (none, stuff (delimit [!b]))
  | some false => (none, if b then stuff (delimit []) else [false])

private def matrix := scan readPair (fun _ => [false]) none

private theorem matrix_spec (w : Word) :
    ∃ tail, matrix w = pack ((decodeCNF w).map line ++ [tail]) := by
  suffices ∀ c, ∃ tail, stuff (line c.reverse) ++ matrix w =
      pack ((decodeAux w c).map line ++ [tail]) from this []
  intro c
  have close (x : Word) : stuff x ++ [false] = delimit x := by
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (fun t => true :: b :: t) ih
  induction w, c using decodeAux.induct with
  | case1 r c ih =>
    obtain ⟨t, ht⟩ := ih
    change matrix r = _ at ht
    refine ⟨t, ?_⟩
    change stuff _ ++ ([false] ++ matrix r) = _
    rw [← List.append_assoc, close, ht, decodeAux]
    rfl
  | case2 r c ih | case3 _ r c ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    simp only [List.reverse_cons, line, pack, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, stuff,
      List.flatMap_append, List.append_assoc] at ht
    simpa only [ite_true, matrix, scan, readPair, stuff, List.nil_append, Option.toList,
      decodeAux, line, pack, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using ht
  | case4 r c h₁ h₂ h₃ =>
    refine ⟨line c.reverse, ?_⟩
    match r with
    | [] => simpa [pack, decodeAux, matrix, scan] using close (line c.reverse)
    | [b] =>
      cases b <;> simpa [pack, decodeAux, matrix, scan, readPair] using close (line c.reverse)
    | a :: b :: r => cases a <;> cases b <;> grind

private def cell (w : Word) (i j : ℕ) :=
  frameAt (encodeNat i) (frameAt (encodeNat j) (matrix w))

private theorem cell_spec (w : Word) (i j : ℕ) (hj : j < count w) (b : Bool) :
    cell w i j = [b] ↔ (decodeCNF w)[j][i]? = some (some b) := by
  have lookup (xs : List Word) (n : ℕ) :
      frameAt (encodeNat n) (pack xs) = xs[n]?.getD [] := by
    simp [pack, frameAt, decode_encodeNat, undelimitBlocks_flatten_delimit,
      List.getD_eq_getElem?_getD]
  obtain ⟨t, ht⟩ := matrix_spec w
  rw [cell, ht, lookup, List.getElem?_append_left (by simpa only [List.length_map] using hj),
    List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    line, lookup, List.getElem?_map]
  rcases (decodeCNF w)[j][i]? with _ | (_ | a) <;> simp

private def advance (w : Word) (j : ℕ) := if j + 1 < width w then j + 1 else 0

-- The two extra positions ensure that the two neighbours are distinct even for
-- an empty formula. Only positions corresponding to actual clauses emit clause edges.
private def block (w : Word) (i j : ℕ) : Edges :=
  let a := j + width w * i
  let b := budget w + a
  let d := budget w + (advance w j + width w * i)
  let z := budget w + (budget w + j)
  (a, b) :: (a, d) :: (if j < count w then
    (a, z) :: (if cell w i j = [true] then [(b, z)]
      else if cell w i j = [false] then [(d, z)] else []) else [])

private def edges (w : Word) : Edges :=
  (List.range (w.length + 1)).flatMap fun i => (List.range (width w)).flatMap (block w i)

private def target (w : Word) : PartitionIntoCliquesInstance :=
  (budget w + (budget w + count w), edges w, budget w)

private def Small (n : Word → ℕ) := IsPolyTime fun s => List.replicate (n s) false

variable {u v : List Bool → ℕ}

private theorem smallLen {x : Word → Word} (h : IsPolyTime x) : Small fun s => (x s).length := by
  simpa [Small, Function.comp_def] using h.comp (polySize Polynomial.X)

private theorem Small.plus (hu : Small u) (hv : Small v) : Small fun s => u s + v s := by
  simp only [Small, List.replicate_add]
  exact polyAppend hu hv

private theorem Small.times (hu : Small u) (hv : Small v) : Small fun s => u s * v s := by
  have rep (n m : ℕ) : (List.range n).flatMap (fun _ => List.replicate m false) =
      List.replicate (n * m) false := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Nat.succ_mul]
  unfold Small
  simp only [← rep]
  apply polyFlatMapRange hu
  exact polyAfterFrame.comp hv

private theorem Small.code (hu : Small u) : IsPolyTime fun s => encodeNat (u s) := by
  have hd (x : Word) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
  simpa [Function.comp_def, hd] using
    (IsPolyTime.comp hu CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem Small.lt (hu : Small u) (hv : Small v) :
    IsPolyTime fun s => decide (u s < v s) := by
  simpa only [decode_encodeNat] using polyNatLt hu.code hv.code

private theorem smallCount {x : Word → Word} (hx : IsPolyTime x) : Small fun s => count (x s) := by
  have len (w : Word) : (frameMarks (matrix w)).tail.length = count w := by
    obtain ⟨t, ht⟩ := matrix_spec w
    rw [ht, pack, frameMarks_frames]
    simp [count]
  have hm : IsPolyTime matrix := polyScan _ _ _
  have hf : IsPolyTime frameMarks := polyScan _ _ _
  simpa only [Function.comp_def, len] using smallLen (((hx.comp hm).comp hf).comp polyTail)

private theorem smallConst (k : ℕ) : Small (fun _ => k) := polyConst _

private theorem emit {es : Word → Edges} (hu : Small u) (hv : Small v)
    (he : IsPolyTime fun s => bitEncode (es s)) :
    IsPolyTime fun s => bitEncode ((u s, v s) :: es s) :=
  polyAppend ((polyPack hu.code hv.code).comp polyDelimit) he

private theorem encBlocks (w : Word) : bitEncode (edges w) =
    (List.range (w.length + 1)).flatMap fun i =>
      (List.range (width w)).flatMap fun j => bitEncode (block w i j) := by
  have concat {α : Type} (l : List α) (f : α → Edges) :
      bitEncode (l.flatMap f) = l.flatMap fun a => bitEncode (f a) := by
    have app (a b : Edges) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
      induction a with
      | nil => rfl
      | cons p a ih =>
        change delimit (bitEncode p) ++ bitEncode (a ++ b) = (delimit _ ++ bitEncode a) ++ _
        rw [ih, List.append_assoc]
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, app, ih, List.flatMap_cons]
  rw [edges, concat]
  simp only [concat]

private theorem select {α : Type} {enc : α → Word} {p : Word → Prop} [DecidablePred p]
    {a b : Word → α} (hp : IsPolyTime fun s => decide (p s))
    (ha : IsPolyTime fun s => enc (a s)) (hb : IsPolyTime fun s => enc (b s)) :
    IsPolyTime fun s => enc (if p s then a s else b s) := by
  simpa only [decide_eq_true_eq, apply_ite enc] using polyIte hp ha hb

private theorem polyBlock {x : Word → Word} (hx : IsPolyTime x) (hi : Small u) (hj : Small v) :
    IsPolyTime fun s => bitEncode (block (x s) (u s) (v s)) := by
  have hc := smallCount hx
  have hm := hc.plus (smallConst 2)
  have hk := ((smallLen hx).plus (smallConst 1)).times hm
  have hn : Small fun s => advance (x s) (v s) := by
    have hs := hj.plus (smallConst 1)
    exact select (enc := fun n => List.replicate n false) (hs.lt hm) hs (smallConst 0)
  have ha := hj.plus (hm.times hi)
  have hb := hk.plus ha
  have hd := hk.plus (hn.plus (hm.times hi))
  have hz := hk.plus (hk.plus hj)
  have ht : IsPolyTime matrix := polyScan _ _ _
  have he : IsPolyTime fun s => cell (x s) (u s) (v s) :=
    polyFrameAt hi.code (polyFrameAt hj.code (hx.comp ht))
  have test (b : Bool) : IsPolyTime fun s => decide (cell (x s) (u s) (v s) = [b]) := by
    have h := IsPolyTime.combine Bool.and (polyNotB (he.comp polyIsEmpty))
      (IsPolyTime.combine Bool.and ((he.comp polyTail).comp polyIsEmpty)
        (IsPolyTime.combine (· == ·) (polyHead he) (polyHead (polyConst [b]))))
    convert h using 2 with s
    simp only [Function.comp_apply]
    match cell (x s) (u s) (v s) with
    | [] => simp
    | [a] => cases a <;> cases b <;> rfl
    | a :: c :: l => simp
  have nil : IsPolyTime fun _ : Word => bitEncode ([] : Edges) := polyConst []
  exact emit ha hb (emit ha hd (select (enc := bitEncode) (hj.lt hc)
    (emit ha hz (select (enc := bitEncode) (test true) (emit hb hz nil)
      (select (enc := bitEncode) (test false) (emit hd hz nil) nil))) nil))

private theorem polynomial : IsPolyTime fun w => bitEncode (target w) := by
  have ident : IsPolyTime fun w : Word => w := polyDecode polyEncode
  have n := (smallLen ident).plus (smallConst 1)
  have c := smallCount ident
  have k := n.times (c.plus (smallConst 2))
  have e : IsPolyTime fun w => bitEncode (edges w) := by
    simp only [encBlocks]
    apply polyFlatMapRange n
    apply polyFlatMapRange ((smallCount polyAfterFrame).plus (smallConst 2))
    exact polyBlock (polyAfterFrame.comp polyAfterFrame)
      (smallLen (polyAfterFrame.comp polyFirstFrame)) (smallLen polyFirstFrame)
  exact polyPack (k.plus (k.plus c)).code (polyPack e k.code)

private abbrev Pos (w : Word) := Fin (w.length + 1) × Fin (width w)
private abbrev Node (w : Word) := Pos w ⊕ (Pos w ⊕ Fin (count w))
private abbrev V (w : Word) := Fin (budget w + (budget w + count w))

private def index (w : Word) : Node w ≃ V w :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

variable {w : List Bool}

private def A (p : Pos w) : Node w := .inl p
private def B (p : Pos w) : Node w := .inr (.inl p)
private def C (j : Fin (count w)) : Node w := .inr (.inr j)

private def turn (p : Pos w) : Pos w := (p.1, finRotate _ p.2)

private theorem rot (j : Fin (width w)) :
    (finRotate _ j).val = advance w j.val := by
  rw [finRotate_apply]
  change (j.val + 1) % width w = _
  unfold advance
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [show j.val + 1 = width w by omega, Nat.mod_self]

private theorem number (p : Pos w) :
    (finProdFinEquiv p).val = p.2.val + width w * p.1.val := by
  rw [finProdFinEquiv_apply_val]


private theorem different (p : Pos w) : turn p ≠ p := by
  intro h
  have he := congrArg (fun q : Pos w => q.2.val) h
  change (finRotate _ p.2).val = p.2.val at he
  rw [rot, advance] at he
  unfold width at he
  split at he <;> omega

private def mate (p : Pos w) (b : Bool) := if b then p else turn p

-- The same edges with typed endpoints, before numbering the vertices.
private def batch (p : Pos w) : List (Node w × Node w) :=
  (A p, B p) :: (A p, B (turn p)) :: (if h : p.2.val < count w then
    let z := C (w := w) ⟨p.2.val, h⟩
    (A p, z) :: (if cell w p.1 p.2 = [true] then [(B p, z)]
      else if cell w p.1 p.2 = [false] then [(B (turn p), z)] else []) else [])

private def pairCode (e : Node w × Node w) : ℕ × ℕ :=
  ((index w e.1).val, (index w e.2).val)

private theorem batch_code (p : Pos w) :
    (batch p).map pairCode = block w p.1 p.2 := by
  have a (q : Pos w) : (index w (A q)).val = q.2.val + width w * q.1.val := number q
  have b (q : Pos w) : (index w (B q)).val =
      budget w + (q.2.val + width w * q.1.val) := congrArg (budget w + ·) (number q)
  have c (j : Fin (count w)) : (index w (C j)).val = budget w + (budget w + j.val) := rfl
  unfold batch block
  split_ifs <;> simp only [List.map_cons, List.map_nil, pairCode, a, b, c, turn, rot]

private def pairs (w : Word) :=
  List.product (List.finRange (w.length + 1)) (List.finRange (width w))

private theorem allPairs (p : Pos w) : p ∈ pairs w := by
  exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

private theorem representation (w : Word) :
    edges w = ((pairs w).flatMap batch).map pairCode := by
  have vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  simp only [edges, ← vals, pairs, List.product, List.flatMap_map, List.flatMap_assoc,
    List.map_flatMap, batch_code]

private inductive Arc : Node w → Node w → Prop
  | cycle (p q : Pos w) (h : q = p ∨ q = turn p) : Arc (A p) (B q)
  | base (p : Pos w) (j : Fin (count w)) (h : p.2.val = j.val) : Arc (A p) (C j)
  | lit (p : Pos w) (j : Fin (count w)) (b : Bool) (h : p.2.val = j.val)
      (hit : cell w p.1 p.2 = [b]) : Arc (B (mate p b)) (C j)

-- For a literal edge the clause determines the position, even on a shifted match.
private def owner : Node w × Node w → ℕ × ℕ
  | (.inl p, _) => (p.1, p.2)
  | (.inr (.inl p), .inr (.inr j)) => (p.1, j)
  | _ => (0, 0)

private theorem batch_spec (p : Pos w) (e : Node w × Node w) (h : e ∈ batch p) :
    owner e = (p.1.val, p.2.val) ∧ Arc e.1 e.2 := by
  simp only [batch, List.mem_cons] at h
  rcases h with rfl | rfl | h
  · exact ⟨rfl, .cycle p _ (.inl rfl)⟩
  · exact ⟨rfl, .cycle p _ (.inr rfl)⟩
  split at h
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, .base p _ rfl⟩
    split at h
    · have := List.mem_singleton.mp h
      subst e
      exact ⟨rfl, .lit p _ true rfl (by assumption)⟩
    split at h
    · have := List.mem_singleton.mp h
      subst e
      exact ⟨rfl, .lit p _ false rfl (by assumption)⟩
    · contradiction
  · contradiction

private theorem simple (w : Word) : (edges w).Nodup := by
  rw [representation]
  apply List.Nodup.map
  · intro e f h
    exact Prod.ext ((index w).injective (Fin.ext (congrArg Prod.fst h)))
      ((index w).injective (Fin.ext (congrArg Prod.snd h)))
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · have hn := different p
    unfold batch
    split_ifs <;> simp [A, B, C, Ne.symm hn]
  · have hd : (pairs w).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
    apply hd.imp
    intro p q hp
    apply List.disjoint_left.mpr
    intro e he hf
    have hh := (batch_spec p e he).1.symm.trans (batch_spec q e hf).1
    exact hp (Prod.ext (Fin.ext (congrArg Prod.fst hh)) (Fin.ext (congrArg Prod.snd hh)))

private theorem arc_iff (x y : Node w) :
    ((index w x).val, (index w y).val) ∈ edges w ↔ Arc x y := by
  rw [representation, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    have h₁ : a = x := (index w).injective (Fin.ext (congrArg Prod.fst h))
    have h₂ : b = y := (index w).injective (Fin.ext (congrArg Prod.snd h))
    subst a b
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he
    exact (batch_spec p _ hp).2
  · intro h
    refine ⟨(x, y), List.mem_flatMap.mpr ?_, rfl⟩
    cases h with
    | cycle p q h => exact ⟨p, allPairs p, by rcases h with rfl | rfl <;> simp [batch]⟩
    | base p j h =>
      refine ⟨p, allPairs p, ?_⟩
      have lt : p.2.val < count w := h ▸ j.isLt
      rw [batch, dite_eq_left lt, show (⟨p.2.val, lt⟩ : Fin (count w)) = j from Fin.ext h]
      simp
    | lit p j b h hit =>
      refine ⟨p, allPairs p, ?_⟩
      have lt : p.2.val < count w := h ▸ j.isLt
      rw [batch, dite_eq_left lt, show (⟨p.2.val, lt⟩ : Fin (count w)) = j from Fin.ext h]
      cases b <;> simp [mate, hit]

private def part : Node w → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private theorem ordered {x y : Node w} (h : Arc x y) : part x < part y := by
  cases h <;> simp [part, A, B, C]

private theorem adjacent (x y : Node w) :
    (Graph (target w)).Adj (index w x) (index w y) ↔ Arc x y ∨ Arc y x := by
  change (_ ∧ (((index w x).val, (index w y).val) ∈ edges w ∨
    ((index w y).val, (index w x).val) ∈ edges w)) ↔ _
  rw [arc_iff, arc_iff]
  apply and_iff_right_of_imp
  intro h he
  obtain rfl := (index w).injective he
  exact (lt_irrefl _) (ordered (h.elim id id))

private theorem valid (w : Word) : WellFormed (target w) := by
  refine ⟨⟨⟨simple w, ?_⟩, Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),
    Nat.le_add_right _ _⟩, ?_⟩
  · intro e he
    change e ∈ edges w at he
    rw [representation, List.mem_map] at he
    obtain ⟨⟨x, y⟩, h, rfl⟩ := he
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
    have lt : part x < part y := ordered (batch_spec p _ hp).2
    refine ⟨(index w x).isLt, (index w y).isLt, fun hh => lt.ne ?_, fun hrev => ?_⟩
    · exact congrArg part ((index w).injective (Fin.ext hh))
    · exact lt.asymm (ordered ((arc_iff y x).mp hrev))
  · intro s hs
    change Finset (V w) at s
    let col (v : V w) := part ((index w).symm v)
    have inj : Set.InjOn col (s : Set (V w)) := by
      intro a ha b hb he
      by_contra ne
      have h := hs.1 ha hb ne
      obtain ⟨x, rfl⟩ := (index w).surjective a
      obtain ⟨y, rfl⟩ := (index w).surjective b
      simp only [col, Equiv.symm_apply_apply] at he
      rcases (adjacent x y).mp h with h | h
      · exact (ordered h).ne he
      · exact (ordered h).ne he.symm
    have h := Finset.card_le_univ (s.image col)
    rw [Finset.card_image_of_injOn inj, show s.card = 4 from hs.2, Fintype.card_fin] at h
    omega

private def Fits (f : Node w → Pos w) :=
  ∀ x y, f x = f y → x = y ∨ Arc x y ∨ Arc y x

private theorem partition (w : Word) :
    PartitionIntoCliquesFeasible (target w) ↔ ∃ f : Node w → Pos w, Fits f := by
  constructor
  · rintro ⟨k, hk, c, hc⟩
    refine ⟨fun x => finProdFinEquiv.symm (Fin.castLE hk (c (index w x))), ?_⟩
    intro x y he
    by_cases h : x = y
    · exact .inl h
    have eq : c (index w x) = c (index w y) :=
      Fin.ext (congrArg (@Fin.val (budget w)) (finProdFinEquiv.symm.injective he))
    exact .inr ((adjacent x y).mp (hc _ eq rfl (fun e => h ((index w).injective e))))
  · rintro ⟨f, hf⟩
    refine ⟨budget w, le_rfl, fun v => finProdFinEquiv (f ((index w).symm v)), ?_⟩
    intro j a ha b hb hn
    obtain ⟨x, rfl⟩ := (index w).surjective a
    obtain ⟨y, rfl⟩ := (index w).surjective b
    have he := finProdFinEquiv.injective (Eq.trans ha (Eq.symm hb))
    simp only [Equiv.symm_apply_apply] at he
    exact (adjacent x y).mpr ((hf x y he).resolve_left (fun h => hn (congrArg _ h)))

private abbrev Assignment (w : Word) := Fin (w.length + 1) → Bool

private def Good (a : Assignment w) :=
  ∀ j : Fin (count w), ∃ p : Pos w, p.2.val = j.val ∧ cell w p.1 p.2 = [a p.1]

private theorem assignment (w : Word) : SAT w ↔ ∃ a : Assignment w, Good a := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun i => s.getD i false, fun j => ?_⟩
    have hm := List.getElem_mem (l := decodeCNF w) j.isLt
    obtain ⟨i, b, hi, hb⟩ := hs _ hm
    have hl := length_le_of_mem_decodeAux w [] _ hm
    have hi' := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_nil, zero_add] at hl
    refine ⟨(⟨i, by omega⟩, ⟨j.val, by unfold width; omega⟩), rfl, ?_⟩
    apply (cell_spec w i j j.isLt _).mpr
    simpa [List.getD_eq_getElem?_getD, hb] using hi
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn a, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨p, h, hit⟩ := ha ⟨j, hj⟩
    change p.2.val = j at h
    rw [h] at hit
    exact ⟨p.1, a p.1, (cell_spec w _ _ hj _).mp hit, by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact p.1.isLt), List.getElem_ofFn]⟩

private def perm (a : Assignment w) : Pos w ≃ Pos w where
  toFun p := mate p (a p.1)
  invFun q := if a q.1 then q else (q.1, (finRotate _).symm q.2)
  left_inv p := by cases h : a p.1 <;> simp [mate, h, turn]
  right_inv p := by cases h : a p.1 <;> simp [mate, h, turn]

private theorem build (a : Assignment w) (ha : Good a) : ∃ f : Node w → Pos w, Fits f := by
  choose pick pos hit using ha
  let f : Node w → Pos w := Sum.elim id (Sum.elim (perm a).symm pick)
  have inj : Function.Injective pick := by
    intro i j h
    exact Fin.ext (by rw [← pos i, ← pos j, h])
  have ab (p q : Pos w) (h : f (A p) = f (B q)) : Arc (A p) (B q) := by
    have e : q = mate p (a p.1) := ((perm a).eq_symm_apply.mp h).symm
    exact .cycle p q (by rw [e]; unfold mate; split <;> simp)
  have bc (q : Pos w) (j : Fin (count w)) (h : f (B q) = f (C j)) : Arc (B q) (C j) := by
    have e : q = mate (pick j) (a (pick j).1) := (perm a).symm_apply_eq.mp h
    rw [e]
    exact .lit _ _ _ (pos j) (hit j)
  refine ⟨f, ?_⟩
  rintro (p | q | j) (r | s | k) h
  · exact .inl (congrArg A h)
  · exact .inr (.inl (ab p s h))
  · exact .inr (.inl (.base p k (by rw [show p = pick k from h, pos])))
  · exact .inr (.inr (ab r q h.symm))
  · exact .inl (congrArg B ((perm a).symm.injective h))
  · exact .inr (.inl (bc q k h))
  · exact .inr (.inr (.base r j (by rw [show r = pick j from h.symm, pos])))
  · exact .inr (.inr (bc s j h.symm))
  · exact .inl (congrArg C (inj h))

private theorem turn_inj : Function.Injective (turn (w := w)) := by
  intro p q h
  have he := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  exact Prod.ext he ((finRotate _).injective hs)

private theorem same_cycle (f : Node w → Pos w) (hf : Fits f) (p q : Pos w)
    (h : f (A p) = f (B q)) : q = p ∨ q = turn p := by
  rcases hf _ _ h with e | e | e
  · cases e
  · cases e with | cycle _ _ he => exact he
  · cases e

private theorem recover (f : Node w → Pos w) (hf : Fits f) : ∃ a : Assignment w, Good a := by
  have ia : Function.Injective (fun p => f (A p)) := by
    intro p q he
    rcases hf (A p) (A q) he with e | e | e
    · exact Sum.inl.inj e
    · cases e
    · cases e
  have ib : Function.Injective (fun p => f (B p)) := by
    intro p q he
    rcases hf (B p) (B q) he with e | e | e
    · exact Sum.inl.inj (Sum.inr.inj e)
    · cases e
    · cases e
  -- Both sides exhaust the budget. Each A vertex therefore shares its block with
  -- exactly one B vertex, and conversely.
  have sa := Finite.surjective_of_injective ia
  have sb := Finite.surjective_of_injective ib
  let straight (p : Pos w) := f (A p) = f (B p)
  -- A straight match excludes a shifted match into the same B vertex.
  have step (p : Pos w) : straight (turn p) ↔ straight p := by
    constructor
    · intro h
      obtain ⟨q, hq⟩ := sb (f (A p))
      rcases same_cycle f hf p q hq.symm with rfl | rfl
      · exact hq.symm
      · exact (different p (ia (Eq.trans h hq))).elim
    · intro h
      obtain ⟨q, hq⟩ := sa (f (B (turn p)))
      rcases same_cycle f hf q (turn p) hq with he | he
      · rw [he] at hq ⊢
        exact hq
      · obtain rfl := turn_inj he
        exact (different p (ib (hq.symm.trans h))).elim
  have uniform (i : Fin (w.length + 1)) (n : ℕ) (hn : n < width w) :
      straight (i, ⟨n, hn⟩) ↔ straight (i, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let p : Pos w := (i, ⟨n, by omega⟩)
      have eq : turn p = (i, ⟨n + 1, hn⟩) := by
        refine Prod.ext rfl ?_
        apply Fin.ext
        exact (rot p.2).trans (ite_eq_left hn)
      rw [← eq]
      exact (step p).trans (ih (by omega))
  let a : Assignment w := fun i => decide (f (A (i, 0)) = f (B (i, 0)))
  have truth (p : Pos w) : a p.1 = true ↔ straight p := by
    exact decide_eq_true_iff.trans (uniform p.1 p.2 p.2.isLt).symm
  refine ⟨a, fun j => ?_⟩
  obtain ⟨p, hp⟩ := sa (f (C j))
  obtain ⟨q, hq⟩ := sb (f (C j))
  have hj : p.2.val = j.val := by
    rcases hf (A p) (C j) hp with e | e | e
    · cases e
    · cases e with | base _ _ he => exact he
    · cases e
  have hm := same_cycle f hf p q (hp.trans hq.symm)
  rcases hf (B q) (C j) hq with e | e | e
  · cases e
  · cases e with
    | lit r _ b hr hit =>
      have eq : r = p := by
        apply Prod.ext _ (Fin.ext (hr.trans hj.symm))
        have fst : (mate r b).1 = p.1 := by
          rcases hm with h | h <;> rw [h]
          rfl
        cases b <;> exact fst
      subst r
      refine ⟨p, hj, ?_⟩
      have eqb : a p.1 = b := by
        cases b with
        | true => exact (truth p).mpr (hp.trans hq.symm)
        | false =>
          apply Bool.eq_false_iff.mpr
          intro h
          exact different p (ib (hq.trans (hp.symm.trans ((truth p).mp h))))
      rw [eqb]
      exact hit
  · cases e

private theorem correct (w : Word) : SAT w ↔ PartitionIntoCliquesFeasible (target w) := by
  rw [assignment, partition]
  exact ⟨fun ⟨a, ha⟩ => build a ha, fun ⟨f, hf⟩ => recover f hf⟩

end Helpers

/-- **SAT reduces to PARTITION INTO CLIQUES for K₄-free graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT15], comment, and Theorem 3.7.
-/
public theorem satDec_polyManyOneRed_partitionIntoCliquesK4Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesK4FreeDec
    := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1).trans
  refine ⟨fun w => bitEncode (target w), polynomial, fun w => ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, partitionIntoCliquesK4FreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    valid, true_and, correct]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK4Free
