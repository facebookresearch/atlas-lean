/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Wheels
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-! # Polynomial-time enumeration of the weighted edges

The same bounded loops produce either the encoded edge list or one marker per occurrence.
The markers supply a unary bound for the final loop that assigns subdivision vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private abbrev Bits := List Bool

private theorem prev {n : Bits → ℕ} (h : PolyCount n) : PolyCount fun w => n w - 1 := by
  unfold PolyCount at *
  simpa only [Function.comp_def, List.tail_replicate] using h.comp polyTail

private theorem under {n : Bits → ℕ} (h : PolyCount n) : PolyCount fun w => n (afterFrame w) :=
  polyAfterFrame.comp h

private theorem branch {g : Bits → Bool} {a b : Bits → ℕ} (hg : IsPolyTime g)
    (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun s => if g s then a s else b s := by
  unfold PolyCount at *
  convert polyIte hg ha hb using 2 with s
  dsimp only
  split <;> rfl

private theorem table {g : Bits → Bool} (hg : IsPolyTime g) (f : Bool → ℕ) :
    PolyCount fun w => f (g w) := by
  convert branch hg (PolyCount.const (f true)) (PolyCount.const (f false)) using 2 with w
  cases g w <;> rfl

private theorem evenTest {n : Bits → ℕ} (h : PolyCount n) :
    IsPolyTime fun w => decide (n w % 2 = 0) := by
  let step := fun (q _ : Bool) => (!q, ([] : Bits))
  have aux (k : ℕ) (q : Bool) : scan step (fun z => [z]) q (List.replicate k false) =
      [if k % 2 = 0 then q else !q] := by
    induction k generalizing q with
    | zero => simp [scan]
    | succ k ih =>
      rw [List.replicate_succ, scan, ih]
      simp only [step, List.nil_append, Bool.not_not]
      split_ifs <;> first | rfl | omega
  unfold PolyCount at h
  convert polyHead (h.comp (polyScan step (fun z => [z]) true)) using 2 with w
  rw [Function.comp_apply, aux, List.headD_cons]
  split <;> simp_all

private theorem readBit {s : Bits → Bits} {i : Bits → ℕ} (hs : IsPolyTime s) (hi : PolyCount i) :
    IsPolyTime fun w => (s w).getD (i w) false := by
  convert polyHead (polyFrameAt hi.binary (hs.comp polyEncode)) using 2 with w
  have h : undelimitBlocks (bitEncode (s w)) = some ((s w).map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [Function.comp_apply, frameAt, h, BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (s w)[i w]? <;> rfl

/-- `polyFlatMapRange` on unary outputs adds polynomial-time counters over a unary range. -/
private theorem count_sum {n : Bits → ℕ} {f : Bits → ℕ → ℕ} (hn : PolyCount n)
    (hf : PolyCount fun s => f (afterFrame s) (firstFrame s).length) :
    PolyCount fun w => ((List.range (n w)).map (f w)).sum := by
  unfold PolyCount at hf ⊢
  convert polyFlatMapRange (f := fun w i => List.replicate (f w i) false) hn hf using 2 with w
  change List.replicate ((List.range (n w)).map (f w)).sum false = _
  induction List.range (n w) <;> simp_all [List.replicate_add]

private def Writes (es : Bits → List Edge) : Prop :=
  ∀ g : Edge → Bits, (∀ x y : Bits → ℕ, PolyCount x → PolyCount y →
    IsPolyTime fun w => g (x w, y w)) → IsPolyTime fun w => (es w).flatMap g

private theorem Writes.single {x y : Bits → ℕ} (hx : PolyCount x) (hy : PolyCount y) :
    Writes fun w => [(x w, y w)] := by
  intro g hg
  simpa only [List.flatMap_singleton] using hg _ _ hx hy

private theorem Writes.add {a b : Bits → List Edge} (ha : Writes a) (hb : Writes b) :
    Writes fun w => a w ++ b w := by
  intro g hg
  simp only [List.flatMap_append]
  exact polyAppend (ha g hg) (hb g hg)

/-- Lift `polyFlatMapRange` to edge lists for every polynomial-time block writer. -/
private theorem Writes.loop {n : Bits → ℕ} {f : Bits → ℕ → List Edge} (hn : PolyCount n)
    (hf : Writes fun s => f (afterFrame s) (firstFrame s).length) :
    Writes fun w => (List.range (n w)).flatMap (f w) := by
  intro g hg
  simp only [List.flatMap_assoc]
  exact polyFlatMapRange (f := fun w i => (f w i).flatMap g) hn (hf g hg)

private theorem Writes.fixed {α : Type} (l : List α) {f : Bits → α → List Edge}
    (hf : ∀ a, Writes fun w => f w a) : Writes fun w => l.flatMap (f w) := by
  induction l with
  | nil => exact fun _ _ => polyConst []
  | cons a l ih => simp only [List.flatMap_cons]; exact (hf a).add ih

/-- Apply `polyFlatMapRange` with an index-independent block to repeat a weighted edge. -/
private theorem Writes.copies {n x y : Bits → ℕ} (hn : PolyCount n) (hx : PolyCount x)
    (hy : PolyCount y) : Writes fun w => List.replicate (n w) (x w, y w) := by
  intro g hg
  have h := hg x y hx hy
  convert polyFlatMapRange (f := fun w _ => g (x w, y w)) hn (polyAfterFrame.comp h) using 2 with w
  rw [List.flatMap_replicate, List.flatMap_def, List.map_const', List.length_range]

private theorem Writes.bit {f : Bits → Bool → List Edge} {a : Bits → Bool} (ha : IsPolyTime a)
    (hf : ∀ t, Writes fun w => f w t) : Writes fun w => f w (a w) := by
  intro g hg
  convert polyIte ha (hf true g hg) (hf false g hg) using 2 with w
  dsimp only
  cases a w <;> rfl

private theorem Writes.result {es : Bits → List Edge} (h : Writes es) :
    IsPolyTime (fun w => bitEncode (es w)) ∧ PolyCount (fun w => (es w).length) := by
  constructor
  · simp only [DenseSAT.Converter.bitEncode_eq_flatMap]
    apply h
    intro x y hx hy
    have hh := polyPack (polyPack hx.binary hy.binary) (polyConst [])
    simp only [List.append_nil] at hh
    exact hh
  · have ht := h (fun _ => [false]) (fun _ _ _ _ => polyConst _)
    unfold PolyCount
    convert ht using 2 with w
    dsimp only
    induction es w with
    | nil => rfl
    | cons a l ih => simp only [List.length_cons, List.replicate_succ, List.flatMap_cons, ih]; rfl

/-- Polynomial-time access to two unary dimensions and the raw row-major mask. -/
structure Readable (b : List Bool → Board) : Prop where
  rows : PolyCount fun w => (b w).m
  vars : PolyCount fun w => (b w).n
  mask : IsPolyTime fun w => (b w).bits

variable {b : List Bool → Board} {i j : List Bool → ℕ}

private theorem Readable.more (h : Readable b) : Readable (fun w => b (afterFrame w)) :=
  ⟨under h.rows, under h.vars, polyAfterFrame.comp h.mask⟩

private theorem Readable.width (h : Readable b) : PolyCount (fun w => 2 * (b w).n) :=
  (PolyCount.const 2).mul h.vars

/-- For a readable board family, the layer area including the margin is computable in unary in
polynomial time. -/
theorem Readable.area (h : Readable b) : PolyCount (fun w => (b w).area) :=
  (h.rows.add (PolyCount.const 1)).mul (h.width.add (PolyCount.const 2))

private theorem Readable.flag (h : Readable b) (hi : PolyCount i) (hj : PolyCount j) :
    IsPolyTime fun w => (b w).flag (i w) (j w) :=
  readBit h.mask ((hi.mul h.width).add hj)

private theorem Readable.pos (h : Readable b) {s : Bits → ℕ} (hs : PolyCount s)
    (hi : PolyCount i) (hj : PolyCount j) :
    PolyCount fun w => (b w).atPos (s w) (i w) (j w) :=
  (h.area.mul hs).add ((hi.mul (h.width.add (PolyCount.const 2))).add hj)

private theorem Readable.point (h : Readable b) (hi : PolyCount i) (hj : PolyCount j) (p : ℕ) :
    PolyCount fun w => (b w).point (i w) (j w) p :=
  h.pos (PolyCount.const _) hi hj

private theorem Readable.sat (h : Readable b) (hi : PolyCount i) (hj : PolyCount j) (p : ℕ) :
    PolyCount fun w => (b w).sat (i w) (j w) p := by
  have hc := hj.add (PolyCount.const 1)
  by_cases h₁ : p = 13
  · simp only [Board.sat, h₁, ↓reduceIte]
    simpa only [decide_eq_true_eq] using branch (hi.eq (PolyCount.const 0))
      (branch (evenTest hj) (h.pos (PolyCount.const 26) hi hc) (h.pos (PolyCount.const 45) hi hj))
      (h.pos (PolyCount.const 24) (prev hi) hc)
  by_cases h₂ : p = 14
  · subst p; exact h.pos (PolyCount.const 25) hi hj
  by_cases h₃ : p = 20
  · subst p; exact h.pos (PolyCount.const 24) hi hc
  by_cases h₄ : p = 24
  · subst p; exact h.pos (PolyCount.const 25) hi hc
  simp only [Board.sat, h₁, h₂, h₃, h₄, ↓reduceIte]
  let k := (List.range 16).findIdx fun l => (ports l).1 == p || (ports l).2 == p
  exact h.pos (table (h.flag hi hj) (fun a =>
    (if decide (coeff a k < 0) && (ports k).2 == p then 27 else 8) + k)) hi hc

private theorem Readable.link (h : Readable b) (hi : PolyCount i) (hj : PolyCount j) (k : ℕ) :
    (PolyCount fun w => ((b w).link (i w) (j w) k).1) ∧
    (PolyCount fun w => ((b w).link (i w) (j w) k).2) := by
  by_cases hv : k = 16
  · subst k
    exact ⟨h.point hi hj 20, h.point (hi.add (PolyCount.const 1)) hj 13⟩
  by_cases hh : k = 17
  · subst k
    exact ⟨h.point hi hj 24, h.point hi (hj.add (PolyCount.const 1)) 14⟩
  by_cases ht : k = 18
  · subst k
    exact ⟨h.point hi hj 13, h.point hi (hj.add (PolyCount.const 1)) 13⟩
  simp only [Board.link, hv, hh, ht, ↓reduceIte]
  exact ⟨h.point hi hj _, h.point hi hj _⟩

private theorem Readable.connector (h : Readable b) (hi : PolyCount i) (hj : PolyCount j)
    (k : ℕ) (z : ℤ) : Writes fun w => (b w).connector (i w) (j w) k z := by
  obtain ⟨h₁, h₂⟩ := h.link hi hj k
  have hq := h.pos (PolyCount.const (82 + k)) hi hj
  by_cases hn : z < 0
  · simp only [Board.connector, hn, ↓reduceIte]
    exact (((Writes.copies (PolyCount.const 512) hq (h.pos (PolyCount.const (8+k)) hi hj)).add
      (Writes.copies (PolyCount.const 512) hq (h.pos (PolyCount.const (27+k)) hi hj))).add
      (Writes.copies (PolyCount.const z.natAbs) hq h₁)).add
      (Writes.copies (PolyCount.const z.natAbs) hq h₂)
  · simp only [Board.connector, hn, ↓reduceIte]
    exact Writes.copies (PolyCount.const z.toNat) h₁ h₂

private theorem Readable.wheel (h : Readable b) (hi : PolyCount i) (hj : PolyCount j) (v : ℕ) :
    Writes fun w => (b w).wheel (i w) (j w) v := by
  have hc := hj.add (PolyCount.const 1)
  unfold Board.wheel
  apply Writes.fixed
  rintro ⟨s,t⟩
  have hd := table (h.flag hi hj) fun a => if s = (rim v).headD 0 then bonus a v else 0
  have hs := h.point hi hc s
  exact ((Writes.copies ((PolyCount.const 512).add hd) hs (h.point hi hc v)).add
    (Writes.copies (PolyCount.const 640) hs (h.sat hi hj s))).add
    (Writes.copies (PolyCount.const 128) hs (h.point hi hc t))

private theorem Readable.tile (h : Readable b) (hi : PolyCount i) (hj : PolyCount j) :
    Writes fun w => (b w).tile (i w) (j w) := by
  unfold Board.tile
  apply Writes.add
  · apply Writes.fixed; exact h.wheel hi hj
  · apply Writes.fixed
    intro k
    exact Writes.bit (f := fun w a => (b w).connector (i w) (j w + 1) k (coeff a k))
      (h.flag hi hj) fun a => h.connector hi (hj.add (PolyCount.const 1)) k (coeff a k)

private theorem pairWrites {x y z t : Bits → ℕ} (hx : PolyCount x) (hy : PolyCount y)
    (hz : PolyCount z) (ht : PolyCount t) : Writes fun w => [(x w, y w), (z w, t w)] :=
  (Writes.single hx hy).add (Writes.single hz ht)

private theorem Readable.test (h : Readable b) (hi : PolyCount i) (hj : PolyCount j) (k : ℕ) :
    Writes fun w => (b w).test (i w) (j w) k := by
  unfold Board.test
  apply Writes.add
  · obtain ⟨ha, hb⟩ := h.link hi hj k
    by_cases hv : k = 16
    · simp only [hv, ↓reduceIte]
      subst k
      exact pairWrites ha (h.point hi hj 2) hb (h.point (hi.add (PolyCount.const 1)) hj 0)
    by_cases hh : k = 17
    · subst k
      exact pairWrites ha (h.point hi hj 3) hb (h.point hi (hj.add (PolyCount.const 1)) 1)
    simp only [hv, hh, ↓reduceIte]
    exact pairWrites ha (h.point hi hj 0) hb (h.point hi (hj.add (PolyCount.const 1)) 0)
  · exact h.connector hi hj k _

private theorem Readable.ends (h : Readable b) (hi : PolyCount i) :
    Writes fun w => (b w).ends (i w) :=
  pairWrites (h.point hi (PolyCount.const 1) 14)
    (h.pos (PolyCount.const 25) hi (PolyCount.const 0)) (h.point hi h.width 24)
    (h.point hi h.width 3)

private theorem Readable.writes (h : Readable b) : Writes fun w => (b w).edges := by
  have idx := PolyCount.length polyFirstFrame
  have next := idx.add (PolyCount.const 1)
  simp only [Board.edges]
  refine Writes.add (Writes.add (Writes.add ?_ ?_) ?_) ?_
  · apply Writes.loop h.rows
    apply Writes.loop h.more.width
    exact h.more.more.tile (under idx) idx
  · apply Writes.loop h.rows
    refine Writes.add (h.more.ends idx) ?_
    apply Writes.loop (prev h.more.width)
    exact h.more.more.test (under idx) next 17
  · apply Writes.loop (prev h.rows)
    apply Writes.loop h.more.width
    exact h.more.more.test (under idx) next 16
  · apply Writes.loop h.vars
    exact h.more.test (PolyCount.const 0) (((PolyCount.const 2).mul idx).add (PolyCount.const 1)) 18

/-- For a readable board family, both the encoded edge list and its length in unary are
computable in polynomial time. -/
theorem Readable.edges (h : Readable b) :
    IsPolyTime (fun w => bitEncode (b w).edges) ∧ PolyCount (fun w => (b w).edges.length) :=
  h.writes.result

/-- For a readable board family, the cut budget is computable in unary in polynomial time. -/
theorem Readable.budget (h : Readable b) : PolyCount (fun w => (b w).budget) := by
  have idx := PolyCount.length polyFirstFrame
  unfold Board.budget
  refine PolyCount.add (PolyCount.add (PolyCount.add ?_
    (h.rows.mul ((prev h.width).mul (PolyCount.const 2))))
    ((prev h.rows).mul (h.width.mul (PolyCount.const 2)))) (h.vars.mul (PolyCount.const 515))
  apply count_sum h.rows
  apply count_sum h.more.width
  exact table (h.more.more.flag (under idx) idx) fee

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
