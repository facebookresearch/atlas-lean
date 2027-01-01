/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Grid
public import
  CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Partner
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.ProdSigma

/-!
# Emitting the planar cubic instance

A finite choice of shapes only has to support reading entries in fixed vertex tables.
Compute those entries and the two destination coordinates on demand. Two nested
range iterators then write the filtered list of increasing pairs in canonical order.
-/

public section

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine

variable {α : Type} {f : List Bool → List Bool} {i j r c b d : List Bool → ℕ}

/-- A choice among alternatives that preserves polynomial unary computations
indexed by the alternatives. -/
private def Choice (x : List Bool → α) :=
  ∀ g : α → List Bool → ℕ, (∀ a, PolyCount (g a)) → PolyCount fun w => g (x w) w

private theorem fixed (a : α) : Choice fun _ => a := fun _ h => h a

private theorem chooseIf {p : List Bool → Prop} [DecidablePred p] (hp : Test p)
    {x y : List Bool → α} (hx : Choice x) (hy : Choice y) :
    Choice fun w => if p w then x w else y w := by
  intro g h
  convert hp.count (hx g h) (hy g h) using 1
  funext w
  by_cases e : p w <;> simp [e]

private theorem lookup (l : List α) (a : α) (hi : PolyCount i) :
    Choice fun w => l.getD (i w) a := by
  induction l generalizing i with
  | nil => simpa using fixed a
  | cons v l ih =>
    convert chooseIf (testBy (hi.eq (.const 0))) (fixed v) (ih (sub hi (.const 1))) using 1
    funext w
    cases i w <;> simp

private theorem field {x : List Bool → α} (hx : Choice x) (g : α → ℕ) :
    PolyCount fun w => g (x w) := hx (fun a _ => g a) fun _ => .const _

private theorem cellTime (hf : IsPolyTime f) (hr : PolyCount r) (hc : PolyCount c) :
    Choice fun w => (parse (f w)).cell (r w) (c w) := by
  have hm := mateTime hf hc
  have hn := mateTime hf hr
  have hh := (less hr hc).both (less hc hn)
  exact chooseIf ((testBy (hr.eq hc)).both (less hc hm)) (fixed Cell.turnE)
    (chooseIf ((less hr hc).both (testBy (hc.eq hn))) (fixed Cell.turnW)
      (chooseIf ((less hr hc).both (less hr hm))
        (chooseIf hh (fixed Cell.cross) (fixed Cell.vertical))
        (chooseIf hh (fixed Cell.horizontal) (fixed Cell.idle))))

private theorem widthTime (hf : IsPolyTime f) : PolyCount fun w => (parse (f w)).width :=
  (PolyCount.const 6).mul (countTime hf)

private theorem blockTime (hf : IsPolyTime f) (hr : PolyCount r) (hc : PolyCount c) :
    PolyCount fun w => (parse (f w)).block (r w) (c w) :=
  (countTime hf).add ((hr.mul (widthTime hf)).add hc)

private def Coordinates (x : List Bool → ℕ × ℕ) :=
  (PolyCount fun w => (x w).1) ∧ PolyCount fun w => (x w).2

private theorem coordsIf {p : List Bool → Prop} [DecidablePred p] (hp : Test p)
    {x y : List Bool → ℕ × ℕ} (hx : Coordinates x) (hy : Coordinates y) :
    Coordinates fun w => if p w then x w else y w := by
  constructor
  · simpa only [apply_ite Prod.fst] using hp.count hx.1 hy.1
  simpa only [apply_ite Prod.snd] using hp.count hx.2 hy.2

private theorem routeTime (hf : IsPolyTime f) (hr : PolyCount r) (hc : PolyCount c)
    (hi : PolyCount i) :
    Coordinates fun w => (parse (f w)).route (r w) (c w) (i w) := by
  have ha := cellTime hf hr hc
  have hs := sub hr (.const 1)
  have hw := sub hc (.const 1)
  have he := hc.add (.const 1)
  unfold Triples.route
  refine coordsIf (testBy (hi.eq (field ha Cell.south))) ?_ ?_
  · refine coordsIf (testBy (hr.eq (.const 0))) ⟨quotient hc (.const 6), ?_⟩
      ⟨blockTime hf hs hc, field (cellTime hf hs hc) Cell.north⟩
    unfold tip
    exact field (lookup _ _ (remainder hc (.const 6))) id
  refine coordsIf (testBy (hi.eq (field ha Cell.north)))
    ⟨blockTime hf (hr.add (.const 1)) hc, .const 3⟩ ?_
  exact coordsIf (testBy (hi.eq (field ha Cell.west)))
    ⟨blockTime hf hr hw, field (cellTime hf hr hw) Cell.east⟩
    ⟨blockTime hf hr he, field (cellTime hf hr he) Cell.west⟩

private theorem nearTime (hf : IsPolyTime f) (hb : PolyCount b) (hi : PolyCount i)
    (hd : PolyCount d) (hj : PolyCount j) :
    Test fun w => (parse (f w)).layout.Near (b w) (i w) (d w) (j w) := by
  have hn := countTime hf
  have hr := quotient (sub hb hn) (widthTime hf)
  have hc := remainder (sub hb hn) (widthTime hf)
  have ha := cellTime hf hr hc
  have rows : Choice fun w => ((parse (f w)).layout.shape (b w)).nb (i w) := by
    intro g hg
    have row (s : Shape) := lookup s.rows (0, 0, 0) hi g hg
    have h := (less hb hn).count (row .clause)
      (ha (fun a w => g (a.shape.nb (i w)) w) (fun a => row a.shape))
    convert h using 1
    funext w
    simp only [Triples.layout]
    split <;> rfl
  have dest : Coordinates fun w => (parse (f w)).layout.dest (b w) (i w) := by
    refine coordsIf (less hb hn) ⟨blockTime hf (.const 0) (((PolyCount.const 6).mul hb).add ?_),
      .const 3⟩ (routeTime hf hr hc hi)
    unfold offset
    exact field (lookup _ _ hi) id
  have last := field rows (fun x => x.2.2)
  have internal := (less hj (.const 12)).both ((testBy (hj.eq (field rows Prod.fst))).either
    ((testBy (hj.eq (field rows (fun x => x.2.1)))).either (testBy (hj.eq last))))
  have external := (testBy (last.eq (.const 12))).both
    ((testBy (dest.1.eq hd)).both (testBy (dest.2.eq hj)))
  apply (((testBy (hb.eq hd)).both internal).either external).congr
  intro w
  simp only [Layout.Near, Shape.internal, Shape.terminal, Prod.ext_iff]

private theorem emitFilter {l : List (ℕ × ℕ)} (p : ℕ × ℕ → Bool) :
    bitEncode (l.filter p) =
      l.flatMap (fun e => if p e then delimit (bitEncode e) else []) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  induction l with
  | nil => rfl
  | cons e l ih => cases h : p e <;> simp [h, ih]

private theorem edgesTime (hf : IsPolyTime f)
    (hn : PolyCount fun w => 12 * (parse (f w)).layout.size) :
    IsPolyTime fun w => bitEncode (parse (f w)).layout.edges := by
  classical
  simp only [Layout.edges, emitFilter, SProd.sprod, List.product, List.flatMap_assoc,
    List.flatMap_map, decide_eq_true_eq]
  apply polyFlatMapRange hn
  apply polyFlatMapRange (shift hn)
  have h := polyAfterFrame.comp (polyAfterFrame.comp hf)
  have hj := PolyCount.length polyFirstFrame
  have hi := shift hj
  have ht := nearTime h (quotient hi (.const 12)) (remainder hi (.const 12))
    (quotient hj (.const 12)) (remainder hj (.const 12))
  exact ((less hi hj).both ht).word ((polyPack hi.binary hj.binary).comp polyDelimit)
    (polyConst [])

/-- For any polynomial-time bit string, emit the canonical instance with the full
edge list of its parsed layout and the fixed part bound two. -/
theorem emitTime (hf : IsPolyTime f) :
    IsPolyTime fun w => bitEncode (parse (f w)).layout.instanceOf := by
  have hw := widthTime hf
  have hn := (PolyCount.const 12).mul ((countTime hf).add (hw.mul hw))
  exact polyPack hn.binary (polyPack (edgesTime hf hn) (polyConst (bitEncode (2 : ℕ))))

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic.Machine
