/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Draw
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time emission of diamonds

Use two output strings. One contains the framed coordinates. The other
concatenates one unary block per radius. Both admit bounded range loops.
The length of the second string gives the radius sum, which is doubled
and written in binary at the end. No assignment or tour is computed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit

open BitstringEncoding ComplexityTheory Patch Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

@[expose] public section

/-- A radius block in the counting pass or one framed site in the point pass. -/
def block (count : Bool) (d : Diamond) : List Bool :=
  if count then List.replicate d.rad false else delimit (bitEncode (site d))

/-- Each of the two concatenations of blocks takes polynomial time in
the encoded input string. -/
def Writable (f : List Bool → List Diamond) : Prop :=
  ∀ count, IsPolyTime fun x => (f x).flatMap (block count)

end

variable {f g : List Bool → List Diamond} {x y n : List Bool → ℕ}

/-- Truncated subtraction of polynomial-time unary counts is polynomial-time
by `polyCountIterate` applied to `polyTail`. -/
public theorem subtract (hx : PolyCount x) (hy : PolyCount y) : PolyCount (fun w => x w - y w) := by
  have h := polyCountIterate polyTail (fun u => by simp) hy hx
  simpa only [List.tail_iterate, List.drop_replicate, PolyCount] using h

/-- Append two writable lists by applying `polyAppend` in each pass. -/
public theorem Writable.append (hf : Writable f) (hg : Writable g) :
    Writable fun w => f w ++ g w := by
  intro c
  simp only [List.flatMap_append]
  exact polyAppend (hf c) (hg c)

/-- Use `polyIte` in both passes to branch between two writable lists by a
polynomial-time Boolean test. -/
public theorem Writable.branch {r : List Bool → Bool} (hr : IsPolyTime r)
    (hf : Writable f) (hg : Writable g) : Writable fun w => if r w then f w else g w := by
  intro c
  convert polyIte hr (hf c) (hg c) using 2 with w
  dsimp only
  split <;> rfl

/-- Concatenate writable blocks indexed by a polynomial-time unary count.
In each pass, `polyFlatMapRange` supplies the index as the length of
the first frame of the block input. -/
public theorem Writable.loop {a : List Bool → ℕ → List Diamond} (hn : PolyCount n)
    (ha : Writable fun w => a (afterFrame w) (firstFrame w).length) :
    Writable fun w => (List.range (n w)).flatMap (a w) := by
  intro c
  simp only [List.flatMap_assoc]
  exact polyFlatMapRange (f := fun w i => (a w i).flatMap (block c)) hn (ha c)

private theorem radii (l : List Diamond) :
    l.flatMap (block true) = List.replicate (l.map Diamond.rad).sum false := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons, List.replicate_add]
    rfl

/-- The canonical encoding of a writable cloud, including its binary
budget, is computable in polynomial time. -/
public theorem Writable.encode (hf : Writable f) :
    IsPolyTime fun w => bitEncode (cloud (f w)) := by
  have hp : IsPolyTime fun w => bitEncode ((f w).map site) := by
    simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
    exact hf false
  have hs : PolyCount fun w => ((f w).map Diamond.rad).sum := by
    unfold PolyCount
    simp only [← radii]
    exact hf true
  exact polyPack hp ((PolyCount.const 2).mul hs).binary

private def move (x y : ℕ) (d : Diamond) : Diamond :=
  ⟨(901 * x + d.pos.1, 901 * y + d.pos.2), d.rad⟩

private theorem coordinate (hx : PolyCount x) (z : ℤ) :
    IsPolyTime fun w => bitEncode
      (2 * (901 * (x w : ℤ) + z).toNat, 2 * (-(901 * (x w : ℤ) + z)).toNat) := by
  have a := ((PolyCount.const 901).mul hx).add (PolyCount.const z.toNat)
  have b := PolyCount.const (-z).toNat
  have pos (w) : (901 * (x w : ℤ) + z).toNat = 901 * x w + z.toNat - (-z).toNat := by omega
  have neg (w) : (-(901 * (x w : ℤ) + z)).toNat = (-z).toNat - (901 * x w + z.toNat) := by omega
  simp only [pos, neg]
  exact polyPack ((PolyCount.const 2).mul (subtract a b)).binary
    ((PolyCount.const 2).mul (subtract b a)).binary

private theorem fixed (hx : PolyCount x) (hy : PolyCount y) (l : List Diamond) :
    Writable fun w => l.map (move (x w) (y w)) := by
  intro count
  induction l with
  | nil => exact polyConst []
  | cons d l ih =>
    simp only [List.map_cons, List.flatMap_cons]
    apply polyAppend _ ih
    cases count
    · exact (polyPack (coordinate hx d.pos.1) (coordinate hy d.pos.2)).comp polyDelimit
    · exact polyConst (List.replicate d.rad false)

private theorem moved (a b : ℕ) (t : Tile) (s : Bool) :
    (shift (a, b) t).points s = (t.points s).map (move a b) := by
  have he : place (((a, b) : Cell) + t.cell) t.rot = move a b ∘ place t.cell t.rot := by
    funext d
    simp [place, move, mul_add, add_assoc]
  cases s <;> simp [Tile.points, List.map_flatMap, shift, he]

/-- A fixed patch can be emitted at offsets given by polynomial-time
unary counts. This applies to either pass over the tiles. -/
public theorem write_draw (hx : PolyCount x) (hy : PolyCount y) (b : Bool) (p : Patch) :
    Writable fun w => draw b (x w) (y w) p := by
  have hf := fixed hx hy ((if b then p.signals else p.gates).flatMap (·.points b))
  simp only [draw, moved, List.map_flatMap] at hf ⊢
  exact hf

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman.Emit
