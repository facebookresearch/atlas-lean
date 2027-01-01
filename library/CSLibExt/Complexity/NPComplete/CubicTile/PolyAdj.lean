/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Address
public import CSLibExt.Complexity.NPComplete.CubicTile.Counts
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial-time adjacency

Compile the finite test of a chord by branching on its inputs. Even the
block offsets range over a fixed finite type. Only the range checks,
the coordinates, and the mask addresses involve growing counts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Address

/-- A choice of index from the input word that preserves polynomial time
when selecting among Boolean functions of that word. -/
private def Select {α : Type} (f : List Bool → α) :=
  ∀ g : α → List Bool → Bool, (∀ i, IsPolyTime (g i)) → IsPolyTime (fun w => g (f w) w)

variable {α β : Type} {f : List Bool → α} {g : List Bool → β}

private theorem Select.map (hf : Select f) (h : α → β) : Select (fun w => h (f w)) :=
  fun v hv => hf (fun i => v (h i)) (fun _ => hv _)

private theorem Select.pair (hf : Select f) (hg : Select g) :
    Select (fun w => (f w, g w)) := by
  intro v hv
  exact hf (fun i w => v (i, g w) w) (fun i => hg (fun j => v (i, j)) (fun _ => hv _))

private theorem Select.test (hf : Select f) (v : α → Bool) :
    IsPolyTime (fun w => v (f w)) :=
  hf (fun i _ => v i) (fun i => polyHead (polyConst [v i]))

private theorem selectBool {b : List Bool → Bool} (hb : IsPolyTime b) : Select b := by
  intro v hv
  convert polyIteB hb (hv true) (hv false) using 2 with w
  cases b w <;> rfl

private theorem selectFin {k : ℕ} {u : List Bool → Fin k}
    (hu : PolyCount (fun w => (u w).val)) : Select u := by
  intro v hv
  have hs (s : Finset (Fin k)) :
      IsPolyTime (fun w => if u w ∈ s then v (u w) w else false) := by
    induction s using Finset.induction_on with
    | empty => simpa using (polyHead (polyConst [false]))
    | @insert i s _ ih =>
      convert polyIteB (hu.eq (PolyCount.const i.val)) (hv i) ih using 2 with w
      simp only [Finset.mem_insert, decide_eq_true_eq, ← Fin.ext_iff]
      by_cases he : u w = i <;> simp [he]
  simpa using hs Finset.univ

variable {m n a b : List Bool → ℕ} {bits : List Bool → List Bool}

private theorem polyColumn (hn : PolyCount n) (ha : PolyCount a) :
    PolyCount (fun w => column (n w) (a w)) :=
  PolyCount.ite (((ha.div hn).mod (PolyCount.const 2)).eq (PolyCount.const 1))
    (hn.sub ((ha.mod hn).add (PolyCount.const 1))) (ha.mod hn)

private theorem selectLayout (hm : PolyCount m) (hn : PolyCount n) (hf : IsPolyTime bits)
    (ha : PolyCount a) : Select (fun w => layout (m w) (n w) (bits w) (a w)) := by
  have hi := ha.div hn
  have ho := (hi.mod (PolyCount.const 2)).eq (PolyCount.const 1)
  have hj := polyColumn hn ha
  have hw := hj.eq (PolyCount.const 0)
  have he := (hj.add (PolyCount.const 1)).eq hn
  have hr := hi.mul ((PolyCount.const 2).mul hn)
  have hc := (PolyCount.const 2).mul hj
  have hmask := (selectBool ((hr.add hc).bit hf)).pair
    (selectBool ((hr.add (hc.add (PolyCount.const 1))).bit hf))
  have habove := (PolyCount.const 1).le hi
  have hbelow := (hi.add (PolyCount.const 2)).le hm
  have hd := polyIteB ho habove hbelow
  have hl := polyIteB ho hbelow habove
  exact ((selectBool ho).pair ((selectBool hw).pair ((selectBool he).pair
    (hmask.pair ((selectBool hd).pair (selectBool hl)))))).map
    (fun (o, west, east, mask, direct, tails) => Mode.mk o west east mask direct tails)

private theorem selectDirections (hn : PolyCount n) (ha : PolyCount a) (hb : PolyCount b) :
    Select (fun w => directions (n w) (a w) (b w)) := by
  have succEq {x y : List Bool → ℕ} (hx : PolyCount x) (hy : PolyCount y) :=
    (hx.add (PolyCount.const 1)).eq hy
  exact (selectBool (IsPolyTime.combine Bool.and ((ha.div hn).eq (hb.div hn))
    (succEq ha hb))).pair (selectBool (IsPolyTime.combine Bool.and
      (succEq (ha.div hn) (hb.div hn)) ((polyColumn hn ha).eq (polyColumn hn hb))))

open Classical in
private theorem polyMatching (hm : PolyCount m) (hn : PolyCount n) (hf : IsPolyTime bits)
    (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime (fun w => decide (∃ p, Chord (m w) (n w) (bits w) p (a w) (b w))) := by
  have hr := ha.div (PolyCount.const 26376)
  have ht := hb.div (PolyCount.const 26376)
  have hu : Select (fun w => offset (a w)) := selectFin (ha.mod (PolyCount.const 26376))
  have hv : Select (fun w => offset (b w)) := selectFin (hb.mod (PolyCount.const 26376))
  have hz := (selectLayout hm hn hf hr).pair (selectLayout hm hn hf ht)
  have hd := (selectDirections hn hr ht).pair (selectDirections hn ht hr)
  have hs := hz.pair ((hu.pair hv).pair ((selectBool (hr.eq ht)).pair hd))
  have htest := hs.test (fun ((z, w), (u, v), same, d, e) => decide (∃ p, Test z w u v same d e p))
  have hN : PolyCount (fun w => order (m w) (n w)) := (PolyCount.const _).mul (hm.mul hn)
  have bound {x : List Bool → ℕ} (hx : PolyCount x) := (hx.add (PolyCount.const 1)).le hN
  convert IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (bound ha) (bound hb))
    htest using 2 with w
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, chord_iff, Nat.lt_iff_add_one_le]
  grind

private theorem polyCycle (hn : PolyCount n) (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime (fun w => decide (a w + 1 = b w ∨ b w + 1 = a w ∨
      (a w = 0 ∧ b w + 1 = n w) ∨ (b w = 0 ∧ a w + 1 = n w))) := by
  have succEq {x y : List Bool → ℕ} (hx : PolyCount x) (hy : PolyCount y) :=
    (hx.add (PolyCount.const 1)).eq hy
  have close {x y : List Bool → ℕ} (hx : PolyCount x) (hy : PolyCount y) :=
    IsPolyTime.combine Bool.and (hx.eq (PolyCount.const 0)) (succEq hy hn)
  convert IsPolyTime.combine Bool.or (succEq ha hb)
    (IsPolyTime.combine Bool.or (succEq hb ha)
      (IsPolyTime.combine Bool.or (close ha hb) (close hb ha))) using 2 with w

open Classical in
/-- Adjacency is polynomial-time decidable for polynomial-time unary dimensions
and vertex numbers and a polynomial-time bit payload. No range hypotheses are needed. -/
theorem polyAdj (hm : PolyCount m) (hn : PolyCount n) (hf : IsPolyTime bits)
    (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime (fun w => decide (Adj (m w) (n w) (bits w) (a w) (b w))) := by
  have hN : PolyCount (fun w => order (m w) (n w)) := (PolyCount.const _).mul (hm.mul hn)
  convert IsPolyTime.combine Bool.or (polyCycle hN ha hb) (polyMatching hm hn hf ha hb)
    using 2 with w
  simp [Adj, Consecutive]

end MetaMathlibExt.Complexity.NPComplete.CubicTile
