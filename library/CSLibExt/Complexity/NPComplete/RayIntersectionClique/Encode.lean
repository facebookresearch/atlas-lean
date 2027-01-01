/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Packing
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import MathlibExt.Computability.TuringMachine.Composition
public import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold

/-!
# Polynomial-time scans of the layout

The address calculations use unary counts. To avoid encoding intermediate graphs, a list is
represented by its ability to concatenate a polynomial-time output block per element.
Composition of these scans implements both the tests for incidences and the final emission.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Build

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Book Grid

/-- Bit strings used as inputs and outputs of the scans. -/
abbrev Bits := List Bool

variable {a b : Bits → ℕ} {u : Bits → Bits} {p : Bits → Bool}

/-- A polynomial-time unary count stays polynomial-time after precomposition with a
polynomial-time map on bit strings, by `IsPolyTime.comp`. -/
theorem pull (ha : PolyCount a) (hu : IsPolyTime u) : PolyCount (fun w => a (u w)) :=
  hu.comp (show IsPolyTime (fun x => List.replicate (a x) false) from ha)

/-- Strict comparison of two polynomial-time unary counts is polynomial-time by `PolyCount.le`
and `polyNotB`. -/
theorem less (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime (fun w => decide (a w < b w)) := by
  convert polyNotB (hb.le ha) using 2 with w
  rw [Bool.eq_iff_iff]
  simp

/-- A polynomial-time Boolean can select between two polynomial-time unary counts by `polyIte`. -/
theorem branch (hp : IsPolyTime p) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun w => if p w then a w else b w) := by
  unfold PolyCount at *
  convert polyIte hp ha hb using 2 with w
  dsimp only
  split <;> rfl

/-- Dropping a polynomial-time unary count of bits from a polynomial-time bit string is
polynomial-time by `PolyTime.dropU`. -/
theorem drop (ha : PolyCount a) (hu : IsPolyTime u) :
    IsPolyTime (fun w => (u w).drop (a w)) := by
  unfold PolyCount at ha
  simpa only [Function.comp_def, List.length_replicate] using
    (PolyTime.pair ha hu).comp (PolyTime.dropU (α := Bool))

/-- Truncated subtraction of two polynomial-time unary counts takes polynomial time. -/
theorem sub (ha : PolyCount a) (hb : PolyCount b) : PolyCount (fun w => a w - b w) := by
  unfold PolyCount at ha
  simpa using PolyCount.length (drop hb ha)

/-- Reading a polynomial-time bit string at a polynomial-time unary index takes polynomial
time, with false outside the string. -/
theorem read (hu : IsPolyTime u) (ha : PolyCount a) :
    IsPolyTime (fun w => (u w).getD (a w) false) := by
  convert polyHead (drop ha hu) using 2 with w
  rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (a w), ← List.getElem?_drop]
  simp only [Nat.add_zero]
  cases (u w).drop (a w) <;> rfl

/-- The remainder of a polynomial-time unary count modulo a fixed positive `d` is a
polynomial-time unary count. -/
theorem modConst (ha : PolyCount a) (d : ℕ) (hd : 0 < d) :
    PolyCount (fun w => a w % d) := by
  let step := fun (q : Fin d) (_ : Bool) =>
    ((⟨(q.val + 1) % d, Nat.mod_lt _ hd⟩ : Fin d), ([] : Bits))
  let finish := fun (q : Fin d) => List.replicate q.val false
  have he (i : ℕ) (q : Fin d) : scan step finish q (List.replicate i false) =
      List.replicate ((q.val + i) % d) false := by
    induction i generalizing q with
    | zero => simp [scan, finish, Nat.mod_eq_of_lt q.isLt]
    | succ i ih =>
      rw [List.replicate_succ, scan, ih]
      simp [step, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1]
  unfold PolyCount at *
  simpa [Function.comp_def, he] using ha.comp (polyScan step finish ⟨0, hd⟩)

/-- A scan over `l` can concatenate arbitrary polynomial-time blocks. `P` describes which
functions represent a single element. `t` is the saved input in a nested range loop. -/
def Scan {α : Type} (P : (Bits → α) → Prop) (l : Bits → List α) : Prop :=
  ∀ g : Bits → α → Bits,
    (∀ (t : Bits → Bits), IsPolyTime t → ∀ x, P x → IsPolyTime (fun w => g (t w) (x w))) →
    IsPolyTime (fun w => (l w).flatMap (g w))

namespace Scan

variable {α β : Type} {P : (Bits → α) → Prop} {Q : (Bits → β) → Prop}
  {l r : Bits → List α}

/-- For a polynomial-time unary count, scanning the smaller indices supplies unary counts to
the output block via `polyFlatMapRange`. -/
theorem range (ha : PolyCount a) : Scan PolyCount (fun w => List.range (a w)) := by
  intro g h
  exact polyFlatMapRange ha (h _ polyAfterFrame _ (PolyCount.length polyFirstFrame))

/-- The empty scan emits no bits. -/
theorem nil : Scan P (fun _ => []) := fun _ _ => polyConst []

/-- An element can be prepended to a scan when its representation satisfies `P` after every
polynomial-time change of input. -/
theorem cons {x : Bits → α} (hx : ∀ t : Bits → Bits, IsPolyTime t → P (fun w => x (t w)))
    (hl : Scan P l) : Scan P (fun w => x w :: l w) := by
  intro g h
  exact polyAppend (h _ PolyTime.polyId _ (hx _ PolyTime.polyId)) (hl g h)

/-- Scan a fixed list, given a representation of each constant. -/
theorem fixed (h : ∀ x : α, P (fun _ => x)) (xs : List α) : Scan P (fun _ => xs) := by
  induction xs with
  | nil => exact nil
  | cons a xs ih => exact cons (fun _ _ => h a) ih

/-- Concatenate two scans. -/
theorem append (hl : Scan P l) (hr : Scan P r) : Scan P (fun w => l w ++ r w) := by
  intro g h
  simp only [List.flatMap_append]
  exact polyAppend (hl g h) (hr g h)

/-- A polynomial-time Boolean can choose between two scans with the same element predicate. -/
theorem ite (hp : IsPolyTime p) (hl : Scan P l) (hr : Scan P r) :
    Scan P (fun w => if p w then l w else r w) := by
  intro g h
  convert polyIte hp (hl g h) (hr g h) using 2 with w
  dsimp only
  split <;> rfl

/-- A scan with predicate `P` maps to one with predicate `Q` if the mapper produces `Q` from
each `P` element and any polynomial-time saved input. -/
theorem map {f : Bits → α → β} (hl : Scan P l)
    (hf : ∀ t : Bits → Bits, IsPolyTime t → ∀ x, P x → Q (fun w => f (t w) (x w))) :
    Scan Q (fun w => (l w).map (f w)) := by
  intro g h
  simp only [List.flatMap_map]
  exact hl _ (fun t ht x hx => h t ht _ (hf t ht x hx))

/-- A scan with predicate `P` can concatenate scans with predicate `Q` produced from each `P`
element and any polynomial-time saved input. -/
theorem flatMap {f : Bits → α → List β} (hl : Scan P l)
    (hf : ∀ t : Bits → Bits, IsPolyTime t → ∀ x, P x → Scan Q (fun w => f (t w) (x w))) :
    Scan Q (fun w => (l w).flatMap (f w)) := by
  intro g h
  simp only [List.flatMap_assoc]
  apply hl
  intro t ht x hx
  exact hf t ht x hx _ (fun u hu y hy => h _ (hu.comp ht) y hy)

/-- A scan can filter by any test that runs in polynomial time on a represented element and any
polynomial-time saved input. -/
theorem filter {f : Bits → α → Bool} (hl : Scan P l)
    (hf : ∀ t : Bits → Bits, IsPolyTime t → ∀ x, P x → IsPolyTime (fun w => f (t w) (x w))) :
    Scan P (fun w => (l w).filter (f w)) := by
  intro g h
  have he (w : Bits) (xs : List α) : (xs.filter (f w)).flatMap (g w) =
      xs.flatMap (fun x => if f w x then g w x else []) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hx : f w x <;> simp [hx, ih]
  simp only [he]
  exact hl _ fun t ht x hx => polyIte (hf t ht x hx) (h t ht x hx) (polyConst _)

/-- The length of a scanned list is a polynomial-time unary count. -/
theorem length (hl : Scan P l) : PolyCount (fun w => (l w).length) := by
  have h := hl (fun _ _ => [false]) (fun _ _ _ _ => polyConst _)
  unfold PolyCount
  convert h using 2 with w
  dsimp only
  induction l w with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

/-- Existence in a scan is decidable in polynomial time for a polynomial-time test of a
represented element and any polynomial-time saved input. -/
theorem any {f : Bits → α → Bool} (hl : Scan P l)
    (hf : ∀ t : Bits → Bits, IsPolyTime t → ∀ x, P x → IsPolyTime (fun w => f (t w) (x w))) :
    IsPolyTime (fun w => (l w).any (f w)) := by
  have h := polyNotB (((hl.filter hf).length).eq (PolyCount.const 0))
  convert h using 2 with w
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true, List.filter_eq_nil_iff]

end Scan

/-- A chord with a polynomial page bit and two unary addresses. -/
structure PE (e : Bits → Edge) : Prop where
  page : IsPolyTime (fun w => (e w).high)
  x : PolyCount (fun w => (e w).x)
  y : PolyCount (fun w => (e w).y)

variable {e : Bits → Edge} {es : Bits → List Edge}
  {m n i j : Bits → ℕ} {bits : Bits → Bits}

/-- Reindex a chord by a polynomial-time bit map. -/
theorem PE.pullback (he : PE e) (hu : IsPolyTime u) : PE (fun w => e (u w)) :=
  ⟨hu.comp he.page, pull he.x hu, pull he.y hu⟩

private theorem fixedEdge (e : Edge) : PE (fun _ => e) :=
  ⟨PolyTime.const _, PolyCount.const _, PolyCount.const _⟩

private theorem parity (hi : PolyCount i) : IsPolyTime (fun w => backward (i w)) :=
  (modConst hi 2 (by decide)).eq (PolyCount.const 1)

private theorem address (hn : PolyCount n) (hi : PolyCount i) (hj : PolyCount j) :
    PolyCount (fun w => block (n w) (i w) (j w)) :=
  (hi.mul hn).add (branch (parity hi) (sub hn (hj.add (PolyCount.const 1))) hj)

private theorem translated (ha : PolyCount a) (he : PE e) :
    PE (fun w => shift (a w) (e w)) := by
  have h := (PolyCount.const 2355).mul ha
  exact ⟨he.page, h.add he.x, h.add he.y⟩

private theorem tie_scan (p : Bool) (ha : PolyCount a) (hb : PolyCount b) :
    Scan PE (fun w => tie p (a w) (b w)) := by
  have h₁ : PE (fun w => ⟨p, a w, b w + 5⟩) := ⟨PolyTime.const _, ha, hb.add (PolyCount.const 5)⟩
  have h₂ : PE (fun w => ⟨p, a w + 5, b w⟩) := ⟨PolyTime.const _, ha.add (PolyCount.const 5), hb⟩
  unfold tie
  exact Scan.cons (fun _ ht => h₁.pullback ht) (Scan.cons (fun _ ht => h₂.pullback ht) Scan.nil)

private theorem by_bit (f : Bits → Bool → List Edge) (hp : IsPolyTime p)
    (h : ∀ b, Scan PE (fun w => f w b)) : Scan PE (fun w => f w (p w)) := by
  have he : (fun w => f w (p w)) = (fun w => if p w then f w true else f w false) := by
    funext w
    cases p w <;> rfl
  rw [he]
  exact Scan.ite hp (h true) (h false)

private theorem tiles {o neg d l r : Bits → Bool} (ho : IsPolyTime o) (hg : IsPolyTime neg)
    (hd : IsPolyTime d) (hl : IsPolyTime l) (hr : IsPolyTime r) :
    Scan PE (fun w => tileEdges (o w) ⟨neg w, d w, l w, r w⟩) := by
  refine by_bit (fun w x => tileEdges x ⟨neg w, d w, l w, r w⟩) ho fun x => ?_
  refine by_bit (fun w y => tileEdges x ⟨y, d w, l w, r w⟩) hg fun y => ?_
  refine by_bit (fun w z => tileEdges x ⟨y, z, l w, r w⟩) hd fun z => ?_
  refine by_bit (fun w t => tileEdges x ⟨y, z, t, r w⟩) hl fun t => ?_
  exact by_bit (fun _ b => tileEdges x ⟨y, z, t, b⟩) hr fun _ => Scan.fixed fixedEdge _

private theorem tile_scan (hn : PolyCount n) (hb : IsPolyTime bits)
    (hi : PolyCount i) (hj : PolyCount j) :
    Scan PE (fun w => (tileEdges (backward (i w)) (mode (n w) (bits w) (i w) (j w))).map
      (shift (block (n w) (i w) (j w)))) := by
  have h₂ := PolyCount.const 2
  have k := (hi.mul (h₂.mul hn)).add (h₂.mul hj)
  have hneg := read hb (k.add (PolyCount.const 1))
  have hpres := IsPolyTime.combine (· || ·) (read hb k) hneg
  have ht := tiles (parity hi) hneg hpres (hj.eq (PolyCount.const 0))
    ((hj.add (PolyCount.const 1)).eq hn)
  exact ht.map (f := fun w => shift (block (n w) (i w) (j w)))
    (fun _ hu _ he => translated (pull (address hn hi hj) hu) he)

private theorem conditional {P : Bits → Prop} [DecidablePred P]
    {l r : Bits → List Edge} (hp : IsPolyTime (fun w => decide (P w))) (hl : Scan PE l)
    (hr : Scan PE r) : Scan PE (fun w => if P w then l w else r w) := by
  simpa only [decide_eq_true_eq] using Scan.ite hp hl hr

private theorem cell_scan (hm : PolyCount m) (hn : PolyCount n) (hb : IsPolyTime bits)
    (hi : PolyCount i) (hj : PolyCount j) :
    Scan PE (fun w => cell (m w) (n w) (bits w) (i w) (j w)) := by
  have one := PolyCount.const 1
  have h := PolyCount.const 2355
  have hi' := hi.add one
  have hj' := hj.add one
  have hp := parity hi
  have h₁ := address hn hi hj
  have h₂ := address hn hi' hj
  have h₃ := branch hp (address hn hi hj') h₁
  unfold cell
  refine Scan.append (Scan.append (tile_scan hn hb hi hj) ?_) ?_
  · exact conditional (less hj' hn) (tie_scan true ((h.mul h₃).add (PolyCount.const 24))
      ((h.mul (h₃.add one)).add (PolyCount.const 4))) Scan.nil
  · exact conditional (less hi' hm) (Scan.ite hp
      (tie_scan false ((h.mul h₁).add (PolyCount.const 2345))
        ((h.mul h₂).add (PolyCount.const 2345)))
      (tie_scan true ((h.mul h₁).add (PolyCount.const 14)) ((h.mul h₂).add (PolyCount.const 14))))
      Scan.nil

/-- Given polynomial-time unary dimensions and literal bits, the array admits a scan with
polynomial-time page bits and unary endpoint positions. -/
theorem board_scan (hm : PolyCount m) (hn : PolyCount n) (hb : IsPolyTime bits) :
    Scan PE (fun w => board (m w) (n w) (bits w)) := by
  unfold board
  refine (Scan.range hm).flatMap (f := fun w i =>
    (List.range (n w)).flatMap (cell (m w) (n w) (bits w) i)) ?_
  intro t ht i hi
  refine (Scan.range (pull hn ht)).flatMap (f := fun w =>
    cell (m (t w)) (n (t w)) (bits (t w)) (i w)) ?_
  intro u hu j hj
  exact cell_scan (pull hm (hu.comp ht)) (pull hn (hu.comp ht))
    ((hu.comp ht).comp hb) (pull hi hu) hj

private theorem addresses_scan (hn : PolyCount n) : Scan PE (fun w => addresses (n w)) := by
  have h : Scan IsPolyTime (fun _ => [false, true]) := Scan.fixed PolyTime.const _
  simp only [addresses, List.product, List.map_flatMap, List.map_map, Function.comp_def]
  refine h.flatMap (f := fun w p => (List.range (n w)).flatMap fun x =>
    (List.range (n w)).map fun y => (⟨p, x, y⟩ : Edge)) ?_
  intro t ht p hp
  refine (Scan.range (pull hn ht)).flatMap (f := fun w x =>
    (List.range (n (t w))).map fun y => (⟨p w, x, y⟩ : Edge)) ?_
  intro u hu x hx
  refine (Scan.range (pull hn (hu.comp ht))).map (f := fun w y =>
    (⟨p (u w), x w, y⟩ : Edge)) ?_
  intro v hv y hy
  exact ⟨(hv.comp hu).comp hp, pull hx hv, hy⟩

private theorem enabled_poly (hs : Scan PE es) (he : PE e) :
    IsPolyTime (fun w => enabled (es w) (e w)) := by
  have ht := modConst he.x 5 (by decide)
  have hu : PolyCount (fun w => socket (e w).x) := he.x.add (modConst ht 2 (by decide))
  have hother : IsPolyTime (fun w => otherPage (es w) (socket (e w).x)) := by
    apply hs.any (f := fun w f => !f.high && (f.x == socket (e w).x || f.y == socket (e w).x))
    intro t h f hf
    exact IsPolyTime.combine (· && ·) (polyNotB hf.page)
      (IsPolyTime.combine (· || ·) (PolyCount.eq hf.x (pull hu h)) (PolyCount.eq hf.y (pull hu h)))
  refine IsPolyTime.combine (· || ·) (hs.any (f := fun w f =>
    f.high == (e w).high && f.x == (e w).x && f.y == (e w).y) ?_)
    (IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·) (less ht (PolyCount.const 4))
      (PolyCount.eq he.y (he.x.add (PolyCount.const 1))))
      (IsPolyTime.combine (· == ·) he.page hother))
  intro t h f hf
  have he' := he.pullback h
  exact IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· == ·) hf.page he'.page) (PolyCount.eq hf.x he'.x))
    (PolyCount.eq hf.y he'.y)

/-- Given polynomial-time unary dimensions and literal bits, the split array admits a scan with
polynomial-time page bits and unary addresses, even on malformed inputs. -/
theorem split_scan (hm : PolyCount m) (hn : PolyCount n) (hb : IsPolyTime bits) :
    Scan PE (fun w => splitEdges (471 * (m w * n w)) (board (m w) (n w) (bits w))) := by
  have ht := (PolyCount.const 5).mul ((PolyCount.const 471).mul (hm.mul hn))
  apply (addresses_scan ht).filter (f := fun w => enabled (board (m w) (n w) (bits w)))
  intro t h e he
  exact enabled_poly (board_scan (pull hm h) (pull hn h) (h.comp hb)) he

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Build
