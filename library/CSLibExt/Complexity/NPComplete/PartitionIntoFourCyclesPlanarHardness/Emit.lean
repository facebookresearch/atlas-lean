/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarDefs
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Serializing a fixed collection of four-cycle patches

A patch has private vertices and four bundles of terminals. All terminals are numbered
first. The starting offset of each private block is a prefix sum of the actual sizes of
preceding blocks. Only the mask and the boundary conditions select a template.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Emit

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open PartitionIntoIsomorphicSubgraphs (PartitionIntoIsomorphicSubgraphsInstance)
open Finset

@[expose] public section

abbrev Word := List Bool
abbrev Port := Fin 4 × Fin 4
abbrev End := ℕ ⊕ Port
abbrev Edge := ℕ × ℕ

/-- A fixed block of local edges with a private vertex count and four-port terminals. -/
abbrev Tile := ℕ × List (End × End)

/-- The mask, north boundary configuration and bottom indicator determine a template. -/
abbrev Table := Bool → Fin 3 → Bool → Tile

def tile (T : Table) (m n : ℕ) (bits : Word) (r c : ℕ) : Tile :=
  T (bits.getD (r * (2 * n) + c) false)
    (if r = 0 then (if c % 2 = 0 then 1 else 2) else 0) (decide (r + 1 = m))

/-- Number of groups of four horizontal contacts. -/
def horizontals (m n : ℕ) := m * (2 * n + 1)

/-- Number of vertices at the horizontal, top-pair and vertical contacts. -/
def shared (m n : ℕ) := 4 * (horizontals m n + n + m * (2 * n))

def bundle (m n r c : ℕ) (s : Fin 4) : ℕ :=
  if s = 0 then
    if r = 0 then horizontals m n + c / 2
    else horizontals m n + n + ((r - 1) * (2 * n) + c)
  else if s = 1 then r * (2 * n + 1) + c
  else if s = 2 then horizontals m n + n + (r * (2 * n) + c)
  else r * (2 * n + 1) + (c + 1)

def colPrefix (T : Table) (m n : ℕ) (bits : Word) (r c : ℕ) : ℕ :=
  ∑ j ∈ range c, (tile T m n bits r j).1

def rowPrefix (T : Table) (m n : ℕ) (bits : Word) (r : ℕ) : ℕ :=
  ∑ i ∈ range r, colPrefix T m n bits i (2 * n)

def number (T : Table) (m n : ℕ) (bits : Word) (r c : ℕ) : End → ℕ
  | .inl j => shared m n + rowPrefix T m n bits r + colPrefix T m n bits r c + j
  | .inr (s, k) => 4 * bundle m n r c s + k.val

def block (T : Table) (m n : ℕ) (bits : Word) (r c : ℕ) : List Edge :=
  (tile T m n bits r c).2.map fun (u, v) =>
    (number T m n bits r c u, number T m n bits r c v)

def edges (T : Table) (m n : ℕ) (bits : Word) : List Edge :=
  (List.range m).flatMap fun r => (List.range (2 * n)).flatMap (block T m n bits r)

def pattern : ℕ × List Edge := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

def board (T : Table) (m n : ℕ) (bits : Word) : PartitionIntoIsomorphicSubgraphsInstance :=
  (shared m n + rowPrefix T m n bits m, edges T m n bits, pattern)

end

private theorem count_comp {f : Word → ℕ} {g : Word → Word} (hf : PolyCount f)
    (hg : IsPolyTime g) : PolyCount fun x => f (g x) := hg.comp hf

private theorem count_pred {f : Word → ℕ} (hf : PolyCount f) : PolyCount fun x => f x - 1 := by
  simpa only [Function.comp_def, List.length_tail, List.length_replicate] using
    PolyCount.length (IsPolyTime.comp hf polyTail)

private def halfScan := scan (fun (q : Bool) _ => (!q, if q then [false] else []))
  (fun _ => []) false

private theorem halfScan_rep (n : ℕ) : halfScan (List.replicate n false) =
    List.replicate (n / 2) false := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n ih _ =>
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, List.replicate_succ, List.replicate_succ,
      List.replicate_succ]
    change false :: halfScan (List.replicate n false) = _
    rw [ih]

private theorem count_half {f : Word → ℕ} (hf : PolyCount f) : PolyCount fun x => f x / 2 := by
  have h : IsPolyTime halfScan := polyScan _ _ _
  simpa only [Function.comp_def, halfScan_rep, PolyCount] using (IsPolyTime.comp hf h)

private theorem getBit (s : Word) (n : ℕ) :
    (frameAt (bitEncode n) (bitEncode s)).headD false = s.getD n false := by
  have hb : undelimitBlocks (bitEncode s) = some (s.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  rw [frameAt, hb, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[n]? <;> rfl

private theorem polyGet {s : Word → Word} {n : Word → ℕ} (hs : IsPolyTime s) (hn : PolyCount n) :
    IsPolyTime fun x => (s x).getD (n x) false := by
  simpa only [Function.comp_def, getBit] using polyHead (polyFrameAt hn.binary (hs.comp polyEncode))

private theorem polyPrefix {k : Word → ℕ} {f : Word → ℕ → ℕ} (hk : PolyCount k)
    (hf : PolyCount fun x => f (afterFrame x) (firstFrame x).length) :
    PolyCount fun x => ∑ j ∈ range (k x), f x j := by
  have h := polyFlatMapRange (f := fun x i => List.replicate (f x i) false) hk hf
  have eq (x : Word) (n : ℕ) :
      (List.range n).flatMap (fun i => List.replicate (f x i) false) =
        List.replicate (∑ j ∈ range n, f x j) false := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, sum_range_succ, ih]
  simpa only [eq, PolyCount] using h

private theorem byTile {T : Table} {m n r c : Word → ℕ} {s : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hr : PolyCount r) (hc : PolyCount c)
    (hs : IsPolyTime s) (f : Word → Tile → Word) (hf : ∀ p, IsPolyTime fun x => f x p) :
    IsPolyTime fun x => f x (tile T (m x) (n x) (s x) (r x) (c x)) := by
  have top := hr.eq (PolyCount.const 0)
  have even := ((PolyCount.const 2).mul (count_half hc)).eq hc
  have parity : IsPolyTime fun x => decide (c x % 2 = 0) := by
    convert even using 2 with x
    exact decide_eq_decide.mpr (by omega)
  have bottom := (hr.add (PolyCount.const 1)).eq hm
  have mask := polyGet hs ((hr.mul ((PolyCount.const 2).mul hn)).add hc)
  have h₁ (v : Bool) (i : Fin 3) : IsPolyTime fun x => f x (T v i (decide (r x + 1 = m x))) := by
    convert polyIte bottom (hf (T v i true)) (hf (T v i false)) using 2 with x
    cases decide (r x + 1 = m x) <;> rfl
  have h₂ (v : Bool) : IsPolyTime fun x => f x (T v
      (if r x = 0 then (if c x % 2 = 0 then 1 else 2) else 0) (decide (r x + 1 = m x))) := by
    convert polyIte top (polyIte parity (h₁ v 1) (h₁ v 2)) (h₁ v 0) using 2 with x
    simp only [decide_eq_true_eq]; split_ifs <;> rfl
  convert polyIte mask (h₂ true) (h₂ false) using 2 with x
  unfold tile
  cases (s x).getD (r x * (2 * n x) + c x) false <;> rfl

private theorem colPoly (T : Table) {m n r c : Word → ℕ} {s : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hr : PolyCount r) (hc : PolyCount c)
    (hs : IsPolyTime s) :
    PolyCount fun x => colPrefix T (m x) (n x) (s x) (r x) (c x) := by
  apply polyPrefix (f := fun x i => (tile T (m x) (n x) (s x) (r x) i).1) hc
  exact byTile (T := T) (count_comp hm polyAfterFrame) (count_comp hn polyAfterFrame)
    (count_comp hr polyAfterFrame) (PolyCount.length polyFirstFrame) (polyAfterFrame.comp hs)
    (fun _ p => List.replicate p.1 false) (fun _ => polyConst _)

private theorem rowPoly (T : Table) {m n r : Word → ℕ} {s : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hr : PolyCount r) (hs : IsPolyTime s) :
    PolyCount fun x => rowPrefix T (m x) (n x) (s x) (r x) := by
  apply polyPrefix (f := fun x i => colPrefix T (m x) (n x) (s x) i (2 * n x)) hr
  exact colPoly T (count_comp hm polyAfterFrame) (count_comp hn polyAfterFrame)
    (PolyCount.length polyFirstFrame) (count_comp ((PolyCount.const 2).mul hn) polyAfterFrame)
    (polyAfterFrame.comp hs)

private theorem sharedPoly {m n : Word → ℕ} (hm : PolyCount m) (hn : PolyCount n) :
    PolyCount fun x => shared (m x) (n x) := by
  have h₂ := (PolyCount.const 2).mul hn
  exact (PolyCount.const 4).mul (((hm.mul (h₂.add (PolyCount.const 1))).add hn).add (hm.mul h₂))

private theorem bundlePoly {m n r c : Word → ℕ} (hm : PolyCount m) (hn : PolyCount n)
    (hr : PolyCount r) (hc : PolyCount c) (s : Fin 4) :
    PolyCount fun x => bundle (m x) (n x) (r x) (c x) s := by
  have h₂ := (PolyCount.const 2).mul hn
  have w := h₂.add (PolyCount.const 1)
  have hH := hm.mul w
  unfold bundle
  by_cases h0 : s = 0
  · simp only [h0, ↓reduceIte]
    unfold PolyCount
    convert polyIte (hr.eq (PolyCount.const 0)) (hH.add (count_half hc))
      ((hH.add hn).add (((count_pred hr).mul h₂).add hc)) using 2 with x
    simp only [decide_eq_true_eq, horizontals]; split <;> rfl
  by_cases h1 : s = 1
  · simp only [h1, ↓reduceIte]; exact (hr.mul w).add hc
  by_cases h2 : s = 2
  · simp only [h2, ↓reduceIte]; exact (hH.add hn).add ((hr.mul h₂).add hc)
  simp only [h0, h1, h2, ↓reduceIte]; exact (hr.mul w).add (hc.add (PolyCount.const 1))

private theorem numberPoly (T : Table) {m n r c : Word → ℕ} {s : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hr : PolyCount r) (hc : PolyCount c) (hs : IsPolyTime s)
    (v : End) : PolyCount fun x => number T (m x) (n x) (s x) (r x) (c x) v := by
  rcases v with j | ⟨u, k⟩
  · exact (((sharedPoly hm hn).add (rowPoly T hm hn hr hs)).add (colPoly T hm hn hr hc hs)).add
      (PolyCount.const j)
  · exact ((PolyCount.const 4).mul (bundlePoly hm hn hr hc u)).add (PolyCount.const k.val)

private theorem blockPoly (T : Table) {m n r c : Word → ℕ} {s : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hr : PolyCount r) (hc : PolyCount c)
    (hs : IsPolyTime s) :
    IsPolyTime fun x => bitEncode (block T (m x) (n x) (s x) (r x) (c x)) := by
  let tag (x : Word) := number T (m x) (n x) (s x) (r x) (c x)
  apply byTile (T := T) hm hn hr hc hs (fun x p =>
    bitEncode (p.2.map fun e => (tag x e.1, tag x e.2)))
  rintro ⟨_, l⟩
  simp only [bitEncode_eq_flatMap, List.flatMap_map]
  induction l with
  | nil => exact polyConst []
  | cons e l ih =>
    exact polyPack (polyPack (numberPoly T hm hn hr hc hs e.1).binary
      (numberPoly T hm hn hr hc hs e.2).binary) ih

private theorem polyListRange {n : Word → ℕ} (l : Word → ℕ → List Edge) (hn : PolyCount n)
    (hf : IsPolyTime fun w => bitEncode (l (afterFrame w) (firstFrame w).length)) :
    IsPolyTime fun w => bitEncode ((List.range (n w)).flatMap (l w)) := by
  have h := polyFlatMapRange (f := fun w i => bitEncode (l w i)) hn hf
  simpa only [bitEncode_eq_flatMap, List.flatMap_assoc] using h

private theorem edgesPoly (T : Table) {m n : Word → ℕ} {s : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hs : IsPolyTime s) :
    IsPolyTime fun x => bitEncode (edges T (m x) (n x) (s x)) := by
  apply polyListRange (fun x i => (List.range (2 * n x)).flatMap (block T (m x) (n x) (s x) i)) hm
  apply polyListRange (fun w => block T (m (afterFrame w)) (n (afterFrame w)) (s (afterFrame w))
      (firstFrame w).length) (count_comp ((PolyCount.const 2).mul hn) polyAfterFrame)
  have ha := polyAfterFrame.comp polyAfterFrame
  exact blockPoly T (count_comp hm ha) (count_comp hn ha)
    (PolyCount.length (polyAfterFrame.comp polyFirstFrame)) (PolyCount.length polyFirstFrame)
    (ha.comp hs)

/-- For a fixed template table there is a polynomial-time emitter. It sends the empty
input to the given constant. On two positive unary headers `n` and `m`, each terminated
by a zero bit, it encodes the board for the remaining bits. -/
public theorem polyBoard (T : Table) (empty : List Bool) :
    ∃ emit : List Bool → List Bool, IsPolyTime emit ∧ emit [] = empty ∧
      ∀ m n : ℕ, 0 < m → 0 < n → ∀ bits : List Bool,
        emit (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
          bitEncode (board T m n bits) := by
  let take := scan (fun (q : Bool) b => (q && b, if q && b then [false] else []))
    (fun _ => []) true
  let rest := scan (fun (q : Bool) b => (q && b, if q then [] else [b])) (fun _ => []) true
  have ht : IsPolyTime take := polyScan _ _ _
  have hr : IsPolyTime rest := polyScan _ _ _
  let n := fun w => (take w).length
  let m := fun w => (take (rest w)).length
  let s := fun w => rest (rest w)
  have hn : PolyCount n := PolyCount.length ht
  have hm : PolyCount m := PolyCount.length (hr.comp ht)
  have hs : IsPolyTime s := hr.comp hr
  let out (w : Word) := bitEncode (board T (m w) (n w) (s w))
  have hp : IsPolyTime out :=
    polyPack ((sharedPoly hm hn).add (rowPoly T hm hn hm hs)).binary
      (polyPack (edgesPoly T hm hn hs) (polyConst (bitEncode pattern)))
  refine ⟨fun w => if w.isEmpty then empty else out w,
    polyIte polyIsEmpty (polyConst _) hp, rfl, ?_⟩
  have drop (k : ℕ) (w : Word) : rest (List.replicate k true ++ false :: w) = w := by
    induction k with
    | zero =>
      change scan (fun (q : Bool) b => (q && b, if q then [] else [b])) (fun _ => []) false w = w
      induction w with
      | nil => rfl
      | cons b w ih => simpa [scan] using congrArg (List.cons b) ih
    | succ k ih => rw [List.replicate_succ]; exact ih
  have size (k : ℕ) (w : Word) : (take (List.replicate k true ++ false :: w)).length = k := by
    induction k with
    | zero =>
      change (scan (fun (q : Bool) b => (q && b, if q && b then [false] else []))
        (fun _ => []) false w).length = 0
      induction w with
      | nil => rfl
      | cons b w ih => simpa [scan] using ih
    | succ k ih => rw [List.replicate_succ]; exact congrArg Nat.succ ih
  intro rows cols _ _ bits
  simp [out, m, n, s, size, drop]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Emit
