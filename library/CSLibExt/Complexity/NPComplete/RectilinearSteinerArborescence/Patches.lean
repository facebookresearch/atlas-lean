/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

/-!
# Local charges for rectilinear arborescences

Each port has weight one and every other site has weight two. For the listed square and wire
templates, the fee bounds the charge from below for every set containing the forced cells and
obeying the local support rules. Equality implies a listed port code, and each such code has a
listed filling attaining the fee. The lower bound follows by scanning cells in reverse column
order and branching on possible predecessors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

/-- A point of the integer lattice. -/
abbrev Site := ℤ × ℤ

/-- The lattice neighbor one unit to the west. -/
def left (z : Site) : Site := (z.1 - 1, z.2)

/-- The lattice neighbor one unit to the south. -/
def below (z : Site) : Site := (z.1, z.2 - 1)

/-- Masks are columns, with the least significant bit at the bottom. An out-of-range
port index means that the corresponding side has no port. Each entry of `fills` lists
one port code and the column masks of a proposed filling at price `fee`. -/
structure Patch where
  height : ℕ
  cols : List ℕ
  west : ℕ
  south : ℕ
  east : ℕ
  north : ℕ
  fee : ℕ
  fills : List (ℕ × List ℕ)

namespace Patch

variable (g : Patch)

/-- Number of columns in the patch's mask list. -/
abbrev width := g.cols.length

/-- All sites of the rectangle, ordered by increasing column and then increasing height. -/
def cells : List Site := (List.range g.width).flatMap fun x =>
  (List.range g.height).map fun y => ((x : ℤ), (y : ℤ))

/-- Candidate west input site, one column to the left of the rectangle. -/
def w : Site := (-1, g.west)

/-- Candidate south input site, one row below the rectangle. -/
def s : Site := (g.south, -1)

/-- Candidate east output site in the last column. -/
def e : Site := ((g.width : ℤ) - 1, g.east)

/-- Candidate north output site in the top row. -/
def n : Site := (g.north, (g.height : ℤ) - 1)

/-- West and south input sites whose offsets lie within their respective sides. -/
def inputs : List Site :=
  (if g.west < g.height then [g.w] else []) ++ (if g.south < g.width then [g.s] else [])

/-- East and north output sites whose offsets lie within their respective sides. -/
def outputs : List Site :=
  (if g.east < g.height then [g.e] else []) ++ (if g.north < g.width then [g.n] else [])

/-- All rectangle cells followed by the active input sites. -/
def nodes : List Site := g.cells ++ g.inputs

/-- Keep the cells whose row bits are set in the supplied column masks, with missing columns
treated as zero. -/
def decode (cols : List ℕ) : List Site :=
  g.cells.filter fun z => ((cols[z.1.toNat]?).getD 0).testBit z.2.toNat

/-- Cells required by the patch's own column masks. -/
def forced : List Site := g.decode g.cols

/-- Charge one unit at any active input or output site and two units elsewhere. -/
def weight (z : Site) : ℕ := if (g.inputs ++ g.outputs).contains z then 1 else 2

/-- Sum the patch weights of the sites in the finite set. -/
def charge (A : Finset Site) : ℕ := ∑ z ∈ A, g.weight z

/-- Read the predicate at the four candidate sites as bits zero through three in west, south,
east, north order. -/
def code (f : Site → Bool) : ℕ :=
  (f g.w).toNat + 2 * (f g.s).toNat + 4 * (f g.e).toNat + 8 * (f g.n).toNat

/-- Port codes of the listed fillings, in list order. -/
def codes : List ℕ := g.fills.map Prod.fst

/-- Encode membership in a finite set at the four candidate port sites. -/
def ports (A : Finset Site) : ℕ := g.code fun z => decide (z ∈ A)

/-- Only cells with both predecessors tracked impose a constraint in the lower bound. -/
def rules : List Site :=
  g.cells.reverse.filter fun z => g.nodes.contains (left z) && g.nodes.contains (below z)

/-- Every listed site in the set has its left or lower neighbor in the set. -/
def Supports (rs : List Site) (A : Finset Site) : Prop :=
  ∀ z ∈ rs, z ∈ A → left z ∈ A ∨ below z ∈ A

/-- The charge is at least the fee, and equality implies that the port code belongs to the
patch's list. -/
def TightBound (A : Finset Site) : Prop :=
  g.fee ≤ g.charge A ∧ (g.fee = g.charge A → g.ports A ∈ g.codes)

private def scan : List Site → List Site → Bool
  | [], F =>
    let price := (F.map g.weight).sum
    decide (g.fee < price) || (g.fee == price && g.codes.contains (g.code F.contains))
  | z :: rs, F =>
    if F.contains z && !F.contains (left z) && !F.contains (below z) then
      scan rs (left z :: F) && scan rs (below z :: F)
    else scan rs F

private theorem scan_sound (rs F : List Site) (A : Finset Site) (hn : F.Nodup)
    (hs : F.toFinset ⊆ A) (ha : Supports rs A) (hc : g.scan rs F = true) :
    g.TightBound A := by
  induction rs generalizing F with
  | nil =>
    have hle : g.charge F.toFinset ≤ g.charge A := Finset.sum_le_sum_of_subset hs
    have he : g.charge F.toFinset = (F.map g.weight).sum := List.sum_toFinset _ hn
    simp only [scan, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem, ← he] at hc
    rcases hc with h | ⟨h, hk⟩
    · exact ⟨h.le.trans hle, fun heq => (h.ne (le_antisymm h.le (hle.trans_eq heq.symm))).elim⟩
    refine ⟨h.le.trans hle, fun heq => ?_⟩
    have hsub : A ⊆ F.toFinset := by
      intro z hz
      by_contra hz'
      have hp : 0 < g.weight z := by unfold weight; split <;> decide
      have hlt : g.charge F.toFinset < g.charge A :=
        Finset.sum_lt_sum_of_subset hs hz hz' hp fun _ _ _ => Nat.zero_le _
      exact hlt.ne (h.symm.trans heq)
    rw [Finset.Subset.antisymm hsub hs, ports]
    have hh : (fun z => decide (z ∈ F.toFinset)) = F.contains := by
      funext z
      rw [Bool.eq_iff_iff, decide_eq_true_eq, List.mem_toFinset, List.contains_iff_mem]
    rwa [hh]
  | cons z rs ih =>
    have ht : Supports rs A := fun p hp => ha p (List.mem_cons_of_mem z hp)
    rw [scan] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        List.contains_iff_mem] at h
      obtain ⟨⟨hz, hl⟩, hd⟩ := h
      obtain ⟨cl, cd⟩ := Bool.and_eq_true_iff.mp hc
      rcases ha z List.mem_cons_self (hs (List.mem_toFinset.mpr hz)) with hL | hD
      · exact ih _ (List.nodup_cons.mpr ⟨hl, hn⟩)
          (by rw [List.toFinset_cons]; exact Finset.insert_subset hL hs) ht cl
      · exact ih _ (List.nodup_cons.mpr ⟨hd, hn⟩)
          (by rw [List.toFinset_cons]; exact Finset.insert_subset hD hs) ht cd
    · exact ih F hn hs ht hc

/-- Combine the decoded cells with the west and south sites selected by the low two bits of `k`. -/
def filling (k : ℕ) (cols : List ℕ) : List Site :=
  g.decode cols ++ (if k.testBit 0 then [g.w] else []) ++ (if k.testBit 1 then [g.s] else [])

private def checkFill (entry : ℕ × List ℕ) : Bool :=
  let F := g.filling entry.1 entry.2
  decide F.Nodup && F.all g.nodes.contains && g.forced.all F.contains &&
    (F.map g.weight).sum == g.fee && g.code F.contains == entry.1 &&
    g.rules.all fun z => !F.contains z || F.contains (left z) || F.contains (below z)

/-- Every finite set covering the forced cells and obeying the rules satisfies the fee bound and
its equality condition. For each listed code there are listed column masks giving a filling
within the nodes that covers the forced cells, meets the rules, has that code and costs exactly
the fee. -/
def Certified : Prop :=
  (∀ A : Finset Site, g.forced.toFinset ⊆ A → Supports g.rules A → g.TightBound A) ∧
  ∀ k ∈ g.codes, ∃ cols, (k, cols) ∈ g.fills ∧
    let A := (g.filling k cols).toFinset
    A ⊆ g.nodes.toFinset ∧ g.forced.toFinset ⊆ A ∧ g.charge A = g.fee ∧
      g.ports A = k ∧ Supports g.rules A

private theorem certified_of_check (hn : g.forced.Nodup)
    (hl : g.scan g.rules g.forced = true) (hu : g.fills.all g.checkFill = true) : g.Certified := by
  refine ⟨fun A hs ha => g.scan_sound _ _ A hn hs ha hl, ?_⟩
  intro k hk
  obtain ⟨⟨a, cols⟩, hm, rfl⟩ := List.mem_map.mp hk
  refine ⟨cols, hm, ?_⟩
  have h := List.all_eq_true.mp hu _ hm
  simp only [checkFill, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hnd, hA⟩, hf⟩, hc⟩, hp⟩, hr⟩ := h
  refine ⟨fun z hz => List.mem_toFinset.mpr (hA z (List.mem_toFinset.mp hz)),
    fun z hz => List.mem_toFinset.mpr (hf z (List.mem_toFinset.mp hz)),
    (List.sum_toFinset _ hnd).trans hc, ?_, ?_⟩
  · let F := g.filling a cols
    have hh : (fun z => decide (z ∈ F.toFinset)) = F.contains := by
      funext z
      rw [Bool.eq_iff_iff, decide_eq_true_eq, List.mem_toFinset, List.contains_iff_mem]
    exact (congrArg g.code hh).trans hp
  · intro z hz hz'
    rcases hr z hz with (hnot | hL) | hD
    · exact (hnot (List.mem_toFinset.mp hz')).elim
    · exact Or.inl (List.mem_toFinset.mpr hL)
    · exact Or.inr (List.mem_toFinset.mpr hD)

/-- The eight basic squares before transposition. Codes use weights 1, 2, 4, 8
for the west, south, east, and north ports, respectively. -/
def squares : List Patch := [
  ⟨3, [0, 2, 0], 1, 1, 3, 3, 5, [(2, [0, 3, 0]), (1, [2, 2, 0])]⟩,
  ⟨3, [2, 1, 4], 3, 3, 1, 1, 9, [(4, [2, 1, 7]), (8, [2, 7, 4])]⟩,
  ⟨4, [1, 0, 8, 4], 2, 2, 1, 4, 13,
    [(4, [9, 8, 8, 7]), (2, [1, 0, 15, 4]), (1, [5, 4, 12, 4])]⟩,
  ⟨5, [18, 0, 16, 8, 21], 3, 3, 1, 1, 24,
    [(10, [18, 16, 16, 15, 29]), (5, [26, 8, 24, 8, 31])]⟩,
  ⟨5, [0, 0, 16, 24, 2], 3, 5, 5, 1, 17,
    [(8, [16, 16, 16, 31, 2]), (1, [8, 8, 24, 24, 3])]⟩,
  ⟨5, [0, 0, 8, 0, 4], 3, 5, 1, 5, 12,
    [(0, [0, 0, 15, 4, 4]), (5, [8, 8, 8, 0, 7])]⟩,
  ⟨3, [2, 0, 0], 1, 3, 3, 3, 3, [(1, [2, 0, 0])]⟩,
  ⟨3, [7, 7, 5], 3, 3, 1, 3, 16, [(0, [7, 7, 5])]⟩]

/-- Wire template for the displacements `(1, 1)`, `(2, 1)`, `(3, 1)` and `(2, 2)`.
The first coordinate is the horizontal displacement and the second is the vertical drop. -/
def step (r d : ℕ) : Patch :=
  ⟨r + 1, List.replicate (r - 1) 0 ++ [2 ^ r], r, r, r - d, r, 2 * r + 1,
   [(1, List.replicate r (2 ^ r)), (4, List.replicate (r - 1) 0 ++ [2 ^ (r + 1) - 1])]⟩

/-- The four wire patches with horizontal displacement and drop `(1, 1)`, `(2, 1)`, `(3, 1)` and
`(2, 2)`. -/
def steps : List Patch := [step 1 1, step 2 1, step 3 1, step 2 2]

set_option maxHeartbeats 1800000 in
-- The kernel checks all twelve finite search trees and their attaining fillings here.
/-- For any listed square or step patch, every finite set covering the forced cells and obeying
its rules costs at least the fee, with equality only at a listed code. Each listed code has a
listed filling on the nodes covering the forced cells, obeying the rules and realizing that code
at the fee. -/
theorem certified (h : g ∈ squares ++ steps) : g.Certified := by
  simp only [squares, steps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  all_goals apply certified_of_check <;> decide +kernel

end Patch

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
