/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
public import CSLibExt.Complexity.NPComplete.MinBisectionCubicDefs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fin.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to minimum bisection on cubic graphs

`satDec_polyManyOneRed_minBisectionCubic` proves a polynomial-time many-one reduction
from SAT to `minBisectionCubicDec`. The reduction first forms a CLIQUE instance. Two groups
of vertices force a balanced cut to select the requested number of original vertices.
Each missing edge between selected vertices raises the cut cost above the bound.

To obtain a simple 3-regular graph, each vertex becomes a block of cycles. Matchings inside
a block let us round a sufficiently small bisection to a cut of whole blocks. Swapping two
matching edges between blocks represents a link of the intermediate graph. The proof checks
`WellFormed`, including the degree of each vertex of `Graph`, and implements the construction
on bit strings using polynomial-time operations on encoded lists and natural numbers.

Source: T. N. Bui, S. Chaudhuri, F. T. Leighton and M. Sipser, "Graph bisection algorithms with
good average case behavior", Combinatorica 7(2) (1987), 171-191, doi:10.1007/BF02579448
(not read; unverified); M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to
the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND17] MINIMUM CUT INTO BOUNDED
SETS (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic

open MinBisection (MinBisectionInstance MinBisectionFeasible)

open Finset

/-!
### Rounding a bisection to whole blocks

Each block has two families of `r` cycles of length `r + 1`. Each row in one family has one
grid edge to every row in the other family. The last position on each cycle is a port.

A cut of size at most `K` splits at most `K` rows. When `2 * K < r`, the uncut rows in each
block agree on a side, since a disagreement would cut too many edges between the families.
-/

private abbrev Row (α : Type) (r : ℕ) := α × Bool × Fin r

private abbrev Vertex (α : Type) (r : ℕ) := Row α r × Fin (r + 1)

private abbrev GridIndex (α : Type) (r : ℕ) := α × Fin r × Fin r

private def gridLeft {α : Type} {r : ℕ} (e : GridIndex α r) : Vertex α r :=
  ((e.1, false, e.2.1), e.2.2.castSucc)

private def gridRight {α : Type} {r : ℕ} (e : GridIndex α r) : Vertex α r :=
  ((e.1, true, e.2.2), e.2.1.castSucc)

private def RowConstant {α : Type} {r : ℕ} (x : Vertex α r → Bool) (i : Row α r) : Prop :=
  ∀ j, x (i, j) = x (i, 0)

private theorem rowConstant_of_no_cut {α : Type} {r : ℕ} {x : Vertex α r → Bool}
    {i : Row α r} (h : ∀ j, x (i, j) = x (i, finRotate (r + 1) j)) :
    RowConstant x i := by
  intro j
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < r + 1 := by omega
    have hr : finRotate (r + 1) ⟨j, hj'⟩ = ⟨j + 1, hj⟩ := by
      apply Fin.ext
      rw [coe_finRotate_of_ne_last]
      exact fun he => by have := congrArg Fin.val he; simp at this; omega
    simpa only [hr, ih hj'] using (h ⟨j, hj'⟩).symm

open Classical in
private noncomputable def mixed {α : Type} [Fintype α] {r : ℕ}
    (x : Vertex α r → Bool) : Finset (Row α r) :=
  univ.filter fun i => ¬RowConstant x i

private def rowCuts {α : Type} [Fintype α] {r : ℕ}
    (x : Vertex α r → Bool) : Finset (Vertex α r) :=
  univ.filter fun v => x v ≠ x (v.1, finRotate (r + 1) v.2)

private def gridCuts {α : Type} [Fintype α] {r : ℕ}
    (x : Vertex α r → Bool) : Finset (GridIndex α r) :=
  univ.filter fun e => x (gridLeft e) ≠ x (gridRight e)

private theorem mixed_card_le {α : Type} [Fintype α] {r : ℕ} (x : Vertex α r → Bool) :
    (mixed x).card ≤ (rowCuts x).card := by
  classical
  have existsCut (i : Row α r) (hi : i ∈ mixed x) :
      ∃ j, x (i, j) ≠ x (i, finRotate (r + 1) j) := by
    by_contra! h
    exact (mem_filter.mp hi).2 (rowConstant_of_no_cut h)
  let pick (i : Row α r) : Fin (r + 1) :=
    if hi : i ∈ mixed x then (existsCut i hi).choose else 0
  refine card_le_card_of_injOn (fun i => (i, pick i)) ?_ (fun _ _ _ _ h => congrArg Prod.fst h)
  intro i hi
  change i ∈ mixed x at hi
  change (i, pick i) ∈ rowCuts x
  exact mem_filter.mpr ⟨mem_univ _, by
    simpa only [pick, dite_eq_left hi] using (existsCut i hi).choose_spec⟩

open Classical in
private noncomputable def constantRows {α : Type} {r : ℕ} (x : Vertex α r → Bool)
    (a : α) (b : Bool) : Finset (Fin r) :=
  univ.filter fun j => RowConstant x (a, b, j)

private theorem constantRows_card {α : Type} [Fintype α] {r K : ℕ}
    {x : Vertex α r → Bool} (hK : (rowCuts x).card ≤ K) (a : α) (b : Bool) :
    r ≤ (constantRows x a b).card + K := by
  classical
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    (fun j => RowConstant x (a, b, j))
  have hi : (univ.filter fun j => ¬RowConstant x (a, b, j)).card ≤ (mixed x).card := by
    refine card_le_card_of_injOn (fun j => (a, b, j)) ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro i _ j _ h
      exact congrArg (fun a : Row α r => a.2.2) h
  change (constantRows x a b).card + _ = _ at hc
  rw [card_univ, Fintype.card_fin] at hc
  have := (mixed_card_le x).trans hK
  omega

private def gridIndex {α : Type} {r : ℕ} (a : α) (b : Bool) (i j : Fin r) : GridIndex α r :=
  if b then (a, j, i) else (a, i, j)

private theorem gridIndex_ne_of_ne {α : Type} {r : ℕ} (a : α) (b : Bool)
    {i i' j j' : Fin r} (h : gridIndex a b i j = gridIndex a b i' j') : j = j' := by
  cases b
  · exact congrArg (fun e : GridIndex α r => e.2.2) h
  · exact congrArg (fun e : GridIndex α r => e.2.1) h

private theorem gridIndex_mem_gridCuts {α : Type} [Fintype α] {r : ℕ}
    {x : Vertex α r → Bool} {a : α} {b : Bool} {i j : Fin r}
    (hi : RowConstant x (a, b, i)) (hj : RowConstant x (a, !b, j))
    (hne : x ((a, b, i), 0) ≠ x ((a, !b, j), 0)) :
    gridIndex a b i j ∈ gridCuts x := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  cases b
  · change RowConstant x (a, true, j) at hj
    change x ((a, false, i), j.castSucc) ≠ x ((a, true, j), i.castSucc)
    rw [hi _, hj _]
    exact hne
  · change RowConstant x (a, false, j) at hj
    change x ((a, false, j), i.castSucc) ≠ x ((a, true, i), j.castSucc)
    rw [hi _, hj _]
    exact hne.symm

private theorem constantRows_same_side {α : Type} [Fintype α] {r K : ℕ}
    {x : Vertex α r → Bool} (hK : (rowCuts x).card ≤ K)
    (hG : (gridCuts x).card ≤ K) (hr : 2 * K < r)
    {a : α} {b : Bool} {i i' : Fin r}
    (hi : RowConstant x (a, b, i)) (hi' : RowConstant x (a, b, i')) :
    x ((a, b, i), 0) = x ((a, b, i'), 0) := by
  classical
  by_contra hne
  let pick (j : Fin r) :=
    if x ((a, b, i), 0) = x ((a, !b, j), 0) then i' else i
  have hinj : (constantRows x a (!b)).card ≤ (gridCuts x).card := by
    refine card_le_card_of_injOn (fun j => gridIndex a b (pick j) j) ?_
      (fun _ _ _ _ h => gridIndex_ne_of_ne a b h)
    intro j hj
    have hj' := (mem_filter.mp hj).2
    change gridIndex a b (pick j) j ∈ gridCuts x
    by_cases he : x ((a, b, i), 0) = x ((a, !b, j), 0)
    · simpa only [pick, he, ↓reduceIte] using
        gridIndex_mem_gridCuts hi' hj' (fun h => hne (he.trans h.symm))
    · simpa only [pick, he, ↓reduceIte] using gridIndex_mem_gridCuts hi hj' he
  have := constantRows_card hK a (!b)
  omega

private theorem constantRows_agree {α : Type} [Fintype α] {r K : ℕ}
    {x : Vertex α r → Bool} (hK : (rowCuts x).card ≤ K)
    (hG : (gridCuts x).card ≤ K) (hr : 2 * K < r)
    {a : α} {b b' : Bool} {i i' : Fin r}
    (hi : RowConstant x (a, b, i)) (hi' : RowConstant x (a, b', i')) :
    x ((a, b, i), 0) = x ((a, b', i'), 0) := by
  classical
  by_cases hbb : b = b'
  · subst b'
    exact constantRows_same_side hK hG hr hi hi'
  have hb : b' = !b := by cases b <;> cases b' <;> simp_all
  subst b'
  by_contra hne
  have hinj : (constantRows x a (!b)).card ≤ (gridCuts x).card := by
    refine card_le_card_of_injOn (gridIndex a b i) ?_
      (fun _ _ _ _ h => gridIndex_ne_of_ne a b h)
    intro j hj
    have hj' := (mem_filter.mp hj).2
    exact gridIndex_mem_gridCuts hi hj' (fun h => hne
      (h.trans (constantRows_same_side hK hG hr hj' hi')))
  have := constantRows_card hK a (!b)
  omega

private theorem exists_constant_row {α : Type} [Fintype α] {r K : ℕ}
    {x : Vertex α r → Bool} (hK : (rowCuts x).card ≤ K) (hr : K < r) (a : α) :
    ∃ j, RowConstant x (a, false, j) := by
  classical
  have h := constantRows_card hK a false
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (constantRows x a false).card by omega)
  exact ⟨j, (mem_filter.mp hj).2⟩

private def liftColor {α : Type} {r : ℕ} (c : α → Bool) : Vertex α r → Bool :=
  fun v => c v.1.1

private theorem exists_rounding {α : Type} [Fintype α] {r K : ℕ}
    {x : Vertex α r → Bool} (hK : (rowCuts x).card ≤ K)
    (hG : (gridCuts x).card ≤ K) (hr : 2 * K < r) :
    ∃ c : α → Bool, ∀ i, RowConstant x i → ∀ j, x (i, j) = liftColor c (i, j) := by
  choose pick hpick using exists_constant_row hK (show K < r by omega)
  refine ⟨fun a => x ((a, false, pick a), 0), ?_⟩
  rintro ⟨a, b, i⟩ hi j
  exact (hi j).trans (constantRows_agree hK hG hr hi (hpick a))

private def port {α : Type} {r : ℕ} (b : Bool) (q : α × Fin r) : Vertex α r :=
  ((q.1, b, q.2), Fin.last r)

private def portCuts {α : Type} [Fintype α] {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (x : Vertex α r → Bool) : Finset (α × Fin r) :=
  univ.filter fun q => x (port false q) ≠ x (port true (p q))

-- Each port edge newly cut by rounding has an endpoint in a split row. Charge it to a cut
-- edge of that row. Different port edges use different rows, so this charge is injective.
private theorem rounded_portCuts_le {α : Type} [Fintype α] {r : ℕ}
    (p : Equiv.Perm (α × Fin r)) (x : Vertex α r → Bool) (c : α → Bool)
    (hc : ∀ i, RowConstant x i → ∀ j, x (i, j) = liftColor c (i, j)) :
    (portCuts p (liftColor c)).card ≤ (portCuts p x).card + (rowCuts x).card := by
  classical
  have existsCut (i : Row α r) (hi : ¬RowConstant x i) :
      ∃ j, x (i, j) ≠ x (i, finRotate (r + 1) j) := by
    by_contra! h
    exact hi (rowConstant_of_no_cut h)
  let pick (i : Row α r) : Fin (r + 1) :=
    if hi : ¬RowConstant x i then (existsCut i hi).choose else 0
  have hpick (i : Row α r) (hi : ¬RowConstant x i) : (i, pick i) ∈ rowCuts x := by
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa only [pick, dite_eq_left hi] using (existsCut i hi).choose_spec⟩
  let row (q : α × Fin r) : Row α r :=
    if RowConstant x (port false q).1 then (port true (p q)).1 else (port false q).1
  let f (q : α × Fin r) : (α × Fin r) ⊕ Vertex α r :=
    if q ∈ portCuts p x then .inl q else .inr (row q, pick (row q))
  rw [← card_disjSum]
  refine card_le_card_of_injOn f ?_ ?_
  · intro q hq
    change f q ∈ (portCuts p x).disjSum (rowCuts x)
    by_cases he : q ∈ portCuts p x
    · simp [f, he]
    have heq : x (port false q) = x (port true (p q)) := by
      simpa [portCuts] using he
    have hne := (mem_filter.mp hq).2
    have hb : ¬RowConstant x (row q) := by
      by_cases h : RowConstant x (port false q).1
      · simp only [row, h, ↓reduceIte]
        intro h'
        exact hne ((hc _ h _).symm.trans (heq.trans (hc _ h' _)))
      · simpa only [row, h, ↓reduceIte] using h
    simpa [f, he] using hpick _ hb
  · intro q _ q' _ h
    by_cases hq : q ∈ portCuts p x <;> by_cases hq' : q' ∈ portCuts p x
    · simpa only [f, hq, hq', ↓reduceIte, Sum.inl.injEq] using h
    · simp [f, hq, hq'] at h
    · simp [f, hq, hq'] at h
    · have hrow : row q = row q' := by
        simp only [f, hq, hq', ↓reduceIte, Sum.inr.injEq] at h
        exact congrArg Prod.fst h
      by_cases hl : RowConstant x (port false q).1 <;>
        by_cases hl' : RowConstant x (port false q').1 <;>
          simp only [row, hl, hl', ↓reduceIte] at hrow
      · exact p.injective (congrArg (fun v : Row α r => (v.1, v.2.2)) hrow)
      · cases congrArg (fun v : Row α r => v.2.1) hrow
      · cases congrArg (fun v : Row α r => v.2.1) hrow
      · exact congrArg (fun v : Row α r => (v.1, v.2.2)) hrow

private def selected {α : Type} [Fintype α] (x : α → Bool) : Finset α :=
  univ.filter fun a => x a = true

private theorem selected_liftColor_card {α : Type} [Fintype α] {r : ℕ} (c : α → Bool) :
    (selected (liftColor (r := r) c)).card = (selected c).card * (2 * r * (r + 1)) := by
  let e : Vertex α r ≃ α × ((Bool × Fin r) × Fin (r + 1)) := Equiv.prodAssoc _ _ _
  have he : (selected (liftColor c)).map e.toEmbedding = (selected c) ×ˢ univ := by
    ext v
    obtain ⟨a, ⟨⟨b, i⟩, j⟩⟩ := v
    simp only [mem_map_equiv, mem_product, mem_univ, and_true]
    change ((a, b, i), j) ∈ selected (liftColor c) ↔ a ∈ selected c
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩
  rw [← card_map e.toEmbedding, he]
  change ((selected c) ×ˢ (univ : Finset ((Bool × Fin r) × Fin (r + 1)))).card = _
  simp [card_product, Fintype.card_prod]

open Classical in
private theorem rounding_deviation_le {α : Type} [Fintype α] {r : ℕ}
    (x : Vertex α r → Bool) (c : α → Bool)
    (hc : ∀ i, RowConstant x i → ∀ j, x (i, j) = liftColor c (i, j)) :
    (univ.filter fun v => x v ≠ liftColor c v).card ≤ (rowCuts x).card * (r + 1) := by
  have hs : (univ.filter fun v => x v ≠ liftColor c v) ⊆ (mixed x).product univ := by
    intro v hv
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
    exact fun h => (mem_filter.mp hv).2 (hc _ h _)
  have hb := card_le_card hs
  change _ ≤ ((mixed x) ×ˢ (univ : Finset (Fin (r + 1)))).card at hb
  rw [card_product, card_univ, Fintype.card_fin] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (mixed_card_le x))

private theorem selected_card_le {α : Type} [Fintype α] (x y : α → Bool) :
    (selected x).card ≤ (selected y).card + (univ.filter fun v => x v ≠ y v).card := by
  classical
  calc
    _ ≤ ((selected y) ∪ (univ.filter fun v => x v ≠ y v)).card := by
      apply card_le_card
      intro v hv
      have ht := (mem_filter.mp hv).2
      by_cases he : x v = y v
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he.symm.trans ht⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    _ ≤ _ := card_union_le _ _

-- Rounding moves fewer vertices than one block contains. Since the old and new sizes are
-- both multiples of the block size, the size of the selected side cannot change.
private theorem rounding_preserves_balance {α : Type} [Fintype α] {r K h : ℕ}
    {x : Vertex α r → Bool} (hK : (rowCuts x).card ≤ K) (hr : 2 * K < r)
    (hx : (selected x).card = h * (2 * r * (r + 1))) {c : α → Bool}
    (hc : ∀ i, RowConstant x i → ∀ j, x (i, j) = liftColor c (i, j)) :
    (selected c).card = h := by
  let R := 2 * r * (r + 1)
  let y := liftColor (r := r) c
  have d := rounding_deviation_le x c hc
  have hlt : (univ.filter fun v => x v ≠ y v).card < R :=
    (d.trans (Nat.mul_le_mul_right _ hK)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hy : (selected y).card = (selected c).card * R := selected_liftColor_card c
  have hxy := selected_card_le x y
  have hyx := selected_card_le y x
  rw [show (univ.filter fun v => y v ≠ x v) = univ.filter (fun v => x v ≠ y v) by
    ext v
    simp only [mem_filter, mem_univ, true_and, ne_comm]] at hyx
  change (selected x).card = h * R at hx
  rw [hx, hy] at hxy hyx
  apply le_antisymm
  · by_contra! hn
    have := Nat.mul_le_mul_right R (show h + 1 ≤ (selected c).card by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · by_contra! hn
    have := Nat.mul_le_mul_right R (show (selected c).card + 1 ≤ h by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

private theorem rounding {α : Type} [Fintype α] {r K h : ℕ}
    (p : Equiv.Perm (α × Fin r)) (x : Vertex α r → Bool)
    (hcut : (rowCuts x).card + (gridCuts x).card + (portCuts p x).card ≤ K)
    (hr : 2 * K < r) (hb : (selected x).card = h * (2 * r * (r + 1))) :
    ∃ c : α → Bool, (selected c).card = h ∧ (portCuts p (liftColor c)).card ≤ K := by
  have hK : (rowCuts x).card ≤ K := by omega
  have hG : (gridCuts x).card ≤ K := by omega
  obtain ⟨c, hc⟩ := exists_rounding hK hG hr
  refine ⟨c, rounding_preserves_balance hK hr hb hc, ?_⟩
  have hp := rounded_portCuts_le p x c hc
  omega

/-! ### The two cycle neighbors and the matching neighbor of each vertex -/

private def rowNext {α : Type} {r : ℕ} (v : Vertex α r) : Vertex α r :=
  (v.1, finRotate (r + 1) v.2)

private def rowPrev {α : Type} {r : ℕ} (v : Vertex α r) : Vertex α r :=
  (v.1, (finRotate (r + 1)).symm v.2)

private theorem rowNext_rowPrev {α : Type} {r : ℕ} (v : Vertex α r) :
    rowNext (rowPrev v) = v := by
  simp [rowNext, rowPrev]

private theorem rowPrev_rowNext {α : Type} {r : ℕ} (v : Vertex α r) :
    rowPrev (rowNext v) = v := by
  simp [rowNext, rowPrev]

private theorem rowNext_ne {α : Type} {r : ℕ} (hr : 2 ≤ r) (v : Vertex α r) :
    rowNext v ≠ v := by
  intro hv
  have h := congrArg (fun w : Vertex α r => w.2) hv
  change finRotate (r + 1) v.2 = v.2 at h
  rw [finRotate_apply, ← add_zero v.2] at h
  have h1 : (1 : Fin (r + 1)) = 0 := add_left_cancel (by simpa only [add_zero] using h)
  have hh := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (show 1 < r + 1 by omega)] at hh

private theorem rowNext_ne_rowPrev {α : Type} {r : ℕ} (hr : 2 ≤ r) (v : Vertex α r) :
    rowNext v ≠ rowPrev v := by
  intro hv
  have h := congrArg rowNext hv
  rw [rowNext_rowPrev] at h
  have hj := congrArg (fun w : Vertex α r => w.2) h
  change finRotate (r + 1) (finRotate (r + 1) v.2) = v.2 at hj
  rw [finRotate_apply, finRotate_apply, add_assoc] at hj
  have hsum : (1 : Fin (r + 1)) + 1 = 0 :=
    add_left_cancel (hj.trans (add_zero _).symm)
  have hh := congrArg Fin.val hsum
  simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < r + 1 by omega),
    Nat.mod_eq_of_lt (show 2 < r + 1 by omega)] at hh

private def mate {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (v : Vertex α r) : Vertex α r :=
  let (a, b, i) := v.1
  Fin.lastCases (if b then port false (p.symm (a, i)) else port true (p (a, i)))
    (fun j => ((a, !b, j), i.castSucc)) v.2

private theorem mate_gridLeft {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (e : GridIndex α r) : mate p (gridLeft e) = gridRight e := by
  simp [mate, gridLeft, gridRight]

private theorem mate_gridRight {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (e : GridIndex α r) : mate p (gridRight e) = gridLeft e := by
  simp [mate, gridLeft, gridRight]

private theorem mate_portLeft {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (q : α × Fin r) : mate p (port false q) = port true (p q) := by
  simp [mate, port]

private theorem mate_portRight {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (q : α × Fin r) : mate p (port true (p q)) = port false q := by
  simp [mate, port]

private theorem matching_endpoint {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (v : Vertex α r) :
    (∃ e, v = gridLeft e ∨ v = gridRight e) ∨
      (∃ q, v = port false q ∨ v = port true (p q)) := by
  obtain ⟨⟨a, b, i⟩, j⟩ := v
  refine Fin.lastCases ?_ (fun t => ?_) j
  · right
    cases b
    · exact ⟨(a, i), Or.inl rfl⟩
    · exact ⟨p.symm (a, i), Or.inr (by rw [p.apply_symm_apply]; rfl)⟩
  · left
    cases b
    · exact ⟨(a, i, t), Or.inl rfl⟩
    · exact ⟨(a, t, i), Or.inr rfl⟩

private theorem mate_side {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (v : Vertex α r) :
    (mate p v).1.2.1 = !v.1.2.1 := by
  rcases matching_endpoint p v with ⟨e, rfl | rfl⟩ | ⟨q, rfl | rfl⟩
  · rw [mate_gridLeft]; rfl
  · rw [mate_gridRight]; rfl
  · rw [mate_portLeft]; rfl
  · rw [mate_portRight]; rfl

private def vertexCode (n r : ℕ) :
    Vertex (Fin n) r ≃ Fin (((n * (2 * r))) * (r + 1)) :=
  ((Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans
      finProdFinEquiv)).trans finProdFinEquiv) (Equiv.refl _)).trans finProdFinEquiv)

private def rowIndices (n r : ℕ) : List (Vertex (Fin n) r) :=
  ((List.finRange n).product ([false, true].product (List.finRange r))).product
    (List.finRange (r + 1))

private def gridIndices (n r : ℕ) : List (GridIndex (Fin n) r) :=
  (List.finRange n).product ((List.finRange r).product (List.finRange r))

private def portIndices (n r : ℕ) : List (Fin n × Fin r) :=
  (List.finRange n).product (List.finRange r)

private def cubicEdges {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r)) :
    List (Vertex (Fin n) r × Vertex (Fin n) r) :=
  ((rowIndices n r).map fun v => (v, rowNext v)) ++
  ((gridIndices n r).map fun i => (gridLeft i, gridRight i)) ++
  ((portIndices n r).map fun q => (port false q, port true (p q)))

private theorem mem_cubicEdges {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    (u v : Vertex (Fin n) r) :
    (u, v) ∈ cubicEdges p ↔ v = rowNext u ∨
      (∃ i, u = gridLeft i ∧ v = gridRight i) ∨
      (∃ q, u = port false q ∧ v = port true (p q)) := by
  have hrow (w : Vertex (Fin n) r) : w ∈ rowIndices n r := by
    obtain ⟨⟨a, b, i⟩, j⟩ := w
    cases b <;> simp [rowIndices]
  have hgrid (i : GridIndex (Fin n) r) : i ∈ gridIndices n r := by
    obtain ⟨a, b, c⟩ := i
    simp [gridIndices]
  have hport (q : Fin n × Fin r) : q ∈ portIndices n r := by
    obtain ⟨a, b⟩ := q
    simp [portIndices]
  simp only [cubicEdges, List.mem_append, List.mem_map, hrow, hgrid, hport, true_and,
    Prod.mk.injEq, eq_comm (a := u), eq_comm (a := v), or_assoc]
  apply or_congr_left
  exact ⟨fun ⟨a, ha, h⟩ => ha ▸ h, fun h => ⟨u, rfl, h⟩⟩

private theorem cubicEdges_symm {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    (u v : Vertex (Fin n) r) :
    (u, v) ∈ cubicEdges p ∨ (v, u) ∈ cubicEdges p ↔
      v = rowNext u ∨ v = rowPrev u ∨ v = mate p u := by
  simp only [mem_cubicEdges]
  constructor
  · rintro ((h | ⟨e, rfl, rfl⟩ | ⟨q, rfl, rfl⟩) | (h | ⟨e, rfl, rfl⟩ | ⟨q, rfl, rfl⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr (mate_gridLeft p e).symm)
    · exact Or.inr (Or.inr (mate_portLeft p q).symm)
    · exact Or.inr (Or.inl (by rw [h, rowPrev_rowNext]))
    · exact Or.inr (Or.inr (mate_gridRight p e).symm)
    · exact Or.inr (Or.inr (mate_portRight p q).symm)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (rowNext_rowPrev _).symm)
    · rcases matching_endpoint p u with ⟨e, rfl | rfl⟩ | ⟨q, rfl | rfl⟩
      · rw [mate_gridLeft]
        exact Or.inl (Or.inr (Or.inl ⟨e, rfl, rfl⟩))
      · rw [mate_gridRight]
        exact Or.inr (Or.inr (Or.inl ⟨e, rfl, rfl⟩))
      · rw [mate_portLeft]
        exact Or.inl (Or.inr (Or.inr ⟨q, rfl, rfl⟩))
      · rw [mate_portRight]
        exact Or.inr (Or.inr (Or.inr ⟨q, rfl, rfl⟩))

private def encodedEdge {n r : ℕ} (e : Vertex (Fin n) r × Vertex (Fin n) r) : ℕ × ℕ :=
  ((vertexCode n r e.1).val, (vertexCode n r e.2).val)

private abbrev cubicInstance {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r)) (K : ℕ) :
    MinBisectionInstance :=
  (n * (2 * r) * (r + 1), (cubicEdges p).map encodedEdge, K)

private theorem encodedEdge_injective {n r : ℕ} :
    Function.Injective (encodedEdge (n := n) (r := r)) := by
  rintro ⟨u, v⟩ ⟨a, b⟩ h
  apply Prod.ext
  · exact (vertexCode n r).injective (Fin.ext (congrArg Prod.fst h))
  · exact (vertexCode n r).injective (Fin.ext (congrArg Prod.snd h))

private theorem mem_encodedEdges {n r K : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    (u v : Vertex (Fin n) r) :
    encodedEdge (u, v) ∈ (cubicInstance p K).2.1 ↔ (u, v) ∈ cubicEdges p := by
  change encodedEdge (u, v) ∈ (cubicEdges p).map encodedEdge ↔ _
  constructor
  · intro h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    rwa [encodedEdge_injective eq] at he
  · intro h
    exact List.mem_map_of_mem h

private theorem mate_ne_row {α : Type} {r : ℕ} (p : Equiv.Perm (α × Fin r))
    (u v : Vertex α r) (h : v.1 = u.1) : mate p u ≠ v := by
  intro hv
  have he := congrArg (fun w : Vertex α r => w.1.2.1) hv
  rw [mate_side, h] at he
  cases hb : u.1.2.1 <;> simp [hb] at he

private theorem graph_cubicInstance_adj {n r K : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    (hr : 2 ≤ r) (u v : Vertex (Fin n) r) :
    (Graph (cubicInstance p K)).Adj (vertexCode n r u) (vertexCode n r v) ↔
      v = rowNext u ∨ v = rowPrev u ∨ v = mate p u := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  change vertexCode n r u ≠ vertexCode n r v ∧
    (encodedEdge (u, v) ∈ (cubicInstance p K).2.1 ∨
      encodedEdge (v, u) ∈ (cubicInstance p K).2.1) ↔ _
  rw [mem_encodedEdges, mem_encodedEdges, cubicEdges_symm]
  refine ⟨And.right, fun h => ⟨fun he => ?_, h⟩⟩
  obtain rfl := (vertexCode n r).injective he
  rcases h with h | h | h
  · exact rowNext_ne hr u h.symm
  · exact rowNext_ne hr (rowPrev u) ((rowNext_rowPrev u).trans h)
  · exact mate_ne_row p u u rfl h.symm

open Classical in
private theorem cubicInstance_regular {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    (hr : 2 ≤ r) (K : ℕ) : (Graph (cubicInstance p K)).IsRegularOfDegree 3 := by
  intro v
  obtain ⟨u, rfl⟩ := (vertexCode n r).surjective v
  let code := vertexCode n r
  have h : (Graph (cubicInstance p K)).neighborFinset (code u) =
      {code (rowNext u), code (rowPrev u), code (mate p u)} := by
    ext w
    obtain ⟨w, rfl⟩ := code.surjective w
    rw [SimpleGraph.mem_neighborFinset, graph_cubicInstance_adj p hr]
    simp only [mem_insert, mem_singleton, code.apply_eq_iff_eq]
  change (Graph (cubicInstance p K)).degree (code u) = 3
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  have hnp : code (rowNext u) ≠ code (rowPrev u) :=
    fun h => rowNext_ne_rowPrev hr u (code.injective h)
  have hnm : code (rowNext u) ≠ code (mate p u) :=
    fun h => mate_ne_row p u (rowNext u) rfl (code.injective h).symm
  have hpm : code (rowPrev u) ≠ code (mate p u) :=
    fun h => mate_ne_row p u (rowPrev u) rfl (code.injective h).symm
  rw [card_insert_of_notMem (by simp [hnp, hnm]),
    card_insert_of_notMem (by simp [hpm]), card_singleton]

private theorem rowIndices_nodup (n r : ℕ) : (rowIndices n r).Nodup :=
  ((List.nodup_finRange n).product
    ((by decide : ([false, true] : List Bool).Nodup).product (List.nodup_finRange r))).product
      (List.nodup_finRange (r + 1))

private theorem gridIndices_nodup (n r : ℕ) : (gridIndices n r).Nodup :=
  (List.nodup_finRange n).product ((List.nodup_finRange r).product (List.nodup_finRange r))

private theorem portIndices_nodup (n r : ℕ) : (portIndices n r).Nodup :=
  (List.nodup_finRange n).product (List.nodup_finRange r)

private theorem cubicEdges_nodup {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r)) :
    (cubicEdges p).Nodup := by
  have hm₁ : Function.Injective
      (fun v : Vertex (Fin n) r => (v, rowNext v)) := fun _ _ h => congrArg Prod.fst h
  have hm₂ : Function.Injective
      (fun q : GridIndex (Fin n) r => (gridLeft q, gridRight q)) := by
    rintro ⟨a, i, j⟩ ⟨b, k, l⟩ h
    have left := congrArg Prod.fst h
    simp only [gridLeft, true_and, Fin.castSucc_inj, Prod.ext_iff] at left
    exact Prod.ext left.1.1 (Prod.ext left.1.2 left.2)
  have hm₃ : Function.Injective
      (fun q : Fin n × Fin r => (port false q, port true (p q))) := by
    intro a b h
    exact congrArg (fun e : Vertex (Fin n) r × Vertex (Fin n) r =>
      (e.1.1.1, e.1.1.2.2)) h
  simp only [cubicEdges, List.nodup_append]
  refine ⟨⟨(rowIndices_nodup n r).map hm₁, (gridIndices_nodup n r).map hm₂, ?_⟩,
    (portIndices_nodup n r).map hm₃, ?_⟩
  · rintro e he _ hq rfl
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, -, hi⟩ := List.mem_map.mp hq
    have hleft := congrArg (fun e : Vertex (Fin n) r × Vertex (Fin n) r => e.1.1.2.1) hi
    have hright := congrArg (fun e : Vertex (Fin n) r × Vertex (Fin n) r => e.2.1.2.1) hi
    exact Bool.false_ne_true (hleft.trans hright.symm)
  · rintro e he _ hq rfl
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp he with he | he
    · obtain ⟨v, -, hv⟩ := List.mem_map.mp he
      have hleft := congrArg (fun e : Vertex (Fin n) r × Vertex (Fin n) r => e.1.1.2.1) hv
      have hright := congrArg (fun e : Vertex (Fin n) r × Vertex (Fin n) r => e.2.1.2.1) hv
      exact Bool.false_ne_true (hleft.symm.trans hright)
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp he
      have hpos := congrArg (fun e : Vertex (Fin n) r × Vertex (Fin n) r => e.1.2.val) hi
      change i.2.2.val = r at hpos
      exact i.2.2.isLt.ne hpos

private theorem cubicEdges_side {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    {u v : Vertex (Fin n) r} (h : (u, v) ∈ cubicEdges p) :
    v = rowNext u ∨ u.1.2.1 = false ∧ v.1.2.1 = true := by
  rcases (mem_cubicEdges p u v).mp h with h | ⟨i, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem cubicEdges_no_flip {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    (hr : 2 ≤ r) {u v : Vertex (Fin n) r} (h : (u, v) ∈ cubicEdges p) :
    (v, u) ∉ cubicEdges p := by
  intro hs
  rcases cubicEdges_side p h with h | ⟨ha, hb⟩
  · subst v
    rcases cubicEdges_side p hs with hs | ⟨ha, hb⟩
    · apply rowNext_ne_rowPrev hr u
      have h' := congrArg rowPrev hs
      rwa [rowPrev_rowNext, eq_comm] at h'
    · exact Bool.false_ne_true (ha.symm.trans hb)
  · rcases cubicEdges_side p hs with hs | ⟨ha', _⟩
    · exact Bool.false_ne_true (ha.symm.trans ((congrArg
        (fun v : Vertex (Fin n) r => v.1.2.1) hs).trans hb))
    · exact Bool.false_ne_true (ha'.symm.trans hb)

private theorem cubicInstance_wellFormed {n r : ℕ} (p : Equiv.Perm (Fin n × Fin r))
    (hr : 2 ≤ r) (K : ℕ) : WellFormed (cubicInstance p K) := by
  refine ⟨⟨?_, (cubicEdges_nodup p).map encodedEdge_injective, ?_⟩,
    cubicInstance_regular p hr K⟩
  · change n * (2 * r) * (r + 1) % 2 = 0
    rw [show n * (2 * r) * (r + 1) = 2 * (n * r * (r + 1)) by ac_rfl]
    exact Nat.mul_mod_right _ _
  · intro e he
    obtain ⟨⟨u, v⟩, h, rfl⟩ := List.mem_map.mp he
    refine ⟨(vertexCode n r u).isLt, (vertexCode n r v).isLt, ?_, ?_⟩
    · intro heq
      have huv : u = v := (vertexCode n r).injective (Fin.ext heq)
      subst v
      exact cubicEdges_no_flip p hr h h
    · exact fun hv => cubicEdges_no_flip p hr h ((mem_encodedEdges p v u).mp hv)

private theorem no_crossing_sublist_iff {α : Type} (l : List α) (test : α → Bool) (K : ℕ) :
    (¬ ∃ cut : List α, cut.Sublist l ∧ cut.length = K + 1 ∧
      ∀ e ∈ cut, test e = true) ↔ (l.filter test).length ≤ K := by
  constructor
  · intro h
    by_contra! hl
    refine h ⟨(l.filter test).take (K + 1), (List.take_sublist _ _).trans List.filter_sublist,
      by rw [List.length_take, min_eq_left (by omega)], fun e he => ?_⟩
    exact (List.mem_filter.mp (List.mem_of_mem_take he)).2
  · rintro h ⟨cut, hs, hc, ht⟩
    have hfilter : cut.filter test = cut := List.filter_eq_self.mpr ht
    have hl := (hs.filter test).length_le
    rw [hfilter, hc] at hl
    omega

private theorem length_filter_map_eq_card {α β : Type} [Fintype α]
    (l : List α) (hn : l.Nodup) (hall : ∀ a, a ∈ l) (f : α → β) (test : β → Bool) :
    ((l.map f).filter test).length = (univ.filter (fun a => test (f a) = true)).card := by
  classical
  rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext a
  simp only [List.mem_toFinset, List.mem_filter, hall, true_and, mem_filter, mem_univ,
    Function.comp_apply]

private def cuts {α : Type} (x : α → Bool) (e : α × α) : Bool :=
  x e.1 != x e.2

private theorem length_cubicEdges_filter {n r : ℕ}
    (p : Equiv.Perm (Fin n × Fin r)) (x : Vertex (Fin n) r → Bool) :
    ((cubicEdges p).filter (cuts x)).length =
      (rowCuts x).card + (gridCuts x).card + (portCuts p x).card := by
  rw [cubicEdges, List.filter_append, List.filter_append, List.length_append, List.length_append,
    length_filter_map_eq_card _ (rowIndices_nodup n r) ?_,
    length_filter_map_eq_card _ (gridIndices_nodup n r) ?_,
    length_filter_map_eq_card _ (portIndices_nodup n r) ?_]
  · simp [cuts, rowCuts, gridCuts, portCuts, rowNext, bne_iff_ne]
  · intro q
    obtain ⟨a, i⟩ := q
    simp [portIndices]
  · intro q
    obtain ⟨a, i, j⟩ := q
    simp [gridIndices]
  · intro v
    obtain ⟨⟨a, b, i⟩, j⟩ := v
    cases b <;> simp [rowIndices]

private def naturalCode (n r : ℕ) : Vertex (Fin n) r ↪ ℕ :=
  (vertexCode n r).toEmbedding.trans Fin.valEmbedding

private theorem mem_selected_map {n r : ℕ} (x : Vertex (Fin n) r → Bool)
    (v : Vertex (Fin n) r) :
    naturalCode n r v ∈ (selected x).map (naturalCode n r) ↔ x v = true := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, h⟩
    rw [← (naturalCode n r).injective h]
    exact (mem_filter.mp hw).2
  · intro h
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

private theorem feasible_cubicInstance {n r K : ℕ} (p : Equiv.Perm (Fin n × Fin r)) :
    MinBisectionFeasible (cubicInstance p K) ↔
      ∃ x : Vertex (Fin n) r → Bool, (selected x).card = (n * (2 * r) * (r + 1)) / 2 ∧
        (rowCuts x).card + (gridCuts x).card + (portCuts p x).card ≤ K := by
  classical
  have hcount (S : Finset ℕ) (x : Vertex (Fin n) r → Bool)
      (hx : ∀ v, naturalCode n r v ∈ S ↔ x v = true) :
      ((((cubicInstance p K).2.1).filter
        (cuts (fun v => decide (v ∈ S)))).length ≤ K) ↔
        (rowCuts x).card + (gridCuts x).card + (portCuts p x).card ≤ K := by
    change (((cubicEdges p).map encodedEdge).filter (cuts (fun v => decide (v ∈ S)))).length ≤ K ↔ _
    rw [List.filter_map, List.length_map, ← length_cubicEdges_filter p x]
    have hfun (v : Vertex (Fin n) r) : decide (naturalCode n r v ∈ S) = x v := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, hx]
    suffices (cuts (fun v => decide (v ∈ S)) ∘ encodedEdge) = cuts x by rw [this]
    funext e
    obtain ⟨u, v⟩ := e
    change (decide (naturalCode n r u ∈ S) != decide (naturalCode n r v ∈ S)) = (x u != x v)
    rw [hfun, hfun]
  have hcross (S : Finset ℕ) (e : ℕ × ℕ) :
      cuts (fun v => decide (v ∈ S)) e = true ↔
        (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) := by
    by_cases hu : e.1 ∈ S <;> by_cases hv : e.2 ∈ S <;> simp [cuts, hu, hv]
  constructor
  · rintro ⟨S, hS, hcard, hcut⟩
    let x (v : Vertex (Fin n) r) := decide (naturalCode n r v ∈ S)
    have hw : (selected x).map (naturalCode n r) = S := by
      ext v
      by_cases hv : v < n * (2 * r) * (r + 1)
      · obtain ⟨u, hu⟩ := (vertexCode n r).surjective ⟨v, hv⟩
        have hu' : naturalCode n r u = v := congrArg Fin.val hu
        rw [← hu', mem_selected_map x u]
        simp [x]
      · have hn : v ∉ S := fun hm => hv (hS v hm)
        simp only [hn, iff_false, mem_map]
        rintro ⟨u, -, rfl⟩
        exact hv (vertexCode n r u).isLt
    refine ⟨x, by rwa [← card_map (naturalCode n r), hw], (hcount S x (by simp [x])).mp ?_⟩
    apply (no_crossing_sublist_iff _ _ _).mp
    simpa only [hcross] using hcut
  · rintro ⟨x, hc, hcut⟩
    let S := (selected x).map (naturalCode n r)
    refine ⟨S, ?_, by simpa [S] using hc, ?_⟩
    · intro v hv
      obtain ⟨u, -, rfl⟩ := mem_map.mp hv
      exact (vertexCode n r u).isLt
    · have hn := (hcount S x (mem_selected_map x)).mpr hcut
      simpa only [hcross] using (no_crossing_sublist_iff _ _ _).mpr hn

private theorem feasible_cubicInstance_iff_rounded {h r K : ℕ}
    (p : Equiv.Perm (Fin (2 * h) × Fin r)) (hr : 2 * K < r) :
    MinBisectionFeasible (cubicInstance p K) ↔
      ∃ c : Fin (2 * h) → Bool, (selected c).card = h ∧ (portCuts p (liftColor c)).card ≤ K := by
  have he : 2 * h * (2 * r) * (r + 1) / 2 = h * (2 * r * (r + 1)) := by
    rw [show 2 * h * (2 * r) * (r + 1) = (h * (2 * r * (r + 1))) * 2 by ac_rfl]
    exact Nat.mul_div_cancel _ (by decide)
  rw [feasible_cubicInstance, he]
  refine ⟨fun ⟨x, hx, hc⟩ => rounding p x hc hr hx, ?_⟩
  rintro ⟨c, hc, hcut⟩
  refine ⟨liftColor c, by rw [selected_liftColor_card, hc], ?_⟩
  simpa [rowCuts, gridCuts, liftColor, rowNext, gridLeft, gridRight] using hcut

/-!
### Representing a list of links by a matching of ports

Link number `i` exchanges the two destinations of the matching at position `i` in its endpoint
blocks. Thus a crossing link contributes two cut edges. Repeated links use distinct positions.
-/

private def exchangeAt {n : ℕ} (es : List (Fin n × Fin n)) (i : ℕ) : Equiv.Perm (Fin n) :=
  match es[i]? with
  | none => Equiv.refl _
  | some (a, b) => Equiv.swap a b

private theorem exchangeAt_involutive {n : ℕ} (es : List (Fin n × Fin n)) (i : ℕ) :
    Function.Involutive (exchangeAt es i) := by
  intro a
  unfold exchangeAt
  split
  · rfl
  · exact Equiv.swap_apply_self _ _ _

private def edgePorts {n r : ℕ} (es : List (Fin n × Fin n)) :
    Equiv.Perm (Fin n × Fin r) where
  toFun q := (exchangeAt es q.2 q.1, q.2)
  invFun q := (exchangeAt es q.2 q.1, q.2)
  left_inv q := Prod.ext (exchangeAt_involutive es q.2 q.1) rfl
  right_inv q := Prod.ext (exchangeAt_involutive es q.2 q.1) rfl

private theorem mem_edgePorts_cut {n r : ℕ} (es : List (Fin n × Fin n))
    (c : Fin n → Bool) (q : Fin n × Fin r) :
    q ∈ portCuts (edgePorts es) (liftColor c) ↔
      ∃ h : q.2.val < es.length, c es[q.2.val].1 ≠ c es[q.2.val].2 ∧
        (q.1 = es[q.2.val].1 ∨ q.1 = es[q.2.val].2) := by
  simp only [portCuts, mem_filter, mem_univ, true_and]
  change c q.1 ≠ c (exchangeAt es q.2 q.1) ↔ _
  by_cases h : q.2.val < es.length
  · rw [exchangeAt, List.getElem?_eq_getElem h]
    set e := es[q.2.val]
    change c q.1 ≠ c (Equiv.swap e.1 e.2 q.1) ↔
      ∃ _ : q.2.val < es.length, c e.1 ≠ c e.2 ∧ (q.1 = e.1 ∨ q.1 = e.2)
    by_cases h₁ : q.1 = e.1
    · rw [h₁, Equiv.swap_apply_left]
      simp [h]
    by_cases h₂ : q.1 = e.2
    · rw [h₂, Equiv.swap_apply_right]
      simp [h, ne_comm]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      simp [h₁, h₂]
  · rw [exchangeAt, List.getElem?_eq_none (by omega)]
    simp [h]

private theorem edgePorts_cut_card {n r : ℕ} (es : List (Fin n × Fin n))
    (hr : es.length ≤ r) (c : Fin n → Bool) :
    (portCuts (edgePorts (r := r) es) (liftColor c)).card = 2 * (es.filter (cuts c)).length := by
  let orig : Finset (Fin es.length) := univ.filter fun j => cuts c es[j.val] = true
  have hcard : orig.card = (es.filter (cuts c)).length := by
    have hmap : (List.finRange es.length).map (fun i => es[i.val]) = es := by
      rw [← List.ofFn_eq_map, List.ofFn_getElem]
    rw [← congrArg List.length (congrArg (List.filter (cuts c)) hmap)]
    exact (length_filter_map_eq_card (List.finRange _) (List.nodup_finRange _) List.mem_finRange
      (fun i => es[i.val]) (cuts c)).symm
  let f (e : Fin es.length × Bool) : Fin n × Fin r :=
    ((if e.2 then es[e.1.val].2 else es[e.1.val].1), e.1.castLE hr)
  have hmem (q : Fin n × Fin r) :
      q ∈ portCuts (edgePorts es) (liftColor c) ↔ ∃ e ∈ orig ×ˢ univ, f e = q := by
    rw [mem_edgePorts_cut]
    constructor
    · rintro ⟨h, hc, he | he⟩
      · refine ⟨(⟨q.2.val, h⟩, false), ?_, Prod.ext he.symm rfl⟩
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, bne_iff_ne.mpr hc⟩, mem_univ _⟩
      · refine ⟨(⟨q.2.val, h⟩, true), ?_, Prod.ext he.symm rfl⟩
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, bne_iff_ne.mpr hc⟩, mem_univ _⟩
    · rintro ⟨⟨i, b⟩, hi, rfl⟩
      have hc := bne_iff_ne.mp (mem_filter.mp (mem_product.mp hi).1).2
      exact ⟨i.isLt, hc, by cases b <;> simp [f]⟩
  have hi : Set.InjOn f (↑(orig ×ˢ (univ : Finset Bool))) := by
    rintro ⟨i, a⟩ hi ⟨j, b⟩ hj he
    have hij : i = j := Fin.ext (congrArg (fun q : Fin n × Fin r => q.2.val) he)
    subst j
    have hc := bne_iff_ne.mp (mem_filter.mp (mem_product.mp hi).1).2
    have hn : es[i.val].1 ≠ es[i.val].2 := fun h => hc (congrArg c h)
    have he₁ := congrArg Prod.fst he
    cases a <;> cases b
    · rfl
    · exact (hn he₁).elim
    · exact (hn he₁.symm).elim
    · rfl
  have he : (orig ×ˢ (univ : Finset Bool)).image f =
      portCuts (edgePorts (r := r) es) (liftColor c) := by
    ext q
    exact mem_image.trans (hmem q).symm
  rw [← he, card_image_of_injOn hi, card_product, hcard]
  simp [mul_comm]

private theorem edgePorts_cubic_decision {h : ℕ} (es : List (Fin (2 * h) × Fin (2 * h)))
    (T : ℕ) :
    minBisectionCubicDec (MetaMathlibExt.BitstringEncoding.bitEncode
      (cubicInstance (edgePorts (r := es.length + 4 * T + 3) es) (2 * T))) = true ↔
      ∃ c : Fin (2 * h) → Bool, (selected c).card = h ∧ (es.filter (cuts c)).length ≤ T := by
  classical
  have hr : es.length ≤ es.length + 4 * T + 3 := by omega
  rw [minBisectionCubicDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (cubicInstance_wellFormed _ (by omega) _),
    feasible_cubicInstance_iff_rounded _ (by omega)]
  simp only [edgePorts_cut_card es hr]
  constructor <;> rintro ⟨c, hc, hcut⟩ <;> exact ⟨c, hc, by omega⟩

/-! ### Encoding the cardinality and adjacency requirements of CLIQUE -/

-- The left and right groups have sizes n - k + 1 and k + 1. Each group must stay together
-- because of the repeated links to its anchor. Together they exceed half the vertices, so
-- they lie on opposite sides. The side of the left anchor has room for k original vertices.
private abbrev Blocks (n k : ℕ) := (Fin n) ⊕ ((Fin (n - k + 1)) ⊕ (Fin (k + 1)))

private def leftAnchor (n k : ℕ) : Blocks n k := .inr (.inl 0)

private def rightAnchor (n k : ℕ) : Blocks n k := .inr (.inr 0)

-- For a nonedge replace the direct link by two links to the right anchor. This retains
-- the cost for a separated pair and adds two precisely when both endpoints are selected.
private def pairLinks {n k : ℕ} (adj : Fin n → Fin n → Bool) (ij : Fin n × Fin n) :
    List (Blocks n k × Blocks n k) :=
  if ij.1 = ij.2 ∨ adj ij.1 ij.2 = true then [(.inl ij.1, .inl ij.2)]
  else [(.inl ij.1, rightAnchor n k), (.inl ij.2, rightAnchor n k)]

private def bound (n k : ℕ) := 2 * k * (n - k)

private def originalLinks {n k : ℕ} (adj : Fin n → Fin n → Bool) :
    List (Blocks n k × Blocks n k) :=
  ((List.finRange n).product (List.finRange n)).flatMap (pairLinks adj)

private def anchorLinks (n k : ℕ) : List (Blocks n k × Blocks n k) :=
  ((List.finRange (n - k + 1)).flatMap fun i =>
    List.replicate (bound n k + 1) (.inr (.inl i), leftAnchor n k)) ++
  ((List.finRange (k + 1)).flatMap fun i =>
    List.replicate (bound n k + 1) (.inr (.inr i), rightAnchor n k))

private def cliqueLinks {n k : ℕ} (adj : Fin n → Fin n → Bool) :
    List (Blocks n k × Blocks n k) :=
  originalLinks adj ++ anchorLinks n k

private theorem card_selected_sum {α β : Type} [Fintype α] [Fintype β] (c : α ⊕ β → Bool) :
    (selected c).card = (selected (c ∘ Sum.inl)).card + (selected (c ∘ Sum.inr)).card := by
  rw [← card_disjSum]
  congr 1
  ext v
  cases v <;> simp [selected]

private theorem selected_not {α : Type} [Fintype α] (c : α → Bool) :
    (selected (fun a => !c a)).card + (selected c).card = Fintype.card α := by
  rw [add_comm]
  have h := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => c a = true)
  simpa [selected] using h

private theorem cuts_not {α : Type} (c : α → Bool) :
    cuts (fun a => !c a) = cuts c := by
  funext e
  cases he₁ : c e.1 <;> cases he₂ : c e.2 <;> simp [cuts, he₁, he₂]

private theorem flatMap_sublist_of_mem {α β : Type} {l : List α} {a : α}
    (f : α → List β) (ha : a ∈ l) : (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.sublist_append_left _ _
    · exact (ih ha).trans (List.sublist_append_right _ _)

private theorem anchors_constant {n k : ℕ} {adj : Fin n → Fin n → Bool}
    {c : Blocks n k → Bool}
    (hcut : ((cliqueLinks (k := k) adj).filter (cuts c)).length ≤ bound n k) :
    (∀ i, c (.inr (.inl i)) = c (leftAnchor n k)) ∧
      (∀ i, c (.inr (.inr i)) = c (rightAnchor n k)) := by
  have force (u v : Blocks n k)
      (hsub : (List.replicate (bound n k + 1) (u, v)).Sublist (cliqueLinks adj)) :
      c u = c v := by
    by_contra h
    have hl := (hsub.filter (cuts c)).length_le
    have hb : cuts c (u, v) = true := bne_iff_ne.mpr h
    simp only [List.filter_replicate, hb, ↓reduceIte, List.length_replicate] at hl
    omega
  constructor
  · intro i
    apply force
    apply List.Sublist.trans (flatMap_sublist_of_mem _ (List.mem_finRange i))
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  · intro i
    apply force
    apply List.Sublist.trans (flatMap_sublist_of_mem _ (List.mem_finRange i))
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)

private theorem anchors_opposite {n k : ℕ} (hk : k ≤ n) (c : Blocks n k → Bool)
    (hcard : (selected c).card = n + 1)
    (hA : ∀ i, c (.inr (.inl i)) = c (leftAnchor n k))
    (hB : ∀ i, c (.inr (.inr i)) = c (rightAnchor n k)) :
    c (leftAnchor n k) ≠ c (rightAnchor n k) := by
  have hsum := card_selected_sum c
  rw [card_selected_sum (c ∘ Sum.inr), hcard] at hsum
  have ha : (c ∘ Sum.inr ∘ Sum.inl) = fun _ : Fin (n - k + 1) => c (leftAnchor n k) :=
    funext hA
  have hb : (c ∘ Sum.inr ∘ Sum.inr) = fun _ : Fin (k + 1) => c (rightAnchor n k) :=
    funext hB
  change n + 1 = _ + ((selected (c ∘ Sum.inr ∘ Sum.inl)).card +
    (selected (c ∘ Sum.inr ∘ Sum.inr)).card) at hsum
  rw [ha, hb] at hsum
  have hN : (selected (c ∘ Sum.inl)).card ≤ n := by
    simpa using card_le_univ (selected (c ∘ Sum.inl))
  intro he
  rw [← he] at hsum
  have t₁ : (selected (fun _ : Fin (n - k + 1) => true)).card = n - k + 1 := by
    simp [selected]
  have t₂ : (selected (fun _ : Fin (k + 1) => true)).card = k + 1 := by simp [selected]
  have f₁ : (selected (fun _ : Fin (n - k + 1) => false)).card = 0 := by simp [selected]
  have f₂ : (selected (fun _ : Fin (k + 1) => false)).card = 0 := by simp [selected]
  cases h : c (leftAnchor n k)
  · rw [h, f₁, f₂] at hsum
    omega
  · rw [h, t₁, t₂] at hsum
    omega

private theorem selected_originals {n k : ℕ} (hk : k ≤ n) (c : Blocks n k → Bool)
    (hA : ∀ i, c (.inr (.inl i)) = true) (hB : ∀ i, c (.inr (.inr i)) = false) :
    (selected c).card = n + 1 ↔ (selected (c ∘ Sum.inl)).card = k := by
  have ha : (c ∘ Sum.inr ∘ Sum.inl) = fun _ : Fin (n - k + 1) => true := funext hA
  have hb : (c ∘ Sum.inr ∘ Sum.inr) = fun _ : Fin (k + 1) => false := funext hB
  rw [card_selected_sum c, card_selected_sum (c ∘ Sum.inr)]
  change _ + ((selected (c ∘ Sum.inr ∘ Sum.inl)).card +
    (selected (c ∘ Sum.inr ∘ Sum.inr)).card) = _ ↔ _
  rw [ha, hb]
  have h₁ : (selected (fun _ : Fin (n - k + 1) => true)).card = n - k + 1 := by
    simp [selected]
  have h₂ : (selected (fun _ : Fin (k + 1) => false)).card = 0 := by simp [selected]
  rw [h₁, h₂]
  omega

private theorem card_cross_pairs {n : ℕ} (c : Fin n → Bool) :
    (univ.filter (fun e : Fin n × Fin n => cuts c e = true)).card =
      2 * (selected c).card * (n - (selected c).card) := by
  classical
  let A := selected c
  let B := selected (fun i => !c i)
  have hdis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    refine disjoint_left.mpr fun e he hf => ?_
    have ha := (mem_filter.mp (mem_product.mp he).1).2
    have hb := (mem_filter.mp (mem_product.mp hf).1).2
    change c e.1 = true at ha
    change (!c e.1) = true at hb
    simp [ha] at hb
  have he : univ.filter (fun e : Fin n × Fin n => cuts c e = true) =
      (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext e
    cases he₁ : c e.1 <;> cases he₂ : c e.2 <;> simp [A, B, selected, cuts, he₁, he₂]
  have hsum := selected_not c
  rw [Fintype.card_fin] at hsum
  have hb : B.card = n - A.card := by
    change B.card + A.card = n at hsum
    omega
  rw [he, card_union_of_disjoint hdis, card_product, card_product, hb]
  simp only [A, two_mul, add_mul, mul_comm (n - (selected c).card)]

private def defect {n : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → Bool)
    (e : Fin n × Fin n) : Bool :=
  (e.1 != e.2) && !adj e.1 e.2 && c e.1 && c e.2

private theorem pairLinks_cost {n k : ℕ} (adj : Fin n → Fin n → Bool) (c : Blocks n k → Bool)
    (hB : c (rightAnchor n k) = false) (e : Fin n × Fin n) :
    ((pairLinks adj e).filter (cuts c)).length =
      (if cuts (c ∘ Sum.inl) e then 1 else 0) + (if defect adj (c ∘ Sum.inl) e then 2 else 0) := by
  obtain ⟨i, j⟩ := e
  by_cases hn : i = j
  · subst j
    simp [pairLinks, cuts, defect]
  · cases hadj : adj i j <;> cases hi : c (.inl i) <;> cases hj : c (.inl j) <;>
      simp [pairLinks, cuts, defect, hn, hadj, hi, hj, hB]

private theorem originalLinks_cost {n k : ℕ} (adj : Fin n → Fin n → Bool) (c : Blocks n k → Bool)
    (hB : c (rightAnchor n k) = false) :
    ((originalLinks adj).filter (cuts c)).length =
      2 * (selected (c ∘ Sum.inl)).card * (n - (selected (c ∘ Sum.inl)).card) +
        2 * (univ.filter (fun e => defect adj (c ∘ Sum.inl) e = true)).card := by
  let l := (List.finRange n).product (List.finRange n)
  have hnd : l.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have hall (i : Fin n × Fin n) : i ∈ l :=
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  have hcount (f : Fin n × Fin n → Bool) :
      (l.filter f).length = (univ.filter fun e => f e = true).card := by
    simpa only [List.map_id, id_eq] using length_filter_map_eq_card l hnd hall id f
  have hlen (m : List (Fin n × Fin n)) :
      ((m.flatMap (pairLinks adj)).filter (cuts c)).length =
        (m.filter (cuts (c ∘ Sum.inl))).length +
          2 * (m.filter (defect adj (c ∘ Sum.inl))).length := by
    induction m with
    | nil => simp
    | cons e m ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, pairLinks_cost adj c hB, ih]
      cases he₁ : cuts (c ∘ Sum.inl) e <;> cases he₂ : defect adj (c ∘ Sum.inl) e <;>
        simp [he₁, he₂] <;> omega
  change ((l.flatMap (pairLinks adj)).filter (cuts c)).length = _
  rw [hlen, hcount, hcount, card_cross_pairs]

private theorem no_anchor_cost {n k : ℕ} (c : Blocks n k → Bool)
    (hA : ∀ i, c (.inr (.inl i)) = c (leftAnchor n k))
    (hB : ∀ i, c (.inr (.inr i)) = c (rightAnchor n k)) :
    (anchorLinks n k).filter (cuts c) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp he
    have hi' := List.eq_of_mem_replicate hi
    simp [hi', cuts, hA]
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp he
    have hi' := List.eq_of_mem_replicate hi
    simp [hi', cuts, hB]

open Cslib.Complexity.Karp in
private theorem cliqueLinks_correct {n k : ℕ} (hk : k ≤ n) (bits : List Bool) :
    (∃ c : Blocks n k → Bool, (selected c).card = n + 1 ∧
      ((cliqueLinks (k := k) (fun i j => adjBits n bits i j)).filter (cuts c)).length ≤ bound n k) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  let adj (i j : Fin n) := adjBits n bits i j
  have oriented (c : Blocks n k → Bool) (hb : c (rightAnchor n k) = false)
      (hn : (selected c).card = n + 1)
      (hcut : ((cliqueLinks adj).filter (cuts c)).length ≤ bound n k) :
      ∃ s, (toGraph n bits).IsNClique k s := by
    obtain ⟨hA, hB⟩ := anchors_constant hcut
    have ha : c (leftAnchor n k) = true := by
      have := anchors_opposite hk c hn hA hB
      rw [hb] at this
      exact Bool.eq_true_of_ne_false this
    have hsize := (selected_originals hk c (fun i => (hA i).trans ha)
      (fun i => (hB i).trans hb)).mp hn
    have hlen := originalLinks_cost adj c hb
    rw [hsize] at hlen
    have hz : (univ.filter (fun e => defect adj (c ∘ Sum.inl) e = true)).card = 0 := by
      simp only [cliqueLinks, List.filter_append, no_anchor_cost c hA hB,
        List.append_nil] at hcut
      unfold bound at hcut
      omega
    refine ⟨selected (c ∘ Sum.inl), ⟨?_, hsize⟩⟩
    intro i hi j hj hij
    have hi' := (mem_filter.mp (show i ∈ selected (c ∘ Sum.inl) from hi)).2
    have hj' := (mem_filter.mp (show j ∈ selected (c ∘ Sum.inl) from hj)).2
    refine ⟨hij, ?_⟩
    change adj i j = true
    by_contra! h
    have hm : (i, j) ∈ univ.filter (fun e => defect adj (c ∘ Sum.inl) e = true) := by
      simpa [defect, hij, h] using And.intro hi' hj'
    exact (card_pos.mpr ⟨_, hm⟩).ne' hz
  constructor
  · rintro ⟨c, hc, ht⟩
    cases h : c (rightAnchor n k)
    · exact oriented c h hc ht
    · apply oriented (fun a => !c a)
      · simp [h]
      · have hs := selected_not c
        rw [hc, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin] at hs
        omega
      · rwa [cuts_not]
  · rintro ⟨s, hs⟩
    let c : Blocks n k → Bool :=
      Sum.elim (fun i => decide (i ∈ s)) (Sum.elim (fun _ => true) (fun _ => false))
    have hA (i : Fin (n - k + 1)) : c (.inr (.inl i)) = c (leftAnchor n k) := rfl
    have hB (j : Fin (k + 1)) : c (.inr (.inr j)) = c (rightAnchor n k) := rfl
    have hS : selected (c ∘ Sum.inl) = s := by
      ext i
      simp [selected, c]
    refine ⟨c, (selected_originals hk c hA hB).mpr (hS.symm ▸ hs.card_eq), ?_⟩
    have hd : (univ.filter (fun e => defect adj (c ∘ Sum.inl) e = true)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨i, j⟩ he
      simp only [mem_filter, mem_univ, true_and, defect, Bool.and_eq_true,
        bne_iff_ne, Bool.not_eq_true', Function.comp_apply, c, Sum.elim_inl,
        decide_eq_true_eq] at he
      exact Bool.false_ne_true (he.1.1.2.symm.trans (hs.isClique he.1.2 he.2 he.1.1.1).2)
    have hlen := originalLinks_cost adj c (by rfl)
    simp only [hS, hs.card_eq, hd, card_empty, Nat.mul_zero, add_zero] at hlen
    rw [cliqueLinks, List.filter_append, no_anchor_cost c hA hB, List.append_nil]
    exact hlen.le

private def blockCode (n k : ℕ) (hk : k ≤ n) : Blocks n k ≃ Fin (2 * (n + 1)) :=
  ((Equiv.refl (Fin n)).sumCongr finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private def cliqueEdges (n k : ℕ) (hk : k ≤ n) (bits : List Bool) :
    List (Fin (2 * (n + 1)) × Fin (2 * (n + 1))) :=
  (cliqueLinks (fun i j : Fin n => Cslib.Complexity.Karp.adjBits n bits i j)).map
    (Prod.map (blockCode n k hk) (blockCode n k hk))

private theorem selected_comp_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (c : β → Bool) : (selected (c ∘ e)).card = (selected c).card := by
  rw [← card_map e.toEmbedding]
  congr 1
  ext a
  simp [selected, Function.comp_apply]

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding in
private theorem cliqueEdges_correct {n k : ℕ} (hk : k ≤ n) (bits : List Bool) :
    minBisectionCubicDec (bitEncode (cubicInstance
      (edgePorts (r := (cliqueEdges n k hk bits).length + 4 * bound n k + 3)
        (cliqueEdges n k hk bits)) (2 * bound n k))) = true ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [edgePorts_cubic_decision, ← cliqueLinks_correct hk bits]
  let e := blockCode n k hk
  have hr (c : Fin (2 * (n + 1)) → Bool) :
      (((cliqueEdges n k hk bits).filter (cuts c)).length ≤ bound n k) ↔
      (((cliqueLinks (k := k) (fun i j => adjBits n bits i j)).filter (cuts (c ∘ e))).length
        ≤ bound n k) := by
    simp only [cliqueEdges, List.filter_map, List.length_map]
    rfl
  constructor
  · rintro ⟨c, hs, hcut⟩
    exact ⟨c ∘ e, (selected_comp_equiv e c).trans hs, (hr c).mp hcut⟩
  · rintro ⟨c, hs, hcut⟩
    let c' := c ∘ e.symm
    have hc : c' ∘ e = c := by ext i; simp [c']
    exact ⟨c', (selected_comp_equiv e c').symm.trans (hc.symm ▸ hs),
      (hr c').mpr (hc.symm ▸ hcut)⟩

/-! ### Polynomial-time operations on the graph encodings -/

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

open PolyRaw (natAdd natMul natSub)

section RawArithmetic

variable {α : Type} [BitstringEncoding α]

private theorem raw_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp PolyRaw.natEq

private theorem raw_min {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => min (f a) (g a)) := by
  refine (((hf.pair hg).comp PolyRaw.natLt).ite hf hg).congr fun a => ?_
  by_cases h : f a < g a
  · simp [h, Nat.min_eq_left h.le]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_gt h)]

end RawArithmetic


private abbrev CliqueData := List Bool × (ℕ × List (ℕ × ℕ) × ℕ × ℕ)

-- Clamp the numerical fields so even arbitrary decoded inputs yield polynomially bounded
-- ranges. The original CLIQUE encoding supplies the length bound for the number of vertices.
private def order (d : CliqueData) := min d.2.1 d.1.length

private def quota (d : CliqueData) := min d.2.2.2.1 (order d)

private theorem raw_order : PolyRaw order :=
  raw_min (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.length)

private theorem raw_quota : PolyRaw quota :=
  raw_min (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))) raw_order

private theorem order_le_encoding (d : CliqueData) : order d ≤ (bitEncode d).length := by
  have hl := PolyRaw.length_le_encode_list d.1
  rw [PolyRaw.encode_prod d, List.length_append, length_delimit]
  exact (min_le_right _ d.1.length).trans (by omega)

private theorem quota_le_order (d : CliqueData) : quota d ≤ order d := min_le_right _ _

private def allowed (d : CliqueData) := bound (order d) (quota d)

private theorem raw_allowed : PolyRaw allowed :=
  natMul (natMul (PolyRaw.const 2) raw_quota) (natSub raw_order raw_quota)

private theorem allowed_le_encoding (d : CliqueData) :
    allowed d ≤ 2 * (bitEncode d).length ^ 2 := by
  unfold allowed bound
  rw [pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ((quota_le_order d).trans (order_le_encoding d)))
    ((Nat.sub_le _ _).trans (order_le_encoding d))

private def orderedPair (e : (ℕ × ℕ)) : (ℕ × ℕ) := if e.1 < e.2 then e else e.swap

private theorem raw_orderedPair : PolyRaw orderedPair :=
  (PolyRaw.natLt.ite PolyRaw.id (PolyRaw.snd.pair PolyRaw.fst)).congr
    (fun e => by simp [orderedPair, Prod.swap])

private theorem raw_edge_mem : PolyRaw (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2 ∈ p.1)) := by
  let marked (p : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) := if p.1.2 = p.2 then [true] else []
  have h₁ : PolyRaw (fun p : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (p.1.2.1 = p.2.1)) :=
    raw_eq (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)) (PolyRaw.snd.comp PolyRaw.fst)
  have h₂ : PolyRaw (fun p : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (p.1.2.2 = p.2.2)) :=
    raw_eq (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) (PolyRaw.snd.comp PolyRaw.snd)
  have hmark : PolyRaw marked :=
    ((h₁.boolOp Bool.and h₂).ite (PolyRaw.const [true]) PolyRaw.nil).congr (fun p => by
      simp [marked, Prod.ext_iff])
  have hm := PolyRaw.listFlatMap (h := fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.1)
    (f := fun p e => marked (p, e)) PolyRaw.fst hmark
  refine (((PolyRaw.const 0).pair (hm.comp PolyRaw.length)).comp PolyRaw.natLt).congr ?_
  rintro ⟨l, e⟩
  change decide (0 < (l.flatMap fun i => marked ((l, e), i)).length) = decide (e ∈ l)
  rw [decide_eq_decide]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.mem_cons, marked] at *
    by_cases h : e = a
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_nil, Nat.zero_add, false_or, ih]

private def dataAdj (d : CliqueData) (e : (ℕ × ℕ)) := decide (orderedPair e ∈ d.2.2.1)

private theorem raw_dataAdj :
    PolyRaw (fun p : CliqueData × (ℕ × ℕ) => dataAdj p.1 p.2) :=
  ((PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))).pair
    (PolyRaw.snd.comp raw_orderedPair)).comp raw_edge_mem

private def rawPairLinks (d : CliqueData) (e : (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if e.1 = e.2 ∨ dataAdj d e = true then [e]
  else [(e.1, order d + (order d - quota d + 1)),
    (e.2, order d + (order d - quota d + 1))]

private theorem poly_rawPairLinks :
    PolyRaw (fun p : CliqueData × (ℕ × ℕ) => rawPairLinks p.1 p.2) := by
  have hn := (PolyRaw.fst (β := (ℕ × ℕ))).comp raw_order
  have hk := (PolyRaw.fst (β := (ℕ × ℕ))).comp raw_quota
  have bi := natAdd hn (natAdd (natSub hn hk) (PolyRaw.const 1))
  have hfst : PolyRaw (fun p : CliqueData × (ℕ × ℕ) => p.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hsnd : PolyRaw (fun p : CliqueData × (ℕ × ℕ) => p.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  exact (((raw_eq hfst hsnd).boolOp Bool.or raw_dataAdj).ite
    (PolyRaw.singleton PolyRaw.snd)
    (PolyRaw.cons (hfst.pair bi) (PolyRaw.singleton (hsnd.pair bi)))).congr
      (fun p => by simp [rawPairLinks])

private theorem raw_product {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a).product (g a)) := by
  apply PolyRaw.listFlatMap hf
  exact PolyRaw.listMap (PolyRaw.fst.comp hg)
    ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)

private def rawOriginalLinks (d : CliqueData) : List (ℕ × ℕ) :=
  ((List.range (order d)).product (List.range (order d))).flatMap (rawPairLinks d)

private theorem poly_rawOriginalLinks : PolyRaw rawOriginalLinks := by
  have h := PolyRaw.range raw_order Polynomial.X (by simpa using order_le_encoding)
  exact PolyRaw.listFlatMap (raw_product h h) poly_rawPairLinks

private def anchorBlock (d : CliqueData) (offset count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).flatMap fun i => List.replicate (allowed d + 1) (offset + i, offset)

private theorem raw_anchorBlock {offset count : CliqueData → ℕ} (ho : PolyRaw offset)
    (hc : PolyRaw count) (hbound : ∀ d, count d ≤ (bitEncode d).length + 1) :
    PolyRaw (fun d => anchorBlock d (offset d) (count d)) := by
  have unroll := PolyRaw.range hc (Polynomial.X + 1) (by simpa using hbound)
  have steps :
      PolyRaw (fun p : CliqueData × ℕ => List.range (allowed p.1 + 1)) := by
    apply PolyRaw.range (PolyRaw.fst.comp (natAdd raw_allowed (PolyRaw.const 1)))
      (Polynomial.C 2 * Polynomial.X ^ 2 + 1)
    intro p
    have hl := allowed_le_encoding p.1
    have hb : (bitEncode p.1).length ≤ (bitEncode p).length := by
      rw [PolyRaw.encode_prod p, List.length_append, length_delimit]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right (hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))) _
  have slot := (natAdd (PolyRaw.fst.comp ho) PolyRaw.snd).pair (PolyRaw.fst.comp ho)
  have hrep := PolyRaw.listMap (f := fun p _ => (offset p.1 + p.2, offset p.1))
    steps (PolyRaw.fst.comp slot)
  apply PolyRaw.listFlatMap unroll
  exact hrep.congr fun p => by simp [List.map_const']

private def rawArcList (d : CliqueData) : List (ℕ × ℕ) :=
  rawOriginalLinks d ++ (anchorBlock d (order d) (order d - quota d + 1) ++
    anchorBlock d (order d + (order d - quota d + 1)) (quota d + 1))

private theorem poly_rawArcList : PolyRaw rawArcList := by
  have left := natAdd (natSub raw_order raw_quota) (PolyRaw.const 1)
  have leftBound (d : CliqueData) :
      order d - quota d + 1 ≤ (bitEncode d).length + 1 :=
    Nat.add_le_add_right ((Nat.sub_le _ _).trans (order_le_encoding d)) _
  have rightBound (d : CliqueData) : quota d + 1 ≤ (bitEncode d).length + 1 :=
    Nat.add_le_add_right ((quota_le_order d).trans (order_le_encoding d)) _
  exact poly_rawOriginalLinks.append ((raw_anchorBlock raw_order left leftBound).append
    (raw_anchorBlock (natAdd raw_order left) (natAdd raw_quota (PolyRaw.const 1)) rightBound))

open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem raw_headD {α : Type} [BitstringEncoding α] :
    PolyRaw (fun p : List α × α => p.1.headD p.2) := by
  refine ⟨fun x => if (firstFrame x).isEmpty then afterFrame x else firstFrame (firstFrame x),
    polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨l, d⟩
  simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit]
  cases l with
  | nil => rfl
  | cons a l =>
    have hn : (delimit (bitEncode a) ++ bitEncode l).isEmpty = false := by
      cases bitEncode a <;> rfl
    simp [PolyRaw.encode_cons, hn]

private theorem raw_getD {α : Type} [BitstringEncoding α] :
    PolyRaw (fun p : (List α × ℕ) × α => p.1.1[p.1.2]?.getD p.2) := by
  refine ((PolyRaw.fst.comp PolyRaw.dropTakeOne).pair PolyRaw.snd).comp raw_headD |>.congr ?_
  rintro ⟨⟨l, i⟩, d⟩
  simp [List.head?_take, List.head?_drop]

private def width (d : CliqueData) : ℕ := (rawArcList d).length + 4 * allowed d + 3

private theorem raw_width : PolyRaw width :=
  natAdd (natAdd (poly_rawArcList.comp PolyRaw.length)
    (natMul (PolyRaw.const 4) raw_allowed)) (PolyRaw.const 3)

private def copies (d : CliqueData) : ℕ := 2 * (order d + 1)

private theorem raw_copies : PolyRaw copies :=
  natMul (PolyRaw.const 2) (natAdd raw_order (PolyRaw.const 1))

private theorem raw_copyRange : PolyRaw (fun d => List.range (copies d)) := by
  apply PolyRaw.range raw_copies (Polynomial.C 2 * (Polynomial.X + 1))
  intro d
  simpa [copies] using order_le_encoding d

private theorem raw_widthRange (b : ℕ) : PolyRaw (fun d => List.range (width d + b)) := by
  obtain ⟨F, hF, hFe⟩ := poly_rawArcList
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hF
  apply PolyRaw.range (natAdd raw_width (PolyRaw.const b))
    (q + Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C (3 + b))
  intro d
  have hl := hq (bitEncode d)
  rw [hFe d] at hl
  have hs := (PolyRaw.length_le_encode_list (rawArcList d)).trans hl
  have hb := Nat.mul_le_mul_left 4 (allowed_le_encoding d)
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, width]
  omega

private abbrev NatVertex := (ℕ × ℕ × ℕ) × ℕ

private def label (r : ℕ) (v : NatVertex) : ℕ :=
  (v.1.1 * (2 * r) + v.1.2.1 * r + v.1.2.2) * (r + 1) + v.2

private theorem raw_label : PolyRaw (fun p : ℕ × NatVertex => label p.1 p.2) := by
  have ha : PolyRaw (fun p : ℕ × NatVertex => p.2.1.1) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hb : PolyRaw (fun p : ℕ × NatVertex => p.2.1.2.1) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hi : PolyRaw (fun p : ℕ × NatVertex => p.2.1.2.2) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))
  have hj : PolyRaw (fun p : ℕ × NatVertex => p.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have hbin := natAdd (natAdd (natMul ha (natMul (PolyRaw.const 2) PolyRaw.fst))
    (natMul hb PolyRaw.fst)) hi
  exact natAdd (natMul hbin (natAdd PolyRaw.fst (PolyRaw.const 1))) hj

private def rawCycles (d : CliqueData) : List (ℕ × ℕ) :=
  let r := width d
  let vs := ((List.range (copies d)).product ([0, 1].product (List.range r))).product
    (List.range (r + 1))
  vs.map fun v => (label r v, label r (v.1, (v.2 + 1) % (r + 1)))

private theorem poly_rawCycles : PolyRaw rawCycles := by
  have hr := (PolyRaw.fst (β := NatVertex)).comp raw_width
  have hv : PolyRaw (fun p : CliqueData × NatVertex => p.2) := PolyRaw.snd
  have hrow := hv.comp PolyRaw.fst
  have hpos := hv.comp PolyRaw.snd
  have hv' := hrow.pair (((natAdd hpos (PolyRaw.const 1)).pair
    (natAdd hr (PolyRaw.const 1))).comp BinaryNatArith.natMod_raw)
  exact PolyRaw.listMap
    (raw_product (raw_product raw_copyRange (raw_product (PolyRaw.const [0, 1])
      (raw_widthRange 0))) (raw_widthRange 1))
    (((hr.pair hv).comp raw_label).pair ((hr.pair hv').comp raw_label))

private def rawGrid (d : CliqueData) : List (ℕ × ℕ) :=
  let r := width d
  ((List.range (copies d)).product ((List.range r).product (List.range r))).map
    fun (a, i, j) => (label r ((a, 0, i), j), label r ((a, 1, j), i))

private theorem poly_rawGrid : PolyRaw rawGrid := by
  have hr := (PolyRaw.fst (β := ℕ × ℕ × ℕ)).comp raw_width
  have ha : PolyRaw (fun p : CliqueData × (ℕ × ℕ × ℕ) => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hi : PolyRaw (fun p : CliqueData × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hj : PolyRaw (fun p : CliqueData × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)
  have hL := (ha.pair ((PolyRaw.const 0).pair hi)).pair hj
  have hR := (ha.pair ((PolyRaw.const 1).pair hj)).pair hi
  exact PolyRaw.listMap
    (raw_product raw_copyRange (raw_product (raw_widthRange 0) (raw_widthRange 0)))
    (((hr.pair hL).comp raw_label).pair ((hr.pair hR).comp raw_label))

private def exchange (e : (ℕ × ℕ)) (a : ℕ) : ℕ :=
  if a = e.1 then e.2 else if a = e.2 then e.1 else a

private theorem raw_exchange : PolyRaw (fun p : (ℕ × ℕ) × ℕ => exchange p.1 p.2) := by
  have hL : PolyRaw (fun p : (ℕ × ℕ) × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hR : PolyRaw (fun p : (ℕ × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  exact ((raw_eq PolyRaw.snd hL).ite hR ((raw_eq PolyRaw.snd hR).ite hL PolyRaw.snd)).congr
    (fun p => by simp [exchange])

private def rawPorts (d : CliqueData) : List (ℕ × ℕ) :=
  let r := width d
  ((List.range (copies d)).product (List.range r)).map fun (a, i) =>
    let b := exchange ((rawArcList d)[i]?.getD (a, a)) a
    (label r ((a, 0, i), r), label r ((b, 1, i), r))

private theorem poly_rawPorts : PolyRaw rawPorts := by
  have hr := (PolyRaw.fst (β := (ℕ × ℕ))).comp raw_width
  have ha : PolyRaw (fun p : CliqueData × (ℕ × ℕ) => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hi : PolyRaw (fun p : CliqueData × (ℕ × ℕ) => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hl : PolyRaw (fun p : CliqueData × (ℕ × ℕ) => rawArcList p.1) :=
    PolyRaw.fst.comp poly_rawArcList
  have hb := ((((hl.pair hi).pair (ha.pair ha)).comp raw_getD).pair ha).comp raw_exchange
  have hL := (ha.pair ((PolyRaw.const 0).pair hi)).pair hr
  have hR := (hb.pair ((PolyRaw.const 1).pair hi)).pair hr
  exact PolyRaw.listMap (raw_product raw_copyRange (raw_widthRange 0))
    (((hr.pair hL).comp raw_label).pair ((hr.pair hR).comp raw_label))

private def rawTarget (d : CliqueData) : MinBisectionInstance :=
  (copies d * (2 * width d) * (width d + 1), rawCycles d ++ rawGrid d ++ rawPorts d, 2 * allowed d)

private theorem poly_rawTarget : PolyRaw rawTarget :=
  (natMul (natMul raw_copies (natMul (PolyRaw.const 2) raw_width))
    (natAdd raw_width (PolyRaw.const 1))).pair
    ((poly_rawCycles.append poly_rawGrid |>.append poly_rawPorts).pair
      (natMul (PolyRaw.const 2) raw_allowed))

/-! ### Agreement of the natural-number encoding with the finite graph construction -/

private theorem map_product {α β γ δ : Type} (f : α → γ) (g : β → δ)
    (l : List α) (m : List β) :
    (l.product m).map (Prod.map f g) = (l.map f).product (m.map g) := by
  simp only [List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    Prod.map_apply]

private def rawVertex {n r : ℕ} (v : Vertex (Fin n) r) : NatVertex :=
  ((v.1.1.val, (finTwoEquiv.symm v.1.2.1).val, v.1.2.2.val), v.2.val)

private theorem rawVertex_code {n r : ℕ} (v : Vertex (Fin n) r) :
    label r (rawVertex v) = (vertexCode n r v).val := by
  obtain ⟨⟨a, b, i⟩, j⟩ := v
  simp only [label, rawVertex, vertexCode, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, finProdFinEquiv_apply_val]
  ac_rfl

private theorem rawVertex_next {n r : ℕ} (v : Vertex (Fin n) r) :
    rawVertex (rowNext v) = ((rawVertex v).1, ((rawVertex v).2 + 1) % (r + 1)) := by
  simp [rawVertex, rowNext, finRotate_apply, Fin.val_add, Nat.add_mod_mod]

private theorem rawVertex_rowIndices (n r : ℕ) :
    (rowIndices n r).map rawVertex =
      ((List.range n).product ([0, 1].product (List.range r))).product (List.range (r + 1)) := by
  change ((rowIndices n r).map
    (Prod.map (Prod.map Fin.val (Prod.map (fun b => (finTwoEquiv.symm b).val)
      Fin.val)) Fin.val)) = _
  simp only [rowIndices, map_product, List.map_coe_finRange_eq_range]
  rfl

private def unfinEdge {n : ℕ} : (Fin n × Fin n) → (ℕ × ℕ) :=
  Prod.map Fin.val Fin.val

private theorem exchange_map {n : ℕ} (es : List (Fin n × Fin n)) (i : ℕ) (a : Fin n) :
    exchange ((es.map unfinEdge)[i]?.getD (a.val, a.val)) a.val = (exchangeAt es i a).val := by
  rw [List.getElem?_map]
  cases he : es[i]? with
  | none => simp [exchange, exchangeAt, he]
  | some e =>
    obtain ⟨u, v⟩ := e
    by_cases h : a = u
    · subst a
      simp [exchange, exchangeAt, he, unfinEdge]
    by_cases h' : a = v
    · subst a
      simp [exchange, exchangeAt, he, unfinEdge, Fin.val_inj, h]
    · simp [exchange, exchangeAt, he, unfinEdge, Fin.val_inj, h, h',
        Equiv.swap_apply_of_ne_of_ne h h']

private theorem rawTarget_eq (d : CliqueData) {n r : ℕ} (hn : copies d = n)
    (hr : width d = r) (es : List (Fin n × Fin n)) (he : rawArcList d = es.map unfinEdge) :
    rawTarget d = cubicInstance (edgePorts (r := r) es) (2 * allowed d) := by
  unfold rawTarget cubicInstance
  simp only [hn, hr, Prod.mk.injEq, true_and, and_true]
  unfold rawCycles rawGrid rawPorts cubicEdges
  simp only [hn, hr, he, List.map_append, List.map_map]
  refine congrArg₂ List.append (congrArg₂ List.append ?_ ?_) ?_
  · rw [← rawVertex_rowIndices n r, List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, encodedEdge, rawVertex_code]
    rw [← rawVertex_next, rawVertex_code]
  · have hRange : (gridIndices n r).map (Prod.map Fin.val (Prod.map Fin.val Fin.val)) =
        (List.range n).product ((List.range r).product (List.range r)) := by
      simp only [gridIndices, map_product, List.map_coe_finRange_eq_range]
    rw [← hRange, List.map_map]
    apply List.map_congr_left
    intro e _
    change (label r (rawVertex (gridLeft e)), label r (rawVertex (gridRight e))) = _
    simp [encodedEdge, rawVertex_code]
  · have hRange : (portIndices n r).map (Prod.map Fin.val Fin.val) =
        (List.range n).product (List.range r) := by
      simp only [portIndices, map_product, List.map_coe_finRange_eq_range]
    rw [← hRange, List.map_map]
    apply List.map_congr_left
    intro q _
    have hswap := exchange_map es q.2.val q.1
    change (label r ((q.1.val, 0, q.2.val), r),
      label r ((exchange ((es.map unfinEdge)[q.2.val]?.getD (q.1.val, q.1.val)) q.1.val,
        1, q.2.val), r)) = _
    rw [hswap]
    change (label r (rawVertex (port false q)),
      label r (rawVertex (port true (edgePorts es q)))) = _
    simp [encodedEdge, rawVertex_code]

private theorem blockCode_input {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (blockCode n k hk (.inl i)).val = i.val := by
  simp [blockCode, finSumFinEquiv_apply_left]

private theorem blockCode_left {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k + 1)) :
    (blockCode n k hk (.inr (.inl i))).val = n + i.val := by
  simp [blockCode, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]

private theorem blockCode_right {n k : ℕ} (hk : k ≤ n) (i : Fin (k + 1)) :
    (blockCode n k hk (.inr (.inr i))).val = n + (n - k + 1) + i.val := by
  simp [blockCode, finSumFinEquiv_apply_right, Nat.add_assoc]

open Cslib.Complexity.Karp in
private theorem rawArcList_eq (d : CliqueData) {n k : ℕ} (hk : k ≤ n) (bits : List Bool)
    (hn : order d = n) (hquota : quota d = k)
    (hadj : ∀ i j : Fin n, i ≠ j → dataAdj d (i.val, j.val) = adjBits n bits i j) :
    rawArcList d = (cliqueEdges n k hk bits).map unfinEdge := by
  let e := blockCode n k hk
  let f : Blocks n k × Blocks n k → (ℕ × ℕ) :=
    fun p => ((e p.1).val, (e p.2).val)
  rw [cliqueEdges, List.map_map]
  change rawArcList d = (cliqueLinks (fun i j => adjBits n bits i j)).map f
  have hA : allowed d = bound n k := by simp [allowed, hn, hquota]
  have hleft (i : Fin (n - k + 1)) : (e (.inr (.inl i))).val = n + i.val :=
    blockCode_left hk i
  have hright (i : Fin (k + 1)) : (e (.inr (.inr i))).val = n + (n - k + 1) + i.val :=
    blockCode_right hk i
  unfold rawArcList rawOriginalLinks cliqueLinks originalLinks anchorBlock anchorLinks
  simp only [List.map_append, List.map_flatMap, hn, hquota, hA]
  refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_)
  · rw [← List.map_coe_finRange_eq_range, ← map_product, List.flatMap_map]
    apply List.flatMap_congr
    intro ij _
    obtain ⟨i, j⟩ := ij
    by_cases h : i = j
    · subst j
      simp [rawPairLinks, pairLinks, f, e, blockCode_input]
    · have huv : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp only [Prod.map_apply, rawPairLinks, pairLinks,
        huv, h, false_or, hadj i j h, hn, hquota]
      split <;> simp [f, e, blockCode_input, rightAnchor, blockCode_right]
  · rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simp [f, hleft, leftAnchor]
  · rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simp [f, hright, rightAnchor]

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (cliqueToDensest edgesOfBits mem_edges)

private theorem dataAdj_of_encoding {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (i j : Fin n) (hij : i ≠ j) :
    dataAdj (encodeKG k n bits,
      (n, edgesOfBits n bits, k, k.choose 2))
      (i.val, j.val) = adjBits n bits i j := by
  rw [Bool.eq_iff_iff]
  by_cases h : i.val < j.val
  · simpa [dataAdj, orderedPair, h] using mem_edges hb h j.isLt
  · have hj : j.val < i.val := by
      have : i.val ≠ j.val := fun he => hij (Fin.ext he)
      omega
    rw [adjBits_comm]
    simpa [dataAdj, orderedPair, h, Prod.swap] using mem_edges hb hj i.isLt

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- Reuse the CLIQUE edge-list conversion and retain the input for its length bound.
private def prepare (x : List Bool) : List Bool :=
  delimit (bitEncode x) ++ cliqueToDensest x

private theorem poly_prepare : IsPolyTime prepare := polyPack polyEncode isPolyTime_cliqueToDensest

private def emitTarget (d : CliqueData) : List Bool :=
  if order d < d.2.2.2.1 then [] else bitEncode (rawTarget d)

private theorem raw_emitTarget : PolyRaw emitTarget := by
  have hk : PolyRaw (fun d : CliqueData => d.2.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  obtain ⟨f, hf, he⟩ := poly_rawTarget
  have fout : PolyRaw (fun d => bitEncode (rawTarget d)) :=
    ⟨fun x => bitEncode (f x), hf.comp polyEncode, fun x => congrArg bitEncode (he x)⟩
  exact (((raw_order.pair hk).comp PolyRaw.natLt).ite PolyRaw.nil fout).congr
    (fun d => by simp [emitTarget])

private def convertClique (x : List Bool) : List Bool :=
  (bitDecode (α := CliqueData) (prepare x)).elim [] emitTarget

private theorem poly_convertClique : IsPolyTime convertClique := by
  have hcE := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hdE := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hc := polyCanonical_prod (polyCanonical_list polyCanonical_bool)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hcE) hcE))
  have hd := polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hdE) hdE))
  exact poly_prepare.comp (PolyRaw.decodeElim hc hd raw_emitTarget [])

private theorem convertClique_correct (n k : ℕ) (bits : List Bool)
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = minBisectionCubicDec (convertClique (encodeKG k n bits)) := by
  let d : CliqueData := (encodeKG k n bits, (n, edgesOfBits n bits, k, k.choose 2))
  have hd : prepare (encodeKG k n bits) = bitEncode d := by
    rw [prepare, cliqueToDensest, decodeKG_encodeKG]
    simp only [hb, ↓reduceIte]
    rfl
  have hn : order d = n := by
    apply min_eq_left
    simp [d, encodeKG]
    omega
  change cliqueDec _ = minBisectionCubicDec ((bitDecode (α := CliqueData) _).elim [] emitTarget)
  rw [hd, bitDecode_bitEncode]
  change cliqueDec _ = minBisectionCubicDec (emitTarget d)
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  unfold emitTarget
  rw [hn]
  change _ ↔ minBisectionCubicDec (if n < k then [] else bitEncode (rawTarget d)) = true
  by_cases hk : k ≤ n
  · have hq : quota d = k := by change min k (order d) = k; rw [hn, min_eq_left hk]
    have he := rawArcList_eq d hk bits hn hq (dataAdj_of_encoding hb)
    have hK : allowed d = bound n k := by simp [allowed, hn, hq]
    have hW : width d = (cliqueEdges n k hk bits).length + 4 * bound n k + 3 := by
      simp [width, he, hK]
    have hN : copies d = 2 * (n + 1) := by simp [copies, hn]
    rw [ite_eq_right (Nat.not_lt.mpr hk), rawTarget_eq d hN hW _ he, hK]
    exact (cliqueEdges_correct hk bits).symm
  · have hno : minBisectionCubicDec [] = false := rfl
    rw [ite_eq_left (Nat.lt_of_not_ge hk), hno]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨s, hs⟩
    exact hk (by simpa [hs.card_eq] using card_le_univ s)

/-- **SAT reduces to MINIMUM BISECTION on 3-regular graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bui, Chaudhuri, Leighton and Sipser (1987), as recorded by
Lichev and Mitsche (2023); Garey and Johnson (1979), [ND17]. -/
public theorem satDec_polyManyOneRed_minBisectionCubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minBisectionCubicDec := by
  refine ⟨convertClique ∘ reduceClique, isPolyTime_reduceClique.comp poly_convertClique,
    fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convertClique_correct 0 1 [] rfl
  | some φ => exact convertClique_correct _ _ _ (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.MinBisectionCubic
