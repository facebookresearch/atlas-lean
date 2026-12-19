/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingDefs
public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction

import Batteries.Data.List.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-dimensional matching to exact 4-bin packing

Internal Stage 2 combinatorial reduction from 3-dimensional matching
(`ThreeDimensionalMatching.ThreeDimensionalMatchingFeasible`) to exact 4-bin packing
(`ExactFourBin`), with item-list length, positivity, sum, and feasibility equivalence.

This reduction is adapted from the 3-DIMENSIONAL MATCHING to 4-PARTITION transformation in
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), Section 4.2 (not read;
unverified). The construction here uses mixed-radix bases `(9, 4q, 4q, 4q)` with type weights
`1, 4, 16, 64`, extra dummy items for coordinates occurring `2` or `3` times controlled by the
`cut` parameter, and exact bins of `4` items with no size window; these details are not compared
here with the book's construction. The feasibility equivalence `threeDM_iff_exactFourBin` is
proved for well-formed instances with `1 ≤ q` in which every value `i < q` occurs exactly `2`
times (if `i < cut`) or `3` times (otherwise) in each of the three coordinates.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
namespace Internal

open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
  (ThreeDimensionalMatchingFeasible)
open MetaMathlibExt.Complexity.NPComplete

-- Stage 2: 3-dimensional matching to exact 4-bin packing.

-- A 3-dimensional matching of size `q` inside a list `ts` of triples on `{0, …, q - 1}^3`: a
-- subset `M` of `q` triple indices covering every coordinate in each of the three components.
private def ThreeDM (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ M : Finset (Fin ts.length),
    M.card = q ∧
    (∀ i : Fin q, ∃ r ∈ M, (ts.get r).1 = i.1) ∧
    (∀ j : Fin q, ∃ r ∈ M, (ts.get r).2.1 = j.1) ∧
    (∀ k : Fin q, ∃ r ∈ M, (ts.get r).2.2 = k.1)

-- Mixed-radix item value with bases `(9, 4q, 4q, 4q, -)`.
def binVal (q d4 d3 d2 d1 d0 : ℕ) : ℕ :=
  let R := 4 * q
  d4 * (9 * R ^ 3) + d3 * (9 * R ^ 2) + d2 * (9 * R) + d1 * 9 + d0

-- Target bin sum `B = binVal q 85 (q - 1) (q - 1) (q - 1) 5`.
def binTarget (q : ℕ) : ℕ :=
  binVal q 85 (q - 1) (q - 1) (q - 1) 5

-- The `X`-items for `i = 0, …, q - 1`: one real (`d0 = 2`) and `1` or `2` dummies (`d0 = 1`),
-- according to `i < cut`.
def xItems (q cut : ℕ) : List ℕ :=
  (List.range q).flatMap fun i =>
    if i < cut then
      [binVal q 1 0 0 (q - 1 - i) 2, binVal q 1 0 0 (q - 1 - i) 1]
    else
      [binVal q 1 0 0 (q - 1 - i) 2, binVal q 1 0 0 (q - 1 - i) 1,
        binVal q 1 0 0 (q - 1 - i) 1]

-- The `Y`-items for `j = 0, …, q - 1`: one real (`d0 = 2`) and `1` or `2` dummies (`d0 = 1`).
def yItems (q cut : ℕ) : List ℕ :=
  (List.range q).flatMap fun j =>
    if j < cut then
      [binVal q 4 0 (q - 1 - j) 0 2, binVal q 4 0 (q - 1 - j) 0 1]
    else
      [binVal q 4 0 (q - 1 - j) 0 2, binVal q 4 0 (q - 1 - j) 0 1,
        binVal q 4 0 (q - 1 - j) 0 1]

-- The `Z`-items for `k = 0, …, q - 1`: one real (`d0 = 0`) and `1` or `2` dummies (`d0 = 2`).
def zItems (q cut : ℕ) : List ℕ :=
  (List.range q).flatMap fun k =>
    if k < cut then
      [binVal q 16 (q - 1 - k) 0 0 0, binVal q 16 (q - 1 - k) 0 0 2]
    else
      [binVal q 16 (q - 1 - k) 0 0 0, binVal q 16 (q - 1 - k) 0 0 2,
        binVal q 16 (q - 1 - k) 0 0 2]

-- The triple items for `ts`.
def tItems (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) : List ℕ :=
  ts.map fun t => binVal q 64 t.2.2 t.2.1 t.1 1

-- All items of the exact 4-bin packing instance (length `4 * ts.length` when `cut ≤ q` and
-- `ts.length = 3 * q - cut`, see `fourBinItems_length_and_pos`).
def fourBinItems (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ)) : List ℕ :=
  xItems q cut ++ yItems q cut ++ zItems q cut ++ tItems q ts

private theorem binVal_pos (q d4 d3 d2 d1 d0 : ℕ) (hq : 1 ≤ q) (h4 : 1 ≤ d4) :
    1 ≤ binVal q d4 d3 d2 d1 d0 := by
  unfold binVal
  have hR : 1 ≤ 4 * q := by omega
  have hR3 : 1 ≤ (4 * q) ^ 3 := Nat.one_le_pow 3 (4 * q) hR
  nlinarith

private theorem binVal_add (q a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : ℕ) :
    binVal q a4 a3 a2 a1 a0 + binVal q b4 b3 b2 b1 b0 =
      binVal q (a4 + b4) (a3 + b3) (a2 + b2) (a1 + b1) (a0 + b0) := by
  unfold binVal; ring

private theorem binVal_inj_digits {q : ℕ} (hq : 1 ≤ q)
    {s4 s3 s2 s1 s0 t4 t3 t2 t1 t0 : ℕ}
    (hs0 : s0 < 9) (ht0 : t0 < 9)
    (hs1 : s1 < 4 * q) (ht1 : t1 < 4 * q)
    (hs2 : s2 < 4 * q) (ht2 : t2 < 4 * q)
    (hs3 : s3 < 4 * q) (ht3 : t3 < 4 * q)
    (heq : binVal q s4 s3 s2 s1 s0 = binVal q t4 t3 t2 t1 t0) :
    s4 = t4 ∧ s3 = t3 ∧ s2 = t2 ∧ s1 = t1 ∧ s0 = t0 := by
  set R := 4 * q
  have hR : 0 < R := by omega
  have hmul : ∀ (A B c d : ℕ) (m : ℕ), c < m → d < m → A * m + c = B * m + d → A = B ∧ c = d := by
    intro A B c d m hc hd h
    have hmod : (A * m + c) % m = (B * m + d) % m := congrArg (· % m) h
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at hmod
    refine ⟨?_, hmod⟩
    subst hmod
    have hmpos : 0 < m := by omega
    exact Nat.eq_of_mul_eq_mul_right hmpos (by omega)
  have h0 : (s4 * R ^ 3 + s3 * R ^ 2 + s2 * R + s1) * 9 + s0 =
      (t4 * R ^ 3 + t3 * R ^ 2 + t2 * R + t1) * 9 + t0 := by
    have hl : binVal q s4 s3 s2 s1 s0 = (s4 * R ^ 3 + s3 * R ^ 2 + s2 * R + s1) * 9 + s0 := by
      unfold binVal; dsimp only [R]; ring
    have hr : binVal q t4 t3 t2 t1 t0 = (t4 * R ^ 3 + t3 * R ^ 2 + t2 * R + t1) * 9 + t0 := by
      unfold binVal; dsimp only [R]; ring
    rw [← hl, ← hr]; exact heq
  obtain ⟨h1, e0⟩ := hmul _ _ _ _ 9 hs0 ht0 h0
  have h1' : (s4 * R ^ 2 + s3 * R + s2) * R + s1 =
      (t4 * R ^ 2 + t3 * R + t2) * R + t1 := by
    have hl : s4 * R ^ 3 + s3 * R ^ 2 + s2 * R + s1 = (s4 * R ^ 2 + s3 * R + s2) * R + s1 := by ring
    have hr : t4 * R ^ 3 + t3 * R ^ 2 + t2 * R + t1 = (t4 * R ^ 2 + t3 * R + t2) * R + t1 := by ring
    rw [← hl, ← hr]; exact h1
  obtain ⟨h2, e1⟩ := hmul _ _ _ _ R hs1 ht1 h1'
  have h2' : (s4 * R + s3) * R + s2 = (t4 * R + t3) * R + t2 := by
    have hl : s4 * R ^ 2 + s3 * R + s2 = (s4 * R + s3) * R + s2 := by ring
    have hr : t4 * R ^ 2 + t3 * R + t2 = (t4 * R + t3) * R + t2 := by ring
    rw [← hl, ← hr]; exact h2
  obtain ⟨h3, e2⟩ := hmul _ _ _ _ R hs2 ht2 h2'
  obtain ⟨e4, e3⟩ := hmul _ _ _ _ R hs3 ht3 h3
  exact ⟨e4, e3, e2, e1, e0⟩

private theorem type_sum_eq_85 {a b c d : ℕ}
    (ha : a = 1 ∨ a = 4 ∨ a = 16 ∨ a = 64)
    (hb : b = 1 ∨ b = 4 ∨ b = 16 ∨ b = 64)
    (hc : c = 1 ∨ c = 4 ∨ c = 16 ∨ c = 64)
    (hd : d = 1 ∨ d = 4 ∨ d = 16 ∨ d = 64)
    (hsum : a + b + c + d = 85) :
    (1 ∈ [a, b, c, d]) ∧ (4 ∈ [a, b, c, d]) ∧ (16 ∈ [a, b, c, d]) ∧ (64 ∈ [a, b, c, d]) := by
  rcases ha with rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl <;>
  rcases hd with rfl | rfl | rfl | rfl <;>
  first | omega | decide

-- Tag identifying the role of an item in `fourBinItems`.
private inductive ItemTag
  | X (i : ℕ) (real : Bool)
  | Y (j : ℕ) (real : Bool)
  | Z (k : ℕ) (real : Bool)
  | T (r : ℕ) (x y z : ℕ)
  deriving DecidableEq

private def itemTagVal (q : ℕ) : ItemTag → ℕ
  | .X i true => binVal q 1 0 0 (q - 1 - i) 2
  | .X i false => binVal q 1 0 0 (q - 1 - i) 1
  | .Y j true => binVal q 4 0 (q - 1 - j) 0 2
  | .Y j false => binVal q 4 0 (q - 1 - j) 0 1
  | .Z k true => binVal q 16 (q - 1 - k) 0 0 0
  | .Z k false => binVal q 16 (q - 1 - k) 0 0 2
  | .T _ x y z => binVal q 64 z y x 1

private def itemTagD4 : ItemTag → ℕ
  | .X _ _ => 1
  | .Y _ _ => 4
  | .Z _ _ => 16
  | .T _ _ _ _ => 64

private def itemTagD3 (q : ℕ) : ItemTag → ℕ
  | .Z k _ => q - 1 - k
  | .T _ _ _ z => z
  | _ => 0

private def itemTagD2 (q : ℕ) : ItemTag → ℕ
  | .Y j _ => q - 1 - j
  | .T _ _ y _ => y
  | _ => 0

private def itemTagD1 (q : ℕ) : ItemTag → ℕ
  | .X i _ => q - 1 - i
  | .T _ x _ _ => x
  | _ => 0

private def itemTagD0 : ItemTag → ℕ
  | .X _ true => 2
  | .X _ false => 1
  | .Y _ true => 2
  | .Y _ false => 1
  | .Z _ true => 0
  | .Z _ false => 2
  | .T _ _ _ _ => 1

private theorem itemTagVal_eq (q : ℕ) (g : ItemTag) :
    itemTagVal q g = binVal q (itemTagD4 g) (itemTagD3 q g) (itemTagD2 q g) (itemTagD1 q g)
      (itemTagD0 g) := by
  cases g with
  | X i b => cases b <;> rfl
  | Y j b => cases b <;> rfl
  | Z k b => cases b <;> rfl
  | T r x y z => rfl

private def xTags (q cut : ℕ) : List ItemTag :=
  (List.range q).flatMap fun i =>
    if i < cut then [.X i true, .X i false] else [.X i true, .X i false, .X i false]

private def yTags (q cut : ℕ) : List ItemTag :=
  (List.range q).flatMap fun j =>
    if j < cut then [.Y j true, .Y j false] else [.Y j true, .Y j false, .Y j false]

private def zTags (q cut : ℕ) : List ItemTag :=
  (List.range q).flatMap fun k =>
    if k < cut then [.Z k true, .Z k false] else [.Z k true, .Z k false, .Z k false]

private def tTags (ts : List (ℕ × ℕ × ℕ)) : List ItemTag :=
  (List.range ts.length).map fun r =>
    let t := ts.getD r (0, 0, 0)
    .T r t.1 t.2.1 t.2.2

private def allTags (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ)) : List ItemTag :=
  xTags q cut ++ yTags q cut ++ zTags q cut ++ tTags ts

private theorem map_itemTagVal_allTags (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    (allTags q cut ts).map (itemTagVal q) = fourBinItems q cut ts := by
  have hx : (xTags q cut).map (itemTagVal q) = xItems q cut := by
    simp only [xTags, xItems, List.map_flatMap]
    congr 1; funext i; split_ifs <;> rfl
  have hy : (yTags q cut).map (itemTagVal q) = yItems q cut := by
    simp only [yTags, yItems, List.map_flatMap]
    congr 1; funext j; split_ifs <;> rfl
  have hz : (zTags q cut).map (itemTagVal q) = zItems q cut := by
    simp only [zTags, zItems, List.map_flatMap]
    congr 1; funext k; split_ifs <;> rfl
  have ht : (tTags ts).map (itemTagVal q) = tItems q ts := by
    simp only [tTags, tItems, List.map_map]
    refine List.ext_getElem (by simp) fun r hr1 hr2 => ?_
    simp only [List.length_map, List.length_range] at hr1
    simp only [List.getElem_map, List.getElem_range, Function.comp_def,
      List.getD_eq_getElem _ _ hr1, itemTagVal]
  simp [allTags, fourBinItems, hx, hy, hz, ht]

private theorem length_xyz_tags (q cut : ℕ) (hcut : cut ≤ q) :
    (xTags q cut).length = 3 * q - cut ∧
    (yTags q cut).length = 3 * q - cut ∧
    (zTags q cut).length = 3 * q - cut := by
  have hgen' : ∀ (f2 f3 : ℕ → List ItemTag), (∀ i, (f2 i).length = 2) → (∀ i, (f3 i).length = 3) →
      ∀ n, ((List.range n).flatMap fun i => if i < cut then f2 i else f3 i).length =
        3 * n - min n cut := by
    intro f2 f3 h2 h3 n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
      split_ifs with h
      · rw [h2 n]; omega
      · rw [h3 n]; omega
  have hmin : min q cut = cut := Nat.min_eq_right hcut
  exact ⟨by simpa [xTags, hmin] using hgen' _ _ (fun _ => rfl) (fun _ => rfl) q,
    by simpa [yTags, hmin] using hgen' _ _ (fun _ => rfl) (fun _ => rfl) q,
    by simpa [zTags, hmin] using hgen' _ _ (fun _ => rfl) (fun _ => rfl) q⟩

theorem fourBinItems_length_and_pos (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hq : 1 ≤ q) (hcut : cut ≤ q) (hp : ts.length = 3 * q - cut) :
    (fourBinItems q cut ts).length = 4 * ts.length ∧
    ∀ a ∈ fourBinItems q cut ts, 1 ≤ a := by
  have hxyz := length_xyz_tags q cut hcut
  rw [← map_itemTagVal_allTags]
  refine ⟨?_, ?_⟩
  · simp only [List.length_map, allTags, List.length_append, hxyz.1, hxyz.2.1, hxyz.2.2, tTags,
      List.length_range, hp]; ring
  · intro a ha
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 ha
    rw [itemTagVal_eq]
    apply binVal_pos q _ _ _ _ _ hq
    cases g <;> simp [itemTagD4]

theorem fourBinItems_sum (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hq : 1 ≤ q) (hcut : cut ≤ q) (hp : ts.length = 3 * q - cut)
    (hxb : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hmx : ∀ i < q, (ts.filter (fun t => decide (t.1 = i))).length = if i < cut then 2 else 3)
    (hmy : ∀ j < q, (ts.filter (fun t => decide (t.2.1 = j))).length = if j < cut then 2 else 3)
    (hmz : ∀ k < q, (ts.filter (fun t => decide (t.2.2 = k))).length = if k < cut then 2 else 3) :
    (fourBinItems q cut ts).sum = ts.length * binTarget q := by
  -- Express sum componentwise via `itemTagD4 .. itemTagD0`.
  set R := 4 * q
  have hsum_map : ∀ l : List ItemTag,
      (l.map (itemTagVal q)).sum =
        (l.map itemTagD4).sum * (9 * R ^ 3) + (l.map (itemTagD3 q)).sum * (9 * R ^ 2) +
        (l.map (itemTagD2 q)).sum * (9 * R) + (l.map (itemTagD1 q)).sum * 9 +
        (l.map itemTagD0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, ih, itemTagVal_eq, binVal, R]
      ring
  rw [← map_itemTagVal_allTags, hsum_map]
  -- Sum of `ts.map f` equals `∑ i ∈ range q, mult(i) * i`.
  have hsum_coord : ∀ (coord : ℕ × ℕ × ℕ → ℕ),
      (∀ t ∈ ts, coord t < q) →
      (∀ i < q, (ts.filter (fun t => decide (coord t = i))).length = if i < cut then 2 else 3) →
      (ts.map coord).sum + ((List.range q).map fun i =>
          (if i < cut then 2 else 3) * (q - 1 - i)).sum = ts.length * (q - 1) := by
    intro coord hlt hcnt
    have hsplit : (ts.map coord).sum =
        ((List.range q).map fun i =>
          (ts.filter (fun t => decide (coord t = i))).length * i).sum := by
      have aux : ∀ l : List (ℕ × ℕ × ℕ), (∀ t ∈ l, coord t < q) →
          (l.map coord).sum =
            ((List.range q).map fun i =>
              (l.filter (fun t => decide (coord t = i))).length * i).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons t l ih =>
          intro hlt'
          have ht : coord t < q := hlt' t (List.mem_cons_self ..)
          have hl := ih fun x hx => hlt' x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, List.sum_cons, hl]
          have hstep : ∀ m,
              ((List.range m).map fun i =>
                ((t :: l).filter (fun s => decide (coord s = i))).length * i).sum =
              (if coord t < m then coord t else 0) +
                ((List.range m).map fun i =>
                  (l.filter (fun s => decide (coord s = i))).length * i).sum := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, ihm, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, List.filter_cons]
              by_cases heq : coord t = m
              · simp [heq]; ring
              · have hne : decide (coord t = m) = false := decide_eq_false heq
                have hlt_iff : (coord t < m + 1) ↔ (coord t < m) := by omega
                simp [hne, hlt_iff]; ring
          rw [hstep q]; simp only [ht, ↓reduceIte]
      exact aux ts hlt
    rw [hsplit]
    have hmap_eq : ((List.range q).map fun i =>
        (ts.filter (fun t => decide (coord t = i))).length * i) =
        ((List.range q).map fun i => (if i < cut then 2 else 3) * i) :=
      List.map_congr_left fun i hi => by rw [hcnt i (List.mem_range.1 hi)]
    rw [hmap_eq]
    have hcomb : ∀ n, n ≤ q →
        ((List.range n).map fun i => (if i < cut then 2 else 3) * i).sum +
        ((List.range n).map fun i => (if i < cut then 2 else 3) * (q - 1 - i)).sum =
        ((List.range n).map fun i => if i < cut then 2 else 3).sum * (q - 1) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Nat.add_mul, ← ih (by omega)]
        have hsub : n + (q - 1 - n) = q - 1 := by omega
        split_ifs <;> omega
    rw [hcomb q le_rfl]
    have hsum_mult : ((List.range q).map fun i => if i < cut then 2 else 3).sum = 3 * q - cut := by
      have aux : ∀ n, ((List.range n).map fun i => if i < cut then 2 else 3).sum =
          3 * n - min n cut := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih]
          split_ifs <;> omega
      rw [aux q, Nat.min_eq_right hcut]
    rw [hsum_mult, hp]
  have hxyz := length_xyz_tags q cut hcut
  have hconst_map : ∀ (l : List ItemTag) (f : ItemTag → ℕ) (c : ℕ),
      (∀ g ∈ l, f g = c) → (l.map f).sum = c * l.length := fun l f c hf => by
    have : l.map f = List.replicate l.length c :=
      List.eq_replicate_iff.2 ⟨by simp, fun y hy => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy; exact hf g hg⟩
    rw [this, List.sum_replicate, smul_eq_mul, mul_comm]
  have hxyz_mem : ∀ (mk : ℕ → Bool → ItemTag) (g : ItemTag),
      g ∈ ((List.range q).flatMap fun i =>
        if i < cut then [mk i true, mk i false] else [mk i true, mk i false, mk i false]) →
      ∃ i b, g = mk i b := fun mk g hg => by
    simp only [List.mem_flatMap] at hg; obtain ⟨i, _, hg⟩ := hg
    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;> exact ⟨i, _, rfl⟩
  have hD4 : ((allTags q cut ts).map itemTagD4).sum = 85 * ts.length := by
    have h1 := hconst_map (xTags q cut) itemTagD4 1 fun g hg => by
      obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.X g hg; rfl
    have h2 := hconst_map (yTags q cut) itemTagD4 4 fun g hg => by
      obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.Y g hg; rfl
    have h3 := hconst_map (zTags q cut) itemTagD4 16 fun g hg => by
      obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.Z g hg; rfl
    have h4 : ((tTags ts).map itemTagD4).sum = 64 * ts.length := by
      have := hconst_map (tTags ts) itemTagD4 64 fun g hg => by
        simp only [tTags, List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; rfl
      simpa [tTags] using this
    simp only [allTags, List.map_append, List.sum_append, h1, h2, h3, h4,
      hxyz.1, hxyz.2.1, hxyz.2.2, ← hp]
    ring
  have hD1 : ((allTags q cut ts).map (itemTagD1 q)).sum = ts.length * (q - 1) := by
    have hx : ((xTags q cut).map (itemTagD1 q)).sum =
        ((List.range q).map fun i => (if i < cut then 2 else 3) * (q - 1 - i)).sum := by
      rw [xTags, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      congr 1; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_def]; split_ifs <;> simp [itemTagD1] <;> ring
    have hy : ((yTags q cut).map (itemTagD1 q)).sum = 0 := by
      simpa using hconst_map (yTags q cut) (itemTagD1 q) 0 fun g hg => by
        obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.Y g hg; rfl
    have hz : ((zTags q cut).map (itemTagD1 q)).sum = 0 := by
      simpa using hconst_map (zTags q cut) (itemTagD1 q) 0 fun g hg => by
        obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.Z g hg; rfl
    have ht : ((tTags ts).map (itemTagD1 q)).sum = (ts.map Prod.fst).sum := by
      congr 1
      refine List.ext_getElem (by simp [tTags]) fun r hr1 _ => ?_
      simp only [List.length_map, tTags, List.length_range] at hr1
      simp only [tTags, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hr1,
        itemTagD1]
    simp only [allTags, List.map_append, List.sum_append, hx, hy, hz, ht, Nat.add_zero]
    rw [Nat.add_comm]
    exact hsum_coord Prod.fst (fun t ht => (hxb t ht).1) hmx
  have hD2 : ((allTags q cut ts).map (itemTagD2 q)).sum = ts.length * (q - 1) := by
    have hx : ((xTags q cut).map (itemTagD2 q)).sum = 0 := by
      simpa using hconst_map (xTags q cut) (itemTagD2 q) 0 fun g hg => by
        obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.X g hg; rfl
    have hy : ((yTags q cut).map (itemTagD2 q)).sum =
        ((List.range q).map fun j => (if j < cut then 2 else 3) * (q - 1 - j)).sum := by
      rw [yTags, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      congr 1; apply List.map_congr_left; intro j _
      dsimp only [Function.comp_def]; split_ifs <;> simp [itemTagD2] <;> ring
    have hz : ((zTags q cut).map (itemTagD2 q)).sum = 0 := by
      simpa using hconst_map (zTags q cut) (itemTagD2 q) 0 fun g hg => by
        obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.Z g hg; rfl
    have ht : ((tTags ts).map (itemTagD2 q)).sum = (ts.map fun t => t.2.1).sum := by
      congr 1
      refine List.ext_getElem (by simp [tTags]) fun r hr1 _ => ?_
      simp only [List.length_map, tTags, List.length_range] at hr1
      simp only [tTags, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hr1,
        itemTagD2]
    simp only [allTags, List.map_append, List.sum_append, hx, hy, hz, ht,
      Nat.zero_add, Nat.add_zero]
    rw [Nat.add_comm]
    exact hsum_coord (fun t => t.2.1) (fun t ht => (hxb t ht).2.1) hmy
  have hD3 : ((allTags q cut ts).map (itemTagD3 q)).sum = ts.length * (q - 1) := by
    have hx : ((xTags q cut).map (itemTagD3 q)).sum = 0 := by
      simpa using hconst_map (xTags q cut) (itemTagD3 q) 0 fun g hg => by
        obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.X g hg; rfl
    have hy : ((yTags q cut).map (itemTagD3 q)).sum = 0 := by
      simpa using hconst_map (yTags q cut) (itemTagD3 q) 0 fun g hg => by
        obtain ⟨_, _, rfl⟩ := hxyz_mem ItemTag.Y g hg; rfl
    have hz : ((zTags q cut).map (itemTagD3 q)).sum =
        ((List.range q).map fun k => (if k < cut then 2 else 3) * (q - 1 - k)).sum := by
      rw [zTags, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      dsimp only [Function.comp_def]; split_ifs <;> simp [itemTagD3] <;> ring
    have ht : ((tTags ts).map (itemTagD3 q)).sum = (ts.map fun t => t.2.2).sum := by
      congr 1
      refine List.ext_getElem (by simp [tTags]) fun r hr1 _ => ?_
      simp only [List.length_map, tTags, List.length_range] at hr1
      simp only [tTags, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hr1,
        itemTagD3]
    simp only [allTags, List.map_append, List.sum_append, hx, hy, hz, ht, Nat.zero_add]
    rw [Nat.add_comm]
    exact hsum_coord (fun t => t.2.2) (fun t ht => (hxb t ht).2.2) hmz
  have hD0 : ((allTags q cut ts).map itemTagD0).sum = 5 * ts.length := by
    have hsum_cut : ∀ (a b : ℕ),
        ((List.range q).map fun i => if i < cut then a else b).sum =
          cut * a + (q - cut) * b := by
      intro a b
      have aux : ∀ n, ((List.range n).map fun i => if i < cut then a else b).sum =
          min n cut * a + (n - min n cut) * b := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih]
          split_ifs with h
          · have h2 : n + 1 - min (n + 1) cut = n - min n cut := by omega
            have h1 : min (n + 1) cut = min n cut + 1 := by omega
            rw [h2, h1]; ring
          · have h2 : n + 1 - min (n + 1) cut = (n - min n cut) + 1 := by omega
            have h1 : min (n + 1) cut = min n cut := by omega
            rw [h2, h1]; ring
      rw [aux q, Nat.min_eq_right hcut]
    have hx : ((xTags q cut).map itemTagD0).sum = cut * 3 + (q - cut) * 4 := by
      rw [xTags, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← hsum_cut 3 4]
      congr 1; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_def]; split_ifs <;> rfl
    have hy : ((yTags q cut).map itemTagD0).sum = cut * 3 + (q - cut) * 4 := by
      rw [yTags, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← hsum_cut 3 4]
      congr 1; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_def]; split_ifs <;> rfl
    have hz : ((zTags q cut).map itemTagD0).sum = cut * 2 + (q - cut) * 4 := by
      rw [zTags, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← hsum_cut 2 4]
      congr 1; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_def]; split_ifs <;> rfl
    have ht : ((tTags ts).map itemTagD0).sum = ts.length := by
      have := hconst_map (tTags ts) itemTagD0 1 fun g hg => by
        simp only [tTags, List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; rfl
      simpa [tTags] using this
    simp only [allTags, List.map_append, List.sum_append, hx, hy, hz, ht]
    omega
  rw [hD4, hD3, hD2, hD1, hD0]
  unfold binTarget binVal
  dsimp only [R]
  ring

private theorem count_xyz_tags (q cut : ℕ) (b : Bool) :
    (∀ i < q, (xTags q cut).count (.X i b) = if b then 1 else if i < cut then 1 else 2) ∧
    (∀ j < q, (yTags q cut).count (.Y j b) = if b then 1 else if j < cut then 1 else 2) ∧
    (∀ k < q, (zTags q cut).count (.Z k b) = if b then 1 else if k < cut then 1 else 2) := by
  have hgen : ∀ (mk : ℕ → Bool → ItemTag),
      (∀ a b₁ c d, mk a b₁ = mk c d → a = c ∧ b₁ = d) →
      ∀ i < q, ((List.range q).flatMap fun r =>
        if r < cut then [mk r true, mk r false] else [mk r true, mk r false, mk r false]).count
          (mk i b) = if b then 1 else if i < cut then 1 else 2 := by
    intro mk hinj i hi
    have aux : ∀ n, ((List.range n).flatMap fun r =>
        if r < cut then [mk r true, mk r false] else [mk r true, mk r false, mk r false]).count
          (mk i b) = if i < n then (if b then 1 else if i < cut then 1 else 2) else 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append, ih]
        by_cases h : n = i
        · subst h
          have hne1 : mk n false ≠ mk n true := fun e => Bool.noConfusion (hinj _ _ _ _ e).2
          have hne2 : mk n true ≠ mk n false := fun e => Bool.noConfusion (hinj _ _ _ _ e).2
          cases b <;> by_cases hnc : n < cut <;> simp [hnc, hne1, hne2]
        · have hne1 : mk n true ≠ mk i b := fun e => h (hinj _ _ _ _ e).1
          have hne2 : mk n false ≠ mk i b := fun e => h (hinj _ _ _ _ e).1
          have hiff : (i < n + 1) ↔ (i < n) := by omega
          by_cases hnc : n < cut <;> simp [hnc, hne1, hne2, hiff]
    rw [aux q]; simp only [hi, ↓reduceIte]
  exact ⟨hgen ItemTag.X (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩),
    hgen ItemTag.Y (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩),
    hgen ItemTag.Z (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩)⟩

private theorem tag_bounds_of_mem (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ)) (hq : 1 ≤ q)
    (hxb : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) :
    ∀ g ∈ allTags q cut ts,
      itemTagD0 g ≤ 2 ∧ itemTagD1 q g < q ∧ itemTagD2 q g < q ∧ itemTagD3 q g < q ∧
      (itemTagD4 g = 1 ∨ itemTagD4 g = 4 ∨ itemTagD4 g = 16 ∨ itemTagD4 g = 64) := by
  intro g hg
  simp only [allTags, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · simp only [xTags, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨i, hi, hg⟩ := hg
    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;>
      exact ⟨by simp [itemTagD0], by simp [itemTagD1]; omega, by simp [itemTagD2]; omega,
        by simp [itemTagD3]; omega, Or.inl rfl⟩
  · simp only [yTags, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨j, hj, hg⟩ := hg
    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;>
      exact ⟨by simp [itemTagD0], by simp [itemTagD1]; omega, by simp [itemTagD2]; omega,
        by simp [itemTagD3]; omega, Or.inr (Or.inl rfl)⟩
  · simp only [zTags, List.mem_flatMap, List.mem_range] at hg
    obtain ⟨k, hk, hg⟩ := hg
    split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
      rcases hg with rfl | rfl | rfl <;>
      exact ⟨by simp [itemTagD0], by simp [itemTagD1]; omega, by simp [itemTagD2]; omega,
        by simp [itemTagD3]; omega, Or.inr (Or.inr (Or.inl rfl))⟩
  · simp only [tTags, List.mem_map, List.mem_range] at hg
    obtain ⟨r, hr, rfl⟩ := hg
    have hmem : ts.getD r (0, 0, 0) ∈ ts := by
      rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hb := hxb _ hmem
    exact ⟨by simp [itemTagD0], hb.1, hb.2.1, hb.2.2, Or.inr (Or.inr (Or.inr rfl))⟩

private theorem threeDM_to_exactFourBin (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hxb : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hmx : ∀ i < q, (ts.filter (fun t => decide (t.1 = i))).length = if i < cut then 2 else 3)
    (hmy : ∀ j < q, (ts.filter (fun t => decide (t.2.1 = j))).length = if j < cut then 2 else 3)
    (hmz : ∀ k < q, (ts.filter (fun t => decide (t.2.2 = k))).length = if k < cut then 2 else 3)
    (h3 : ThreeDM q ts) :
    ExactFourBin ts.length (binTarget q) (fourBinItems q cut ts) := by
  classical
  have hlen_eq : (fourBinItems q cut ts).length = (allTags q cut ts).length := by
    rw [← map_itemTagVal_allTags, List.length_map]
  have hget_tag (i : Fin (allTags q cut ts).length) :
      (fourBinItems q cut ts).get (i.cast hlen_eq.symm) =
        itemTagVal q ((allTags q cut ts).get i) := by
    change (fourBinItems q cut ts)[i.1] = itemTagVal q (allTags q cut ts)[i.1]
    simp only [← map_itemTagVal_allTags, List.getElem_map]
  have hreal := count_xyz_tags q cut true
  have hdum := count_xyz_tags q cut false
  simp only [↓reduceIte, Bool.false_eq_true] at hreal hdum
  obtain ⟨M, hMcard, hMx, hMy, hMz⟩ := h3
  -- Build the target list of `4 * ts.length` tags grouped by bin `r : Fin ts.length`.
  let binList (r : Fin ts.length) : List ItemTag :=
    let t := ts.get r
    let real := decide (r ∈ M)
    [.X t.1 real, .Y t.2.1 real, .Z t.2.2 real, .T r.1 t.1 t.2.1 t.2.2]
  let grouped : List ItemTag := (List.finRange ts.length).flatMap binList
  -- Each coordinate appears once in `M` (bijection on `Fin q`).
  have hM_uniq : ∀ (coord : ℕ × ℕ × ℕ → ℕ),
      (∀ t ∈ ts, coord t < q) →
      (∀ i : Fin q, ∃ r ∈ M, coord (ts.get r) = i.1) →
      ∀ i < q,
        (Finset.univ.filter fun r : Fin ts.length => r ∈ M ∧ coord (ts.get r) = i).card = 1 :=
    fun coord hlt hcov => by
      have hsurj : (M.image fun r : Fin ts.length => coord (ts.get r)) = Finset.range q := by
        ext i; simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨r, _, h⟩ => h ▸ hlt _ (List.get_mem _ r), fun hi => hcov ⟨i, hi⟩⟩
      have hinj : Set.InjOn (fun r : Fin ts.length => coord (ts.get r)) M :=
        Finset.injOn_of_card_image_eq (by rw [hsurj, Finset.card_range, hMcard])
      intro i hi
      obtain ⟨r, hrM, hri⟩ := hcov ⟨i, hi⟩
      have hsing :
          (Finset.univ.filter fun s : Fin ts.length => s ∈ M ∧ coord (ts.get s) = i) = {r} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hsM, hsi⟩ => hinj hsM hrM (hsi.trans hri.symm), fun hs => hs ▸ ⟨hrM, hri⟩⟩
      rw [hsing, Finset.card_singleton]
  have hM_uniq_x := hM_uniq Prod.fst (fun t ht => (hxb t ht).1) hMx
  have hM_uniq_y := hM_uniq (fun t => t.2.1) (fun t ht => (hxb t ht).2.1) hMy
  have hM_uniq_z := hM_uniq (fun t => t.2.2) (fun t ht => (hxb t ht).2.2) hMz
  have hcount_finRange : ∀ (P : Fin ts.length → Prop) [DecidablePred P],
      ((List.finRange ts.length).map fun r => if P r then 1 else 0).sum =
        (Finset.univ.filter P).card := by
    intro P _
    have h1 : ((List.finRange ts.length).map fun r => if P r then 1 else 0).sum =
        ((List.finRange ts.length).filter fun r => decide (P r)).length := by
      have aux : ∀ l : List (Fin ts.length),
          (l.map fun r => if P r then 1 else 0).sum =
            (l.filter fun r => decide (P r)).length := fun l => by
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases h : P a
          · simp only [h, ↓reduceIte, decide_true, List.length_cons]; omega
          · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.zero_add]
      exact aux _
    rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext r; simp
  have hfilter_eq : ∀ (f : ℕ × ℕ × ℕ → ℕ) (v : ℕ),
      (Finset.univ.filter fun r : Fin ts.length => f (ts.get r) = v).card =
        (ts.filter fun t => decide (f t = v)).length := by
    intro f v
    have hmap : ts.filter (fun t => decide (f t = v)) =
        ((List.finRange ts.length).filter fun r => decide (f (ts.get r) = v)).map ts.get := by
      conv_lhs => rw [← List.map_get_finRange ts]
      rw [List.filter_map]; rfl
    rw [hmap, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext r; simp
  have hperm : (allTags q cut ts).Perm grouped := by
    rw [List.perm_iff_count]
    intro g
    have hgrp : grouped.count g =
        ((List.finRange ts.length).map fun r => (binList r).count g).sum := by
      have aux : ∀ l : List (Fin ts.length), (l.flatMap binList).count g =
          (l.map fun r => (binList r).count g).sum := fun l => by
        induction l with
        | nil => simp
        | cons a l ih => simp [List.count_append, ih]
      exact aux _
    have hall : (allTags q cut ts).count g =
        (xTags q cut).count g + (yTags q cut).count g +
          (zTags q cut).count g + (tTags ts).count g := by
      simp only [allTags, List.count_append]
    rw [hall, hgrp]
    have hnoGen : ∀ (mk : ℕ → Bool → ItemTag) (tags : List ItemTag) (g' : ItemTag),
        tags = ((List.range q).flatMap fun i =>
          if i < cut then [mk i true, mk i false]
          else [mk i true, mk i false, mk i false]) →
        (∀ i b, g' ≠ mk i b) → tags.count g' = 0 :=
      fun mk tags g' htags h => List.count_eq_zero.2 fun hm => by
        rw [htags] at hm; simp only [List.mem_flatMap] at hm
        obtain ⟨i, _, hm⟩ := hm
        split_ifs at hm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact h _ _ rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> exact h _ _ rfl
    have hnoT : ∀ g', (∀ r x y z, g' ≠ .T r x y z) → (tTags ts).count g' = 0 := fun g' h =>
      List.count_eq_zero.2 fun hm => by
        simp only [tTags, List.mem_map] at hm; obtain ⟨r, _, rfl⟩ := hm; exact h _ _ _ _ rfl
    have hxyz_step : ∀ (mk : ℕ → Bool → ItemTag) (coord : ℕ × ℕ × ℕ → ℕ)
        (tags : List ItemTag),
        (tags = (List.range q).flatMap fun i =>
          if i < cut then [mk i true, mk i false]
          else [mk i true, mk i false, mk i false]) →
        (∀ a b c d, mk a b = mk c d → a = c) →
        (∀ t ∈ ts, coord t < q) →
        (∀ i < q, tags.count (mk i true) = 1) →
        (∀ i < q, tags.count (mk i false) = if i < cut then 1 else 2) →
        (∀ i < q, (ts.filter (fun t => decide (coord t = i))).length =
          if i < cut then 2 else 3) →
        (∀ i < q, (Finset.univ.filter fun r : Fin ts.length =>
          r ∈ M ∧ coord (ts.get r) = i).card = 1) →
        ∀ i b, tags.count (mk i b) =
          (Finset.univ.filter fun r : Fin ts.length =>
            coord (ts.get r) = i ∧ decide (r ∈ M) = b).card := by
      intro mk coord tags htags hinj hlt hre hdu hm huniq i b
      by_cases hi : i < q
      · cases b with
        | true =>
          rw [hre i hi]
          have : (Finset.univ.filter fun r : Fin ts.length =>
              coord (ts.get r) = i ∧ decide (r ∈ M) = true) =
              Finset.univ.filter fun r : Fin ts.length => r ∈ M ∧ coord (ts.get r) = i := by
            ext r; simp [and_comm]
          rw [this, huniq i hi]
        | false =>
          rw [hdu i hi]
          have htot := (hfilter_eq coord i).trans (hm i hi)
          have hpart : (Finset.univ.filter fun r : Fin ts.length => coord (ts.get r) = i).card =
              (Finset.univ.filter fun r : Fin ts.length => r ∈ M ∧ coord (ts.get r) = i).card +
              (Finset.univ.filter fun r : Fin ts.length =>
                coord (ts.get r) = i ∧ decide (r ∈ M) = false).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases hr : r ∈ M <;> simp [hr]
            · rw [Finset.disjoint_left]; intro r h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_false_iff_not] at h1 h2
              exact h2.2 h1.1
          have := huniq i hi
          split_ifs at htot ⊢ <;> omega
      · have h0 : tags.count (mk i b) = 0 := List.count_eq_zero.2 fun hmem => by
          rw [htags] at hmem
          simp only [List.mem_flatMap, List.mem_range] at hmem
          obtain ⟨i', hi', hmem⟩ := hmem
          split_ifs at hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h <;> exact hi (by rw [hinj _ _ _ _ h]; exact hi')
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h <;> exact hi (by rw [hinj _ _ _ _ h]; exact hi')
        have hf0 : (Finset.univ.filter fun r : Fin ts.length =>
            coord (ts.get r) = i ∧ decide (r ∈ M) = b).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _ h; exact hi (h.1 ▸ hlt _ (List.get_mem _ r))
        rw [h0, hf0]
    cases g with
    | X i b =>
      rw [hnoGen ItemTag.Y (yTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoGen ItemTag.Z (zTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoT _ (fun _ _ _ _ e => by cases e)]
      have hbin : ∀ r : Fin ts.length, (binList r).count (.X i b) =
          if (ts.get r).1 = i ∧ decide (r ∈ M) = b then 1 else 0 := fun r => by
        simp only [binList, List.count_cons, List.count_nil]
        have h1 : (ItemTag.Y (ts.get r).2.1 (decide (r ∈ M)) == .X i b) = false := by simp
        have h2 : (ItemTag.Z (ts.get r).2.2 (decide (r ∈ M)) == .X i b) = false := by simp
        have h3 : (ItemTag.T r.1 (ts.get r).1 (ts.get r).2.1 (ts.get r).2.2 == .X i b) = false := by
          simp
        rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases h : (ts.get r).1 = i ∧ decide (r ∈ M) = b <;> simp [h]
      simp_rw [hbin]
      rw [hcount_finRange]
      simp only [Nat.add_zero]
      exact hxyz_step ItemTag.X Prod.fst (xTags q cut) rfl
        (fun _ _ _ _ e => by cases e; rfl) (fun t ht => (hxb t ht).1)
        hreal.1 hdum.1 hmx hM_uniq_x i b
    | Y j b =>
      rw [hnoGen ItemTag.X (xTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoGen ItemTag.Z (zTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoT _ (fun _ _ _ _ e => by cases e)]
      have hbin : ∀ r : Fin ts.length, (binList r).count (.Y j b) =
          if (ts.get r).2.1 = j ∧ decide (r ∈ M) = b then 1 else 0 := fun r => by
        simp only [binList, List.count_cons, List.count_nil]
        have h1 : (ItemTag.X (ts.get r).1 (decide (r ∈ M)) == .Y j b) = false := by simp
        have h2 : (ItemTag.Z (ts.get r).2.2 (decide (r ∈ M)) == .Y j b) = false := by simp
        have h3 : (ItemTag.T r.1 (ts.get r).1 (ts.get r).2.1 (ts.get r).2.2 == .Y j b) = false := by
          simp
        rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
        by_cases h : (ts.get r).2.1 = j ∧ decide (r ∈ M) = b <;> simp [h]
      simp_rw [hbin]
      rw [hcount_finRange]
      simp only [Nat.zero_add, Nat.add_zero]
      exact hxyz_step ItemTag.Y (fun t => t.2.1) (yTags q cut) rfl
        (fun _ _ _ _ e => by cases e; rfl) (fun t ht => (hxb t ht).2.1)
        hreal.2.1 hdum.2.1 hmy hM_uniq_y j b
    | Z k b =>
      rw [hnoGen ItemTag.X (xTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoGen ItemTag.Y (yTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoT _ (fun _ _ _ _ e => by cases e)]
      have hbin : ∀ r : Fin ts.length, (binList r).count (.Z k b) =
          if (ts.get r).2.2 = k ∧ decide (r ∈ M) = b then 1 else 0 := fun r => by
        simp only [binList, List.count_cons, List.count_nil]
        have h1 : (ItemTag.X (ts.get r).1 (decide (r ∈ M)) == .Z k b) = false := by simp
        have h2 : (ItemTag.Y (ts.get r).2.1 (decide (r ∈ M)) == .Z k b) = false := by simp
        have h3 : (ItemTag.T r.1 (ts.get r).1 (ts.get r).2.1 (ts.get r).2.2 == .Z k b) = false := by
          simp
        rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
        by_cases h : (ts.get r).2.2 = k ∧ decide (r ∈ M) = b <;> simp [h]
      simp_rw [hbin]
      rw [hcount_finRange]
      simp only [Nat.zero_add, Nat.add_zero]
      exact hxyz_step ItemTag.Z (fun t => t.2.2) (zTags q cut) rfl
        (fun _ _ _ _ e => by cases e; rfl) (fun t ht => (hxb t ht).2.2)
        hreal.2.2 hdum.2.2 hmz hM_uniq_z k b
    | T r x y z =>
      rw [hnoGen ItemTag.X (xTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoGen ItemTag.Y (yTags q cut) _ rfl (fun _ _ e => by cases e),
        hnoGen ItemTag.Z (zTags q cut) _ rfl (fun _ _ e => by cases e)]
      have hbin : ∀ s : Fin ts.length, (binList s).count (.T r x y z) =
          if s.1 = r ∧ (ts.get s).1 = x ∧ (ts.get s).2.1 = y ∧ (ts.get s).2.2 = z then 1 else 0 :=
        fun s => by
          simp only [binList, List.count_cons, List.count_nil]
          have h1 : (ItemTag.X (ts.get s).1 (decide (s ∈ M)) == .T r x y z) = false := by simp
          have h2 : (ItemTag.Y (ts.get s).2.1 (decide (s ∈ M)) == .T r x y z) = false := by simp
          have h3 : (ItemTag.Z (ts.get s).2.2 (decide (s ∈ M)) == .T r x y z) = false := by simp
          rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
          by_cases h : s.1 = r ∧ (ts.get s).1 = x ∧ (ts.get s).2.1 = y ∧ (ts.get s).2.2 = z <;>
            simp [h]
      simp_rw [hbin]
      rw [hcount_finRange (fun s =>
        s.1 = r ∧ (ts.get s).1 = x ∧ (ts.get s).2.1 = y ∧ (ts.get s).2.2 = z)]
      simp only [Nat.zero_add]
      have hnodupT : (tTags ts).Nodup := by
        apply List.Nodup.map _ List.nodup_range
        intro a b h; cases h; rfl
      by_cases hmem : ItemTag.T r x y z ∈ tTags ts
      · rw [List.count_eq_one_of_mem hnodupT hmem]
        simp only [tTags, List.mem_map, List.mem_range] at hmem
        obtain ⟨r', hr', heq⟩ := hmem
        have ⟨hr_eq, hx_eq, hy_eq, hz_eq⟩ :
            r' = r ∧ (ts.getD r' (0, 0, 0)).1 = x ∧
            (ts.getD r' (0, 0, 0)).2.1 = y ∧ (ts.getD r' (0, 0, 0)).2.2 = z := by
          cases heq; exact ⟨rfl, rfl, rfl, rfl⟩
        subst hr_eq hx_eq hy_eq hz_eq
        have hsing : (Finset.univ.filter fun s : Fin ts.length =>
            s.1 = r' ∧ (ts.get s).1 = (ts.getD r' (0, 0, 0)).1 ∧
            (ts.get s).2.1 = (ts.getD r' (0, 0, 0)).2.1 ∧
            (ts.get s).2.2 = (ts.getD r' (0, 0, 0)).2.2) = {⟨r', hr'⟩} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Fin.ext h.1
          · rintro rfl
            simp only [List.get_eq_getElem, List.getD_eq_getElem _ _ hr', and_self]
        rw [hsing, Finset.card_singleton]
      · rw [List.count_eq_zero.2 hmem]
        symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s _ h; apply hmem
        simp only [tTags, List.mem_map, List.mem_range]
        refine ⟨s.1, s.isLt, ?_⟩
        rw [List.getD_eq_getElem _ _ s.isLt]
        rcases h with ⟨rfl, hx, hy, hz⟩
        change ItemTag.T s.1 (ts.get s).1 (ts.get s).2.1 (ts.get s).2.2 = ItemTag.T s.1 x y z
        rw [hx, hy, hz]
  -- Transport the bin assignment along `hperm.idxBij`.
  let e : Fin (allTags q cut ts).length ≃ Fin grouped.length :=
    ⟨hperm.idxBij, hperm.symm.idxBij,
      fun _ => hperm.idxBij_symm_idxBij, fun _ => hperm.idxBij_idxBij_symm⟩
  have he : ∀ i : Fin (allTags q cut ts).length, grouped.get (e i) = (allTags q cut ts).get i :=
    fun i => hperm.getElem_idxBij_eq_getElem i
  have hglen : grouped.length = 4 * ts.length := by
    have aux : ∀ l : List (Fin ts.length), (l.flatMap binList).length = 4 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.flatMap_cons, List.length_append, binList,
          List.length_cons, List.length_nil, ih]; omega
    simpa [grouped] using aux (List.finRange ts.length)
  let binG (idx : Fin grouped.length) : Fin ts.length := ⟨idx.1 / 4, by omega⟩
  let bin (i : Fin (fourBinItems q cut ts).length) : Fin ts.length :=
    binG (e (i.cast hlen_eq))
  have hbin_eq : ∀ r : Fin ts.length,
      (Finset.univ.filter fun idx : Fin grouped.length => binG idx = r) =
      (Finset.univ : Finset (Fin 4)).image fun k => ⟨4 * r.1 + k.1, by omega⟩ := fun r => by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, binG, Fin.ext_iff, Finset.mem_image]
    constructor
    · intro h; refine ⟨⟨idx.1 % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
      dsimp only; have := Nat.div_add_mod idx.1 4; omega
    · rintro ⟨k, hk⟩; have := k.isLt; omega
  have hgrp_get : ∀ (r : Fin ts.length) (k : Fin 4),
      grouped.get ⟨4 * r.1 + k.1, by omega⟩ =
        (binList r).get ⟨k.1, by simp [binList]⟩ := by
    have hll : ∀ l : List (Fin ts.length), (l.flatMap binList).length = 4 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.flatMap_cons, List.length_append, binList,
          List.length_cons, List.length_nil, ih]
        omega
    have aux : ∀ (l : List (Fin ts.length)) (i : ℕ) (hi : i < l.length) (k : Fin 4),
        (l.flatMap binList)[4 * i + k.1]'(by rw [hll l]; omega) =
          (binList l[i])[k.1]'(by simp [binList]) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons a l ih =>
        intro i hi k
        cases i with
        | zero =>
          simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
          exact List.getElem_append_left (by simp [binList])
        | succ i =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp [binList]; omega)]
          have hsub : 4 * (i + 1) + k.1 - (binList a).length = 4 * i + k.1 := by
            simp [binList]; omega
          rw [getElem_congr_idx hsub]
          exact ih i (by simpa using hi) k
    intro r k
    have h := aux (List.finRange ts.length) r.1 (by simp) k
    change (List.flatMap binList (List.finRange ts.length))[4 * r.1 + k.1]'(by
      rw [hll]; simp; omega) = (binList r)[k.1]'(by simp [binList])
    rw [h]
    have hfr : (List.finRange ts.length)[r.1]'(by simp) = r := by
      simp [List.getElem_finRange]
    rw [hfr]
  refine ⟨bin, fun r => ?_, fun r => ?_⟩
  · have hbij : (Finset.univ.filter fun i : Fin (fourBinItems q cut ts).length => bin i = r).card =
        (Finset.univ.filter fun idx : Fin grouped.length => binG idx = r).card := by
      refine Finset.card_bij (fun i _ => e (i.cast hlen_eq)) ?_ ?_ ?_
      · intro i hi; simpa [bin] using hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by have := congrArg Fin.val (e.injective h); simpa using this)
      · intro idx hidx; refine ⟨(e.symm idx).cast hlen_eq.symm, ?_, by simp⟩
        simpa [bin] using hidx
    rw [hbij, hbin_eq r, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
  · have hsum_bij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (fourBinItems q cut ts).length => bin i = r),
          (fourBinItems q cut ts).get i) =
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin grouped.length => binG idx = r),
          itemTagVal q (grouped.get idx) := by
      refine Finset.sum_bij (fun i _ => e (i.cast hlen_eq)) ?_ ?_ ?_ ?_
      · intro i hi; simpa [bin] using hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by have := congrArg Fin.val (e.injective h); simpa using this)
      · intro idx hidx; refine ⟨(e.symm idx).cast hlen_eq.symm, ?_, by simp⟩
        simpa [bin] using hidx
      · intro i _
        have h1 := hget_tag (i.cast hlen_eq)
        have h2 := he (i.cast hlen_eq)
        rw [h2]; exact h1
    rw [hsum_bij, hbin_eq r, Finset.sum_image (fun a _ b _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega))]
    simp_rw [hgrp_get r]
    rw [Fin.sum_univ_four]
    have htb := hxb (ts.get r) (List.get_mem _ r)
    have h1 : (q - 1 - (ts.get r).1) + (ts.get r).1 = q - 1 := by omega
    have h2 : (q - 1 - (ts.get r).2.1) + (ts.get r).2.1 = q - 1 := by omega
    have h3 : (q - 1 - (ts.get r).2.2) + (ts.get r).2.2 = q - 1 := by omega
    have hb0 : (binList r).get ⟨(0 : Fin 4).1, by simp [binList]⟩ =
        .X (ts.get r).1 (decide (r ∈ M)) := rfl
    have hb1 : (binList r).get ⟨(1 : Fin 4).1, by simp [binList]⟩ =
        .Y (ts.get r).2.1 (decide (r ∈ M)) := rfl
    have hb2 : (binList r).get ⟨(2 : Fin 4).1, by simp [binList]⟩ =
        .Z (ts.get r).2.2 (decide (r ∈ M)) := rfl
    have hb3 : (binList r).get ⟨(3 : Fin 4).1, by simp [binList]⟩ =
        .T r.1 (ts.get r).1 (ts.get r).2.1 (ts.get r).2.2 := rfl
    rw [hb0, hb1, hb2, hb3]
    unfold binTarget
    cases decide (r ∈ M) <;>
      simp only [itemTagVal, binVal_add, Nat.add_zero, Nat.zero_add, h1, h2, h3]

private theorem fourBin_bin_struct (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ)) (hq : 1 ≤ q)
    (hxb : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (bTag : Fin (allTags q cut ts).length → Fin ts.length)
    (hcardT : ∀ b : Fin ts.length, (Finset.univ.filter fun i => bTag i = b).card = 4)
    (hsumT : ∀ b : Fin ts.length,
      (∑ i ∈ Finset.univ.filter (fun i => bTag i = b),
        itemTagVal q ((allTags q cut ts).get i)) = binTarget q)
    (b : Fin ts.length) :
    ∃ iX iY iZ iT : Fin (allTags q cut ts).length,
      bTag iX = b ∧ bTag iY = b ∧ bTag iZ = b ∧ bTag iT = b ∧
      ∃ (x y z r : ℕ) (real : Bool) (hr : r < ts.length),
        (allTags q cut ts).get iX = .X x real ∧
        (allTags q cut ts).get iY = .Y y real ∧
        (allTags q cut ts).get iZ = .Z z real ∧
        (allTags q cut ts).get iT = .T r x y z ∧
        ts.get ⟨r, hr⟩ = (x, y, z) := by
  classical
  have htag_bounds := tag_bounds_of_mem q cut ts hq hxb
  set S := Finset.univ.filter fun i : Fin (allTags q cut ts).length => bTag i = b
  have hScard : S.card = 4 := hcardT b
  obtain ⟨l, hl_nodup, hl_eq⟩ := Finset.exists_list_nodup_eq S
  have hl_len : l.length = 4 := by
    rw [← hl_eq, List.toFinset_card_of_nodup hl_nodup] at hScard; exact hScard
  rcases l with _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _ | ⟨i₄, _ | ⟨i₅, _⟩⟩⟩⟩⟩
  · simp only [List.length_nil] at hl_len; omega
  · simp only [List.length_cons, List.length_nil] at hl_len; omega
  · simp only [List.length_cons, List.length_nil] at hl_len; omega
  · simp only [List.length_cons, List.length_nil] at hl_len; omega
  swap
  · simp only [List.length_cons] at hl_len; omega
  have hS_eq : S = {i₁, i₂, i₃, i₄} := by
    rw [← hl_eq]; ext x; simp
  have hsum4 : itemTagVal q ((allTags q cut ts).get i₁) +
      itemTagVal q ((allTags q cut ts).get i₂) +
      itemTagVal q ((allTags q cut ts).get i₃) +
      itemTagVal q ((allTags q cut ts).get i₄) = binTarget q := by
    have hs := hsumT b
    change (∑ i ∈ S, itemTagVal q ((allTags q cut ts).get i)) = binTarget q at hs
    rw [hS_eq] at hs
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hl_nodup
    have h1n : i₁ ∉ ({i₂, i₃, i₄} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hl_nodup.1
    have h2n : i₂ ∉ ({i₃, i₄} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hl_nodup.2.1
    have h3n : i₃ ∉ ({i₄} : Finset _) := by
      simp only [Finset.mem_singleton]; exact hl_nodup.2.2.1
    rw [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_insert h3n,
      Finset.sum_singleton] at hs
    omega
  set g₁ := (allTags q cut ts).get i₁; set g₂ := (allTags q cut ts).get i₂
  set g₃ := (allTags q cut ts).get i₃; set g₄ := (allTags q cut ts).get i₄
  have hb₁ := htag_bounds g₁ (List.get_mem _ i₁)
  have hb₂ := htag_bounds g₂ (List.get_mem _ i₂)
  have hb₃ := htag_bounds g₃ (List.get_mem _ i₃)
  have hb₄ := htag_bounds g₄ (List.get_mem _ i₄)
  simp only [itemTagVal_eq, binVal_add] at hsum4
  obtain ⟨hd4, hd3, hd2, hd1, hd0⟩ := binVal_inj_digits hq
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsum4
  obtain ⟨hm1, hm4, hm16, hm64⟩ :=
    type_sum_eq_85 hb₁.2.2.2.2 hb₂.2.2.2.2 hb₃.2.2.2.2 hb₄.2.2.2.2 hd4
  have hmem_S : ∀ i ∈ [i₁, i₂, i₃, i₄], bTag i = b := fun i hi => by
    have : i ∈ S := by rw [hS_eq]; simpa using hi
    exact (Finset.mem_filter.1 this).2
  have hex_of_d4 : ∀ d ∈ [1, 4, 16, 64],
      ∃ i ∈ [i₁, i₂, i₃, i₄], itemTagD4 ((allTags q cut ts).get i) = d := fun d hd => by
    have hmem_d : d ∈ [itemTagD4 g₁, itemTagD4 g₂, itemTagD4 g₃, itemTagD4 g₄] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hm1
      · exact hm4
      · exact hm16
      · exact hm64
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_d
    rcases hmem_d with h | h | h | h
    · exact ⟨i₁, by simp, h.symm⟩
    · exact ⟨i₂, by simp, h.symm⟩
    · exact ⟨i₃, by simp, h.symm⟩
    · exact ⟨i₄, by simp, h.symm⟩
  obtain ⟨iX, hiX, hdX⟩ := hex_of_d4 1 (by decide)
  obtain ⟨iY, hiY, hdY⟩ := hex_of_d4 4 (by decide)
  obtain ⟨iZ, hiZ, hdZ⟩ := hex_of_d4 16 (by decide)
  obtain ⟨iT, hiT, hdT⟩ := hex_of_d4 64 (by decide)
  -- `[iX, iY, iZ, iT]` permutes `[i₁, i₂, i₃, i₄]` since their `itemTagD4` values are distinct.
  have hsumXYZT : itemTagVal q ((allTags q cut ts).get iX) +
      itemTagVal q ((allTags q cut ts).get iY) +
      itemTagVal q ((allTags q cut ts).get iZ) +
      itemTagVal q ((allTags q cut ts).get iT) = binTarget q := by
    have hne : iX ≠ iY ∧ iX ≠ iZ ∧ iX ≠ iT ∧ iY ≠ iZ ∧ iY ≠ iT ∧ iZ ≠ iT := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        (have := congrArg (fun j => itemTagD4 ((allTags q cut ts).get j)) heq; omega)
    have hX_nm : iX ∉ ({iY, iZ, iT} : Finset _) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hne.1 rfl
      · exact hne.2.1 rfl
      · exact hne.2.2.1 rfl
    have hY_nm : iY ∉ ({iZ, iT} : Finset _) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hne.2.2.2.1 rfl
      · exact hne.2.2.2.2.1 rfl
    have hZ_nm : iZ ∉ ({iT} : Finset _) := by
      intro h; simp only [Finset.mem_singleton] at h; exact hne.2.2.2.2.2 h
    have hset_eq : ({iX, iY, iZ, iT} : Finset _) = S := by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        rcases hj with rfl | rfl | rfl | rfl <;> simpa using ‹_ ∈ [i₁, i₂, i₃, i₄]›
      · rw [Finset.card_insert_of_notMem hX_nm, Finset.card_insert_of_notMem hY_nm,
          Finset.card_insert_of_notMem hZ_nm, Finset.card_singleton, hScard]
    have hs := hsumT b
    change (∑ i ∈ S, itemTagVal q ((allTags q cut ts).get i)) = binTarget q at hs
    rw [← hset_eq, Finset.sum_insert hX_nm, Finset.sum_insert hY_nm,
      Finset.sum_insert hZ_nm, Finset.sum_singleton] at hs
    omega
  -- Unpack the 4 tags.
  cases hX : (allTags q cut ts).get iX with
  | X x bX =>
    cases hY : (allTags q cut ts).get iY with
    | Y y bY =>
      cases hZ : (allTags q cut ts).get iZ with
      | Z z bZ =>
        cases hT : (allTags q cut ts).get iT with
        | T r tx ty tz =>
          rw [hX, hY, hZ, hT] at hsumXYZT
          have hTX_mem := htag_bounds _ (hX ▸ List.get_mem _ iX)
          have hTY_mem := htag_bounds _ (hY ▸ List.get_mem _ iY)
          have hTZ_mem := htag_bounds _ (hZ ▸ List.get_mem _ iZ)
          have hTT_mem := htag_bounds _ (hT ▸ List.get_mem _ iT)
          have hmemT : ItemTag.T r tx ty tz ∈ tTags ts := by
            have hm := hT ▸ List.get_mem (allTags q cut ts) iT
            simp only [allTags, List.mem_append] at hm
            rcases hm with ((hm | hm) | hm) | hm
            · simp only [xTags, List.mem_flatMap] at hm
              obtain ⟨_, _, hm⟩ := hm; split_ifs at hm <;> simp at hm
            · simp only [yTags, List.mem_flatMap] at hm
              obtain ⟨_, _, hm⟩ := hm; split_ifs at hm <;> simp at hm
            · simp only [zTags, List.mem_flatMap] at hm
              obtain ⟨_, _, hm⟩ := hm; split_ifs at hm <;> simp at hm
            · exact hm
          simp only [tTags, List.mem_map, List.mem_range] at hmemT
          obtain ⟨r', hr', hre⟩ := hmemT
          have ⟨hr_eq, htx_eq, hty_eq, htz_eq⟩ :
              r' = r ∧ (ts.getD r' (0, 0, 0)).1 = tx ∧
              (ts.getD r' (0, 0, 0)).2.1 = ty ∧ (ts.getD r' (0, 0, 0)).2.2 = tz := by
            cases hre; exact ⟨rfl, rfl, rfl, rfl⟩
          subst hr_eq
          have hr_get : ts.get ⟨r', hr'⟩ = (tx, ty, tz) := by
            have hd := List.getD_eq_getElem ts (0, 0, 0) hr'
            rw [hd] at htx_eq hty_eq htz_eq
            exact Prod.ext htx_eq (Prod.ext hty_eq htz_eq)
          have hxyz_lt : ∀ (mk : ℕ → Bool → ItemTag) (i : ℕ) (b' : Bool),
              (∀ a b c d, mk a b = mk c d → a = c) →
              (mk i b' ∈ ((List.range q).flatMap fun r =>
                if r < cut then [mk r true, mk r false]
                else [mk r true, mk r false, mk r false])) → i < q := by
            intro mk i b' hinj hm
            simp only [List.mem_flatMap, List.mem_range] at hm
            obtain ⟨r', hr', hm⟩ := hm
            split_ifs at hm
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h <;> rw [hinj _ _ _ _ h] <;> exact hr'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h | h <;> rw [hinj _ _ _ _ h] <;> exact hr'
          have hnot_in : ∀ (mk : ℕ → Bool → ItemTag) (g : ItemTag),
              (∀ r b', g ≠ mk r b') →
              g ∉ ((List.range q).flatMap fun r =>
                if r < cut then [mk r true, mk r false]
                else [mk r true, mk r false, mk r false]) := by
            intro mk g hne hm
            simp only [List.mem_flatMap] at hm
            obtain ⟨_, _, hm⟩ := hm
            split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
              rcases hm with rfl | rfl | rfl <;> exact hne _ _ rfl
          have hx_lt : x < q := by
            have hm := hX ▸ List.get_mem (allTags q cut ts) iX
            simp only [allTags, List.mem_append] at hm
            rcases hm with ((hm | hm) | hm) | hm
            · exact hxyz_lt ItemTag.X x bX (fun _ _ _ _ e => by cases e; rfl) hm
            · exact absurd hm (hnot_in ItemTag.Y _ fun _ _ e => by cases e)
            · exact absurd hm (hnot_in ItemTag.Z _ fun _ _ e => by cases e)
            · simp only [tTags, List.mem_map] at hm; obtain ⟨_, _, e⟩ := hm; cases e
          have hy_lt : y < q := by
            have hm := hY ▸ List.get_mem (allTags q cut ts) iY
            simp only [allTags, List.mem_append] at hm
            rcases hm with ((hm | hm) | hm) | hm
            · exact absurd hm (hnot_in ItemTag.X _ fun _ _ e => by cases e)
            · exact hxyz_lt ItemTag.Y y bY (fun _ _ _ _ e => by cases e; rfl) hm
            · exact absurd hm (hnot_in ItemTag.Z _ fun _ _ e => by cases e)
            · simp only [tTags, List.mem_map] at hm; obtain ⟨_, _, e⟩ := hm; cases e
          have hz_lt : z < q := by
            have hm := hZ ▸ List.get_mem (allTags q cut ts) iZ
            simp only [allTags, List.mem_append] at hm
            rcases hm with ((hm | hm) | hm) | hm
            · exact absurd hm (hnot_in ItemTag.X _ fun _ _ e => by cases e)
            · exact absurd hm (hnot_in ItemTag.Y _ fun _ _ e => by cases e)
            · exact hxyz_lt ItemTag.Z z bZ (fun _ _ _ _ e => by cases e; rfl) hm
            · simp only [tTags, List.mem_map] at hm; obtain ⟨_, _, e⟩ := hm; cases e
          have htb_r := hxb (ts.get ⟨r', hr'⟩) (List.get_mem _ ⟨r', hr'⟩)
          rw [hr_get] at htb_r
          dsimp only at htb_r
          simp only [itemTagVal_eq, binVal_add] at hsumXYZT
          have h0lt : itemTagD0 (.X x bX) + itemTagD0 (.Y y bY) +
              itemTagD0 (.Z z bZ) + itemTagD0 (.T r' tx ty tz) < 9 := by
            cases bX <;> cases bY <;> cases bZ <;> simp [itemTagD0]
          have h1lt : itemTagD1 q (.X x bX) + itemTagD1 q (.Y y bY) +
              itemTagD1 q (.Z z bZ) + itemTagD1 q (.T r' tx ty tz) < 4 * q := by
            simp only [itemTagD1]; omega
          have h2lt : itemTagD2 q (.X x bX) + itemTagD2 q (.Y y bY) +
              itemTagD2 q (.Z z bZ) + itemTagD2 q (.T r' tx ty tz) < 4 * q := by
            simp only [itemTagD2]; omega
          have h3lt : itemTagD3 q (.X x bX) + itemTagD3 q (.Y y bY) +
              itemTagD3 q (.Z z bZ) + itemTagD3 q (.T r' tx ty tz) < 4 * q := by
            simp only [itemTagD3]; omega
          obtain ⟨_, e3, e2, e1, e0⟩ := binVal_inj_digits hq h0lt (by omega) h1lt (by omega)
            h2lt (by omega) h3lt (by omega) hsumXYZT
          simp only [itemTagD1, itemTagD2, itemTagD3, itemTagD0] at e1 e2 e3 e0
          have htx : tx = x := by omega
          have hty : ty = y := by omega
          have htz : tz = z := by omega
          have hbool : bY = bX ∧ bZ = bX := by
            cases bX <;> cases bY <;> cases bZ <;> simp at e0 ⊢
          have hbX_m := hmem_S iX hiX; have hbY_m := hmem_S iY hiY
          have hbZ_m := hmem_S iZ hiZ; have hbT_m := hmem_S iT hiT
          rw [htx, hty, htz] at hT hr_get
          exact ⟨iX, iY, iZ, iT, hbX_m, hbY_m, hbZ_m, hbT_m,
            x, y, z, r', bX, hr', hX, hbool.1 ▸ hY, hbool.2 ▸ hZ, hT, hr_get⟩
        | X _ _ | Y _ _ | Z _ _ => rw [hT] at hdT; simp only [itemTagD4] at hdT; omega
      | X _ _ | Y _ _ | T _ _ _ _ => rw [hZ] at hdZ; simp only [itemTagD4] at hdZ; omega
    | X _ _ | Z _ _ | T _ _ _ _ => rw [hY] at hdY; simp only [itemTagD4] at hdY; omega
  | Y _ _ | Z _ _ | T _ _ _ _ => rw [hX] at hdX; simp only [itemTagD4] at hdX; omega

private theorem exactFourBin_to_threeDM (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ)) (hq : 1 ≤ q)
    (hxb : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (hbin : ExactFourBin ts.length (binTarget q) (fourBinItems q cut ts)) :
    ThreeDM q ts := by
  classical
  have hlen_eq : (fourBinItems q cut ts).length = (allTags q cut ts).length := by
    rw [← map_itemTagVal_allTags, List.length_map]
  have hget_tag (i : Fin (allTags q cut ts).length) :
      (fourBinItems q cut ts).get (i.cast hlen_eq.symm) =
        itemTagVal q ((allTags q cut ts).get i) := by
    change (fourBinItems q cut ts)[i.1] = itemTagVal q (allTags q cut ts)[i.1]
    simp only [← map_itemTagVal_allTags, List.getElem_map]
  have hreal := count_xyz_tags q cut true
  simp only [↓reduceIte] at hreal
  obtain ⟨bin, hcard, hbinsum⟩ := hbin
  let bTag (i : Fin (allTags q cut ts).length) : Fin ts.length := bin (i.cast hlen_eq.symm)
  have hcardT (b : Fin ts.length) : (Finset.univ.filter fun i => bTag i = b).card = 4 := by
    rw [← hcard b]
    refine Finset.card_bij (fun i _ => i.cast hlen_eq.symm) (fun i h => by simpa [bTag] using h)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
      (fun j hj => ⟨j.cast hlen_eq, by simpa [bTag] using hj, by simp⟩)
  have hsumT (b : Fin ts.length) :
      (∑ i ∈ Finset.univ.filter (fun i => bTag i = b),
        itemTagVal q ((allTags q cut ts).get i)) = binTarget q := by
    rw [← hbinsum b]
    refine Finset.sum_bij (fun i _ => i.cast hlen_eq.symm) (fun i h => by simpa [bTag] using h)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
      (fun j hj => ⟨j.cast hlen_eq, by simpa [bTag] using hj, by simp⟩)
      (fun i _ => (hget_tag i).symm)
  have hbin_struct := fourBin_bin_struct q cut ts hq hxb bTag hcardT hsumT
  have huniq_Xtrue : ∀ x < q, ∃! i : Fin (allTags q cut ts).length,
      (allTags q cut ts).get i = .X x true := by
    intro x hx
    have hcnt : (allTags q cut ts).count (.X x true) = 1 := by
      have hnoY : (yTags q cut).count (.X x true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [yTags, List.mem_flatMap] at hm; obtain ⟨_, _, hm⟩ := hm
        split_ifs at hm <;> simp at hm
      have hnoZ : (zTags q cut).count (.X x true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [zTags, List.mem_flatMap] at hm; obtain ⟨_, _, hm⟩ := hm
        split_ifs at hm <;> simp at hm
      have hnoT : (tTags ts).count (.X x true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [tTags, List.mem_map] at hm; obtain ⟨_, _, e⟩ := hm; cases e
      simp [allTags, List.count_append, hreal.1 x hx, hnoY, hnoZ, hnoT]
    have hcard1 : (Finset.univ.filter fun i : Fin (allTags q cut ts).length =>
        (allTags q cut ts).get i = .X x true).card = 1 := by
      rw [← hcnt, List.count_eq_countP, List.countP_eq_length_filter]
      have hmap : (allTags q cut ts).filter (· == .X x true) =
          ((List.finRange (allTags q cut ts).length).filter
            fun i => (allTags q cut ts).get i == .X x true).map (allTags q cut ts).get := by
        conv_lhs => rw [← List.map_get_finRange (allTags q cut ts)]
        rw [List.filter_map]; rfl
      rw [hmap, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hcard1
    have hi_mem : i ∈ Finset.univ.filter fun j : Fin (allTags q cut ts).length =>
        (allTags q cut ts).get j = .X x true := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.1 hi_mem).2, fun j hj => ?_⟩
    have : j ∈ ({i} : Finset _) := hi ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    exact Finset.mem_singleton.1 this
  let M : Finset (Fin ts.length) := Finset.univ.filter fun r : Fin ts.length =>
    ∃ b : Fin ts.length, ∃ iX iT : Fin (allTags q cut ts).length,
      bTag iX = b ∧ bTag iT = b ∧ (∃ x, (allTags q cut ts).get iX = .X x true) ∧
      (∃ x y z, (allTags q cut ts).get iT = .T r.1 x y z)
  have hbin_unique_d4 : ∀ (b : Fin ts.length) (i₁ i₂ : Fin (allTags q cut ts).length),
      bTag i₁ = b → bTag i₂ = b →
      itemTagD4 ((allTags q cut ts).get i₁) = itemTagD4 ((allTags q cut ts).get i₂) → i₁ = i₂ := by
    intro b i₁ i₂ h1 h2 hd
    obtain ⟨iX, iY, iZ, iT, hbX, hbY, hbZ, hbT, x, y, z, r, real, _, hX, hY, hZ, hT, _⟩ :=
      hbin_struct b
    have hne : iX ≠ iY ∧ iX ≠ iZ ∧ iX ≠ iT ∧ iY ≠ iZ ∧ iY ≠ iT ∧ iZ ≠ iT := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
      · have h := congrArg (fun j => itemTagD4 ((allTags q cut ts).get j)) heq
        rw [hX, hY] at h; simp [itemTagD4] at h
      · have h := congrArg (fun j => itemTagD4 ((allTags q cut ts).get j)) heq
        rw [hX, hZ] at h; simp [itemTagD4] at h
      · have h := congrArg (fun j => itemTagD4 ((allTags q cut ts).get j)) heq
        rw [hX, hT] at h; simp [itemTagD4] at h
      · have h := congrArg (fun j => itemTagD4 ((allTags q cut ts).get j)) heq
        rw [hY, hZ] at h; simp [itemTagD4] at h
      · have h := congrArg (fun j => itemTagD4 ((allTags q cut ts).get j)) heq
        rw [hY, hT] at h; simp [itemTagD4] at h
      · have h := congrArg (fun j => itemTagD4 ((allTags q cut ts).get j)) heq
        rw [hZ, hT] at h; simp [itemTagD4] at h
    have hS : ({iX, iY, iZ, iT} : Finset _) = Finset.univ.filter fun i => bTag i = b := by
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases hj with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hne]),
          Finset.card_insert_of_notMem (by simp [hne]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton, hcardT b]
    have hm1 : i₁ ∈ ({iX, iY, iZ, iT} : Finset _) :=
      hS ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    have hm2 : i₂ ∈ ({iX, iY, iZ, iT} : Finset _) :=
      hS ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with rfl | rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp only [hX, hY, hZ, hT, itemTagD4] at hd; omega)
  have hM_cov_x : ∀ i : Fin q, ∃ r ∈ M, (ts.get r).1 = i.1 := fun i => by
    obtain ⟨iX, hiX, _⟩ := huniq_Xtrue i.1 i.isLt
    obtain ⟨iX', iY, iZ, iT, hbX', hbY, hbZ, hbT, x, y, z, r, real, hr, hX', hY, hZ, hT, hget⟩ :=
      hbin_struct (bTag iX)
    have heqX : iX' = iX := hbin_unique_d4 (bTag iX) iX' iX hbX' rfl (by rw [hX', hiX]; rfl)
    subst heqX
    rw [hiX] at hX'; cases hX'
    refine ⟨⟨r, hr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, bTag iX', iX', iT, rfl, hbT,
      ⟨i.1, hiX⟩, ⟨i.1, y, z, hT⟩⟩, by rw [hget]⟩
  have hM_cov_y : ∀ j : Fin q, ∃ r ∈ M, (ts.get r).2.1 = j.1 := fun j => by
    have hcnt : (allTags q cut ts).count (.Y j.1 true) = 1 := by
      have hnoX : (xTags q cut).count (.Y j.1 true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [xTags, List.mem_flatMap] at hm; obtain ⟨_, _, hm⟩ := hm
        split_ifs at hm <;> simp at hm
      have hnoZ : (zTags q cut).count (.Y j.1 true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [zTags, List.mem_flatMap] at hm; obtain ⟨_, _, hm⟩ := hm
        split_ifs at hm <;> simp at hm
      have hnoT : (tTags ts).count (.Y j.1 true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [tTags, List.mem_map] at hm; obtain ⟨_, _, e⟩ := hm; cases e
      simp [allTags, List.count_append, hreal.2.1 j.1 j.isLt, hnoX, hnoZ, hnoT]
    have hmem : ItemTag.Y j.1 true ∈ allTags q cut ts := List.count_pos_iff.1 (by omega)
    obtain ⟨idx, hidx, hgetY⟩ := List.mem_iff_getElem.1 hmem
    let iY : Fin (allTags q cut ts).length := ⟨idx, hidx⟩
    have hgetY' : (allTags q cut ts).get iY = .Y j.1 true := hgetY
    obtain ⟨iX, iY', iZ, iT, hbX, hbY', hbZ, hbT, x, y, z, r, real, hr, hX, hY', hZ, hT, hget⟩ :=
      hbin_struct (bTag iY)
    have heqY : iY' = iY := hbin_unique_d4 (bTag iY) iY' iY hbY' rfl (by rw [hY', hgetY']; rfl)
    rw [heqY] at hbY' hY'
    rw [hgetY'] at hY'; cases hY'
    refine ⟨⟨r, hr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, bTag iY, iX, iT, hbX, hbT,
      ⟨x, hX⟩, ⟨x, j.1, z, hT⟩⟩, by rw [hget]⟩
  have hM_cov_z : ∀ k : Fin q, ∃ r ∈ M, (ts.get r).2.2 = k.1 := fun k => by
    have hcnt : (allTags q cut ts).count (.Z k.1 true) = 1 := by
      have hnoX : (xTags q cut).count (.Z k.1 true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [xTags, List.mem_flatMap] at hm; obtain ⟨_, _, hm⟩ := hm
        split_ifs at hm <;> simp at hm
      have hnoY : (yTags q cut).count (.Z k.1 true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [yTags, List.mem_flatMap] at hm; obtain ⟨_, _, hm⟩ := hm
        split_ifs at hm <;> simp at hm
      have hnoT : (tTags ts).count (.Z k.1 true) = 0 := List.count_eq_zero.2 fun hm => by
        simp only [tTags, List.mem_map] at hm; obtain ⟨_, _, e⟩ := hm; cases e
      simp [allTags, List.count_append, hreal.2.2 k.1 k.isLt, hnoX, hnoY, hnoT]
    have hmem : ItemTag.Z k.1 true ∈ allTags q cut ts := List.count_pos_iff.1 (by omega)
    obtain ⟨idx, hidx, hgetZ⟩ := List.mem_iff_getElem.1 hmem
    let iZ : Fin (allTags q cut ts).length := ⟨idx, hidx⟩
    have hgetZ' : (allTags q cut ts).get iZ = .Z k.1 true := hgetZ
    obtain ⟨iX, iY, iZ', iT, hbX, hbY, hbZ', hbT, x, y, z, r, real, hr, hX, hY, hZ', hT, hget⟩ :=
      hbin_struct (bTag iZ)
    have heqZ : iZ' = iZ := hbin_unique_d4 (bTag iZ) iZ' iZ hbZ' rfl (by rw [hZ', hgetZ']; rfl)
    rw [heqZ] at hbZ' hZ'
    rw [hgetZ'] at hZ'; cases hZ'
    refine ⟨⟨r, hr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, bTag iZ, iX, iT, hbX, hbT,
      ⟨x, hX⟩, ⟨x, y, k.1, hT⟩⟩, by rw [hget]⟩
  have hM_card : M.card = q := by
    have hinjM : Set.InjOn (fun r : Fin ts.length => (ts.get r).1) M := by
      intro r₁ hr₁ r₂ hr₂ hx
      obtain ⟨b₁, iX₁, iT₁, hbX₁, hbT₁, ⟨x₁, hX₁⟩, ⟨tx₁, ty₁, tz₁, hT₁⟩⟩ :=
        (Finset.mem_filter.1 hr₁).2
      obtain ⟨b₂, iX₂, iT₂, hbX₂, hbT₂, ⟨x₂, hX₂⟩, ⟨tx₂, ty₂, tz₂, hT₂⟩⟩ :=
        (Finset.mem_filter.1 hr₂).2
      obtain ⟨iX₁', _, _, iT₁', hbX₁', _, _, hbT₁', ax₁, ay₁, az₁, ar₁, real₁, har₁, hX₁', _, _,
          hT₁', hget₁⟩ := hbin_struct b₁
      have heqX1 := hbin_unique_d4 b₁ iX₁' iX₁ hbX₁' hbX₁ (by rw [hX₁', hX₁]; rfl)
      have heqT1 := hbin_unique_d4 b₁ iT₁' iT₁ hbT₁' hbT₁ (by rw [hT₁', hT₁]; rfl)
      subst heqX1 heqT1; rw [hX₁] at hX₁'; rw [hT₁] at hT₁'; cases hX₁'; cases hT₁'
      obtain ⟨iX₂', _, _, iT₂', hbX₂', _, _, hbT₂', ax₂, ay₂, az₂, ar₂, real₂, har₂, hX₂', _, _,
          hT₂', hget₂⟩ := hbin_struct b₂
      have heqX2 := hbin_unique_d4 b₂ iX₂' iX₂ hbX₂' hbX₂ (by rw [hX₂', hX₂]; rfl)
      have heqT2 := hbin_unique_d4 b₂ iT₂' iT₂ hbT₂' hbT₂ (by rw [hT₂', hT₂]; rfl)
      subst heqX2 heqT2; rw [hX₂] at hX₂'; rw [hT₂] at hT₂'; cases hX₂'; cases hT₂'
      have hx1 : (ts.get r₁).1 = x₁ := by
        have : (⟨r₁.1, har₁⟩ : Fin ts.length) = r₁ := Fin.ext rfl
        rw [← this, hget₁]
      have hx2 : (ts.get r₂).1 = x₂ := by
        have : (⟨r₂.1, har₂⟩ : Fin ts.length) = r₂ := Fin.ext rfl
        rw [← this, hget₂]
      have hx_eq : x₁ = x₂ := hx1.symm.trans (hx.trans hx2)
      have hx_lt : x₁ < q := hx1 ▸ (hxb _ (List.get_mem _ r₁)).1
      obtain ⟨i₀, _, huniq0⟩ := huniq_Xtrue x₁ hx_lt
      have hiXeq : iX₁' = iX₂' := (huniq0 iX₁' hX₁).trans (huniq0 iX₂' (hx_eq ▸ hX₂)).symm
      have hb_eq : b₁ = b₂ := hbX₁.symm.trans (hiXeq ▸ hbX₂)
      subst hb_eq
      have hiTeq : iT₁' = iT₂' := hbin_unique_d4 b₁ iT₁' iT₂' hbT₁ hbT₂ (by rw [hT₁, hT₂]; rfl)
      rw [hiTeq] at hT₁; rw [hT₂] at hT₁
      have hreq : r₁.1 = r₂.1 := by injection hT₁ with h; exact h.symm
      exact Fin.ext hreq
    have himg : (M.image fun r : Fin ts.length => (ts.get r).1) = Finset.range q := by
      ext x; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨r, _, rfl⟩; exact (hxb _ (List.get_mem _ r)).1
      · intro hx; obtain ⟨r, hrM, hrx⟩ := hM_cov_x ⟨x, hx⟩; exact ⟨r, hrM, hrx⟩
    rw [← Finset.card_image_of_injOn hinjM, himg, Finset.card_range]
  exact ⟨M, hM_card, hM_cov_x, hM_cov_y, hM_cov_z⟩

-- Bridge between the private index-set form `ThreeDM` and `ThreeDimensionalMatchingFeasible`.
private theorem sublist_exists_finset {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ →
      ∃ S : Finset (Fin l₂.length), S.card = l₁.length ∧
        ∀ x, x ∈ l₁ ↔ ∃ r ∈ S, l₂.get r = x
  | _, _, .slnil => ⟨∅, rfl, fun _ => by simp⟩
  | _, _, .cons a h => by
    obtain ⟨S, hcard, hmem⟩ := sublist_exists_finset h
    refine ⟨S.map ⟨Fin.succ, Fin.succ_injective _⟩, by simp [hcard], fun x => ?_⟩
    rw [hmem]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.succ, Finset.mem_map.2 ⟨r, hr, rfl⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', hr', rfl⟩ := Finset.mem_map.1 hr
      exact ⟨r', hr', rfl⟩
  | _, _, .cons_cons a h => by
    obtain ⟨S, hcard, hmem⟩ := sublist_exists_finset h
    let S' : Finset (Fin _) := S.map ⟨Fin.succ, Fin.succ_injective _⟩
    have h0 : (0 : Fin _) ∉ S' := by
      intro h
      obtain ⟨r, _, hr⟩ := Finset.mem_map.1 h
      exact Fin.succ_ne_zero r hr
    refine ⟨insert 0 S', by simp [Finset.card_insert_of_notMem h0, S', hcard], fun x => ?_⟩
    simp only [List.mem_cons, Finset.mem_insert, exists_eq_or_imp, S', Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · obtain ⟨r, hr, rfl⟩ := (hmem x).1 hx
        exact Or.inr ⟨r.succ, ⟨r, hr, rfl⟩, rfl⟩
    · rintro (rfl | ⟨r, ⟨r', hr', rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ((hmem _).2 ⟨r', hr', rfl⟩)

-- Build a `ThreeDimensionalMatchingFeasible (q, ts)` witness from an index finset `M` of
-- cardinality `q` covering every coordinate in `{0, …, q - 1}` of a well-formed list `ts`.
theorem threeDMFeasible_of_finset (q : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hwf : ThreeDimensionalMatching.WellFormed (q, ts)) (M : Finset (Fin ts.length))
    (hMcard : M.card = q)
    (hMx : ∀ i : Fin q, ∃ r ∈ M, (ts.get r).1 = i.1)
    (hMy : ∀ j : Fin q, ∃ r ∈ M, (ts.get r).2.1 = j.1)
    (hMz : ∀ k : Fin q, ∃ r ∈ M, (ts.get r).2.2 = k.1) :
    ThreeDimensionalMatchingFeasible (q, ts) := by
  classical
  let idxL : List (Fin ts.length) := (List.finRange ts.length).filter (· ∈ M)
  let matching : List (ℕ × ℕ × ℕ) := idxL.map (fun r => ts.get r)
  have hsub : matching.Sublist ts := by
    have h1 : idxL.Sublist (List.finRange ts.length) := List.filter_sublist
    have h2 := h1.map (fun r => ts.get r)
    have h3 : (List.finRange ts.length).map (fun r => ts.get r) = ts :=
      List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rwa [h3] at h2
  have hlen : matching.length = q := by
    have hnd : idxL.Nodup := (List.nodup_finRange ts.length).filter _
    have htf : idxL.toFinset = M := by ext r; simp [idxL]
    rw [List.length_map, ← List.toFinset_card_of_nodup hnd, htf, hMcard]
  have huniq : ∀ (coord : ℕ × ℕ × ℕ → ℕ),
      (∀ t ∈ ts, coord t < q) →
      (∀ a : Fin q, ∃ r ∈ M, coord (ts.get r) = a.1) →
      ∀ a < q, ∃! t ∈ matching, coord t = a := by
    intro coord hlt hcov a ha
    have himg : (M.image fun r : Fin ts.length => coord (ts.get r)) = Finset.range q := by
      ext x; simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨r, _, h⟩ => h ▸ hlt _ (List.get_mem _ r), fun hx => hcov ⟨x, hx⟩⟩
    have hinj : Set.InjOn (fun r : Fin ts.length => coord (ts.get r)) M :=
      Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_range, hMcard])
    obtain ⟨r₀, hr₀M, hr₀⟩ := hcov ⟨a, ha⟩
    refine ⟨ts.get r₀, ⟨List.mem_map.2 ⟨r₀, List.mem_filter.2
      ⟨List.mem_finRange r₀, by simpa using hr₀M⟩, rfl⟩, hr₀⟩, ?_⟩
    rintro t ⟨ht, hct⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    have hrM : r ∈ M := by simpa using (List.mem_filter.1 hr).2
    rw [hinj hrM hr₀M (hct.trans hr₀.symm)]
  exact ⟨matching, hsub, hlen,
    huniq Prod.fst (fun t ht => (hwf t ht).1) hMx,
    huniq (fun t => t.2.1) (fun t ht => (hwf t ht).2.1) hMy,
    huniq (fun t => t.2.2) (fun t ht => (hwf t ht).2.2) hMz⟩

private theorem threeDM_iff_feasible (q : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hwf : ThreeDimensionalMatching.WellFormed (q, ts)) :
    ThreeDM q ts ↔ ThreeDimensionalMatchingFeasible (q, ts) := by
  constructor
  · rintro ⟨M, hMcard, hMx, hMy, hMz⟩
    exact threeDMFeasible_of_finset q ts hwf M hMcard hMx hMy hMz
  · rintro ⟨matching, hsub, hlen, h1, h2, h3⟩
    obtain ⟨M, hMcard, hMmem⟩ := sublist_exists_finset hsub
    refine ⟨M, hMcard.trans hlen, ?_, ?_, ?_⟩
    · intro ⟨i, hi⟩
      obtain ⟨t, ⟨ht, ht1⟩, _⟩ := h1 i hi
      obtain ⟨r, hrM, rfl⟩ := (hMmem t).1 ht
      exact ⟨r, hrM, ht1⟩
    · intro ⟨j, hj⟩
      obtain ⟨t, ⟨ht, ht2⟩, _⟩ := h2 j hj
      obtain ⟨r, hrM, rfl⟩ := (hMmem t).1 ht
      exact ⟨r, hrM, ht2⟩
    · intro ⟨k, hk⟩
      obtain ⟨t, ⟨ht, ht3⟩, _⟩ := h3 k hk
      obtain ⟨r, hrM, rfl⟩ := (hMmem t).1 ht
      exact ⟨r, hrM, ht3⟩

-- Stage 2 equivalence: assuming `1 ≤ q`, `ThreeDimensionalMatching.WellFormed (q, ts)`, and that
-- every coordinate value `i < q` occurs exactly `2` times (if `i < cut`) or `3` times (otherwise)
-- in each of the three components of `ts`, `(q, ts)` has a 3-dimensional matching iff
-- `fourBinItems q cut ts` admits an exact 4-bin packing into `ts.length` bins of capacity
-- `binTarget q`.
theorem threeDM_iff_exactFourBin (q cut : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hq : 1 ≤ q)
    (hwf : ThreeDimensionalMatching.WellFormed (q, ts))
    (hmx : ∀ i < q, (ts.filter (fun t => decide (t.1 = i))).length = if i < cut then 2 else 3)
    (hmy : ∀ j < q, (ts.filter (fun t => decide (t.2.1 = j))).length = if j < cut then 2 else 3)
    (hmz : ∀ k < q, (ts.filter (fun t => decide (t.2.2 = k))).length = if k < cut then 2 else 3) :
    ThreeDimensionalMatchingFeasible (q, ts) ↔
      ExactFourBin ts.length (binTarget q) (fourBinItems q cut ts) :=
  (threeDM_iff_feasible q ts hwf).symm.trans
    ⟨threeDM_to_exactFourBin q cut ts hwf hmx hmy hmz,
      exactFourBin_to_threeDM q cut ts hq hwf⟩

end Internal
end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
