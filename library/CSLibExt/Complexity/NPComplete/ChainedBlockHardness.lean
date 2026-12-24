/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainedBlockDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to CHAINED BLOCK

In a strip of height three, large prescribed sizes force a single chain. Each gap
encodes a bit. Two interior blocks have the same shape exactly when their lengths
and the ordered pairs of bits at their ends agree.

The reduction starts with `reduceCol`. A vertex contributes a not-all-equal triple
of bits. Each edge contributes one triple per color, using a common reference bit.
A vertex can use any color whose bit agrees with the reference. Repeating a pair of
lengths on two parts of the strip copies each variable to its clause, where three
blocks of equal size test the not-all-equal condition.

The scan of the unary graph encoding is adapted from
`ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainedBlock

open SimpleGraph Finset Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory

-- `a i` is the nominal left column of block i. Except at the two ends, a
-- block of length L has 3L cells. The extra cell at the start and missing cell
-- at the end force each separator to have a single displaced white cell.
private structure Strip where
  n : ℕ
  pos : 0 < n
  a : ℕ → ℕ
  len : ℕ → ℕ
  zero : a 0 = 0
  step : ∀ j, a (j + 1) = a j + len j + 1
  big : ∀ j, 3 * n + 5 ≤ len j

namespace Strip

variable (s : Strip)

private def w := s.a (s.n + 1) - 1

private def mass (j : ℕ) := 3 * s.len j + (if j = 0 then 1 else 0) - (if j = s.n then 1 else 0)

private theorem inc : StrictMono s.a := strictMono_nat_of_lt_succ fun i => by rw [s.step]; omega

private theorem inside {j : ℕ} (hj : j ≤ s.n) : s.a j + s.len j ≤ s.w := by
  have h : s.a (j + 1) ≤ s.a (s.n + 1) := s.inc.monotone (Nat.succ_le_succ hj)
  rw [s.step j] at h
  unfold w
  omega

private theorem mass_large (j : ℕ) : 9 * s.n < s.mass j := by
  have := s.big j
  unfold mass
  split_ifs <;> omega

private theorem total : ∑ j ∈ range (s.n + 1), s.mass j + 3 * s.n = 3 * s.w := by
  have pre (k : ℕ) (hk : k ≤ s.n) :
      ∑ j ∈ range k, s.mass j + 3 * k = 3 * s.a k + if k = 0 then 0 else 1 := by
    induction k with
    | zero => simp [s.zero]
    | succ k ih =>
      rw [sum_range_succ, s.step]
      specialize ih (by omega)
      unfold mass at *
      split_ifs at * <;> omega
  have := pre s.n le_rfl
  have hn := s.pos
  have hl := s.big s.n
  rw [sum_range_succ, w, s.step]
  unfold mass at *
  split_ifs at * <;> omega

private abbrev Tiles := ℕ → Finset (ℕ × ℕ)

private structure Packing (f : Tiles) : Prop where
  bound : ∀ j ≤ s.n, ∀ r x, (r, x) ∈ f j → r < 3 ∧ x < s.w
  large : ∀ j ≤ s.n, (f j).card = s.mass j
  clue : ∀ j ≤ s.n, (2, s.a j) ∈ f j
  sep : ∀ i ≤ s.n, ∀ j ≤ s.n, ∀ r x t y, (r, x) ∈ f i → (t, y) ∈ f j →
    ((r = t ∧ x ≤ y + 1 ∧ y ≤ x + 1) ∨ (x = y ∧ r ≤ t + 1 ∧ t ≤ r + 1)) → i = j

variable {s} {f : Tiles}

namespace Packing

variable (h : s.Packing f)
include h

-- Only 3n cells can be white. If every column occupied by this block had
-- a white cell, those columns could hold at most 9n cells in total.
private theorem full (j : ℕ) (hj : j ≤ s.n) :
    ∃ x, ∀ r < 3, (r, x) ∈ f j := by
  let board := range 3 ×ˢ range s.w
  let used := (range (s.n + 1)).biUnion f
  have sub : used ⊆ board := by
    rintro ⟨r, x⟩ hp
    obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp hp
    simpa [board] using h.bound i (Nat.le_of_lt_succ (mem_range.mp hi)) r x hi'
  have count : (board \ used).card = 3 * s.n := by
    have hu : used.card = ∑ i ∈ range (s.n + 1), s.mass i := by
      unfold used
      rw [card_biUnion]
      · exact sum_congr rfl fun i hi => h.large i (Nat.le_of_lt_succ (mem_range.mp hi))
      intro i hi k hk hne
      refine disjoint_left.mpr ?_
      rintro ⟨r, x⟩ hi' hk'
      exact hne (h.sep i (by simpa using hi) k (by simpa using hk) r x r x hi' hk'
        (.inl ⟨rfl, by omega, by omega⟩))
    rw [card_sdiff_of_subset sub, hu, show board.card = 3 * s.w by simp [board]]
    have := s.total
    omega
  have ex : ¬ f j ⊆ range 3 ×ˢ ((board \ used).image Prod.snd) := by
    intro hs
    have hm := card_le_card hs
    rw [card_product, card_range, h.large j hj] at hm
    have hc := card_image_le (f := Prod.snd) (s := board \ used)
    have := s.mass_large j
    omega
  obtain ⟨⟨r, x⟩, hx, hn⟩ := not_subset.mp ex
  have hb := h.bound j hj r x hx
  have all (t : ℕ) (ht : t < 3) : ∃ i ≤ s.n, (t, x) ∈ f i := by
    have hs : (t, x) ∈ used := by
      by_contra he
      exact hn (mem_product.mpr ⟨mem_range.mpr hb.1, mem_image.mpr ⟨(t, x),
        mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_range.mpr ht, mem_range.mpr hb.2⟩, he⟩, rfl⟩⟩)
    simpa [used, Nat.lt_succ_iff] using hs
  obtain ⟨i, hi, hi'⟩ := all 1 (by decide)
  have e := h.sep i hi j hj 1 x r x hi' hx (.inr ⟨rfl, by omega, by omega⟩)
  subst i
  refine ⟨x, fun t ht => ?_⟩
  obtain ⟨k, hk, hk'⟩ := all t ht
  rwa [← h.sep k hk j hj t x 1 x hk' hi' (.inr ⟨rfl, by omega, by omega⟩)]


private theorem last : ∃ d : ℕ → ℕ → ℕ, ∀ j ≤ s.n, ∀ r < 3,
    (r, d j r) ∈ f j ∧ ∀ x, (r, x) ∈ f j → x ≤ d j r := by
  classical
  suffices ∀ j r : ℕ, ∃ x, j ≤ s.n → r < 3 →
      (r, x) ∈ f j ∧ ∀ y, (r, y) ∈ f j → y ≤ x by
    choose d hd using this
    exact ⟨d, fun j hj r hr => hd j r hj hr⟩
  intro j r
  by_cases b : j ≤ s.n ∧ r < 3
  · obtain ⟨x, hx⟩ := h.full j b.1
    let l := (range s.w).filter fun y => (r, y) ∈ f j
    have ne : l.Nonempty := ⟨x, mem_filter.mpr ⟨mem_range.mpr
      (h.bound j b.1 r x (hx r b.2)).2, hx r b.2⟩⟩
    exact ⟨l.max' ne, fun _ _ => ⟨(mem_filter.mp (max'_mem _ ne)).2,
      fun y hy => le_max' l y (mem_filter.mpr ⟨mem_range.mpr (h.bound j b.1 r y hy).2, hy⟩)⟩⟩
  exact ⟨0, fun hj hr => (b ⟨hj, hr⟩).elim⟩

end Packing

private structure Ends (s : Strip) (f : Tiles) (d : ℕ → ℕ → ℕ) : Prop extends s.Packing f where
  last : ∀ j ≤ s.n, ∀ r < 3, (r, d j r) ∈ f j ∧ ∀ x, (r, x) ∈ f j → x ≤ d j r

namespace Ends

variable {d : ℕ → ℕ → ℕ} (h : Ends s f d)
include h

private theorem top (i : ℕ) (hi : i ≤ s.n) (r : ℕ) (hr : r < 3) : d i r < s.w :=
  (h.bound i hi r _ (h.last i hi r hr).1).2

-- Give each row one extra column on the right. A tile and the cell just
-- after its last cell in each row have to cover the extended board exactly.
private theorem cover (r x : ℕ) (hr : r < 3) (hx : x ≤ s.w) :
    ∃ i ≤ s.n, (r, x) ∈ f i ∨ x = d i r + 1 := by
  let pad (i : ℕ) := (range 3).image fun t => (t, d i t + 1)
  let g (i : ℕ) := f i ∪ pad i
  have mem (i t y : ℕ) : (t, y) ∈ g i ↔ (t, y) ∈ f i ∨ (t < 3 ∧ d i t + 1 = y) := by
    simp [g, pad]
  have sub : (range (s.n + 1)).biUnion g ⊆ range 3 ×ˢ range (s.w + 1) := by
    rintro ⟨t, y⟩ hg
    obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hg
    replace hi := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [mem_product, mem_range]
    rcases (mem i t y).mp hy with hy | ⟨ht, rfl⟩
    · have := h.bound _ hi _ _ hy
      omega
    · have := h.top _ hi _ ht
      omega
  have sz (i : ℕ) (hi : i ≤ s.n) : (g i).card = s.mass i + 3 := by
    have dis : Disjoint (f i) (pad i) := by
      refine disjoint_left.mpr ?_
      intro p hp hq
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      have := (h.last _ hi t (mem_range.mp ht)).2 _ hp
      omega
    unfold g
    rw [card_union_of_disjoint dis, h.large _ hi]
    unfold pad
    rw [card_image_of_injective _ (fun _ _ hxy => (Prod.mk.inj hxy).1), card_range]
  have pair : (↑(range (s.n + 1)) : Set ℕ).PairwiseDisjoint g := by
    intro i hi j hj hij
    replace hi := Nat.le_of_lt_succ (mem_range.mp hi)
    replace hj := Nat.le_of_lt_succ (mem_range.mp hj)
    refine disjoint_left.mpr ?_
    rintro ⟨t, y⟩ hi' hj'
    rcases (mem _ _ _).mp hi' with a | ⟨ht, a⟩ <;>
      rcases (mem _ _ _).mp hj' with b | ⟨ht', b⟩
    · exact hij (h.sep _ hi _ hj _ _ _ _ a b (.inl ⟨rfl, by omega, by omega⟩))
    · exact hij (h.sep _ hi _ hj _ _ _ _ a (h.last _ hj _ ht').1 (.inl ⟨rfl, by omega, by omega⟩))
    · exact hij (h.sep _ hi _ hj _ _ _ _ (h.last _ hi _ ht).1 b (.inl ⟨rfl, by omega, by omega⟩))
    · exact hij (h.sep _ hi _ hj _ _ _ _ (h.last _ hi _ ht).1 (h.last _ hj _ ht').1
        (.inl ⟨rfl, by omega, by omega⟩))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_biUnion pair, sum_congr rfl (fun i hi => sz i (Nat.le_of_lt_succ (mem_range.mp hi))),
      sum_add_distrib, sum_const, smul_eq_mul, card_range, card_product, card_range, card_range]
    have htotal : ∑ i ∈ range s.n.succ, s.mass i + 3 * s.n = 3 * s.w := s.total
    omega)
  have hm : (r, x) ∈ (range (s.n + 1)).biUnion g := eq.symm ▸
    mem_product.mpr ⟨mem_range.mpr hr, mem_range.mpr (Nat.lt_succ_of_le hx)⟩
  obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hm
  exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), ((mem _ _ _).mp hy).imp_right fun b => b.2.symm⟩

private theorem next {i r x : ℕ} (hi : i ≤ s.n) (hx : (r, x) ∈ f i) (lt : x < d i r) :
    (r, x + 1) ∈ f i := by
  obtain ⟨hr, hw⟩ := h.bound _ hi _ _ hx
  obtain ⟨j, hj, hj'⟩ := h.cover r (x + 1) hr hw
  rcases hj' with a | a
  · rwa [h.sep _ hi _ hj _ _ _ _ hx a (.inl ⟨rfl, by omega, by omega⟩)]
  · have e := h.sep _ hi _ hj _ _ _ _ hx (h.last _ hj _ hr).1 (.inl ⟨rfl, by omega, by omega⟩)
    subst j
    omega

private theorem segment {i r x y : ℕ} (hi : i ≤ s.n) (hx : (r, x) ∈ f i)
    (le : x ≤ y) (lt : y ≤ d i r) : (r, y) ∈ f i := by
  induction y, le using Nat.le_induction with
  | base => exact hx
  | succ y _ ih => exact h.next hi (ih (by omega)) lt

private theorem order {i j r x y : ℕ} (hi : i ≤ s.n) (hj : j ≤ s.n) (hne : i ≠ j)
    (hx : (r, x) ∈ f i) (hy : (r, y) ∈ f j) (hlt : x < y) : d i r + 1 < y := by
  have hr := (h.bound _ hi _ _ hx).1
  by_contra! he
  by_cases b : y ≤ d i r
  · exact hne (h.sep _ hi _ hj _ _ _ _ (h.segment hi hx hlt.le b) hy
      (.inl ⟨rfl, by omega, by omega⟩))
  exact hne (h.sep _ hi _ hj _ _ _ _ (h.last _ hi _ hr).1 hy (.inl ⟨rfl, by omega, by omega⟩))

private theorem sorted {i j r y : ℕ} (ij : i < j) (hj : j ≤ s.n) (hy : (r, y) ∈ f j) :
    d i r + 1 < y := by
  have hi := ij.le.trans hj
  obtain ⟨x, hx⟩ := h.toPacking.full i hi
  obtain ⟨z, hz⟩ := h.toPacking.full j hj
  have hr := (h.bound _ hj _ _ hy).1
  have lt := h.order hi hj ij.ne (h.clue _ hi) (h.clue _ hj) (s.inc ij)
  have xle := (h.last _ hi 2 (by decide)).2 x (hx 2 (by decide))
  have zl : x < z := by
    by_contra! hle
    have hz' := h.segment hj (hz 2 (by decide)) hle (by
      have := (h.last _ hj 2 (by decide)).2 _ (h.clue _ hj)
      omega)
    exact ij.ne (h.sep _ hi _ hj _ _ _ _ (hx _ (by decide)) hz' (.inl ⟨rfl, by omega, by omega⟩))
  have e := h.order hi hj ij.ne (hx r hr) (hz r hr) zl
  apply h.order hi hj ij.ne (hx r hr) hy
  by_contra! he
  have := h.segment hj hy he (by have := (h.last _ hj _ hr).2 _ (hz r hr); omega)
  exact ij.ne (h.sep _ hi _ hj _ _ _ _ (hx _ hr) this (.inl ⟨rfl, by omega, by omega⟩))


private def edge (d : ℕ → ℕ → ℕ) (j r : ℕ) := if j = 0 then 0 else d (j - 1) r + 2

omit h in
private theorem edge_succ (j r : ℕ) : edge d (j + 1) r = d j r + 2 := by simp [edge]

private theorem start {i r : ℕ} (hi : i ≤ s.n) (hr : r < 3) : (r, edge d i r) ∈ f i := by
  have lower (x : ℕ) (hx : (r, x) ∈ f i) : edge d i r ≤ x := by
    cases i with
    | zero => simp [edge]
    | succ i => rw [edge_succ]; exact h.sorted (Nat.lt_succ_self i) hi hx
  have le := lower _ (h.last i hi r hr).1
  obtain ⟨j, hj, hy⟩ := h.cover r _ hr (le.trans (h.top i hi r hr).le)
  rcases lt_trichotomy j i with ji | rfl | ij
  · cases i with
    | zero => omega
    | succ i =>
      rw [edge_succ] at hy
      have hb : d j r ≤ d i r := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ji) with lt | rfl
        · have := h.sorted lt (by omega) (h.last i (by omega) _ hr).1
          omega
        exact le_rfl
      rcases hy with hy | hy
      · have := (h.last _ hj _ hr).2 _ hy
        omega
      · omega
  · exact hy.resolve_right (by omega)
  · have := h.sorted ij hj (h.last _ hj _ hr).1
    rcases hy with hy | hy
    · have := h.sorted ij hj hy
      omega
    · omega

private theorem interval (i : ℕ) (hi : i ≤ s.n) (r x : ℕ) :
    (r, x) ∈ f i ↔ r < 3 ∧ edge d i r ≤ x ∧ x + 1 < edge d (i + 1) r := by
  rw [edge_succ]
  constructor
  · intro hx
    have hr := (h.bound _ hi _ _ hx).1
    refine ⟨hr, ?_, by have := (h.last _ hi _ hr).2 _ hx; omega⟩
    cases i with
    | zero => simp [edge]
    | succ i => rw [edge_succ]; exact h.sorted (Nat.lt_succ_self i) hi hx
  · rintro ⟨hr, hl, hu⟩
    exact h.segment hi (h.start hi hr) hl (by omega)

private theorem slope {i r t : ℕ} (hi : i < s.n) (hr : r < 3) (ht : t < 3)
    (rt : r ≤ t + 1) (tr : t ≤ r + 1) : edge d (i + 1) r ≤ edge d (i + 1) t + 1 := by
  obtain ⟨x, hx⟩ := h.toPacking.full i hi.le
  have := (h.last _ hi.le _ ht).2 _ (hx t ht)
  have hy := h.start hi ht
  rw [edge_succ, edge_succ]
  rw [edge_succ] at hy
  by_contra! hlt
  have hz := h.segment hi.le (hx r hr) (y := d i t + 2) (by omega) (by omega)
  have eq := h.sep i hi.le (i + 1) hi _ _ _ _ hz hy (.inr ⟨rfl, rt, tr⟩)
  omega

private theorem terminal (r : ℕ) (hr : r < 3) : edge d (s.n + 1) r = s.a (s.n + 1) := by
  obtain ⟨i, hi, hy⟩ := h.cover r s.w hr le_rfl
  have hu := h.top s.n le_rfl r hr
  have hl : d i r ≤ d s.n r := by
    rcases lt_or_eq_of_le hi with lt | rfl
    · have := h.sorted lt le_rfl (h.last _ le_rfl _ hr).1
      omega
    exact le_rfl
  rw [edge_succ]
  rcases hy with hy | hy
  · have := h.bound _ hi _ _ hy
    omega
  unfold w at *
  omega

end Ends

private theorem area {p q : ℕ → ℕ} {F : Finset (ℕ × ℕ)}
    (mem : ∀ r x, (r, x) ∈ F ↔ r < 3 ∧ p r ≤ x ∧ x + 1 < q r)
    (le : ∀ r < 3, p r + 1 < q r) :
    F.card + (p 0 + p 1 + p 2) + 3 = q 0 + q 1 + q 2 := by
  let g (r : ℕ) := ({r} : Finset ℕ) ×ˢ Ico (p r) (q r - 1)
  have eq : F = (range 3).biUnion g := by
    ext ⟨r, x⟩
    simp [mem, g]
    omega
  rw [eq, card_biUnion]
  · have h0 := le 0 (by decide)
    have h1 := le 1 (by decide)
    have h2 := le 2 (by decide)
    simp [sum_range_succ, g]
    omega
  intro i _ j _ hij
  refine disjoint_left.mpr ?_
  rintro ⟨r, x⟩ ha hb
  simp [g] at ha hb
  grind

private def offset (s : Strip) (b : ℕ → Bool) (j r : ℕ) :=
  if 0 < j ∧ j ≤ s.n ∧ r = (b j).toNat then 1 else 0

private def cut (s : Strip) (b : ℕ → Bool) (j r : ℕ) := s.a j + offset s b j r

private def region (s : Strip) (b : ℕ → Bool) (i : ℕ) : Finset (ℕ × ℕ) :=
  (range 3).biUnion fun r => ({r} : Finset ℕ) ×ˢ Ico (s.cut b i r) (s.cut b (i + 1) r - 1)

private theorem mem_region {i r x : ℕ} {b : ℕ → Bool} :
    (r, x) ∈ s.region b i ↔ r < 3 ∧ s.cut b i r ≤ x ∧ x + 1 < s.cut b (i + 1) r := by
  simp [region]
  omega

-- Adjacent rows differ by at most one column at a boundary. Their three
-- starting columns sum to 3a + 1. The bottom clue rules out shifting that row.
private theorem forced (h : s.Packing f) : ∃ b, ∀ i ≤ s.n, f i = s.region b i := by
  obtain ⟨d, hd⟩ := h.last
  have e : Ends s f d := ⟨h, hd⟩
  let p := Ends.edge d
  have count (k : ℕ) (hk : k ≤ s.n) :
      p k 0 + p k 1 + p k 2 = 3 * s.a k + if k = 0 then 0 else 1 := by
    induction k with
    | zero => simp [p, Ends.edge, s.zero]
    | succ k ih =>
      have a := area (p := p k) (q := p (k + 1)) (e.interval k (by omega))
        (fun r hr => ((e.interval k (by omega) _ _).mp (e.start (by omega) hr)).2.2)
      rw [h.large k (by omega), mass] at a
      specialize ih (by omega)
      rw [s.step]
      split_ifs at * <;> omega
  have one (k : ℕ) : ∃ z : Bool, ∀ r < 3, k ≤ s.n + 1 →
      p k r = s.a k + if 0 < k ∧ k ≤ s.n ∧ r = z.toNat then 1 else 0 := by
    by_cases hk : 0 < k ∧ k ≤ s.n
    · obtain _ | i := k
      · omega
      have a := count (i + 1) hk.2
      have t := (e.interval _ hk.2 _ _).mp (h.clue _ hk.2)
      have t01 := e.slope hk.2 (r := 0) (t := 1) (by decide) (by decide) (by decide) (by decide)
      have t10 := e.slope hk.2 (r := 1) (t := 0) (by decide) (by decide) (by decide) (by decide)
      have t12 := e.slope hk.2 (r := 1) (t := 2) (by decide) (by decide) (by decide) (by decide)
      have t21 := e.slope hk.2 (r := 2) (t := 1) (by decide) (by decide) (by decide) (by decide)
      unfold p at *
      refine ⟨decide (Ends.edge d (i + 1) 1 > s.a (i + 1)), fun r hr _ => ?_⟩
      have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [hk.2, Bool.toNat] <;> split_ifs at * <;> omega
    · refine ⟨false, fun r hr hb => ?_⟩
      by_cases hz : k = 0
      · simp [p, Ends.edge, hz, s.zero]
      have hlast : k = s.n + 1 := by omega
      simp [p, hlast, e.terminal _ hr]
  choose b hb using one
  refine ⟨b, fun i hi => ?_⟩
  ext ⟨r, x⟩
  rw [e.interval i hi, mem_region]
  by_cases hr : r < 3
  · rw [show Ends.edge d i r = s.cut b i r from hb i r hr (by omega),
      show Ends.edge d (i + 1) r = s.cut b (i + 1) r from hb _ r hr (by omega)]
  simp [hr]


variable (s) (b : ℕ → Bool)

private theorem bump (i r : ℕ) : s.a i ≤ s.cut b i r ∧ s.cut b i r ≤ s.a i + 1 := by
  unfold cut offset
  split <;> omega

private theorem core (i r : ℕ) (hr : r < 3) : (r, s.a i + 1) ∈ s.region b i := by
  have := s.big i
  have := s.bump b i r
  have hu := s.bump b (i + 1) r
  rw [s.step] at hu
  rw [mem_region]
  omega

private theorem spaced {i j r x t y : ℕ} (hij : i < j) (hx : (r, x) ∈ s.region b i)
    (hy : (t, y) ∈ s.region b j) : x < y ∧ (r = t → x + 1 < y) := by
  have ha : s.a (i + 1) ≤ s.a j := s.inc.monotone hij
  have := s.bump b (i + 1) r
  have := s.bump b j t
  rw [mem_region] at hx hy
  refine ⟨by omega, ?_⟩
  rintro rfl
  rcases eq_or_lt_of_le (show i + 1 ≤ j from hij) with rfl | lt
  · omega
  have := s.inc lt
  omega

private theorem cut_sum (i : ℕ) : s.cut b i 0 + s.cut b i 1 + s.cut b i 2 =
    3 * s.a i + if 0 < i ∧ i ≤ s.n then 1 else 0 := by
  cases e : b i <;> simp [cut, offset, e] <;> split_ifs <;> omega

private theorem packed : s.Packing (s.region b) where
  bound i hi r x hx := by
    rw [mem_region] at hx
    have := s.bump b (i + 1) r
    have ht := s.inside hi
    rw [s.step] at this
    rcases eq_or_lt_of_le hi with rfl | lt
    · have e : s.cut b (s.n + 1) r = s.a s.n + s.len s.n + 1 := by
        simp [cut, offset, s.step]
      omega
    have hl := s.big s.n
    have hh : s.a (i + 1) ≤ s.a s.n := s.inc.monotone lt
    rw [s.step] at hh
    have := s.inside (j := s.n) le_rfl
    omega
  large i hi := by
    have hc := area (p := s.cut b i) (q := s.cut b (i + 1)) (F := s.region b i)
      (fun _ _ => mem_region) (fun r hr => by
        have := mem_region.mp (s.core b i r hr)
        omega)
    rw [cut_sum, cut_sum, s.step] at hc
    have := s.big i
    unfold mass
    split_ifs at * <;> omega
  clue i _ := by
    have := mem_region.mp (s.core b i 2 (by decide))
    rw [mem_region]
    have eq : s.cut b i 2 = s.a i := by cases e : b i <;> simp [cut, offset, e]
    omega
  sep i _ j _ r x t y hx hy near := by
    rcases lt_trichotomy i j with lt | eq | gt
    · have := s.spaced b lt hx hy
      rcases near with ⟨rfl, _, _⟩ | _ <;> (try simp at this) <;> omega
    · exact eq
    · have := s.spaced b gt hy hx
      rcases near with ⟨rfl, _, _⟩ | _ <;> (try simp at this) <;> omega

private theorem diagonal (i : ℕ) (hi : i < s.n) :
    ∃ r t, (r, s.a i + s.len i) ∈ s.region b i ∧
      (t, s.a i + s.len i + 1) ∈ s.region b (i + 1) ∧ (r + 1 = t ∨ t + 1 = r) := by
  have hb := s.big i
  have ha := s.big (i + 1)
  have hle : i + 1 ≤ s.n := hi
  have step := s.step i
  have step' := s.step (i + 1)
  cases e : b (i + 1)
  · refine ⟨0, 1, ?_, ?_, .inl rfl⟩ <;> rw [mem_region] <;>
      simp [cut, offset, e, hle] <;> split_ifs <;> omega
  · refine ⟨1, 0, ?_, ?_, .inr rfl⟩ <;> rw [mem_region] <;>
      simp [cut, offset, e, hle] <;> split_ifs <;> omega


private def points (F : Finset (ℕ × ℕ)) : Set (ℤ × ℤ) :=
  (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) '' (F : Set (ℕ × ℕ))

private theorem points_size (F : Finset (ℕ × ℕ)) : (points F).ncard = F.card := by
  unfold points
  rw [Set.ncard_image_of_injective, Set.ncard_coe_finset]
  rintro ⟨a, b⟩ ⟨c, d⟩ e
  simpa using e

private theorem same_size {F G : Finset (ℕ × ℕ)} (he : SameShape (points F) (points G)) :
    F.card = G.card := by
  obtain ⟨⟨a, c, d⟩, t, h⟩ := he
  rw [← points_size, ← points_size G, h, Set.ncard_image_of_injective]
  rintro ⟨x, y⟩ ⟨z, w⟩ e
  replace e := add_right_cancel e
  cases a <;> cases c <;> cases d <;> simp [latticeSymm] at e ⊢ <;> tauto

-- At the left extreme only row u is absent, and at the right only row v is present.
private def outline (a l u v : ℤ) : Set (ℤ × ℤ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ a ≤ p.2 ∧ p.2 ≤ a + l ∧
    (p.2 = a → p.1 ≠ u) ∧ (p.2 = a + l → p.1 = v)}

private theorem outline_eq {i : ℕ} (hi : 0 < i) (hi' : i < s.n) :
    points (s.region b i) = outline (s.a i) (s.len i) (b i).toNat (b (i + 1)).toNat := by
  ext ⟨r, x⟩
  simp only [points, Set.mem_image, mem_coe, Prod.exists, Prod.mk.injEq, outline, Set.mem_ofPred_eq,
    mem_region, cut, offset, s.step, hi, hi'.le, show i + 1 ≤ s.n from hi', Nat.add_pos_right,
    Nat.zero_lt_one, true_and]
  constructor
  · rintro ⟨k, y, ⟨hr, ha, hb⟩, rfl, rfl⟩
    split_ifs at * <;> omega
  · intro h
    refine ⟨r.toNat, x.toNat, ?_, by omega, by omega⟩
    split_ifs <;> omega

private theorem translate {a c l u v : ℤ} : SameShape (outline a l u v) (outline c l u v) := by
  refine ⟨(false, false, false), (0, c - a), Set.ext ?_⟩
  rintro ⟨r, x⟩
  simp [outline, latticeSymm]
  omega

private theorem distinguish {a c l u v z w : ℤ} (hl : 4 ≤ l)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) (h : SameShape (outline a l u v) (outline c l z w)) : u = z ∧ v = w := by
  obtain ⟨⟨sw, neg, rev⟩, ⟨m, n⟩, e⟩ := h
  have send (r x : ℤ) (hx : (r, x) ∈ outline a l u v) :
      latticeSymm (sw, neg, rev) (r, x) + (m, n) ∈ outline c l z w :=
    e.symm ▸ Set.mem_image_of_mem _ hx
  have A := send 2 a (by simp [outline]; omega)
  have B := send (1 - u) a (by simp [outline]; omega)
  have C := send v (a + l) (by simp [outline]; omega)
  have D := send 0 (a + 1) (by simp [outline]; omega)
  cases sw
  · simp only [latticeSymm, Bool.false_eq_true, ↓reduceIte, outline, Prod.mk_add_mk,
      Set.mem_ofPred_eq] at A B C D
    cases rev <;> cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at A B C D <;> omega
  · simp only [latticeSymm, ↓reduceIte, outline, Prod.mk_add_mk, Set.mem_ofPred_eq] at A C
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at A C <;> omega

private def Unique : Prop := ∀ i j, 0 < i → i < s.n → 0 < j → j < s.n →
  s.len i = s.len j → b i = b j → b (i + 1) = b (j + 1) → i = j

private theorem shapes : s.Unique b ↔ ∀ i ≤ s.n, ∀ j ≤ s.n, i ≠ j →
    ¬ SameShape (points (s.region b i)) (points (s.region b j)) := by
  constructor
  · intro hu i hi j hj ne he
    have h := same_size he
    rw [(s.packed b).large _ hi, (s.packed b).large _ hj, mass, mass] at h
    have h1 := s.big i
    have h2 := s.big j
    have hn := s.pos
    obtain ⟨h0i, hin, h0j, hjn, eq⟩ : 0 < i ∧ i < s.n ∧ 0 < j ∧ j < s.n ∧ s.len i = s.len j := by
      split_ifs at h <;> omega
    rw [s.outline_eq b h0i hin, s.outline_eq b h0j hjn, ← eq] at he
    have bounds (z : Bool) : 0 ≤ (z.toNat : ℤ) ∧ (z.toNat : ℤ) ≤ 1 := by cases z <;> decide
    obtain ⟨e₁, e₂⟩ := distinguish (by omega) (bounds _) (bounds _) (bounds _) (bounds _) he
    have inj {x y : Bool} (e : (x.toNat : ℤ) = y.toNat) : x = y := by
      cases x <;> cases y <;> simp at *
    exact ne (hu _ _ h0i hin h0j hjn eq (inj e₁) (inj e₂))
  · intro h i j h0i hin h0j hjn eq e₁ e₂
    by_contra ne
    apply h i hin.le j hjn.le ne
    rw [s.outline_eq b h0i hin, s.outline_eq b h0j hjn, eq, e₁, e₂]
    exact translate


/-! ### Passing between the puzzle's components and the strip -/

variable {s b} {I : ChainedBlockInstance} {B : Set (Cell I)}

private def xy (p : Cell I) : ℕ × ℕ := (p.1.val, p.2.val)

private theorem xy_inj : Function.Injective (xy (I := I)) := by
  intro p q e
  exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))

private noncomputable def sites (c : Block I B) :=
  (blockCells c).toFinite.toFinset.image xy

private theorem site_mem {q : ℕ × ℕ} {c : Block I B} :
    q ∈ sites c ↔ ∃ p ∈ blockCells c, xy p = q := by simp [sites]

private theorem sites_size (c : Block I B) : (sites c).card = (blockCells c).ncard := by
  rw [sites, card_image_of_injective _ xy_inj, Set.ncard_eq_toFinset_card]

private theorem sites_coords (c : Block I B) : points (sites c) = coords (blockCells c) := by
  unfold points sites coords
  rw [coe_image, Set.Finite.coe_toFinset, Set.image_image]
  rfl

private abbrev cc (p : B) := ((gridGraph I).induce B).connectedComponentMk p

private theorem cc_mem (p : B) : p.val ∈ blockCells (cc p) :=
  ⟨p, ((cc p).mem_supp_iff p).mpr rfl, rfl⟩

private def Near (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1) ∨
  (p.2 = q.2 ∧ p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1)

private theorem near_iff (p q : B) : Near (xy p.val) (xy q.val) ↔
    p = q ∨ ((gridGraph I).induce B).Adj p q := by
  rw [induce_adj, gridGraph, boxProd_adj, pathGraph_adj, pathGraph_adj, Subtype.ext_iff,
    Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [Near, xy]
  omega

private theorem linked {p q : Cell I} {c d : Block I B} (hp : p ∈ blockCells c)
    (hq : q ∈ blockCells d) (hn : Near (xy p) (xy q)) : c = d := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨u, hu, rfl⟩ := hq
  rw [← (c.mem_supp_iff v).mp hv, ← (d.mem_supp_iff u).mp hu]
  rcases (near_iff v u).mp hn with rfl | h
  · rfl
  exact ConnectedComponent.connectedComponentMk_eq_of_adj h

private structure Board (s : Strip) (I : ChainedBlockInstance) : Prop where
  height : rows I = 3
  width : cols I = s.w
  clues : ∀ p : Cell I, IsClue I p ↔ ∃ j ≤ s.n, xy p = (2, s.a j)
  value : ∀ (p : Cell I) j, j ≤ s.n → xy p = (2, s.a j) → (entry I p).2 = s.mass j

private theorem Board.cell (H : Board s I) {r x : ℕ} (hr : r < 3) (hx : x < s.w) :
    ∃ p : Cell I, xy p = (r, x) :=
  ⟨(⟨r, H.height.symm ▸ hr⟩, ⟨x, H.width.symm ▸ hx⟩), rfl⟩

private theorem neighbors {c : ℕ → Block I B}
    (he : ∀ i ≤ s.n, sites (c i) = s.region b i)
    (hin : ∀ i ≤ s.n, ∀ j ≤ s.n, c i = c j → i = j) (i : ℕ) (hi : i < s.n) :
    Touch (c i) (c (i + 1)) ∧ Touch (c (i + 1)) (c i) := by
  obtain ⟨r, t, hr, ht, h⟩ := s.diagonal b _ hi
  rw [← he i hi.le] at hr
  rw [← he (i + 1) hi] at ht
  obtain ⟨p, hp, ep⟩ := site_mem.mp hr
  obtain ⟨q, hq, eq⟩ := site_mem.mp ht
  have ne : c i ≠ c (i + 1) := fun e => Nat.ne_of_lt (Nat.lt_succ_self i) (hin i hi.le _ hi e)
  simp only [xy, Prod.mk.injEq] at ep eq
  exact ⟨⟨ne, p, hp, q, hq, by unfold CornerAdj; omega⟩,
    ⟨ne.symm, q, hq, p, hp, by unfold CornerAdj; omega⟩⟩

private theorem read_bits (H : Board s I) (h : ChainedBlockFeasible I) : ∃ b, s.Unique b := by
  classical
  obtain ⟨B, black, unique, size, _, distinct⟩ := h
  have ex (j : ℕ) : ∃ p : B, j ≤ s.n → xy p.val = (2, s.a j) := by
    let k := min j s.n
    have hk : k ≤ s.n := min_le_right _ _
    have hl := s.big k
    have hw := s.inside hk
    obtain ⟨p, hp⟩ := H.cell (r := 2) (x := s.a k) (by decide) (by omega)
    refine ⟨⟨p, black p ((H.clues p).mpr ⟨k, hk, hp⟩)⟩, fun hj => ?_⟩
    simpa [k, min_eq_left hj] using hp
  choose p hp using ex
  let c (j : ℕ) := cc (p j)
  have atClue (i : ℕ) (hi : i ≤ s.n) : (p i).val ∈ blockCells (c i) ∧ IsClue I (p i).val :=
    ⟨cc_mem _, (H.clues _).mpr ⟨i, hi, hp i hi⟩⟩
  have inj (i : ℕ) (hi : i ≤ s.n) (j : ℕ) (hj : j ≤ s.n) (e : c i = c j) : i = j := by
    have hpi := atClue i hi
    rw [e] at hpi
    have ee := congrArg xy ((unique _).unique hpi (atClue j hj))
    rw [hp i hi, hp j hj] at ee
    exact s.inc.injective (Prod.mk.inj ee).2
  have pack : s.Packing (fun i => sites (c i)) := by
    constructor
    · intro i _ r x hx
      obtain ⟨q, _, eq⟩ := site_mem.mp hx
      have hr := H.height
      have hw := H.width
      simp only [xy, Prod.mk.injEq] at eq
      omega
    · intro i hi
      have hv := H.value _ _ hi (hp i hi)
      rw [sites_size, size _ _ (atClue _ hi).1 (atClue _ hi).2, hv]
      rw [hv]
      have := s.mass_large i
      omega
    · exact fun i hi => site_mem.mpr ⟨_, (atClue _ hi).1, hp i hi⟩
    · intro i hi j hj r x t y hx hy hn
      obtain ⟨u, hu, eu⟩ := site_mem.mp hx
      obtain ⟨v, hv, ev⟩ := site_mem.mp hy
      exact inj i hi j hj (linked hu hv (by rw [eu, ev]; exact hn))
  obtain ⟨b, hb⟩ := forced pack
  have path (j : ℕ) (hj : j ≤ s.n) : (chainGraph I B).Reachable (c 0) (c j) := by
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      have ht := (neighbors hb inj j hj).1
      exact (ih (by omega)).trans (Adj.reachable ((fromRel_adj _ _ _).mpr ⟨ht.1, .inl ht⟩))
  refine ⟨b, (s.shapes b).mpr ?_⟩
  intro i hi j hj hij
  rw [← hb i hi, ← hb j hj, sites_coords, sites_coords]
  exact distinct _ _ (fun eq => hij (inj i hi j hj eq)) ((path i hi).symm.trans (path j hj))


private def paint (s : Strip) (b : ℕ → Bool) (I : ChainedBlockInstance) : Set (Cell I) :=
  {p | ∃ i ≤ s.n, xy p ∈ s.region b i}

private theorem realize (H : Board s I) (b : ℕ → Bool) :
    ∃ c : ℕ → Block I (paint s b I), ∀ i ≤ s.n, sites (c i) = s.region b i := by
  classical
  let D := paint s b I
  have cell {i : ℕ} (hi : i ≤ s.n) {q : ℕ × ℕ} (hq : q ∈ s.region b i) :
      ∃ p : D, xy p.val = q := by
    rcases q with ⟨r, x⟩
    have hb := (s.packed b).bound _ hi _ _ hq
    obtain ⟨p, hp⟩ := H.cell hb.1 hb.2
    exact ⟨⟨p, i, hi, hp.symm ▸ hq⟩, hp⟩
  have ex (i : ℕ) : ∃ p : D, i ≤ s.n → xy p.val = (1, s.a i + 1) := by
    obtain ⟨p, hp⟩ := cell (min_le_right i s.n) (s.core b _ 1 (by decide))
    exact ⟨p, fun hi => by simpa [min_eq_left hi] using hp⟩
  choose z hz using ex
  refine ⟨fun i => cc (z i), fun i hi => ?_⟩
  have step {p q : D} (adj : ((gridGraph I).induce D).Adj p q)
      (hp : xy p.val ∈ s.region b i) : xy q.val ∈ s.region b i := by
    obtain ⟨j, hj, hm⟩ := q.property
    have eq := (s.packed b).sep i hi j hj _ _ _ _ hp hm ((near_iff p q).mpr (.inr adj))
    rwa [eq]
  have move {p q : ℕ × ℕ} (hp : p ∈ sites (cc (z i))) (hq : q ∈ s.region b i)
      (hn : Near p q) : q ∈ sites (cc (z i)) := by
    obtain ⟨a, ha, ea⟩ := site_mem.mp hp
    obtain ⟨v, ev⟩ := cell hi hq
    have eq := linked ha (cc_mem v) (by rwa [ea, ev])
    rw [eq]
    exact site_mem.mpr ⟨_, cc_mem _, ev⟩
  apply Subset.antisymm
  · intro q hq
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := site_mem.mp hq
    have hr := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ u).mp hu).symm
    rw [reachable_iff_reflTransGen] at hr
    clear hu hq
    induction hr with
    | refl => rw [hz i hi]; exact s.core b _ _ (by decide)
    | tail _ adj ih => exact step adj ih
  · rintro ⟨r, x⟩ hx
    have hr := (mem_region.mp hx).1
    have h0 := s.core b i r hr
    have start : (r, s.a i + 1) ∈ sites (cc (z i)) :=
      move (site_mem.mpr ⟨_, cc_mem _, hz i hi⟩) h0 (.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
    rw [mem_region] at h0 hx
    rcases le_total (s.a i + 1) x with le | le
    · induction x, le using Nat.le_induction with
      | base => exact start
      | succ x hle ih =>
        exact move (ih (by omega)) (mem_region.mpr hx) (.inl ⟨rfl, by dsimp; omega, le_rfl⟩)
    · have lo := (s.bump b i r).1
      exact move start (mem_region.mpr hx) (.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)

private theorem draw (H : Board s I) (hu : s.Unique b) : ChainedBlockFeasible I := by
  obtain ⟨c, hc⟩ := realize H b
  have mem (i : ℕ) (hi : i ≤ s.n) (p : Cell I) :
      p ∈ blockCells (c i) ↔ xy p ∈ s.region b i := by
    rw [← hc i hi, site_mem]
    exact ⟨fun h => ⟨p, h, rfl⟩, by rintro ⟨q, hq, e⟩; rwa [← xy_inj e]⟩
  have index {i j : ℕ} (hi : i ≤ s.n) (hj : j ≤ s.n) {p : Cell I}
      (hp : p ∈ blockCells (c i)) (e : xy p = (2, s.a j)) : i = j := by
    have hm := (mem _ hi _).mp hp
    rw [e] at hm
    exact (s.packed b).sep i hi j hj _ _ _ _ hm ((s.packed b).clue j hj)
      (.inl ⟨rfl, by omega, by omega⟩)
  have onto (u : Block I (paint s b I)) : ∃ i ≤ s.n, u = c i := by
    obtain ⟨p, rfl⟩ := u.exists_rep
    obtain ⟨i, hi, hp⟩ := p.property
    exact ⟨i, hi, linked (cc_mem p) ((mem i hi _).mpr hp) (.inl ⟨rfl, by omega, by omega⟩)⟩
  have mark (i : ℕ) (hi : i ≤ s.n) : ∃ p ∈ blockCells (c i), xy p = (2, s.a i) :=
    site_mem.mp ((hc i hi).symm ▸ (s.packed b).clue i hi)
  have inj (i : ℕ) (hi : i ≤ s.n) (j : ℕ) (hj : j ≤ s.n) (he : c i = c j) : i = j := by
    obtain ⟨p, hp, ep⟩ := mark j hj
    exact index hi hj (he.symm ▸ hp) ep
  refine ⟨paint s b I, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, e⟩ := (H.clues _).mp hp
    exact ⟨i, hi, e.symm ▸ (s.packed b).clue _ hi⟩
  · intro u
    obtain ⟨i, hi, rfl⟩ := onto u
    obtain ⟨p, hp, ep⟩ := mark i hi
    refine ⟨p, ⟨hp, (H.clues _).mpr ⟨i, hi, ep⟩⟩, ?_⟩
    rintro q ⟨hq, hq'⟩
    obtain ⟨j, hj, eq⟩ := (H.clues _).mp hq'
    obtain rfl := index hi hj hq eq
    exact xy_inj (eq.trans ep.symm)
  · intro u p hp hcl _
    obtain ⟨i, hi, rfl⟩ := onto u
    obtain ⟨j, hj, ep⟩ := (H.clues _).mp hcl
    obtain rfl := index hi hj hp ep
    rw [← sites_size, hc _ hi, (s.packed b).large _ hi, H.value _ _ hi ep]
  · intro u
    obtain ⟨i, hi, rfl⟩ := onto u
    cases i with
    | zero => exact ⟨_, (neighbors hc inj 0 s.pos).1⟩
    | succ i => exact ⟨_, (neighbors hc inj i hi).2⟩
  · intro u v ne _
    obtain ⟨i, hi, rfl⟩ := onto u
    obtain ⟨j, hj, rfl⟩ := onto v
    rw [← sites_coords, ← sites_coords, hc _ hi, hc _ hj]
    exact (s.shapes b).mp hu _ hi _ hj (fun e => ne (congrArg c e))

end Strip


/-! ### Lists of block labels -/

private abbrev Tag := ℕ × ℕ
private abbrev Val := Tag → Bool × Bool

-- Each occurrence has two wire lengths. Role 8 tests the clause, role 9 is a spacer.
private def key (t : Tag) : ℕ :=
  if t.2 < 8 then 4 * t.1 + t.2 % 4 / 2 else if t.2 = 8 then 4 * (t.1 / 3) + 2 else 4 * t.1 + 3

private def Link (v : Val) (u t : Tag) : Prop := u.2 = 9 ∨ t.2 = 9 ∨ (v u).2 = (v t).1

private def Fresh (l : List Tag) (v : Val) : Prop :=
  ∀ u ∈ l, ∀ t ∈ l, key u = key t → v u = v t → u = t

private def Fits (l : List Tag) : Prop := ∃ v, l.IsChain (Link v) ∧ Fresh l v

private def Walks (l : List Tag) : Prop := ∃ b : ℕ → Bool, ∀ i j (hi : i < l.length)
    (hj : j < l.length), key l[i] = key l[j] → b i = b j → b (i + 1) = b (j + 1) → i = j

private theorem walks_iff {l : List Tag} (hn : l.Nodup) (roles : ∀ t ∈ l, t.2 ≤ 9) :
    Walks l ↔ Fits l := by
  constructor
  · rintro ⟨b, hb⟩
    let v : Val := fun t => (b (l.idxOf t), b (l.idxOf t + 1))
    have get (i : ℕ) (hi : i < l.length) : v l[i] = (b i, b (i + 1)) := by
      have h := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
      have e : l.idxOf l[i] = i := hn.getElem_inj_iff.mp (List.getElem_idxOf h)
      simp [v, e]
    refine ⟨v, List.isChain_iff_getElem.mpr ?_, ?_⟩
    · intro i hi
      exact .inr (.inr (by rw [get i (by omega), get (i + 1) hi]))
    · intro u hu t ht e eq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      rw [get i hi, get j hj] at eq
      exact hn.getElem_inj_iff.mpr (hb i j hi hj e (Prod.mk.inj eq).1 (Prod.mk.inj eq).2)
  · rintro ⟨v, hc, hv⟩
    let atD (i : ℕ) := l.getD i (0, 9)
    let b (i : ℕ) := if (atD i).2 = 9 then (v (atD (i - 1))).2 else (v (atD i)).1
    have val (i : ℕ) (hi : i < l.length) (h : l[i].2 ≠ 9) : v l[i] = (b i, b (i + 1)) := by
      have d : atD i = l[i] := List.getD_eq_getElem _ _ hi
      have right : (v l[i]).2 = b (i + 1) := by
        simp only [b, Nat.add_sub_cancel, d]
        split
        · rfl
        · rename_i ne
          by_cases hj : i + 1 < l.length
          · have d' : atD (i + 1) = l[i + 1] := List.getD_eq_getElem _ _ hj
            rw [d'] at ne ⊢
            exact (((List.isChain_iff_getElem.mp hc) i hj).resolve_left h).resolve_left ne
          simp [atD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : l.length ≤ i + 1)] at ne
      exact Prod.ext (by simp [b, d, h]) right
    refine ⟨b, fun i j hi hj e h₁ h₂ => (hn.getElem_inj_iff (hi := hi) (hj := hj)).mp ?_⟩
    have a := roles _ (List.getElem_mem hi)
    have c := roles _ (List.getElem_mem hj)
    by_cases p : l[i].2 = 9 ∨ l[j].2 = 9
    · apply Prod.ext <;> unfold key at e <;> split_ifs at e <;> omega
    push Not at p
    exact hv _ (List.getElem_mem hi) _ (List.getElem_mem hj) e (by
      rw [val i hi p.1, val j hj p.2, h₁, h₂])

-- Rank a key by counting smaller entries rather than using its binary value as a length.
private def shorter (l : List Tag) (t : Tag) := l.filter fun u => decide (key u < key t)

private theorem rank_eq {l : List Tag} {x y : Tag} (hx : x ∈ l) (hy : y ∈ l) :
    (shorter l x).length = (shorter l y).length ↔ key x = key y := by
  have lt {u t : Tag} (hu : u ∈ l) (h : key u < key t) :
      (shorter l u).length < (shorter l t).length := by
    have hs : (shorter l u).Sublist (shorter l t) := by
      have eq : shorter l u = (shorter l t).filter (fun a => decide (key a < key u)) := by
        rw [shorter, shorter, List.filter_filter]
        congr 1
        funext a
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [eq]
      exact List.filter_sublist
    by_contra! he
    have eq := hs.eq_of_length_le he
    have hm : u ∈ shorter l t := by simp [shorter, hu, h]
    rw [← eq] at hm
    simp [shorter] at hm
  constructor
  · intro e
    exact le_antisymm (le_of_not_gt (fun h => (lt hy h).ne e.symm))
      (le_of_not_gt (fun h => (lt hx h).ne e))
  intro e
  simp [shorter, e]


private def base (l : List Tag) := 3 * (l.length + 1) + 5

private def spanOf (l : List Tag) (t : Tag) := base l + (shorter l t).length

private def lengths (l : List Tag) (i : ℕ) :=
  if i = 0 ∨ i = l.length + 1 then base l else spanOf l (l.getD (i - 1) (0, 0))

private def strip (l : List Tag) : Strip where
  n := l.length + 1
  pos := Nat.succ_pos _
  a := Nat.rec 0 (fun j x => x + lengths l j + 1)
  len := lengths l
  zero := rfl
  step _ := rfl
  big _ := by unfold lengths spanOf base; split <;> omega

private theorem len_key {l : List Tag} {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    (strip l).len (i + 1) = (strip l).len (j + 1) ↔ key l[i] = key l[j] := by
  change lengths l _ = lengths l _ ↔ _
  simp only [lengths, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_right_cancel_iff,
    hi.ne, hj.ne, or_self, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hj, spanOf, Nat.add_left_cancel_iff]
  exact rank_eq (List.getElem_mem hi) (List.getElem_mem hj)

private theorem strip_iff (l : List Tag) : (∃ b, (strip l).Unique b) ↔ Walks l := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun i => b (i + 1), fun i j hi hj e a c => ?_⟩
    exact Nat.succ.inj (hb (i + 1) (j + 1) (by omega) (Nat.succ_lt_succ hi) (by omega)
      (Nat.succ_lt_succ hj) ((len_key hi hj).mpr e) a c)
  · rintro ⟨b, hb⟩
    refine ⟨fun i => b (i - 1), ?_⟩
    rintro (_ | i) (_ | j) h0i hi h0j hj e a c <;> try omega
    change i + 1 < l.length + 1 at hi
    change j + 1 < l.length + 1 at hj
    replace hi := Nat.lt_of_succ_lt_succ hi
    replace hj := Nat.lt_of_succ_lt_succ hj
    exact congrArg Nat.succ (hb i j hi hj ((len_key hi hj).mp e) a c)

private abbrev Row := List (Bool × ℕ)
private def blank : Bool × ℕ := (false, 0)
private def chunk (k m : ℕ) : Row := (true, m) :: List.replicate k blank

private def chunks (l : List Tag) : List Row :=
  chunk (base l) (3 * base l + 1) ::
    (l.map (fun t => chunk (spanOf l t) (3 * spanOf l t)) ++ [chunk (base l - 1) (3 * base l - 1)])

private theorem chunks_len (l : List Tag) : (chunks l).length = (strip l).n + 1 := by
  change _ = l.length + 1 + 1
  simp [chunks]

private theorem chunks_at (l : List Tag) (j : ℕ) (hj : j ≤ (strip l).n) :
    (chunks l)[j]'(by rw [chunks_len]; omega) =
      chunk ((strip l).len j - if j = (strip l).n then 1 else 0) ((strip l).mass j) := by
  change j ≤ l.length + 1 at hj
  simp only [Strip.mass, show (strip l).n = l.length + 1 from rfl,
    show (strip l).len = lengths l from rfl, lengths]
  cases j with
  | zero => simp [chunks]
  | succ j =>
    simp only [chunks, List.getElem_cons_succ]
    rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hj) with h | h
    · rw [List.getElem_append_left (by simp [h]), List.getElem_map]
      simp [h.ne, List.getElem?_eq_getElem h]
    · subst j
      rw [List.getElem_append_right (by simp)]
      simp

private theorem starts (l : List Tag) (j : ℕ) (hj : j ≤ (strip l).n) :
    ((chunks l).take j).flatten.length = (strip l).a j := by
  induction j with
  | zero => simp [(strip l).zero]
  | succ j ih =>
    rw [List.take_succ_eq_append_getElem (by rw [chunks_len]; omega), List.flatten_append,
      List.length_append, ih (by omega), chunks_at l j (by omega), (strip l).step]
    simp [chunk, show j ≠ (strip l).n by omega, Nat.add_assoc]

private theorem row_len (l : List Tag) : (chunks l).flatten.length = (strip l).w := by
  let s := strip l
  have h := s.big s.n
  change (chunks l).flatten.length = s.a (s.n + 1) - 1
  rw [s.step]
  have eq : (chunks l).take (s.n + 1) = chunks l := by rw [← show (chunks l).length = s.n + 1 from
    chunks_len l, List.take_length]
  rw [← eq, List.take_succ_eq_append_getElem (by rw [chunks_len]; exact Nat.lt_succ_self _),
    List.flatten_append, List.length_append, starts l s.n le_rfl, chunks_at l s.n le_rfl]
  simp only [show (strip l).n = s.n from rfl, ↓reduceIte, List.flatten_cons, List.flatten_nil,
    List.append_nil, chunk, List.length_cons, List.length_replicate]
  unfold s at *
  omega

private theorem row_entry (l : List Tag) (x : ℕ) (hx : x < (strip l).w) :
    ∃ i ≤ (strip l).n, (∀ j ≤ (strip l).n, x = (strip l).a j → i = j) ∧
      (chunks l).flatten.getD x blank =
        if x = (strip l).a i then (true, (strip l).mass i) else blank := by
  let s := strip l
  have low (k : ℕ) (hk : x < s.a k) : ∃ i < k, s.a i ≤ x ∧ x < s.a (i + 1) := by
    induction k with
    | zero => rw [s.zero] at hk; omega
    | succ k ih =>
      rcases lt_or_ge x (s.a k) with lt | le
      · obtain ⟨i, hi, he⟩ := ih lt
        exact ⟨i, by omega, he⟩
      exact ⟨k, by omega, le, hk⟩
  change x < s.a (s.n + 1) - 1 at hx
  obtain ⟨i, hi, hl, hu⟩ := low (s.n + 1) (by omega)
  replace hi := Nat.le_of_lt_succ hi
  refine ⟨i, hi, fun j _ hj => ?_, ?_⟩
  · change x = s.a j at hj
    have := s.inc.le_iff_le.mp (hl.trans hj.le)
    have := s.inc.lt_iff_lt.mp (hj.ge.trans_lt hu)
    omega
  have part := List.take_append_drop (i + 1) (chunks l)
  rw [List.take_succ_eq_append_getElem (by rw [chunks_len]; exact Nat.lt_succ_of_le hi),
    chunks_at l i hi, List.append_assoc, List.singleton_append] at part
  rw [← part, List.flatten_append, List.flatten_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [starts l _ hi]; exact hl), starts l _ hi]
  change _ = if x = s.a i then (true, s.mass i) else blank
  have hb : x - s.a i < (chunk (s.len i - if i = s.n then 1 else 0) (s.mass i)).length := by
    rw [s.step] at hu
    simp only [chunk, List.length_cons, List.length_replicate]
    split
    · rename_i he
      subst i
      rw [s.step] at hx
      omega
    omega
  rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb, Option.getD_some]
  by_cases he : x = s.a i
  · subst x
    simp [chunk, s]
  · rw [ite_eq_right_iff.mpr (fun h => (he h).elim)]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show x - s.a i ≠ 0 by omega)
    change (chunk (s.len i - if i = s.n then 1 else 0) (s.mass i))[x - s.a i] = blank
    simp [chunk, hk]

private def grid (l : List Tag) : ChainedBlockInstance :=
  let r := (chunks l).flatten
  [r.map (fun _ => blank), r.map (fun _ => blank), r]

private theorem board (l : List Tag) : (strip l).Board (grid l) ∧ WellFormed (grid l) := by
  have width : cols (grid l) = (strip l).w := by
    change ((chunks l).flatten.map fun _ => blank).length = _
    rw [List.length_map, row_len]
  have get (p : Cell (grid l)) : entry (grid l) p =
      if p.1.val = 2 then (chunks l).flatten.getD p.2 blank else blank := by
    have hr : p.1.val < 3 := p.1.isLt
    have he : p.1.val = 0 ∨ p.1.val = 1 ∨ p.1.val = 2 := by omega
    have em : ((chunks l).flatten.map (fun _ => blank)).getD p.2 blank = blank :=
      List.getD_map _ blank (fun _ => blank)
    rcases he with h | h | h <;> rw [entry, h] <;> first | exact em | rfl
  have hx (p : Cell (grid l)) : p.2.val < (strip l).w := lt_of_lt_of_eq p.2.isLt width
  refine ⟨⟨rfl, width, ?_, ?_⟩, ?_⟩
  · intro p
    obtain ⟨i, hi, hh⟩ := row_entry _ _ (hx p)
    rw [IsClue, get, hh.2]
    simp only [Strip.xy, Prod.mk.injEq]
    constructor
    · intro h
      split_ifs at h <;> first | exact ⟨i, hi, by omega⟩ | cases h
    · rintro ⟨j, hj, hr, hj'⟩
      rw [hh.1 j hj hj', ite_eq_left hr, ite_eq_left hj']
  · intro p j hj ep
    obtain ⟨i, hi, hh⟩ := row_entry _ _ (hx p)
    obtain ⟨hr, he⟩ := Prod.mk.inj ep
    rw [get, hh.2, hh.1 _ hj he, ite_eq_left hr, ite_eq_left he]
  · refine ⟨?_, ?_⟩
    · intro r hr
      simp only [grid, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rw [width] <;>
        first | exact row_len l | rw [List.length_map, row_len]
    have all : ∀ e ∈ (chunks l).flatten, e.1 = false → e.2 = 0 := by
      intro e he
      obtain ⟨r, hr, her⟩ := List.mem_flatten.mp he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      rw [chunks_at l i (by rw [chunks_len] at hi; omega)] at her
      simp only [chunk, List.mem_cons, List.mem_replicate, ne_eq] at her
      rcases her with rfl | ⟨_, rfl⟩ <;> simp [blank]
    intro r hr e he
    simp only [grid, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; simp [blank]
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; simp [blank]
    · exact all e he


/-! ### Copying bits and testing clauses -/

-- Four distinct transitions, two consecutive at each end of a wire,
-- must flip the bit twice, with opposite starting bits at the two ends.
private theorem flip_pair : ∀ a b c x y z : Bool,
    (a, b) ≠ (b, c) → (a, b) ≠ (x, y) → (a, b) ≠ (y, z) → (b, c) ≠ (x, y) →
    (b, c) ≠ (y, z) → (x, y) ≠ (y, z) → c = !a ∧ x = !a ∧ z = a := by
  intro a b c x y z
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

private abbrev Occ := ℕ × ℕ

private def feed (p : Occ) : List Tag := [(p.2, 0), (p.2, 1), (p.2, 2), (p.2, 3)]
private def tap (p : Occ) : List Tag :=
  [(2 * p.2 + 1, 9), (p.2, 4), (p.2, 5), (p.2, 6), (p.2, 7), (p.2, 8)]
private def group (xs : List ℕ) (v : ℕ) := xs.zipIdx.filter fun p => decide (p.1 = v)
private def run (xs : List ℕ) (v : ℕ) : List Tag := (2 * v, 9) :: (group xs v).flatMap feed
-- Group the four source blocks of each occurrence by variable. The matching
-- four blocks at the tap transmit the complement of the source bit to role 8.
-- A spacer lets the next run or tap start with either bit.
private def net (n : ℕ) (xs : List ℕ) :=
  (List.range n).flatMap (run xs) ++ xs.zipIdx.flatMap tap

private theorem mem_group {xs : List ℕ} {v : ℕ} {p : Occ} :
    p ∈ group xs v ↔ p ∈ xs.zipIdx ∧ p.1 = v := by simp [group]

private theorem which_run {xs : List ℕ} {v : ℕ} {t : Tag} (h : t ∈ run xs v) :
    t = (2 * v, 9) ∨ t.2 < 4 ∧ xs[t.1]? = some v := by
  rw [run, List.mem_cons] at h
  refine h.imp_right ?_
  intro he
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp he
  obtain ⟨hm, rfl⟩ := mem_group.mp hp
  rw [List.mem_zipIdx_iff_getElem?] at hm
  simp only [feed, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨by simp, hm⟩

private theorem which_tap {p : Occ} {t : Tag} (h : t ∈ tap p) :
    t = (2 * p.2 + 1, 9) ∨ t.1 = p.2 ∧ 4 ≤ t.2 ∧ t.2 ≤ 8 := by
  simp only [tap, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem net_nodup (n : ℕ) (xs : List ℕ) : (net n xs).Nodup := by
  have indices : xs.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) :=
    List.pairwise_map.mp (List.nodup_zipIdx_map_snd xs)
  have hrun (v : ℕ) : (run xs v).Nodup := by
    rw [run, List.nodup_cons]
    constructor
    · simp [List.mem_flatMap, feed]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun p _ => by simp [feed], ?_⟩
    apply List.Pairwise.imp _ (indices.filter (fun p => decide (p.1 = v)))
    intro a b ne u hu t ht e
    have fst (p : Occ) (q : Tag) (hq : q ∈ feed p) : q.1 = p.2 := by
      simp only [feed, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    exact ne ((fst _ _ hu).symm.trans ((congrArg Prod.fst e).trans (fst _ _ ht)))
  rw [net, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun v _ => hrun v, List.nodup_range.imp ?_⟩
    rintro v w ne u hu _ ht rfl
    rcases which_run hu with rfl | ⟨a, b⟩ <;> rcases which_run ht with e | ⟨c, d⟩
    · exact ne (by simp at e; omega)
    · simp at c
    · simp [e] at a
    exact ne (Option.some.inj (b.symm.trans d))
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun p _ => by simp [tap], indices.imp ?_⟩
    rintro p q ne t ht _ hu rfl
    apply ne
    rcases which_tap ht with rfl | ⟨a, b, c⟩ <;> rcases which_tap hu with e | ⟨d, f, g⟩
    · simp at e; omega
    · simp at g
    · simp [e] at c
    omega
  · rintro t ht _ hu rfl
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp ht
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hu
    rcases which_run hv with rfl | ⟨a, b⟩ <;> rcases which_tap hp with e | ⟨c, d, f⟩
    · simp at e; omega
    · simp at f
    · simp [e] at a
    omega

private theorem which_net {n : ℕ} {xs : List ℕ} {t : Tag} (h : t ∈ net n xs) :
    t.2 = 9 ∨ t.2 ≤ 8 ∧ t.1 < xs.length := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
    rcases which_run hv with rfl | ⟨a, b⟩
    · exact .inl rfl
    exact .inr ⟨by omega, (List.getElem?_eq_some_iff.mp b).choose⟩
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp h
  rcases which_tap ht with rfl | ⟨a, _, c⟩
  · exact .inl rfl
  rw [List.mem_zipIdx_iff_getElem?] at hp
  exact .inr ⟨c, a.symm ▸ (List.getElem?_eq_some_iff.mp hp).choose⟩


private theorem split_chain {α : Type} (v : Val) (l : List α) (f : α → List Tag)
    (g : α → ℕ) (r : List Tag) :
    ((l.flatMap fun p => (g p, 9) :: f p) ++ r).IsChain (Link v) ↔
    (∀ p ∈ l, (f p).IsChain (Link v)) ∧ r.IsChain (Link v) ∧
      (∀ x ∈ (l.flatMap fun p => (g p, 9) :: f p).getLast?, ∀ y ∈ r.head?, Link v x y) := by
  rw [List.isChain_append]
  suffices ((l.flatMap fun p => (g p, 9) :: f p)).IsChain (Link v) ↔
      ∀ p ∈ l, (f p).IsChain (Link v) by rw [this]
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.flatMap_cons, List.isChain_append, List.isChain_cons, ih, List.forall_mem_cons]
    have hl (t : Tag) : Link v (g p, 9) t := .inl rfl
    have hr : ∀ y ∈ (l.flatMap fun p => (g p, 9) :: f p).head?, ∀ x, Link v x y := by
      cases l with
      | nil => simp
      | cons q l => simp [Link]
    exact ⟨fun h => ⟨h.1.2, h.2.1⟩,
      fun h => ⟨⟨fun _ _ => hl _, h.1⟩, h.2, fun _ _ y hy => hr y hy _⟩⟩

private theorem net_chain {n : ℕ} {xs : List ℕ} {v : Val} :
    (net n xs).IsChain (Link v) ↔
      (∀ a < n, ((group xs a).flatMap feed).IsChain (Link v)) ∧
      ∀ p ∈ xs.zipIdx, (tap p).IsChain (Link v) := by
  have sep : ∀ y ∈ (xs.zipIdx.flatMap tap).head?, ∀ x, Link v x y := by
    cases xs.zipIdx with
    | nil => simp
    | cons p ps => simp [tap, Link]
  have taps : (xs.zipIdx.flatMap tap).IsChain (Link v) ↔
      ∀ p ∈ xs.zipIdx, (tap p).IsChain (Link v) := by
    generalize xs.zipIdx = ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, List.isChain_append, List.forall_mem_cons, ih]
      have h : ∀ y ∈ (ps.flatMap tap).head?, ∀ x, Link v x y := by
        cases ps with
        | nil => simp
        | cons q qs => simp [tap, Link]
      exact ⟨fun e => ⟨e.1, e.2.1⟩, fun e => ⟨e.1, e.2, fun _ _ y hy => h y hy _⟩⟩
  unfold net run
  rw [split_chain v (List.range n) (fun a => (group xs a).flatMap feed) (fun a => 2 * a), taps]
  simp only [List.mem_range]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ y hy => sep y hy _⟩⟩

private def Distinct (xs : List ℕ) (x z : ℕ → Bool) : Prop :=
  ∀ i j, i < xs.length → j < xs.length → i / 3 = j / 3 →
    x (xs.getD i 0) = x (xs.getD j 0) → z i = z j → i = j

private def wire (a : Bool) (k : ℕ) : Bool × Bool :=
  let x := if k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 then !a else a
  (x, if k % 2 = 0 then x else !x)

private def signal (xs : List ℕ) (x z : ℕ → Bool) (t : Tag) : Bool × Bool :=
  if t.2 = 8 then (x (xs.getD t.1 0), z t.1) else wire (x (xs.getD t.1 0)) t.2

private theorem wave {n : ℕ} {xs : List ℕ} {x z : ℕ → Bool} (h : Distinct xs x z) :
    Fits (net n xs) := by
  let v := signal xs x z
  have atPos (p : Occ) (hp : p ∈ xs.zipIdx) : xs.getD p.2 0 = p.1 := by
    rw [List.mem_zipIdx_iff_getElem?] at hp
    simp [List.getD_eq_getElem?_getD, hp]
  refine ⟨v, net_chain.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a _
    have on (p : Occ) (hp : p ∈ group xs a) : xs.getD p.2 0 = a :=
      (atPos _ (mem_group.mp hp).1).trans (mem_group.mp hp).2
    generalize group xs a = l at *
    induction l with
    | nil => simp
    | cons p ps ih =>
      have ep := on p (by simp)
      specialize ih (fun q hq => on q (List.mem_cons_of_mem _ hq))
      rw [List.flatMap_cons, List.isChain_append]
      refine ⟨by simp [feed, Link, v, signal, wire], ih, ?_⟩
      cases ps with
      | nil => simp
      | cons q qs =>
        have eq := on q (by simp)
        simp only [List.getD_eq_getElem?_getD] at ep eq
        simp [feed, Link, v, signal, wire, ep, eq]
  · intro p _
    simp [tap, Link, v, signal, wire]
  · rintro ⟨i, k⟩ hi ⟨j, r⟩ hj hk he
    have a := which_net hi
    have c := which_net hj
    simp only [key] at hk
    simp only at a c
    have small : ∀ a : Bool, ∀ i j : Fin 8, i.val % 4 / 2 = j.val % 4 / 2 →
        wire a i.val = wire a j.val → i.val = j.val := by decide
    by_cases u : k < 8
    · obtain ⟨rfl, hr, eq⟩ : i = j ∧ r < 8 ∧ k % 4 / 2 = r % 4 / 2 := by split_ifs at hk <;> omega
      simp only [v, signal, show k ≠ 8 by omega, show r ≠ 8 by omega, ↓reduceIte] at he
      exact Prod.ext rfl (small _ ⟨k, u⟩ ⟨r, hr⟩ eq he)
    by_cases w : k = 8
    · obtain ⟨rfl, rfl, eq⟩ : k = 8 ∧ r = 8 ∧ i / 3 = j / 3 := by split_ifs at hk <;> omega
      simp only [v, signal, ↓reduceIte, Prod.mk.injEq] at he
      exact Prod.ext (h i j (by omega) (by omega) eq he.1 he.2) rfl
    apply Prod.ext <;> dsimp <;> split_ifs at hk <;> omega


private theorem flip_of_pairs {a b c d : Bool × Bool} (ab : a.2 = b.1) (cd : c.2 = d.1)
    (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : a ≠ d) (h₄ : b ≠ c) (h₅ : b ≠ d) (h₆ : c ≠ d) :
    b.2 = !a.1 ∧ c.1 = !a.1 ∧ d.2 = a.1 := by
  rcases a with ⟨a, b'⟩
  rcases b with ⟨b, u⟩
  rcases c with ⟨c, d'⟩
  rcases d with ⟨d, v⟩
  dsimp at ab cd
  subst b d
  exact flip_pair _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆

private theorem through {v : Val} {p : Occ} {l : List Tag}
    (hf : (feed p).IsChain (Link v)) (ht : (tap p).IsChain (Link v))
    (fresh : Fresh l v) (all : ∀ k ≤ 8, (p.2, k) ∈ l) :
    (v (p.2, 0)).1 = (v (p.2, 3)).2 ∧ (v (p.2, 8)).1 = !(v (p.2, 0)).1 := by
  simp only [feed, List.isChain_cons_cons, Link, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    false_or, Nat.reduceEqDiff, List.IsChain.singleton, and_true] at hf
  simp only [tap, List.isChain_cons_cons, Link, Nat.reduceEqDiff, false_or, true_or,
    List.IsChain.singleton, and_true, true_and] at ht
  obtain ⟨h01, h12, h23⟩ := hf
  obtain ⟨h45, _, h67, h78⟩ := ht
  have neq (a b : ℕ) (ha : a < 8) (hb : b < 8) (hne : a ≠ b)
      (e : a % 4 / 2 = b % 4 / 2) : v (p.2, a) ≠ v (p.2, b) := fun eq =>
    hne (Prod.mk.inj (fresh _ (all a (by omega)) _ (all b (by omega))
      (by simp [key, ha, hb, e]) eq)).2
  have f := flip_of_pairs h01 h45 (by apply neq <;> decide) (by apply neq <;> decide)
    (by apply neq <;> decide) (by apply neq <;> decide)
    (by apply neq <;> decide) (by apply neq <;> decide)
  have g := flip_of_pairs h23 h67 (by apply neq <;> decide) (by apply neq <;> decide)
    (by apply neq <;> decide) (by apply neq <;> decide)
    (by apply neq <;> decide) (by apply neq <;> decide)
  rw [← h78, g.2.2, g.1, ← h12, f.1, Bool.not_not]
  exact ⟨rfl, rfl⟩

private theorem read_run {v : Val} {l : List Occ}
    (hc : (l.flatMap feed).IsChain (Link v))
    (h : ∀ p ∈ l, (feed p).IsChain (Link v) →
      (v (p.2, 0)).1 = (v (p.2, 3)).2 ∧ (v (p.2, 8)).1 = !(v (p.2, 0)).1) :
    ∃ a : Bool, ∀ p ∈ l, (v (p.2, 0)).1 = !a ∧ (v (p.2, 8)).1 = a := by
  induction l with
  | nil => exact ⟨false, by simp⟩
  | cons p ps ih =>
    rw [List.flatMap_cons, List.isChain_append] at hc
    obtain ⟨eq, ea⟩ := h p (by simp) hc.1
    obtain ⟨a, ha⟩ := ih hc.2.1 (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨!(v (p.2, 0)).1, ?_⟩
    rw [List.forall_mem_cons]
    refine ⟨⟨by simp, ea⟩, ?_⟩
    cases ps with
    | nil => simp
    | cons q qs =>
      have el := hc.2.2 _ (by simp [feed] : (p.2, 3) ∈ (feed p).getLast?)
        _ (by simp [feed] : (q.2, 0) ∈ ((q::qs).flatMap feed).head?)
      simp only [Link, Nat.reduceEqDiff, OfNat.zero_ne_ofNat, false_or] at el
      rw [eq, el, (ha q (by simp)).1, Bool.not_not]
      simp only [Bool.not_not]
      exact ha

private theorem recover {n : ℕ} {xs : List ℕ} (bound : ∀ a ∈ xs, a < n) (h : Fits (net n xs)) :
    ∃ x z, Distinct xs x z := by
  obtain ⟨v, hc, hv⟩ := h
  obtain ⟨feeds, taps⟩ := net_chain.mp hc
  have visible (p : Occ) (hp : p ∈ xs.zipIdx) (k : ℕ) (hk : k ≤ 8) : (p.2, k) ∈ net n xs := by
    by_cases b : k < 4
    · have a : p.1 ∈ xs := by
        obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
        exact e ▸ List.getElem_mem hi
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr (bound _ a), List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨p, mem_group.mpr ⟨hp, rfl⟩, by simp [feed]; omega⟩)⟩
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨p, hp, by simp [tap]; omega⟩
  have uniform (a : ℕ) : ∃ x, ∀ p ∈ group xs a, (v (p.2, 8)).1 = x := by
    by_cases ha : a < n
    · obtain ⟨x, hx⟩ := read_run (feeds _ ha) (fun p hp hf =>
        through hf (taps p (mem_group.mp hp).1) hv (visible _ (mem_group.mp hp).1))
      exact ⟨x, fun p hp => (hx _ hp).2⟩
    refine ⟨false, fun p hp => ?_⟩
    obtain ⟨hm, rfl⟩ := mem_group.mp hp
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
    exact (ha (bound _ (e ▸ List.getElem_mem hi))).elim
  choose x hx using uniform
  have occ (i : ℕ) (hi : i < xs.length) : (xs.getD i 0, i) ∈ xs.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hi]
  have val (i : ℕ) (hi : i < xs.length) : (v (i, 8)).1 = x (xs.getD i 0) :=
    hx _ _ (mem_group.mpr ⟨occ i hi, rfl⟩)
  refine ⟨x, fun i => (v (i, 8)).2, fun i j hi hj e a c => ?_⟩
  have eq := hv _ (visible _ (occ i hi) 8 le_rfl) _ (visible _ (occ j hj) 8 le_rfl)
    (by simp [key, e]) (Prod.ext ((val i hi).trans (a.trans (val j hj).symm)) c)
  exact (Prod.mk.inj eq).1


private abbrev Triple := ℕ × ℕ × ℕ
private def expand (t : Triple) : List ℕ := [t.1, t.2.1, t.2.2]
private def Mixed (x : ℕ → Bool) (t : Triple) : Prop :=
  ¬ (x t.1 = x t.2.1 ∧ x t.2.1 = x t.2.2)

-- There are only two possible right bits per left bit. Thus the three
-- clause blocks can have distinct pairs exactly when their left bits vary.
private theorem three_bits (a b c : Bool) :
    (∃ u v w : Bool, (a, u) ≠ (b, v) ∧ (a, u) ≠ (c, w) ∧ (b, v) ≠ (c, w)) ↔ ¬(a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem triple_test (ts : List Triple) (x : ℕ → Bool) :
    (∃ z, Distinct (ts.flatMap expand) x z) ↔ ∀ t ∈ ts, Mixed x t := by
  induction ts with
  | nil => simp [Distinct]
  | cons t ts ih =>
    rcases t with ⟨a, b, c⟩
    rw [List.flatMap_cons, List.forall_mem_cons, ← ih]
    let xs := ts.flatMap expand
    change (∃ z, Distinct (a::b::c::xs) x z) ↔ ¬(x a = x b ∧ x b = x c) ∧ ∃ z, Distinct xs x z
    rw [← three_bits]
    constructor
    · rintro ⟨z, h⟩
      have diff (i j : ℕ) (hi : i < 3) (hj : j < 3) (ne : i ≠ j) :
          (x ((a::b::c::xs).getD i 0), z i) ≠ (x ((a::b::c::xs).getD j 0), z j) := fun e =>
        ne (h i j (by simp; omega) (by simp; omega) (by omega) (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      refine ⟨⟨z 0, z 1, z 2, diff 0 1 (by decide) (by decide) (by decide),
        diff 0 2 (by decide) (by decide) (by decide), diff 1 2 (by decide) (by decide) (by decide)⟩,
        fun i => z (i + 3), fun i j hi hj eq hx hz => ?_⟩
      exact Nat.add_right_cancel (h (i + 3) (j + 3) (by simpa) (by simpa) (by omega) hx hz)
    · rintro ⟨⟨u, v, w, ab, ac, bc⟩, z, h⟩
      let z' := fun i => if i = 0 then u else if i = 1 then v else if i = 2 then w else z (i - 3)
      refine ⟨z', fun i j hi hj e hx hz => ?_⟩
      simp only [List.length_cons] at hi hj
      by_cases b₀ : i < 3
      · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
          simp [z'] at hx hz ⊢ <;> grind
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
      have eq : k = m := h _ _ (by omega) (by omega) (by omega) hx (by simpa [z'] using hz)
      omega

private theorem network_iff (n : ℕ) (ts : List Triple)
    (bound : ∀ a ∈ ts.flatMap expand, a < n) :
    Fits (net n (ts.flatMap expand)) ↔ ∃ x, ∀ t ∈ ts, Mixed x t := by
  simp only [← triple_test]
  exact ⟨recover bound, by rintro ⟨x, z, hz⟩; exact wave hz⟩


/-! ### Three colors from not-all-equal triples -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev GraphData := List Bool × Edges

private def vertex (i : ℕ) : Triple := (3 * i, 3 * i + 1, 3 * i + 2)
private def testEdge (n : ℕ) (e : ℕ × ℕ) (k : ℕ) : Triple := (3 * e.1 + k, 3 * e.2 + k, 3 * n)
private def triples (n : ℕ) (es : Edges) :=
  (List.range n).map vertex ++ es.flatMap fun e => (List.range 3).map (testEdge n e)

private theorem bound_triples {n : ℕ} {es : Edges} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ a ∈ (triples n es).flatMap expand, a < 3 * n + 1 := by
  intro a ha
  obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hi
    simp [expand, vertex] at hat
    omega
  obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp ht
  obtain ⟨k, hrange, rfl⟩ := List.mem_map.mp hk
  have hb := h _ he
  replace hk := List.mem_range.mp hrange
  simp [expand, testEdge] at hat
  omega

-- Use the bit at 3n as the reference. A vertex must match it at some color,
-- but the two ends of an edge cannot both match it at the same color.
private theorem colors {n : ℕ} {es : Edges} (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ x, ∀ t ∈ triples n es, Mixed x t) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨x, hx⟩
    have pick (i : ℕ) : ∃ k : Fin 3, i < n → x (3 * i + k.val) = x (3 * n) := by
      by_cases hi : i < n
      · have hm := hx (vertex i) (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
        simp only [Mixed, vertex] at hm
        by_cases h0 : x (3 * i) = x (3 * n)
        · exact ⟨0, fun _ => h0⟩
        by_cases h1 : x (3 * i + 1) = x (3 * n)
        · exact ⟨1, fun _ => h1⟩
        have diff (a b c d : Bool) (hne : ¬(a = b ∧ b = c)) (ha : a ≠ d) (hb : b ≠ d) : c = d := by
          cases a <;> cases b <;> cases c <;> cases d <;> simp_all only [not_true_eq_false,
            not_false_eq_true, Bool.false_eq_true, Bool.true_eq_false, true_and, and_true]
        exact ⟨2, fun _ => diff _ _ _ _ hm h0 h1⟩
      exact ⟨0, fun hi' => (hi hi').elim⟩
    choose c hc using pick
    refine ⟨c, fun e he eq => ?_⟩
    obtain ⟨ha, hb⟩ := h _ he
    have hu := hc e.1 ha
    rw [eq] at hu
    exact hx (testEdge n e (c e.2).val) (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e, he, List.mem_map.mpr ⟨_, List.mem_range.mpr (c e.2).isLt, rfl⟩⟩))
      ⟨hu.trans (hc e.2 hb).symm, hc e.2 hb⟩
  · rintro ⟨c, hc⟩
    let x (i : ℕ) := decide (i = 3 * n ∨ (c (i / 3)).val = i % 3)
    have eval (i k : ℕ) (hi : i < n) (hk : k < 3) : x (3 * i + k) = decide ((c i).val = k) := by
      have d : (3 * i + k) / 3 = i := by omega
      have m : (3 * i + k) % 3 = k := by omega
      simp [x, d, m, show 3 * i + k ≠ 3 * n by omega]
    have ref : x (3 * n) = true := by simp [x]
    refine ⟨x, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hi
      have e := eval i 0 hi (by decide)
      rw [Nat.add_zero] at e
      simp only [Mixed, vertex, e, eval i 1 hi (by decide), eval i 2 hi (by decide)]
      generalize c i = a
      fin_cases a <;> decide
    obtain ⟨e, he, hk⟩ := List.mem_flatMap.mp ht
    obtain ⟨k, hrange, rfl⟩ := List.mem_map.mp hk
    replace hk := List.mem_range.mp hrange
    simp only [Mixed, testEdge, eval _ k (h _ he).1 hk, eval _ k (h _ he).2 hk, ref]
    rintro ⟨eq, hb⟩
    exact hc e he (Fin.ext ((of_decide_eq_true (eq.trans hb)).trans (of_decide_eq_true hb).symm))

private def build (g : GraphData) :=
  grid (net (3 * g.1.length + 1) ((triples g.1.length g.2).flatMap expand))

private theorem correct (u : List Bool) (es : Edges)
    (hb : ∀ e ∈ es, e.1 < u.length ∧ e.2 < u.length ∧ e.1 ≠ e.2) :
    col3Dec (encodeE u.length es) = chainedBlockDec (bitEncode (build (u, es))) := by
  have he : ∀ e ∈ es, e.1 < u.length ∧ e.2 < u.length := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  let l := net (3 * u.length + 1) ((triples u.length es).flatMap expand)
  obtain ⟨H, hw⟩ := board l
  have eq : ChainedBlockFeasible (grid l) ↔ ∃ b, (strip l).Unique b :=
    ⟨Strip.read_bits H, by rintro ⟨b, hu⟩; exact Strip.draw H hu⟩
  have range : ∀ t ∈ l, t.2 ≤ 9 := fun t ht => by have := which_net ht; omega
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right he, colorable_iff_exists_colProper hb]
  change _ ↔ chainedBlockDec (bitEncode (grid l)) = true
  simp only [chainedBlockDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and, eq, strip_iff]
  rw [walks_iff (net_nodup _ _) range, network_iff _ _ (bound_triples he), colors he]


/-! ### Computing the strip on canonical encodings -/

private theorem filtered {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hl : PolyRaw l) (p : α → β → Bool)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) :
    PolyRaw (fun a => (l a).filter (p a)) := by
  have eq (f : β → Bool) (xs : List β) :
      xs.flatMap (fun b => if f b then [b] else []) = xs.filter f := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [List.filter_cons, ih]; split <;> simp
  exact (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr (fun _ => eq _ _)

private theorem poly_key : PolyRaw key := by
  have i : PolyRaw (fun t : Tag => t.1) := PolyRaw.fst
  have k : PolyRaw (fun t : Tag => t.2) := PolyRaw.snd
  have small := (k.pair (PolyRaw.const 8)).comp PolyRaw.natLt
  have eq := (k.pair (PolyRaw.const 8)).comp PolyRaw.natEq
  have a := (PolyRaw.const 4).natMul i
  have r := ((k.pair (PolyRaw.const 4)).comp BinaryNatArith.natMod_raw).natDiv (PolyRaw.const 2)
  have b := (PolyRaw.const 4).natMul (i.natDiv (PolyRaw.const 3))
  unfold key
  simpa only [decide_eq_true_eq] using small.ite (a.natAdd r)
    (eq.ite (b.natAdd (PolyRaw.const 2)) (a.natAdd (PolyRaw.const 3)))

private theorem poly_shorter : PolyRaw (fun p : List Tag × Tag => shorter p.1 p.2) := by
  apply filtered PolyRaw.fst (fun p t => decide (key t < key p.2))
  exact ((PolyRaw.snd.comp poly_key).pair ((PolyRaw.fst.comp PolyRaw.snd).comp poly_key)).comp
    PolyRaw.natLt

private theorem poly_pad {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hl : PolyRaw l) : PolyRaw (fun x => List.replicate (l x).length blank) := by
  simpa only [List.map_const'] using
    PolyRaw.listMap (f := fun _ _ => blank) hl (PolyRaw.const blank)

private theorem poly_base (k : ℕ) :
    PolyRaw (fun l : List Tag => List.replicate (3 * l.length + k) blank) := by
  have p := poly_pad (PolyRaw.id (α := List Tag))
  refine (((p.append p).append p).append (PolyRaw.const (List.replicate k blank))).congr ?_
  intro l
  simp only [List.replicate_append_replicate]
  congr 1
  omega

private theorem poly_chunks : PolyRaw chunks := by
  have p : PolyRaw base := ((PolyRaw.const 3).natMul
    ((PolyRaw.length (α := Tag)).natAdd (PolyRaw.const 1))).natAdd (PolyRaw.const 5)
  have pad : PolyRaw (fun l : List Tag => List.replicate (base l) blank) :=
    (poly_base 8).congr (fun l => by unfold base; congr 1)
  have last : PolyRaw (fun l : List Tag => List.replicate (base l - 1) blank) :=
    (poly_base 7).congr (fun l => by unfold base; congr 1)
  have span := (PolyRaw.fst.comp p).natAdd (poly_shorter.comp PolyRaw.length)
  have mid : PolyRaw (fun l : List Tag => l.map fun t => chunk (spanOf l t) (3 * spanOf l t)) := by
    refine PolyRaw.listMap (f := fun l t => chunk (spanOf l t) (3 * spanOf l t)) PolyRaw.id ?_
    have pads := (PolyRaw.fst.comp pad).append (poly_pad poly_shorter)
    exact ((PolyRaw.const true).pair ((PolyRaw.const 3).natMul span)).cons
      (pads.congr (fun _ => List.replicate_append_replicate))
  have m := (PolyRaw.const 3).natMul p
  exact ((PolyRaw.const true).pair (m.natAdd (PolyRaw.const 1))).cons pad |>.cons
    (mid.append (((PolyRaw.const true).pair (m.natSub (PolyRaw.const 1))).cons last).singleton)

private theorem poly_grid : PolyRaw grid := by
  have row := poly_chunks.comp PolyRaw.flatten
  have top := PolyRaw.listMap (f := fun _ _ => blank) row (PolyRaw.const blank)
  exact top.cons (top.cons row.singleton)

private theorem poly_feed : PolyRaw feed := by
  have pair (k : ℕ) : PolyRaw (fun p : Occ => (p.2, k)) := PolyRaw.snd.pair (PolyRaw.const k)
  exact (pair 0).cons ((pair 1).cons ((pair 2).cons (pair 3).singleton))

private theorem poly_tap : PolyRaw tap := by
  have pair (k : ℕ) : PolyRaw (fun p : Occ => (p.2, k)) := PolyRaw.snd.pair (PolyRaw.const k)
  have lead : PolyRaw (fun p : Occ => (2 * p.2 + 1, 9)) :=
    (((PolyRaw.const 2).natMul PolyRaw.snd).natAdd (PolyRaw.const 1)).pair (PolyRaw.const 9)
  exact lead.cons ((pair 4).cons ((pair 5).cons ((pair 6).cons ((pair 7).cons (pair 8).singleton))))

private theorem poly_run : PolyRaw (fun p : List ℕ × ℕ => run p.1 p.2) := by
  have gr : PolyRaw (fun p : List ℕ × ℕ => group p.1 p.2) := by
    apply filtered (PolyRaw.fst.comp PolyRaw.zipIdx) (fun p t => decide (t.1 = p.2))
    exact (PolyRaw.snd_fst.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq
  exact (((PolyRaw.const 2).natMul PolyRaw.snd).pair (PolyRaw.const 9)).cons
    (PolyRaw.listFlatMap (f := fun _ => feed) gr (PolyRaw.snd.comp poly_feed))

private theorem poly_net :
    PolyRaw (fun p : List Bool × List ℕ => net (3 * p.1.length + 1) p.2) := by
  have fst : PolyRaw (fun p : List Bool × List ℕ => p.1) := PolyRaw.fst
  have range : PolyRaw (fun p : List Bool × List ℕ => List.range (3 * p.1.length + 1)) := by
    refine ((((fst.append fst).append fst).append (PolyRaw.const [true])).comp
      PolyRaw.rangeLength).congr ?_
    intro p
    simp only [List.length_append, List.length_cons, List.length_nil]
    congr 1
    omega
  exact (PolyRaw.listFlatMap (f := fun p => run p.2) range
    (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp poly_run)).append
    (PolyRaw.listFlatMapIdx (f := fun _ => tap) PolyRaw.snd (PolyRaw.snd.comp poly_tap))

private theorem poly_triples : PolyRaw (fun g : GraphData => triples g.1.length g.2) := by
  have vs : PolyRaw (fun g : GraphData => (List.range g.1.length).map vertex) := by
    apply PolyRaw.listMap (f := fun _ => vertex) (PolyRaw.fst.comp PolyRaw.rangeLength)
    have t : PolyRaw (fun p : GraphData × ℕ => 3 * p.2) := (PolyRaw.const 3).natMul PolyRaw.snd
    exact t.pair ((t.natAdd (PolyRaw.const 1)).pair (t.natAdd (PolyRaw.const 2)))
  refine vs.append (PolyRaw.listFlatMap (f := fun (g : GraphData) e => (List.range 3).map
    (testEdge g.1.length e)) PolyRaw.snd ?_)
  apply PolyRaw.listMap (f := fun (p : GraphData × ℕ × ℕ) => testEdge p.1.1.length p.2)
    (PolyRaw.const (List.range 3))
  have e : PolyRaw (fun p : (GraphData × ℕ × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have n : PolyRaw (fun p : (GraphData × ℕ × ℕ) × ℕ => p.1.1.1.length) :=
    ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst).comp PolyRaw.length
  exact (((PolyRaw.const 3).natMul (e.comp PolyRaw.fst)).natAdd PolyRaw.snd).pair
    ((((PolyRaw.const 3).natMul (e.comp PolyRaw.snd)).natAdd PolyRaw.snd).pair
      ((PolyRaw.const 3).natMul n))

private theorem poly_build : PolyRaw build := by
  have ex : PolyRaw expand := PolyRaw.fst.cons (PolyRaw.snd_fst.cons PolyRaw.snd_snd.singleton)
  have xs := PolyRaw.listFlatMap (f := fun _ => expand) poly_triples (PolyRaw.snd.comp ex)
  exact ((PolyRaw.fst.pair xs).comp poly_net).comp poly_grid


-- The first endpoint has two enclosing frames, all other tallies have one.
private abbrev UnaryGraph := List Bool × List (List Bool × List Bool)

private def unpack (g : UnaryGraph) : GraphData :=
  (g.1, g.2.map fun e => (e.1.length, e.2.length))

private theorem poly_unpack : PolyRaw unpack := by
  refine PolyRaw.fst.pair (PolyRaw.listMap (f := fun _ (p : List Bool × List Bool) =>
    (p.1.length, p.2.length)) PolyRaw.snd ?_)
  exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)

private def emit : Option Bool → Bool → Option Bool × List Bool
  | some true, true => (some true, List.replicate 11 true ++ [false])
  | q, true => (q, List.replicate 5 true ++ [false])
  | some true, false => (some false, [true, false])
  | _, false => (some true, [false])

private def scanGraph := StreamScan.scan emit (fun _ => [])
private def ones (n : ℕ) := List.replicate n true

private theorem scan_graph (n : ℕ) (es : Edges) :
    scanGraph none (encodeE n es) =
      bitEncode (ones n, es.map (fun e => (ones e.1, ones e.2))) := by
  have single (k : ℕ) (r : List Bool) (q : Option Bool) (hq : q ≠ some true) :
      scanGraph q (ones k ++ false :: r) =
        delimit (bitEncode (ones k)) ++ scanGraph (some true) r := by
    induction k with
    | zero =>
      cases q with
      | none => rfl
      | some b => cases b <;> first | rfl | exact (hq rfl).elim
    | succ k ih =>
      rw [show ones (k + 1) = true :: ones k from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      cases q with
      | none => exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
      | some b =>
        cases b
        · exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
        · exact (hq rfl).elim
  have edge (u v : ℕ) (r : List Bool) :
      scanGraph (some true) (ones u ++ false :: (ones v ++ false :: r)) =
        delimit (bitEncode (ones u, ones v)) ++ scanGraph (some true) r := by
    rw [PolyRaw.encode_pair]
    induction u with
    | zero => exact congrArg (fun l => [true, false] ++ l) (single v r (some false) (by decide))
    | succ u ih =>
      rw [show ones (u + 1) = true :: ones u from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun l => (List.replicate 11 true ++ [false]) ++ l) ih
  rw [encodeE_eq, PolyRaw.encode_pair, ← show ones n = List.replicate n true from rfl,
    single n (edgeBits es) none (by decide)]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact edge e.1 e.2 _

/-- **SAT reduces to CHAINED BLOCK.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Iwamoto and Ide (2024), Theorem 1. -/
public theorem satDec_polyManyOneRed_chainedBlock :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainedBlockDec := by
  obtain ⟨f, hf, enc⟩ := poly_unpack.comp poly_build
  refine ⟨f ∘ scanGraph none ∘ reduceCol,
    (isPolyTime_reduceCol.comp (StreamScan.polyScan emit (fun _ => []) none)).comp hf, fun x => ?_⟩
  obtain ⟨n, es, eq, h⟩ := GraphColoring.Hardness.reduceCol_range x
  have decode : unpack (ones n, es.map fun e => (ones e.1, ones e.2)) = (ones n, es) := by
    simp [unpack, ones, List.map_map, Function.comp_def]
  simp only [satDec_eq_col3Dec_reduceCol, Function.comp_apply, eq, scan_graph, enc, decode]
  have hn : (ones n).length = n := List.length_replicate
  simpa only [hn] using correct (ones n) es (by simpa only [hn] using h)

end MetaMathlibExt.Complexity.NPComplete.ChainedBlock
