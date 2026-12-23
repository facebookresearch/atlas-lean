/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BALANCED 2-INTERVAL GRAPH RECOGNITION is NP-complete

Source:
P. Gambette and S. Vialette, "On restrictions of balanced 2-interval graphs", Graph-Theoretic
Concepts in Computer Science (WG 2007), Lecture Notes in Computer Science 4769 (2007), 55-65,
doi:10.1007/978-3-540-74839-7_6 (arXiv:0704.1571; Section 1: definitions of 2-interval and
balanced 2-interval graphs; Theorem 1: "Recognizing balanced 2-interval graphs is an
NP-complete problem");
ISGCI, class "balanced 2-interval" (gc_876), problem Recognition, NP-complete.
-/
module

public import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolyTime.Combinators

/-!
# BALANCED 2-INTERVAL GRAPH RECOGNITION is NP-complete

INSTANCE: a graph `G = (V, E)`. QUESTION: is `G` a balanced 2-interval graph?

Gambette and Vialette (Section 1): "A graph `G = (V, E)` of order `n` is a 2-interval graph if
it is the intersection graph of a set of `n` unions of two disjoint intervals on the real line,
that is each vertex corresponds to a union of two disjoint intervals `I^k = I^k_l ∪ I^k_r`, …,
and there is an edge between `I^j` and `I^k` iff `I^j ∩ I^k ≠ ∅`"; "A 2-interval graph is said
to be balanced if it has a 2-interval realization in which each 2-interval is composed of two
intervals of the same length". Theorem 1 proves recognition NP-complete.

`IsBalancedTwoIntervalRepresentation G l r`: vertex `v` gets the two closed intervals
`[l v 0, r v 0]` and `[l v 1, r v 1]` (`l v j ≤ r v j`), which are disjoint and have the same
length (`r v 0 - l v 0 = r v 1 - l v 1`), and two distinct vertices are adjacent exactly when the
unions of their intervals intersect. This is the representation of `IsMultipleIntervalGraph 2`
in `IntervalNumberAtMostKWanted` (closed intervals `Set.Icc`, indexed by `Fin 2`) with the
disjointness and equal-length conditions added; the source does not say whether intervals are
open or closed, and for finite graphs both give the same class (enlarge or shrink every interval
by the same small amount). The graph is given by an edge list on `Fin n`
(`Cslib.Complexity.Karp.edgeGraph`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

/-! ### Intervals on a line -/

/-- Four intervals do not form a cycle in which neither pair of opposite ones meets. -/
private theorem no_square {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (h₁ : a₁ ≤ d₁) (h₁' : c₁ ≤ b₁)
    (h₂ : a₂ ≤ d₂) (h₂' : c₂ ≤ b₂) (ha : a₁ ≤ b₂) (ha' : a₂ ≤ b₁) (hc : c₁ ≤ d₂) (hc' : c₂ ≤ d₁)
    (hx : ¬(a₁ ≤ d₂ ∧ c₂ ≤ b₁)) (hy : ¬(a₂ ≤ d₁ ∧ c₁ ≤ b₂)) : False := by
  grind

/-- Of three intervals `[a i, b i]` that pairwise meet, one meets no interval that misses the
other two. -/
private theorem no_net {a b c d : Fin 3 → ℝ} (h : ∀ i j, a i ≤ b j)
    (hp : ∀ i, a i ≤ d i ∧ c i ≤ b i) (hcd : ∀ i, c i ≤ d i)
    (hn : ∀ i j, i ≠ j → ¬(a j ≤ d i ∧ c i ≤ b j)) : False := by
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true] at *
  grind

/-- Of three disjoint intervals `[a i, b i]` that meet `[x, y]`, one meets no interval that
misses `[x, y]`. -/
private theorem no_claw {x y : ℝ} {a b c d : Fin 3 → ℝ} (h : ∀ i, x ≤ b i ∧ a i ≤ y)
    (hp : ∀ i, a i ≤ d i ∧ c i ≤ b i) (hd : ∀ i j, i ≠ j → ¬(a i ≤ b j ∧ a j ≤ b i))
    (hn : ∀ i, ¬(x ≤ d i ∧ c i ≤ y)) : False := by
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true] at *
  grind

/-- Seven disjoint pairs of intervals `a`, each meeting three of four disjoint pairs `b`, leave no
gap between intervals of `b` uncovered. -/
private theorem frame {la ra : Fin 7 → Fin 2 → ℝ} {lb rb : Fin 4 × Fin 2 → ℝ}
    (hle : ∀ p, lb p ≤ rb p)
    (hb : ∀ p q, p ≠ q → ¬(lb p ≤ rb q ∧ lb q ≤ rb p))
    (ha : ∀ i j, i ≠ j → ∀ c d, ¬(la i c ≤ ra j d ∧ la j d ≤ ra i c))
    (hab : ∀ i, ∃ t : Fin 3 → Fin 4, Function.Injective t ∧
      ∀ s, ∃ c d, la i c ≤ rb (t s, d) ∧ lb (t s, d) ≤ ra i c)
    {p q : Fin 4 × Fin 2} (hpq : rb p < lb q) : ∃ i c, la i c ≤ rb p ∧ rb p ≤ ra i c := by
  classical
  have key : ∀ i, ∃ u : Fin 4 × Fin 2, (∃ v, rb u < lb v) ∧ ∃ c, la i c ≤ rb u ∧ rb u ≤ ra i c := by
    intro i
    obtain ⟨t, ht, hm⟩ := hab i
    choose c d hcd using hm
    obtain ⟨s, s', hs, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    have h1 := hcd s
    have h2 := hcd s'
    rw [← hc] at h2
    have hne : (t s, d s) ≠ (t s', d s') := fun e => hs (ht (Prod.ext_iff.mp e).1)
    rcases lt_or_ge (rb (t s, d s)) (lb (t s', d s')) with h | h
    · exact ⟨_, ⟨_, h⟩, c s, h1.1, h.le.trans h2.2⟩
    · have : rb (t s', d s') < lb (t s, d s) := by
        by_contra h'
        exact hb _ _ hne ⟨not_lt.mp h', h⟩
      exact ⟨_, ⟨_, this⟩, c s, h2.1, this.le.trans h1.2⟩
  choose f hf hg using key
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨c, hc⟩ := hg i
    obtain ⟨d, hd⟩ := hg j
    rw [← hij] at hd
    exact ha i j hne c d ⟨hc.1.trans hd.2, hd.1.trans hc.2⟩
  obtain ⟨z, hz⟩ := Finite.exists_max rb
  have ne (u) (hu : ∃ v, rb u < lb v) : u ≠ z := by
    rintro rfl
    obtain ⟨v, hv⟩ := hu
    exact absurd (hv.trans_le (hle v)) (not_lt.mpr (hz v))
  let g : Fin 7 → {u : Fin 4 × Fin 2 // u ≠ z} := fun i => ⟨f i, ne _ (hf i)⟩
  have ginj : Function.Injective g := fun i j h => inj (Subtype.ext_iff.mp h)
  have gsur : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨ginj, by simp [Fintype.card_subtype_compl]⟩).2
  obtain ⟨i, hi⟩ := gsur ⟨p, ne _ ⟨q, hpq⟩⟩
  obtain ⟨c, hc⟩ := hg i
  have hi' : f i = p := Subtype.ext_iff.mp hi
  exact ⟨i, c, hi' ▸ hc⟩

/-- Two unions of two intervals meet when two of the intervals do. -/
private theorem inter_iff {a b c d : Fin 2 → ℝ} (h : ∀ i, a i ≤ b i) (h' : ∀ i, c i ≤ d i) :
    ((⋃ i, Set.Icc (a i) (b i)) ∩ (⋃ i, Set.Icc (c i) (d i))).Nonempty ↔
      ∃ i j, a i ≤ d j ∧ c j ≤ b i := by
  constructor
  · rintro ⟨x, h1, h2⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h2
    exact ⟨i, j, hi.1.trans hj.2, hj.1.trans hi.2⟩
  · rintro ⟨i, j, h1, h2⟩
    exact ⟨max (a i) (c j), Set.mem_iUnion.mpr ⟨i, le_max_left _ _, max_le (h i) h2⟩,
      Set.mem_iUnion.mpr ⟨j, le_max_right _ _, max_le h1 (h' j)⟩⟩

private theorem disjoint_iff' {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) :
    Disjoint (Set.Icc a b) (Set.Icc c d) ↔ ¬(a ≤ d ∧ c ≤ b) := by
  grind [Set.disjoint_iff_inter_eq_empty, Set.Icc_inter_Icc, Set.Icc_eq_empty_iff]

/-! ### Listing pairs -/

/-- All pairs `x < y < N` that pass the test `t`. -/
private def pairsBelow (t : ℕ → ℕ → Bool) (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun y => (List.range y).flatMap fun x => if t x y then [(x, y)] else []

private theorem mem_pairsBelow {t : ℕ → ℕ → Bool} {N : ℕ} {e : ℕ × ℕ} :
    e ∈ pairsBelow t N ↔ e.2 < N ∧ e.1 < e.2 ∧ t e.1 e.2 = true := by
  obtain ⟨x, y⟩ := e
  simp only [pairsBelow, List.mem_flatMap, List.mem_range, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨y', h1, x', h2, h3, rfl, rfl⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨y, h1, x, h2, h3, rfl, rfl⟩

private theorem nodup_pairsBelow (t : ℕ → ℕ → Bool) (N : ℕ) : (pairsBelow t N).Nodup := by
  have row (y : ℕ) : ∀ e ∈ (List.range y).flatMap
      (fun x => if t x y then [(x, y)] else []), e.2 = y := by
    intro e he
    simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton] at he
    obtain ⟨x, -, -, rfl⟩ := he
    rfl
  refine List.nodup_flatMap.mpr ⟨fun y _ => List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩, ?_⟩
  · split_ifs <;> simp
  · refine List.nodup_range.imp fun {x x'} hne => List.disjoint_left.mpr fun e h h' => ?_
    simp only [List.mem_ite_nil_right, List.mem_singleton] at h h'
    exact hne (Prod.ext_iff.mp (h.2.symm.trans h'.2)).1
  · refine List.nodup_range.imp fun {y y'} hne => List.disjoint_left.mpr fun e h h' => ?_
    exact hne ((row y e h).symm.trans (row y' e h'))

private theorem wellFormed_pairsBelow (t : ℕ → ℕ → Bool) (N : ℕ) :
    WellFormed (N, pairsBelow t N) := by
  refine ⟨nodup_pairsBelow t N, fun e he => ?_⟩
  obtain ⟨h1, h2, -⟩ := mem_pairsBelow.mp he
  exact ⟨h2.trans h1, h1, h2.ne, fun h => absurd (mem_pairsBelow.mp h).2.1 (not_lt.mpr h2.le)⟩

/-! ### Polynomial-time tests on unary numbers -/

open Classical in
/-- A property of bit strings that is decidable in polynomial time. -/
private def Test (P : Bits → Prop) : Prop := IsPolyTime fun x => decide (P x)

private theorem Test.congr {P Q : Bits → Prop} (h : Test P) (e : ∀ x, P x ↔ Q x) : Test Q := by
  rwa [show P = Q from funext fun x => propext (e x)] at h

private theorem Test.of {P : Bits → Prop} [DecidablePred P] (h : IsPolyTime fun x => decide (P x)) :
    Test P := by
  unfold Test
  convert h

private theorem Test.run {P : Bits → Prop} [DecidablePred P] (h : Test P) :
    IsPolyTime fun x => decide (P x) := by
  unfold Test at h
  convert h

private theorem Test.const (P : Prop) : Test fun _ => P := PolyTime.const _

private theorem Test.and {P Q : Bits → Prop} (hP : Test P) (hQ : Test Q) :
    Test fun x => P x ∧ Q x := by
  classical
  have h := IsPolyTime.combine (fun a b => a && b) hP hQ
  unfold Test
  convert h using 2 with x
  by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h1, h2]

private theorem Test.or {P Q : Bits → Prop} (hP : Test P) (hQ : Test Q) :
    Test fun x => P x ∨ Q x := by
  classical
  have h := IsPolyTime.combine (fun a b => a || b) hP hQ
  unfold Test
  convert h using 2 with x
  by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h1, h2]

private theorem Test.not {P : Bits → Prop} (hP : Test P) : Test fun x => ¬P x := by
  classical
  have h := polyNotB hP
  unfold Test
  convert h using 2 with x
  by_cases h1 : P x <;> simp [h1]

private theorem Test.eq {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    Test fun x => a x = b x := .of (ha.eq hb)

private theorem Test.le {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    Test fun x => a x ≤ b x := .of (ha.le hb)

private theorem Test.lt {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    Test fun x => a x < b x := (Test.le (ha.add (.const 1)) hb).congr fun _ => Iff.rfl

/-- A case distinction on a small unary number. -/
private theorem Test.pick {k : Bits → ℕ} (hk : PolyCount k) {P : ℕ → Bits → Prop} (N : ℕ)
    (h : ∀ i < N, Test (P i)) : Test fun x => k x < N ∧ P (k x) x := by
  induction N with
  | zero => exact (Test.const False).congr fun x => by simp
  | succ N ih =>
    refine ((ih fun i hi => h i (by omega)).or ((Test.eq hk (.const N)).and (h N (by omega)))).congr
      fun x => ?_
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h3 | h3
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨h3, h3 ▸ h2⟩

private theorem count_at {n : Bits → ℕ} (hn : PolyCount n) {f : Bits → Bits} (hf : IsPolyTime f) :
    PolyCount fun x => n (f x) := hf.comp hn

/-- The index of the innermost enclosing range. -/
private theorem index_poly : PolyCount fun x => (firstFrame x).length := .length polyFirstFrame

/-- A number is countable in unary when it is at most another one and comparison with it is a
polynomial-time test. -/
private theorem count_below {n q : Bits → ℕ} (hn : PolyCount n) (hq : ∀ x, q x ≤ n x)
    (ht : Test fun x => (firstFrame x).length < q (afterFrame x)) : PolyCount q := by
  classical
  have h := polyFlatMapRange (f := fun x i => if decide (i < q x) then [false] else []) hn
    (polyIte ht.run (polyConst [false]) (polyConst []))
  unfold PolyCount
  convert h using 2 with x
  have key (N : ℕ) : (List.range N).flatMap (fun i => if decide (i < q x) then [false] else []) =
      List.replicate (min N (q x)) false := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      by_cases hN : N < q x
      · rw [Nat.min_eq_left hN.le, Nat.min_eq_left hN, List.replicate_succ']
        simp [hN]
      · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
        simp [hN]
  rw [key, Nat.min_eq_right (hq x)]

private theorem count_sub {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => a x - b x :=
  count_below ha (fun _ => Nat.sub_le _ _) ((Test.lt (index_poly.add (count_at hb polyAfterFrame))
    (count_at ha polyAfterFrame)).congr fun _ => by omega)

private theorem count_div {a d : Bits → ℕ} (ha : PolyCount a) (hd : PolyCount d)
    (h0 : ∀ x, 0 < d x) : PolyCount fun x => a x / d x :=
  count_below ha (fun _ => Nat.div_le_self _ _) ((Test.le ((index_poly.add (.const 1)).mul
    (count_at hd polyAfterFrame)) (count_at ha polyAfterFrame)).congr fun _ =>
      (Nat.le_div_iff_mul_le (h0 _)).symm)

private theorem count_mod {a d : Bits → ℕ} (ha : PolyCount a) (hd : PolyCount d)
    (h0 : ∀ x, 0 < d x) : PolyCount fun x => a x % d x := by
  have h := count_sub ha (hd.mul (count_div ha hd h0))
  convert h using 2 with x
  have := Nat.div_add_mod (a x) (d x)
  omega

/-! ### Reading the source graph -/

/-- What follows the first zero. -/
private def cut (x : Bits) : Bits := (x.dropWhile id).tail

/-- The number written in the `i`-th block of ones. -/
private def block (x : Bits) (i : ℕ) : ℕ := ((cut^[i] x).takeWhile id).length

private theorem ones_poly : IsPolyTime (List.takeWhile id : Bits → Bits) := by
  have h (q : Bool) (x : Bits) : scan (fun q b => (q && b, if q && b then [b] else []))
      (fun _ => []) q x = if q then x.takeWhile id else [] := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih =>
      have := ih (q && b)
      cases q <;> cases b <;> simp_all [scan]
  have e := polyScan (fun q b => (q && b, if q && b then [b] else [])) (fun _ => []) true
  rwa [show scan _ _ true = List.takeWhile id from funext fun x => by simpa using h true x] at e

private theorem cut_poly : IsPolyTime cut := by
  have h (q : Bool) (x : Bits) : scan (fun q b => (q && b, if q && b then [] else [b]))
      (fun _ => []) q x = if q then x.dropWhile id else x := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih =>
      have := ih (q && b)
      cases q <;> cases b <;> simp_all [scan]
  have e := polyScan (fun q b => (q && b, if q && b then [] else [b])) (fun _ => []) true
  rw [show scan _ _ true = List.dropWhile id from funext fun x => by simpa using h true x] at e
  exact e.comp polyTail

private theorem cut_block (k : ℕ) (x : Bits) : cut (List.replicate k true ++ false :: x) = x := by
  simp [cut]

private theorem block_zero (k : ℕ) (x : Bits) :
    block (List.replicate k true ++ false :: x) 0 = k := by
  simp [block]

private theorem block_succ (k : ℕ) (x : Bits) (i : ℕ) :
    block (List.replicate k true ++ false :: x) (i + 1) = block x i := by
  simp only [block, Function.iterate_succ_apply, cut_block]

private theorem count_block {f : Bits → Bits} {i : Bits → ℕ} (hf : IsPolyTime f)
    (hi : PolyCount i) : PolyCount fun x => block (f x) (i x) := by
  refine .length ((polyCountIterate cut_poly (fun x => ?_) hi hf).comp ones_poly)
  have := (List.dropWhile_sublist (p := id) (l := x)).length_le
  simp only [cut, List.length_tail]
  omega

private theorem zeros_poly : PolyCount (List.count false) := by
  unfold PolyCount
  convert polyScan (fun (_ : Unit) b => ((), if b then [] else [false])) (fun _ => []) () using 2
    with x
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [scan, ← ih, List.replicate_succ]

/-! ### The graph -/

/-- The source graph: its vertices are the numbers below `n`, and its edges join `u t` and `v t`
for `t < m`. -/
private structure Src where
  n : ℕ
  m : ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ

/-- The vertices of the target graph. In every representation the intervals of the `track`
vertices cut the line into parts, and any vertex outside this frame has one interval on each of two
tracks. A cell belongs to a vertex `v`, a color `k` and a step `j`. -/
private inductive Node
  /-- Frame: covers a gap between two intervals of `track` vertices. -/
  | cover (i : ℕ)
  /-- Frame: owns the track `i`. -/
  | track (i : ℕ)
  /-- Meets the first pair of the cells of `v` at step `0`. -/
  | hub (v : ℕ)
  /-- One end of the first (`g = false`) or second (`g = true`) pair of a cell. -/
  | p (g : Bool) (v k j : ℕ)
  /-- The other end of that pair. -/
  | q (g : Bool) (v k j : ℕ)
  /-- A neighbor of the second pair of a cell. -/
  | tie (v k j : ℕ)
  /-- One end of the pair of the edge `t` and the color `k`. -/
  | s (t k : ℕ)
  /-- The other end of that pair. -/
  | r (t k : ℕ)

namespace Node

/-- The vertices outside the frame. -/
private def Inst : Node → Prop
  | cover _ => False
  | track _ => False
  | _ => True

/-- The two tracks of a vertex. -/
private def tr : Node → ℕ × ℕ
  | cover _ => (0, 1)
  | track _ => (0, 1)
  | hub _ => (2, 3)
  | p g _ _ j => (j % 2, 2 + (j + g.toNat) % 2)
  | q g _ _ j => (j % 2, 2 + (j + g.toNat) % 2)
  | tie _ _ j => (j % 2, 2 + j % 2)
  | s _ _ => (0, 1)
  | r _ _ => (0, 1)

/-- `t` is one of the tracks of `x`. -/
private def On (x : Node) (t : ℕ) : Prop := t = x.tr.1 ∨ t = x.tr.2

/-- The vertices in use. -/
private def Ok (G : Src) : Node → Prop
  | cover i => i < 7
  | track i => i < 4
  | hub v => v < G.n
  | p _ v k j => v < G.n ∧ k < 3 ∧ j < 2 * G.m + 2
  | q _ v k j => v < G.n ∧ k < 3 ∧ j < 2 * G.m + 2
  | tie v k j => v < G.n ∧ k < 3 ∧ j < 2 * G.m + 2
  | s t k => t < G.m ∧ k < 3
  | r t k => t < G.m ∧ k < 3

end Node

open Node

/-- The vertex `v` is the first end of the edge `t` and `j = 2 * t`, or its second end and
`j = 2 * t + 1`. -/
private def Att (G : Src) (t v j : ℕ) : Prop :=
  (j = 2 * t ∧ v = G.u t) ∨ (j = 2 * t + 1 ∧ v = G.v t)

/-- The edges of the target graph, each in one direction. -/
private def E (G : Src) : Node → Node → Prop
  | track _, _ => False
  | cover i, track l => l ≠ (i + 3) % 4
  | cover _, _ => False
  | x, track l => x.On l
  | p false v k j, p true v' k' j' => v = v' ∧ k = k' ∧ (j = j' ∨ j = j' + 1)
  | q false v k j, q true v' k' j' => v = v' ∧ k = k' ∧ (j = j' ∨ j = j' + 1)
  | p g v k j, q g' v' k' j' => g = g' ∧ v = v' ∧ k = k' ∧ j = j'
  | p true v k j, tie v' k' j' => v = v' ∧ k = k' ∧ j = j'
  | hub v, p false v' _ j => v = v' ∧ j = 0
  | s t k, r t' k' => t = t' ∧ k = k'
  | s t k, p _ v k' j => k = k' ∧ Att G t v j
  | _, _ => False

private def Adj (G : Src) (x y : Node) : Prop := E G x y ∨ E G y x

/-! ### From a representation to tracks -/

/-- The intervals of `x` and `y` on the track `t` meet. -/
private def Ov (L R : ℕ → Node → ℝ) (t : ℕ) (x y : Node) : Prop := L t x ≤ R t y ∧ L t y ≤ R t x

/-- One interval for each vertex and track, representing the graph outside the frame. -/
private structure Tracks (G : Src) (L R : ℕ → Node → ℝ) : Prop where
  le : ∀ t x, L t x ≤ R t x
  adj : ∀ {x y t}, x.Ok G → y.Ok G → x.Inst → y.Inst → x ≠ y →
    x.On t → y.On t → Ov L R t x y → Adj G x y
  meet : ∀ {x y}, x.Ok G → y.Ok G → x.Inst → y.Inst → x ≠ y →
    Adj G x y → ∃ t, x.On t ∧ y.On t ∧ Ov L R t x y

private theorem On.lt {x : Node} {t : ℕ} (h : x.On t) : t < 4 := by
  cases x <;> simp only [Node.On, tr] at h <;> omega

private theorem tr_ne (x : Node) : x.tr.1 ≠ x.tr.2 := by
  cases x <;> simp only [tr] <;> omega

private theorem adj_track {G : Src} {x : Node} (hx : x.Inst) (l : ℕ) :
    Adj G x (track l) ↔ x.On l := by
  cases x <;> simp_all [Adj, E, Inst]

private theorem adj_cover {G : Src} {x : Node} (hx : x.Inst) (i : ℕ) : ¬Adj G x (cover i) := by
  cases x <;> simp_all [Adj, E, Inst]

/-- Two disjoint intervals per vertex split into one interval on each track of the vertex. -/
private theorem tracks {G : Src} {l r : Node → Fin 2 → ℝ}
    (hle : ∀ x i, l x i ≤ r x i) (hd : ∀ x, ¬(l x 0 ≤ r x 1 ∧ l x 1 ≤ r x 0))
    (hadj : ∀ x y, x.Ok G → y.Ok G → x ≠ y →
      (Adj G x y ↔ ∃ i j, l x i ≤ r y j ∧ l y j ≤ r x i)) :
    ∃ L R, Tracks G L R := by
  classical
  let lb : Fin 4 × Fin 2 → ℝ := fun p => l (track p.1) p.2
  let rb : Fin 4 × Fin 2 → ℝ := fun p => r (track p.1) p.2
  have okb (t : Fin 4) : (track t).Ok G := t.2
  have oka (i : Fin 7) : (cover i).Ok G := i.2
  have hb : ∀ p q, p ≠ q → ¬(lb p ≤ rb q ∧ lb q ≤ rb p) := by
    rintro ⟨t, i⟩ ⟨u, j⟩ hne ⟨h1, h2⟩
    by_cases htu : t = u
    · subst htu
      have hij : i ≠ j := fun e => hne (by rw [e])
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hd _ ⟨h1, h2⟩
      · exact hd _ ⟨h2, h1⟩
      · exact hij rfl
    · have := (hadj (track t) (track u) (okb t) (okb u) (by simpa [Fin.val_inj] using htu)).mpr
        ⟨i, j, h1, h2⟩
      simp [Adj, E] at this
  have gap {p q : Fin 4 × Fin 2} (hpq : rb p < lb q) :
      ∃ (i : Fin 7) (c : Fin 2), l (cover i) c ≤ rb p ∧ rb p ≤ r (cover i) c := by
    refine frame (la := fun i => l (cover i)) (ra := fun i => r (cover i)) (fun p => hle _ _) hb
      ?_ ?_ hpq
    · intro i j hij c d h
      have := (hadj (cover i) (cover j) (oka i) (oka j)
        (by simpa [Fin.val_inj] using hij)).mpr ⟨c, d, h⟩
      simp [Adj, E] at this
    · intro i
      refine ⟨fun s => ⟨(i + s) % 4, Nat.mod_lt _ (by decide)⟩, ?_, fun s => ?_⟩
      · intro s s' h
        have := Fin.val_eq_of_eq h
        simp only at this
        omega
      · refine (hadj (cover i) (track _) (oka i) (okb _) (by simp)).mp (Or.inl ?_)
        simp only [E]
        omega
  -- the interval of `x` that meets the frame vertex of track `t`
  have pick : ∀ (x : Node) (t : ℕ), ∃ i : Fin 2, x.Ok G → x.Inst → x.On t →
      ∃ d, l x i ≤ r (track t) d ∧ l (track t) d ≤ r x i := by
    intro x t
    by_cases h : x.Ok G ∧ x.Inst ∧ x.On t
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨i, d, hid⟩ := (hadj x (track t) h1 (On.lt h3) (by rintro rfl; exact h2)).mp
        ((adj_track h2 t).mpr h3)
      exact ⟨i, fun _ _ _ => ⟨d, hid⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose c hc using pick
  -- intervals on different tracks do not meet: a gap between them is covered
  have sep {x y : Node} {t u : ℕ} (hx : x.Ok G) (hy : y.Ok G)
      (ix : x.Inst) (iy : y.Inst) (ht : x.On t) (hu : y.On u) (htu : t ≠ u)
      (h1 : l x (c x t) ≤ r y (c y u)) (h2 : l y (c y u) ≤ r x (c x t)) : False := by
    obtain ⟨d, hd1, hd2⟩ := hc x t hx ix ht
    obtain ⟨e, he1, he2⟩ := hc y u hy iy hu
    have hne : ((⟨t, On.lt ht⟩, d) : Fin 4 × Fin 2) ≠ (⟨u, On.lt hu⟩, e) := by
      intro h
      exact htu (by simpa using (Prod.ext_iff.mp h).1)
    have off {z : Node} (hz : z.Ok G) (iz : z.Inst) (i : Fin 7) (c' d' : Fin 2)
        {x : ℝ} (h : l z d' ≤ x ∧ x ≤ r z d')
        (h' : l (cover i) c' ≤ x ∧ x ≤ r (cover i) c') : False :=
      adj_cover iz i ((hadj z (cover i) hz (oka i) (by rintro rfl; exact iz)).mpr
        ⟨d', c', h.1.trans h'.2, h'.1.trans h.2⟩)
    have := hle (track t) d
    have := hle (track u) e
    rcases lt_or_ge (rb (⟨t, On.lt ht⟩, d)) (lb (⟨u, On.lt hu⟩, e)) with h | h
    · obtain ⟨i, c', hi⟩ := gap h
      rcases le_total (rb (⟨t, On.lt ht⟩, d)) (r x (c x t)) with h' | h'
      · exact off hx ix i c' _ ⟨hd1, h'⟩ hi
      · exact off hy iy i c' _ ⟨h2.trans h', h.le.trans he2⟩ hi
    · have h : rb (⟨u, On.lt hu⟩, e) < lb (⟨t, On.lt ht⟩, d) := by
        by_contra h'
        exact hb _ _ hne ⟨not_lt.mp h', h⟩
      obtain ⟨i, c', hi⟩ := gap h
      rcases le_total (rb (⟨u, On.lt hu⟩, e)) (r y (c y u)) with h' | h'
      · exact off hy iy i c' _ ⟨he1, h'⟩ hi
      · exact off hx ix i c' _ ⟨h1.trans h', h.le.trans hd2⟩ hi
  -- so both intervals of a vertex are used, one on each of its tracks
  have onto {x : Node} (hx : x.Ok G) (ix : x.Inst) (i : Fin 2) :
      ∃ t, x.On t ∧ c x t = i := by
    have hne : c x x.tr.1 ≠ c x x.tr.2 := fun h => sep hx hx ix ix (Or.inl rfl) (Or.inr rfl)
      (tr_ne x) (h ▸ hle _ _) (h ▸ hle _ _)
    rcases eq_or_ne (c x x.tr.1) i with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, by omega⟩
  refine ⟨fun t x => l x (c x t), fun t x => r x (c x t), fun t x => hle _ _, ?_, ?_⟩
  · intro x y t hx hy _ _ hne _ _ h
    exact (hadj x y hx hy hne).mpr ⟨_, _, h⟩
  · intro x y hx hy ix iy hne h
    obtain ⟨i, j, hij⟩ := (hadj x y hx hy hne).mp h
    obtain ⟨t, ht, rfl⟩ := onto hx ix i
    obtain ⟨u, hu, rfl⟩ := onto hy iy j
    by_cases htu : t = u
    · subst htu
      exact ⟨t, ht, hu, hij⟩
    · exact (sep hx hy ix iy ht hu htu hij.1 hij.2).elim

/-! ### From tracks to a coloring -/

section Sound

variable {G : Src} {L R : ℕ → Node → ℝ} (H : Tracks G L R)

include H

private theorem Tracks.miss {x y : Node} (t : ℕ) (hx : x.Ok G) (hy : y.Ok G)
    (ix : x.Inst) (iy : y.Inst) (hne : x ≠ y) (tx : x.On t) (ty : y.On t)
    (h : ¬Adj G x y) : ¬(L t x ≤ R t y ∧ L t y ≤ R t x) :=
  fun h' => h (H.adj hx hy ix iy hne tx ty h')

private theorem Tracks.only {x y : Node} (t : ℕ) (hx : x.Ok G) (hy : y.Ok G)
    (ix : x.Inst) (iy : y.Inst) (hne : x ≠ y) (h : Adj G x y)
    (ht : ∀ u, x.On u → y.On u → u = t) : L t x ≤ R t y ∧ L t y ≤ R t x := by
  obtain ⟨u, h1, h2, h3⟩ := H.meet hx hy ix iy hne h
  exact ht u h1 h2 ▸ h3

/-- The pair `g` of a cell meets on the track `t`. -/
private def Lit (L R : ℕ → Node → ℝ) (g : Bool) (v k j : ℕ) (t : ℕ) : Prop :=
  Ov L R t (p g v k j) (q g v k j)

private theorem Tracks.lit (g : Bool) {v k j : ℕ} (h : v < G.n ∧ k < 3 ∧ j < 2 * G.m + 2) :
    Lit L R g v k j (j % 2) ∨ Lit L R g v k j (2 + (j + g.toNat) % 2) := by
  obtain ⟨t, h1, -, h3⟩ := H.meet (x := p g v k j) (y := q g v k j) h h trivial trivial
    (by simp) (Or.inl (by cases g <;> simp [E]))
  rcases h1 with rfl | rfl
  · exact Or.inl h3
  · exact Or.inr h3

/-- The first pair of a cell and the second pair of the same or of the previous cell never both
meet on their common track. -/
private theorem Tracks.square {v k j j' t : ℕ} (hv : v < G.n) (hk : k < 3) (hj : j < 2 * G.m + 2)
    (hj' : j' < 2 * G.m + 2) (hjj : j = j' ∨ j = j' + 1)
    (ht : (p false v k j).On t) (ht' : (p true v k j').On t) :
    ¬(Lit L R false v k j t ∧ Lit L R true v k j' t) := by
  rintro ⟨h1, h2⟩
  have o1 : ∀ g : Bool, (p g v k j).Ok G := fun _ => ⟨hv, hk, hj⟩
  have o2 : ∀ g : Bool, (p g v k j').Ok G := fun _ => ⟨hv, hk, hj'⟩
  have o3 : ∀ g : Bool, (q g v k j).Ok G := fun _ => ⟨hv, hk, hj⟩
  have o4 : ∀ g : Bool, (q g v k j').Ok G := fun _ => ⟨hv, hk, hj'⟩
  have uniq : ∀ u, (p false v k j).On u → (p true v k j').On u → u = t := by
    simp only [Node.On, tr, Bool.toNat_false, Bool.toNat_true] at ht ht' ⊢
    omega
  have hp := H.only t (o1 false) (o2 true) trivial trivial (by simp)
    (Or.inl (by simp [E, hjj])) uniq
  have hq := H.only t (o3 false) (o4 true) trivial trivial (by simp)
    (Or.inl (by simp [E, hjj])) uniq
  have m1 := H.miss t (o1 false) (o4 true) trivial trivial (by simp) ht ht' (by simp [Adj, E])
  have m2 := H.miss t (o2 true) (o3 false) trivial trivial (by simp) ht' ht (by simp [Adj, E])
  exact no_square h1.1 h1.2 h2.1 h2.2 hp.1 hp.2 hq.1 hq.2 m1 m2

/-- A first pair that meets on its first track passes this on to the next step. -/
private theorem Tracks.step {v k j : ℕ} (hv : v < G.n) (hk : k < 3) (hj : j + 1 < 2 * G.m + 2)
    (h : Lit L R false v k j (j % 2)) : Lit L R false v k (j + 1) ((j + 1) % 2) := by
  have h1 := H.square hv hk (by omega : j < _) (by omega : j < _) (Or.inl rfl)
    (t := j % 2) (Or.inl rfl) (Or.inl rfl)
  have h2 := (H.lit true ⟨hv, hk, (by omega : j < _)⟩).resolve_left fun h' => h1 ⟨h, h'⟩
  have h3 := H.square hv hk hj (by omega : j < _) (Or.inr rfl)
    (t := 2 + (j + 1) % 2) (Or.inr (by simp [tr])) (Or.inr (by simp [tr]))
  exact (H.lit false ⟨hv, hk, hj⟩).resolve_right fun h' =>
    h3 ⟨by simpa using h', by simpa using h2⟩

private theorem Tracks.all {v k : ℕ} (hv : v < G.n) (hk : k < 3) (h : Lit L R false v k 0 0) :
    ∀ j < 2 * G.m + 2, Lit L R false v k j (j % 2) := by
  intro j hj
  induction j with
  | zero => exact h
  | succ j ih => exact H.step hv hk hj (ih (by omega))

/-- For some color, the first pair at step `0` meets on its first track. -/
private theorem Tracks.color {v : ℕ} (hv : v < G.n) : ∃ k < 3, Lit L R false v k 0 0 := by
  by_contra! hno
  have hk (k : Fin 3) : Lit L R false v k 0 2 :=
    (H.lit false ⟨hv, k.2, (by omega : 0 < 2 * G.m + 2)⟩).resolve_left (hno k k.2)
  have ow : (hub v).Ok G := hv
  have op (k : Fin 3) : (p false v k 0).Ok G := ⟨hv, k.2, by omega⟩
  have oq (k : Fin 3) : (q false v k 0).Ok G := ⟨hv, k.2, by omega⟩
  refine no_claw (x := L 2 (hub v)) (y := R 2 (hub v)) (a := fun k : Fin 3 => L 2 (p false v k 0))
    (b := fun k => R 2 (p false v k 0)) (c := fun k => L 2 (q false v k 0))
    (d := fun k => R 2 (q false v k 0)) (fun k => ?_) (fun k => hk k)
    (fun i k hik => ?_) (fun k => ?_)
  · exact H.only 2 ow (op k) trivial trivial (by simp) (Or.inl (by simp [E]))
      (by simp only [Node.On, tr, Bool.toNat_false]; omega)
  · exact H.miss 2 (op i) (op k) trivial trivial (by simpa [Fin.val_inj] using hik)
      (Or.inr rfl) (Or.inr rfl) (by simp [Adj, E])
  · exact H.miss 2 ow (oq k) trivial trivial (by simp) (Or.inl rfl) (Or.inr rfl)
      (by simp [Adj, E])

/-- An edge pair cannot meet on the track of a cell whose first pair meets there. -/
private theorem Tracks.net {v k j t : ℕ} (hv : v < G.n) (hk : k < 3) (hj : j < 2 * G.m + 2)
    (ht : t < G.m) (hat : Att G t v j) (h : Lit L R false v k j (j % 2)) :
    ¬Ov L R (j % 2) (s t k) (r t k) := by
  intro hs
  have o1 : ∀ g : Bool, (p g v k j).Ok G := fun _ => ⟨hv, hk, hj⟩
  have o2 : ∀ g : Bool, (q g v k j).Ok G := fun _ => ⟨hv, hk, hj⟩
  have oh : (tie v k j).Ok G := ⟨hv, hk, hj⟩
  have os : (s t k).Ok G := ⟨ht, hk⟩
  have or' : (r t k).Ok G := ⟨ht, hk⟩
  have t1 : ∀ g : Bool, (p g v k j).On (j % 2) := fun _ => Or.inl rfl
  have t2 : ∀ g : Bool, (q g v k j).On (j % 2) := fun _ => Or.inl rfl
  have th : (tie v k j).On (j % 2) := Or.inl rfl
  have ts : (s t k).On (j % 2) := by simp only [Node.On, tr]; omega
  have tr' : (r t k).On (j % 2) := ts
  have pp := H.only (j % 2) (o1 false) (o1 true) trivial trivial (by simp)
    (Or.inl (by simp [E]))
    (by simp only [Node.On, tr, Bool.toNat_false, Bool.toNat_true]; omega)
  have ps := H.only (j % 2) os (o1 false) trivial trivial (by simp)
    (Or.inl (by simp [E, hat])) (by simp only [Node.On, tr]; omega)
  have ps' := H.only (j % 2) os (o1 true) trivial trivial (by simp)
    (Or.inl (by simp [E, hat])) (by simp only [Node.On, tr]; omega)
  have ph := H.only (j % 2) (o1 true) oh trivial trivial (by simp) (Or.inl (by simp [E]))
    (by simp only [Node.On, tr, Bool.toNat_true]; omega)
  refine no_net (a := ![L (j % 2) (p false v k j), L (j % 2) (p true v k j), L (j % 2) (s t k)])
    (b := ![R (j % 2) (p false v k j), R (j % 2) (p true v k j), R (j % 2) (s t k)])
    (c := ![L (j % 2) (q false v k j), L (j % 2) (tie v k j), L (j % 2) (r t k)])
    (d := ![R (j % 2) (q false v k j), R (j % 2) (tie v k j), R (j % 2) (r t k)]) ?_ ?_ ?_ ?_
  · intro i i'
    fin_cases i <;> fin_cases i' <;> simp [H.le, pp, ps, ps']
  · intro i
    fin_cases i
    · exact h
    · exact ph
    · exact hs
  · intro i
    fin_cases i <;> exact H.le _ _
  · intro i i' hii
    fin_cases i <;> fin_cases i' <;> try exact absurd rfl hii
    · exact H.miss _ (o1 true) (o2 false) trivial trivial (by simp) (t1 _) (t2 _) (by simp [Adj, E])
    · exact H.miss _ os (o2 false) trivial trivial (by simp) ts (t2 _) (by simp [Adj, E])
    · exact H.miss _ (o1 false) oh trivial trivial (by simp) (t1 _) th (by simp [Adj, E])
    · exact H.miss _ os oh trivial trivial (by simp) ts th (by simp [Adj, E])
    · exact H.miss _ (o1 false) or' trivial trivial (by simp) (t1 _) tr' (by simp [Adj, E])
    · exact H.miss _ (o1 true) or' trivial trivial (by simp) (t1 _) tr' (by simp [Adj, E])

/-- Colors read off the first pairs at step `0` are proper. -/
private theorem Tracks.coloring (hb : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n) :
    ∃ c : ℕ → ℕ, (∀ v, c v < 3) ∧ ∀ t < G.m, c (G.u t) ≠ c (G.v t) := by
  classical
  have hc : ∀ v, ∃ k < 3, v < G.n → Lit L R false v k 0 0 := by
    intro v
    by_cases hv : v < G.n
    · obtain ⟨k, hk, h⟩ := H.color hv
      exact ⟨k, hk, fun _ => h⟩
    · exact ⟨0, by decide, fun h => absurd h hv⟩
  choose c hc3 hc using hc
  refine ⟨c, hc3, fun t ht heq => ?_⟩
  obtain ⟨h1, h2⟩ := hb t ht
  have n1 := H.net h1 (hc3 _) (by omega : 2 * t < _) ht (Or.inl ⟨rfl, rfl⟩)
    (H.all h1 (hc3 _) (hc _ h1) _ (by omega))
  have n2 := H.net h2 (hc3 _) (by omega : 2 * t + 1 < _) ht (Or.inr ⟨rfl, rfl⟩)
    (H.all h2 (hc3 _) (hc _ h2) _ (by omega))
  rw [← heq] at n2
  obtain ⟨u, hu, -, h⟩ := H.meet (x := s t (c (G.u t))) (y := r t (c (G.u t))) ⟨ht, hc3 _⟩
    ⟨ht, hc3 _⟩ trivial trivial (by simp) (Or.inl (by simp [E]))
  rcases hu with rfl | rfl
  · exact n1 (by simpa [tr] using h)
  · exact n2 (by simpa [tr, Nat.add_mod] using h)

end Sound

/-! ### From a coloring to a representation -/

section Layout

variable (G : Src) (c : ℕ → ℕ)

/-- Cells are numbered lexicographically, with one spare column per vertex. -/
private def cell (v k j : ℕ) : ℕ := k + 3 * (j + (2 * G.m + 3) * v)

/-- The number of cells. -/
private def cells : ℕ := 3 * ((2 * G.m + 3) * G.n)

/-- The length of a part of the line owned by a track. -/
private def slot : ℕ := 40 * cells G + 300

/-- The common length of the two intervals of a vertex. -/
private def len : Node → ℕ
  | cover _ => 3
  | track _ => 40 * cells G + 299
  | hub _ => 8
  | tie _ _ _ => 0
  | _ => 4

/-- Cell and offset on the first track. -/
private def spot : Node → ℕ × ℕ
  | hub v => (cell G v 0 0, 8)
  | p false v k j => (cell G v k j, if c v = k then 2 else 11)
  | p true v k j => (cell G v k j, if c v = k then 0 else 8)
  | q false v k j => (cell G v k j, if c v = k then 6 else 0)
  | q true v k j => (cell G v k j, if c v = k then 10 else 4)
  | tie v k j => (cell G v k j, if c v = k then 0 else 10)
  | s t k => (cell G (G.u t) k (2 * t), if c (G.u t) = k then 1 else 12)
  | r t k => (cell G (G.u t) k (2 * t), 16)
  | _ => (0, 0)

/-- Cell and offset on the second track. -/
private def spot' : Node → ℕ × ℕ
  | hub v => (cell G v 0 0, 0)
  | p false v k 0 => (cell G v 0 0, if c v = k then 10 else if (c v + 1) % 3 = k then 4 else 16)
  | q false v k 0 => (cell G v 0 0, if c v = k then 26 else if (c v + 1) % 3 = k then 0 else 20)
  | p false v k (j + 1) => (cell G v k (j + 1), if c v = k then 0 else 4)
  | q false v k (j + 1) => (cell G v k (j + 1), if c v = k then 12 else 8)
  | p true v k j => (cell G v k (j + 1), if c v = k then 4 else 0)
  | q true v k j => (cell G v k (j + 1), if c v = k then 8 else 12)
  | tie v k j => (cell G v k j, 35)
  | s t k => (cell G (G.v t) k (2 * t + 1), if c (G.v t) = k then 1 else 12)
  | r t k => (cell G (G.v t) k (2 * t + 1), 16)
  | _ => (0, 0)

/-- The left ends of the two intervals of a vertex. The tracks own the first four slots once and the
next four slots once more. -/
private def pos : Node → Fin 2 → ℕ
  | cover i, 0 => i * slot G + (40 * cells G + 298)
  | cover i, 1 => (4 + (i + 2) % 4) * slot G + (10 + 10 * i)
  | track i, 0 => i * slot G
  | track i, 1 => (4 + i) * slot G
  | x, 0 => x.tr.1 * slot G + (100 + 40 * (spot G c x).1 + (spot G c x).2)
  | x, 1 => x.tr.2 * slot G + (100 + 40 * (spot' G c x).1 + (spot' G c x).2)

/-- The intervals of `x` and `y` meet. -/
private def Meet (x y : Node) : Prop :=
  ∃ i j, pos G c x i ≤ pos G c y j + len G y ∧ pos G c y j ≤ pos G c x i + len G x

end Layout

section Layout

variable {G : Src} {c : ℕ → ℕ}

private theorem cell_inj {v k j v' k' j' : ℕ} (hk : k < 3) (hk' : k' < 3) (hj : j < 2 * G.m + 3)
    (hj' : j' < 2 * G.m + 3) :
    cell G v k j = cell G v' k' j' ↔ v = v' ∧ k = k' ∧ j = j' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  unfold cell at h
  have h1 : k = k' := by omega
  have h2 : j + (2 * G.m + 3) * v = j' + (2 * G.m + 3) * v' := by omega
  have h3 : v = v' := by
    have e1 := congrArg (· / (2 * G.m + 3)) h2
    simpa [Nat.add_mul_div_left, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] using e1
  subst h3
  omega

private theorem cell_lt {v k j : ℕ} (hk : k < 3) (hj : j < 2 * G.m + 3) (hv : v < G.n) :
    cell G v k j < cells G := by
  unfold cell cells
  have : (2 * G.m + 3) * (v + 1) ≤ (2 * G.m + 3) * G.n := Nat.mul_le_mul_left _ hv
  rw [Nat.mul_add] at this
  omega

private theorem apart {t t' u u' a a' m m' S : ℕ} (hS : S = 40 * m' + 300) (hu' : u' < m')
    (ha : a' + m < 40) :
    t * S + (100 + 40 * u + a) ≤ t' * S + (100 + 40 * u' + a') + m → t ≤ t' := by
  intro h
  by_contra hlt
  have : (t' + 1) * S ≤ t * S := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at this
  omega

private theorem spot_lt {x : Node} (hes : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n) (hx : x.Ok G)
    (ix : x.Inst) : (spot G c x).1 < cells G ∧ (spot' G c x).1 < cells G ∧
      (spot G c x).2 + len G x < 40 ∧ (spot' G c x).2 + len G x < 40 := by
  have small {x y : ℕ × ℕ} {l : ℕ} (h1 : x.1 < cells G) (h2 : y.1 < cells G)
      (h3 : x.2 + l < 40) (h4 : y.2 + l < 40) :
      x.1 < cells G ∧ y.1 < cells G ∧ x.2 + l < 40 ∧ y.2 + l < 40 := ⟨h1, h2, h3, h4⟩
  rcases x with i | i | v | ⟨_ | _, v, k, _ | j⟩ | ⟨_ | _, v, k, _ | j⟩ | ⟨v, k, j⟩ | ⟨t, k⟩ |
    ⟨t, k⟩
  · exact ix.elim
  · exact ix.elim
  · exact small (cell_lt (by omega) (by omega) hx) (cell_lt (by omega) (by omega) hx)
      (by simp [spot, len]) (by simp [spot', len])
  case s | r =>
    obtain ⟨h1, h2⟩ := hx
    have h3 := hes _ h1
    refine small (cell_lt h2 (by omega) h3.1) (cell_lt h2 (by omega) h3.2) ?_ ?_ <;>
      simp only [spot, spot', len] <;> (try split_ifs) <;> omega
  all_goals
    obtain ⟨h1, h2, h3⟩ := hx
    refine small (cell_lt (by omega) (by omega) h1) (cell_lt (by omega) (by omega) h1) ?_ ?_ <;>
      simp only [spot, spot', len] <;> (try split_ifs) <;> omega

/-- The track of the interval `i` of `x`. -/
private def side (x : Node) (i : Fin 2) : ℕ := if i = 0 then x.tr.1 else x.tr.2

/-- Cell and offset of the interval `i` of `x`. -/
private def at' (G : Src) (c : ℕ → ℕ) (x : Node) (i : Fin 2) : ℕ × ℕ :=
  if i = 0 then spot G c x else spot' G c x

private theorem pos_inst {x : Node} (ix : x.Inst) (i : Fin 2) : pos G c x i =
    side x i * slot G + (100 + 40 * (at' G c x i).1 + (at' G c x i).2) := by
  fin_cases i <;> cases x <;> first | exact ix.elim | rfl

private theorem at_lt {x : Node} (hes : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n) (hx : x.Ok G)
    (ix : x.Inst) (i : Fin 2) : (at' G c x i).1 < cells G ∧
      (at' G c x i).2 + len G x < 40 := by
  have := spot_lt (c := c) hes hx ix
  fin_cases i <;> simp [at', this]

/-- Intervals outside the frame meet when they lie on one track, in one cell, and their offsets
allow it. -/
private theorem touch {x y : Node} (hes : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n) (hx : x.Ok G)
    (hy : y.Ok G) (ix : x.Inst) (iy : y.Inst) (i j : Fin 2) :
    (pos G c x i ≤ pos G c y j + len G y ∧ pos G c y j ≤ pos G c x i + len G x) ↔
      side x i = side y j ∧ (at' G c x i).1 = (at' G c y j).1 ∧
        (at' G c x i).2 ≤ (at' G c y j).2 + len G y ∧
        (at' G c y j).2 ≤ (at' G c x i).2 + len G x := by
  obtain ⟨h1, h2⟩ := at_lt (c := c) hes hx ix i
  obtain ⟨h3, h4⟩ := at_lt (c := c) hes hy iy j
  rw [pos_inst ix, pos_inst iy]
  constructor
  · rintro ⟨h, h'⟩
    have e := le_antisymm (apart rfl h3 h4 h) (apart rfl h1 h2 h')
    rw [e] at h h'
    omega
  · rintro ⟨e, e', h, h'⟩
    rw [e, e']
    omega

private theorem meet_inst {x y : Node} (hes : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n) (hx : x.Ok G)
    (hy : y.Ok G) (ix : x.Inst) (iy : y.Inst) : Meet G c x y ↔
      (x.tr.1 = y.tr.1 ∧ (spot G c x).1 = (spot G c y).1 ∧
        (spot G c x).2 ≤ (spot G c y).2 + len G y ∧
        (spot G c y).2 ≤ (spot G c x).2 + len G x) ∨
      (x.tr.1 = y.tr.2 ∧ (spot G c x).1 = (spot' G c y).1 ∧
        (spot G c x).2 ≤ (spot' G c y).2 + len G y ∧
        (spot' G c y).2 ≤ (spot G c x).2 + len G x) ∨
      (x.tr.2 = y.tr.1 ∧ (spot' G c x).1 = (spot G c y).1 ∧
        (spot' G c x).2 ≤ (spot G c y).2 + len G y ∧
        (spot G c y).2 ≤ (spot' G c x).2 + len G x) ∨
      (x.tr.2 = y.tr.2 ∧ (spot' G c x).1 = (spot' G c y).1 ∧
        (spot' G c x).2 ≤ (spot' G c y).2 + len G y ∧
        (spot' G c y).2 ≤ (spot' G c x).2 + len G x) := by
  simp only [Meet, touch hes hx hy ix iy, Fin.exists_fin_two, side, at', ite_true, ite_false,
    Fin.isValue, one_ne_zero, or_assoc]

/-- A proper coloring with colors `0, 1, 2`. -/
private structure Proper (G : Src) (c : ℕ → ℕ) : Prop where
  bound : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n
  lt : ∀ v, c v < 3
  ne : ∀ t < G.m, c (G.u t) ≠ c (G.v t)

/-- Adjacency at `x` agrees with the intervals, outside the frame. -/
private def Good (G : Src) (c : ℕ → ℕ) (x : Node) : Prop :=
  ∀ y : Node, y.Ok G → y.Inst → x ≠ y → (Adj G x y ↔ Meet G c x y)

/-- Compares a vertex with every kind of vertex outside the frame. -/
local macro "compare" hc:ident hx:ident : tactic => `(tactic|
  (intro y hy iy hne
   rw [meet_inst ($hc).bound $hx hy trivial iy]
   have hlt := ($hc).lt
   have hcol := ($hc).ne
   simp only [Ok] at $hx:ident
   rcases y with i' | i' | v' | ⟨_ | _, v', k', _ | j'⟩ | ⟨_ | _, v', k', _ | j'⟩ |
     ⟨v', k', j'⟩ | ⟨t', k'⟩ | ⟨t', k'⟩ <;>
   first
   | exact iy.elim
   | (simp only [Ok] at hy
      simp (disch := omega) only [Adj, E, Att, tr, spot, spot', len, Bool.toNat_false,
        Bool.toNat_true, cell_inj, reduceCtorEq, not_false_eq_true, ne_eq, hub.injEq, p.injEq,
        q.injEq, tie.injEq, s.injEq, r.injEq] at *
      grind)))

private theorem good_hub (hc : Proper G c) {v : ℕ} (hx : (hub v).Ok G) :
    Good G c (hub v) := by
  compare hc hx

private theorem good_p_false (hc : Proper G c) {v k j : ℕ} (hx : (p false v k j).Ok G) :
    Good G c (p false v k j) := by
  rcases j with _ | j <;> compare hc hx

private theorem good_p_true (hc : Proper G c) {v k j : ℕ} (hx : (p true v k j).Ok G) :
    Good G c (p true v k j) := by
  compare hc hx

private theorem good_q_false (hc : Proper G c) {v k j : ℕ} (hx : (q false v k j).Ok G) :
    Good G c (q false v k j) := by
  rcases j with _ | j <;> compare hc hx

private theorem good_q_true (hc : Proper G c) {v k j : ℕ} (hx : (q true v k j).Ok G) :
    Good G c (q true v k j) := by
  compare hc hx

private theorem good_tie (hc : Proper G c) {v k j : ℕ} (hx : (tie v k j).Ok G) :
    Good G c (tie v k j) := by
  compare hc hx

private theorem good_s (hc : Proper G c) {t k : ℕ} (hx : (s t k).Ok G) :
    Good G c (s t k) := by
  compare hc hx

private theorem good_r (hc : Proper G c) {t k : ℕ} (hx : (r t k).Ok G) :
    Good G c (r t k) := by
  compare hc hx

private theorem good (hc : Proper G c) {x : Node} (hx : x.Ok G) (ix : x.Inst) :
    Good G c x := by
  rcases x with i | i | v | ⟨_ | _, v, k, j⟩ | ⟨_ | _, v, k, j⟩ | ⟨v, k, j⟩ | ⟨t, k⟩ | ⟨t, k⟩
  exacts [ix.elim, ix.elim, good_hub hc hx, good_p_false hc hx, good_p_true hc hx,
    good_q_false hc hx, good_q_true hc hx, good_tie hc hx, good_s hc hx, good_r hc hx]

private theorem Meet.symm {x y : Node} (h : Meet G c x y) : Meet G c y x := by
  obtain ⟨i, j, h1, h2⟩ := h
  exact ⟨j, i, h2, h1⟩

private theorem Adj.symm {x y : Node} (h : Adj G x y) : Adj G y x := Or.symm h

private theorem slot_step {t u : ℕ} (S : ℕ) (h : t < u) : t * S + S ≤ u * S := by
  calc t * S + S = (t + 1) * S := by ring
    _ ≤ u * S := Nat.mul_le_mul_right _ h

/-- A gadget vertex has its two intervals inside two of the first four slots. -/
private theorem inside (hc : Proper G c) {x : Node} (hx : x.Ok G) (ix : x.Inst) (i : Fin 2) :
    side x i < 4 ∧ ∃ d, pos G c x i = side x i * slot G + d ∧ 100 ≤ d ∧
      d + len G x < 40 * cells G + 200 := by
  have h := at_lt (c := c) hc.bound hx ix i
  refine ⟨On.lt (x := x) ?_, _, pos_inst ix i, by omega, by omega⟩
  unfold side Node.On
  split_ifs <;> simp

private theorem meet_track (hc : Proper G c) {x : Node} (hx : x.Ok G) (ix : x.Inst) {l : ℕ}
    (hl : l < 4) : Adj G x (track l) ↔ Meet G c x (track l) := by
  have key (i : Fin 2) : (pos G c x i ≤ pos G c (track l) 0 + len G (track l) ∧
      pos G c (track l) 0 ≤ pos G c x i + len G x) ↔ side x i = l := by
    obtain ⟨-, d, e, h1, h2⟩ := inside hc hx ix i
    rw [e]
    simp only [pos, show len G (track l) = 40 * cells G + 299 from rfl]
    rcases lt_trichotomy (side x i) l with h | h | h
    · have := slot_step (slot G) h
      unfold slot at *
      omega
    · rw [h]
      omega
    · have := slot_step (slot G) h
      unfold slot at *
      omega
  have key' (i : Fin 2) : ¬(pos G c x i ≤ pos G c (track l) 1 + len G (track l) ∧
      pos G c (track l) 1 ≤ pos G c x i + len G x) := by
    obtain ⟨h0, d, e, h1, h2⟩ := inside hc hx ix i
    rw [e]
    simp only [pos, show len G (track l) = 40 * cells G + 299 from rfl]
    have := slot_step (slot G) (show side x i < 4 + l by omega)
    unfold slot at *
    omega
  rw [adj_track ix]
  simp only [Meet, Fin.exists_fin_two, key, key', or_false]
  simp [Node.On, side, eq_comm]

private theorem meet_cover (hc : Proper G c) {x : Node} (hx : x.Ok G) (ix : x.Inst) {l : ℕ}
    (hl : l < 7) : ¬Meet G c x (cover l) := by
  rintro ⟨i, j, h⟩
  obtain ⟨h0, d, e, h1, h2⟩ := inside hc hx ix i
  rw [e] at h
  fin_cases j
  · simp only [pos, show len G (cover l) = 3 from rfl] at h
    rcases lt_or_ge l (side x i) with h' | h'
    · have := slot_step (slot G) h'
      unfold slot at *
      omega
    · have := Nat.mul_le_mul_right (slot G) h'
      omega
  · simp only [pos, show len G (cover l) = 3 from rfl] at h
    have := slot_step (slot G) (show side x i < 4 + (l + 2) % 4 by omega)
    unfold slot at *
    omega

private theorem slot_inj {t u : ℕ} (S d e : ℕ) (hd : d < S) (he : e < S) (h1 : t * S ≤ u * S + e)
    (h2 : u * S ≤ t * S + d) : t = u := by
  rcases lt_trichotomy t u with h | h | h
  · have := slot_step S h
    omega
  · exact h
  · have := slot_step S h
    omega

private theorem cover_cover {i j : ℕ} (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
    ¬Meet G c (cover i) (cover j) := by
  have cross {i j t : ℕ} (hj : j < 7) : ¬(i * slot G + (40 * cells G + 298) ≤
      t * slot G + (10 + 10 * j) + 3 ∧
      t * slot G + (10 + 10 * j) ≤ i * slot G + (40 * cells G + 298) + 3) := by
    rcases lt_or_ge i t with h | h
    · have := slot_step (slot G) h
      unfold slot at *
      omega
    · have := Nat.mul_le_mul_right (slot G) h
      omega
  rintro ⟨u, v, h1, h2⟩
  fin_cases u <;> fin_cases v <;>
    simp only [pos, show ∀ i, len G (cover i) = 3 from fun _ => rfl] at h1 h2
  · exact hne (slot_inj (slot G) 3 3 (by unfold slot; omega) (by unfold slot; omega)
      (by omega) (by omega))
  · exact cross hj ⟨h1, h2⟩
  · exact cross hi ⟨h2, h1⟩
  · have := slot_inj (slot G) (13 + 10 * i) (13 + 10 * j) (by unfold slot; omega)
      (by unfold slot; omega) (by omega) (by omega) (t := 4 + (i + 2) % 4) (u := 4 + (j + 2) % 4)
    rw [this] at h1 h2
    omega

private theorem cover_track {i l : ℕ} (hi : i < 7) (hl : l < 4) :
    Adj G (cover i) (track l) ↔ Meet G c (cover i) (track l) := by
  have one {t u : ℕ} : (t * slot G + (40 * cells G + 298) ≤
      u * slot G + (40 * cells G + 299) ∧
      u * slot G ≤ t * slot G + (40 * cells G + 298) + 3) ↔ u = t ∨ u = t + 1 := by
    constructor
    · intro h
      rcases lt_trichotomy (t + 1) u with h' | h' | h'
      · have h1 := slot_step (slot G) h'
        have h2 := slot_step (slot G) (show t < t + 1 by omega)
        unfold slot at *
        omega
      · omega
      · have := slot_inj (slot G) (40 * cells G + 299) (40 * cells G + 299) (t := u)
          (u := t) (by unfold slot; omega) (by unfold slot; omega)
        by_cases h'' : u = t
        · exact Or.inl h''
        · have := slot_step (slot G) (show u < t by omega)
          unfold slot at *
          omega
    · rintro (rfl | rfl)
      · omega
      · have := Nat.add_mul t 1 (slot G)
        unfold slot at *
        omega
  have two {t u : ℕ} : (t * slot G + (10 + 10 * i) ≤
      u * slot G + (40 * cells G + 299) ∧
      u * slot G ≤ t * slot G + (10 + 10 * i) + 3) ↔ t = u := by
    refine ⟨fun h => slot_inj (slot G) (13 + 10 * i) (40 * cells G + 299)
      (by unfold slot; omega) (by unfold slot; omega) (by omega) (by omega), ?_⟩
    rintro rfl
    omega
  simp only [Meet, Fin.exists_fin_two, pos, show len G (cover i) = 3 from rfl,
    show len G (track l) = 40 * cells G + 299 from rfl, one, two, Adj, E, or_false]
  omega

private theorem track_track {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    ¬Meet G c (track i) (track j) := by
  rintro ⟨u, v, h1, h2⟩
  have key {t u : ℕ} (h1 : t * slot G ≤ u * slot G + (40 * cells G + 299))
      (h2 : u * slot G ≤ t * slot G + (40 * cells G + 299)) : t = u :=
    slot_inj (slot G) _ _ (by unfold slot; omega) (by unfold slot; omega) h1 h2
  fin_cases u <;> fin_cases v <;> simp only [pos,
    show ∀ i, len G (track i) = 40 * cells G + 299 from fun _ => rfl] at h1 h2 <;>
    have := key h1 h2 <;> omega

private theorem frame_layout {x y : Node} (hx : x.Ok G) (hy : y.Ok G)
    (ix : ¬x.Inst) (iy : ¬y.Inst) (hne : x ≠ y) : Adj G x y ↔ Meet G c x y := by
  rcases x with i | i | _ | _ | _ | _ | _ | _ <;> try exact absurd trivial ix
  all_goals rcases y with j | j | _ | _ | _ | _ | _ | _ <;> try exact absurd trivial iy
  · exact iff_of_false (by simp [Adj, E]) (cover_cover hx hy (by simpa using hne))
  · exact cover_track hx hy
  · exact ⟨fun h => ((cover_track hy hx).mp h.symm).symm,
      fun h => ((cover_track hy hx).mpr h.symm).symm⟩
  · exact iff_of_false (by simp [Adj, E]) (track_track hx hy (by simpa using hne))

/-- The intervals built from a proper coloring represent the target graph. -/
private theorem layout (hc : Proper G c) {x y : Node} (hx : x.Ok G) (hy : y.Ok G)
    (hne : x ≠ y) : Adj G x y ↔ Meet G c x y := by
  by_cases ix : x.Inst
  · by_cases iy : y.Inst
    · exact good hc hx ix y hy iy hne
    · rcases y with i | i | _ | _ | _ | _ | _ | _ <;> try exact absurd trivial iy
      · exact iff_of_false (adj_cover ix i) (meet_cover hc hx ix hy)
      · exact meet_track hc hx ix hy
  · by_cases iy : y.Inst
    · rcases x with i | i | _ | _ | _ | _ | _ | _ <;> try exact absurd trivial ix
      · exact iff_of_false (fun h => adj_cover iy i h.symm) (fun h => meet_cover hc hy iy hx h.symm)
      · exact ⟨fun h => ((meet_track hc hy iy hx).mp h.symm).symm,
          fun h => ((meet_track hc hy iy hx).mpr h.symm).symm⟩
    · exact frame_layout hx hy ix iy hne

/-- The two intervals of a vertex are disjoint and lie in the eight slots. -/
private theorem layout_sep (hc : Proper G c) {x : Node} (hx : x.Ok G) :
    ¬(pos G c x 0 ≤ pos G c x 1 + len G x ∧ pos G c x 1 ≤ pos G c x 0 + len G x) ∧
      ∀ i, pos G c x i + len G x < 8 * slot G := by
  by_cases ix : x.Inst
  · obtain ⟨h0, d, e, h1, h2⟩ := inside hc hx ix 0
    obtain ⟨h0', d', e', h1', h2'⟩ := inside hc hx ix 1
    have hne : side x 0 ≠ side x 1 := by simpa [side] using tr_ne x
    refine ⟨?_, fun i => ?_⟩
    · rw [e, e']
      rcases lt_or_gt_of_ne hne with h | h <;> have := slot_step (slot G) h <;>
        unfold slot at * <;> omega
    · obtain ⟨h0, d, e, h1, h2⟩ := inside hc hx ix i
      have := slot_step (slot G) (show side x i < 8 by omega)
      rw [e]
      unfold slot at *
      omega
  · rcases x with i | i | _ | _ | _ | _ | _ | _ <;> try exact absurd trivial ix
    all_goals
      simp only [Ok] at hx
      simp only [Fin.forall_fin_two, pos, len, slot]
      interval_cases i <;> simp <;> omega

end Layout

/-! ### Numbering the vertices -/

section Number

variable (G : Src)

/-- The vertex of kind `i` whose remaining digits are `z`. -/
private def name (i z : ℕ) : Node :=
  match i with
  | 0 => p false (z / 3 / (2 * G.m + 3)) (z % 3) (z / 3 % (2 * G.m + 3))
  | 1 => p true (z / 3 / (2 * G.m + 3)) (z % 3) (z / 3 % (2 * G.m + 3))
  | 2 => q false (z / 3 / (2 * G.m + 3)) (z % 3) (z / 3 % (2 * G.m + 3))
  | 3 => q true (z / 3 / (2 * G.m + 3)) (z % 3) (z / 3 % (2 * G.m + 3))
  | 4 => tie (z / 3 / (2 * G.m + 3)) (z % 3) (z / 3 % (2 * G.m + 3))
  | 5 => hub z
  | 6 => s (z / 3) (z % 3)
  | 7 => r (z / 3) (z % 3)
  | 8 => cover z
  | _ => track z

/-- The number `x` is in use. -/
private def Named (x : ℕ) : Prop := x % 16 < 10 ∧ (name G (x % 16) (x / 16)).Ok G

/-- The numbers `x` and `y` name adjacent vertices. -/
private def Link (x y : ℕ) : Prop :=
  (Named G x ∧ Named G y) ∧ Adj G (name G (x % 16) (x / 16)) (name G (y % 16) (y / 16))

/-- Larger than every number in use. -/
private def size : ℕ := 16 * (3 * ((2 * G.m + 3) * (G.n + 1)))

end Number

section Number

variable {G : Src}

private theorem name_inj {x y : ℕ} (hx : Named G x) (hy : Named G y)
    (h : name G (x % 16) (x / 16) = name G (y % 16) (y / 16)) : x = y := by
  obtain ⟨hx, -⟩ := hx
  obtain ⟨hy, -⟩ := hy
  suffices x % 16 = y % 16 ∧ x / 16 = y / 16 by omega
  generalize x % 16 = i at *
  generalize y % 16 = j at *
  generalize x / 16 = z at *
  generalize y / 16 = z' at *
  have digits (h1 : z / 3 / (2 * G.m + 3) = z' / 3 / (2 * G.m + 3)) (h2 : z % 3 = z' % 3)
      (h3 : z / 3 % (2 * G.m + 3) = z' / 3 % (2 * G.m + 3)) : z = z' := by
    have e1 := Nat.div_add_mod (z / 3) (2 * G.m + 3)
    have e2 := Nat.div_add_mod (z' / 3) (2 * G.m + 3)
    rw [h1, h3, e2] at e1
    omega
  interval_cases i <;> interval_cases j <;>
    simp only [name, reduceCtorEq, p.injEq, q.injEq, tie.injEq, hub.injEq, s.injEq,
      r.injEq, cover.injEq, track.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
  all_goals first | exact ⟨rfl, digits h.1 h.2.1 h.2.2⟩ | omega

private theorem name_surj {x : Node} (hx : x.Ok G) :
    ∃ y < size G, Named G y ∧ name G (y % 16) (y / 16) = x := by
  have big : (2 * G.m + 3) * (G.n + 1) = 2 * G.m + 3 + (2 * G.m + 3) * G.n := by ring
  have big' : G.n ≤ (2 * G.m + 3) * G.n := Nat.le_mul_of_pos_left _ (by omega)
  have gen (i z : ℕ) (hi : i < 10) (hz : z < 3 * ((2 * G.m + 3) * (G.n + 1)))
      (e : name G i z = x) : ∃ y < size G, Named G y ∧ name G (y % 16) (y / 16) = x := by
    have h1 : (16 * z + i) % 16 = i := by omega
    have h2 : (16 * z + i) / 16 = z := by omega
    exact ⟨16 * z + i, by unfold size; omega, ⟨by omega, by rw [h1, h2, e]; exact hx⟩,
      by rw [h1, h2, e]⟩
  have digits {v k j : ℕ} (h : v < G.n ∧ k < 3 ∧ j < 2 * G.m + 2) :
      cell G v k j / 3 / (2 * G.m + 3) = v ∧ cell G v k j % 3 = k ∧
        cell G v k j / 3 % (2 * G.m + 3) = j ∧
        cell G v k j < 3 * ((2 * G.m + 3) * (G.n + 1)) := by
    have e : cell G v k j / 3 = j + (2 * G.m + 3) * v := by unfold cell; omega
    have := cell_lt (G := G) h.2.1 (show j < 2 * G.m + 3 by omega) h.1
    refine ⟨?_, by unfold cell; omega, ?_, by unfold cells at this; omega⟩
    · rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rcases x with i | i | v | ⟨_ | _, v, k, j⟩ | ⟨_ | _, v, k, j⟩ | ⟨v, k, j⟩ | ⟨t, k⟩ | ⟨t, k⟩
  · exact gen 8 i (by omega) (by simp only [Ok] at hx; omega) rfl
  · exact gen 9 i (by omega) (by simp only [Ok] at hx; omega) rfl
  · exact gen 5 v (by omega) (by simp only [Ok] at hx; omega) rfl
  · obtain ⟨h1, h2, h3, h4⟩ := digits hx
    exact gen 0 _ (by omega) h4 (by rw [name, h1, h2, h3])
  · obtain ⟨h1, h2, h3, h4⟩ := digits hx
    exact gen 1 _ (by omega) h4 (by rw [name, h1, h2, h3])
  · obtain ⟨h1, h2, h3, h4⟩ := digits hx
    exact gen 2 _ (by omega) h4 (by rw [name, h1, h2, h3])
  · obtain ⟨h1, h2, h3, h4⟩ := digits hx
    exact gen 3 _ (by omega) h4 (by rw [name, h1, h2, h3])
  · obtain ⟨h1, h2, h3, h4⟩ := digits hx
    exact gen 4 _ (by omega) h4 (by rw [name, h1, h2, h3])
  · obtain ⟨h1, h2⟩ := hx
    exact gen 6 (k + 3 * t) (by omega) (by omega)
      (by rw [name, show (k + 3 * t) / 3 = t by omega, show (k + 3 * t) % 3 = k by omega])
  · obtain ⟨h1, h2⟩ := hx
    exact gen 7 (k + 3 * t) (by omega) (by omega)
      (by rw [name, show (k + 3 * t) / 3 = t by omega, show (k + 3 * t) % 3 = k by omega])

end Number

/-! ### The instance -/

section Instance

variable {G : Src} {t : ℕ → ℕ → Bool}

private theorem adj_pairsBelow (ht : ∀ x y, t x y = true ↔ Link G x y) {N : ℕ} (x y : Fin N) :
    (Graph (N, pairsBelow t N)).Adj x y ↔ x ≠ y ∧ Link G x y := by
  have sym {x y : ℕ} (h : Link G x y) : Link G y x := ⟨h.1.symm, h.2.symm⟩
  rw [BalancedTwoIntervalGraphRecognition.Graph, edgeGraph, SimpleGraph.fromRel_adj]
  simp only [mem_pairsBelow, ht]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.2.2⟩
    · exact ⟨hne, sym h.2.2⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Or.inl ⟨y.2, hlt, h⟩
    · exact Or.inr ⟨x.2, hlt, sym h⟩

/-- A representation of the target graph gives a proper coloring of the source graph. -/
private theorem coloring_of_representation (ht : ∀ x y, t x y = true ↔ Link G x y)
    (hb : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n) {l r : Fin (size G) → Fin 2 → ℝ}
    (H : IsBalancedTwoIntervalRepresentation (Graph (size G, pairsBelow t (size G))) l r) :
    ∃ c : ℕ → ℕ, Proper G c := by
  classical
  obtain ⟨hle, hd, -, hadj⟩ := H
  have pick : ∀ x : Node, ∃ y : Fin (size G), x.Ok G →
      Named G y ∧ name G (y % 16) (y / 16) = x := by
    intro x
    by_cases hx : x.Ok G
    · obtain ⟨y, hy, h⟩ := name_surj hx
      exact ⟨⟨y, hy⟩, fun _ => h⟩
    · exact ⟨⟨0, by unfold size; positivity⟩, fun h => absurd h hx⟩
  choose f hf using pick
  obtain ⟨L, R, HT⟩ := tracks (G := G) (l := fun x i => l (f x) i) (r := fun x i => r (f x) i)
    (fun x i => hle _ i) (fun x => (disjoint_iff' (hle _ 0) (hle _ 1)).mp (hd _))
    (fun x y hx hy hne => by
      obtain ⟨h1, h2⟩ := hf x hx
      obtain ⟨h3, h4⟩ := hf y hy
      have hne' : f x ≠ f y := fun h => hne (by rw [← h2, ← h4, h])
      rw [← inter_iff (hle _) (hle _), ← hadj _ _ hne', adj_pairsBelow ht, Link, h2, h4]
      exact ⟨fun h => ⟨hne', ⟨h1, h3⟩, h⟩, fun h => h.2.2⟩)
  obtain ⟨c, h1, h2⟩ := HT.coloring hb
  exact ⟨c, hb, h1, h2⟩

/-- A proper coloring of the source graph gives a representation of the target graph. -/
private theorem representation_of_coloring (ht : ∀ x y, t x y = true ↔ Link G x y) {c : ℕ → ℕ}
    (hc : Proper G c) : ∃ l r : Fin (size G) → Fin 2 → ℝ,
      IsBalancedTwoIntervalRepresentation (Graph (size G, pairsBelow t (size G))) l r := by
  classical
  -- unused numbers get two points of their own to the right of the eight slots
  let P (x : ℕ) (i : Fin 2) : ℕ := if Named G x then pos G c (name G (x % 16) (x / 16)) i
    else 8 * slot G + 2 * x + i
  let K (x : ℕ) : ℕ := if Named G x then len G (name G (x % 16) (x / 16)) else 0
  have cast {a b d : ℕ} : ((a : ℝ) ≤ (b : ℝ) + (d : ℝ)) ↔ a ≤ b + d := by
    rw [← Nat.cast_add, Nat.cast_le]
  have hle (x : ℕ) (i : Fin 2) : (P x i : ℝ) ≤ (P x i : ℝ) + (K x : ℝ) := by simp
  refine ⟨fun x i => (P x i : ℝ), fun x i => (P x i : ℝ) + (K x : ℝ), fun x i => hle x i,
    fun x => ?_, fun x => by ring, fun x y hne => ?_⟩
  · rw [disjoint_iff' (hle _ _) (hle _ _), cast, cast]
    by_cases hx : Named G x
    · simpa only [P, K, hx, ite_true] using (layout_sep hc hx.2).1
    · simp only [P, K, hx, ite_false, Fin.val_zero, Fin.val_one]
      omega
  · rw [inter_iff (hle _) (hle _), adj_pairsBelow ht]
    simp only [cast]
    have hne' := Fin.val_ne_of_ne hne
    by_cases hx : Named G x <;> by_cases hy : Named G y
    · have key := layout hc hx.2 hy.2 (fun h => hne' (name_inj hx hy h))
      simp only [P, K, hx, hy, ite_true, Link, true_and, key, ne_eq, hne, not_false_eq_true]
      rfl
    all_goals
      refine iff_of_false (fun h => ?_) ?_
      · first | exact hx h.2.1.1 | exact hy h.2.1.2
      rintro ⟨i, j, h⟩
      simp only [P, K, hx, hy, ite_true, ite_false] at h
      try have := (layout_sep hc hx.2).2 i
      try have := (layout_sep hc hy.2).2 j
      omega

private theorem feasible_iff (ht : ∀ x y, t x y = true ↔ Link G x y)
    (hb : ∀ t < G.m, G.u t < G.n ∧ G.v t < G.n) :
    BalancedTwoIntervalGraphRecognitionFeasible (size G, pairsBelow t (size G)) ↔
      ∃ c, Proper G c :=
  ⟨fun ⟨_, _, h⟩ => coloring_of_representation ht hb h,
    fun ⟨_, h⟩ => representation_of_coloring ht h⟩

end Instance

/-! ### The reduction -/

/-- The source graph written in a bit string: the first block of ones is the number of vertices,
and each edge takes the next two. -/
private def src (x : Bits) : Src where
  n := block x 0
  m := x.count false / 2
  u t := block x (2 * t + 1)
  v t := block x (2 * t + 2)

private theorem blocks (es : List (ℕ × ℕ)) (t : ℕ) :
    block (edgeBits es) (2 * t) = (es.getD t (0, 0)).1 ∧
      block (edgeBits es) (2 * t + 1) = (es.getD t (0, 0)).2 := by
  induction es generalizing t with
  | nil =>
    have h (i : ℕ) : cut^[i] [] = [] := Function.iterate_fixed rfl i
    simp [edgeBits, block, h]
  | cons e es ih =>
    rw [show edgeBits (e :: es) = List.replicate e.1 true ++ false ::
      (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits]]
    cases t with
    | zero => exact ⟨block_zero _ _, (block_succ _ _ _).trans (block_zero _ _)⟩
    | succ t =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, block_succ, block_succ, block_succ, block_succ]
      simpa using ih t

private theorem src_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : (src (encodeE n es)).n = n ∧
    (src (encodeE n es)).m = es.length ∧ ∀ t, (src (encodeE n es)).u t = (es.getD t (0, 0)).1 ∧
      (src (encodeE n es)).v t = (es.getD t (0, 0)).2 := by
  refine ⟨block_zero _ _, ?_, fun t => ?_⟩
  · have h : (edgeBits es).count false = 2 * es.length := by
      simp [edgeBits, List.count_flatMap, Function.comp_def, List.count_replicate, Nat.mul_comm]
    simp only [src, encodeE_eq, List.count_append, List.count_cons, h]
    simp [List.count_replicate]
    omega
  · simpa only [src, encodeE_eq, block_succ] using blocks es t

/-- Proves that a number or a test built from known ones is polynomial-time. -/
local macro "unary" : tactic => `(tactic|
  with_reducible repeat first
    | assumption
    | exact Test.const _
    | exact PolyCount.const _
    | apply Test.and
    | apply Test.or
    | apply Test.not
    | apply Test.eq
    | apply Test.lt
    | apply PolyCount.add
    | apply PolyCount.mul
    | (refine count_div ?_ ?_ fun _ => by omega)
    | (refine count_mod ?_ ?_ fun _ => by omega))

variable {f : Bits → Bits} {x y : Bits → ℕ}

private theorem named_test (hf : IsPolyTime f) (hx : PolyCount x) :
    Test fun s => Named (src (f s)) (x s) := by
  have hn : PolyCount fun s => (src (f s)).n := count_block hf (.const 0)
  have hm : PolyCount fun s => (src (f s)).m :=
    count_at (count_div zeros_poly (.const 2) fun _ => by omega) hf
  have hz : PolyCount fun s => x s / 16 := count_div hx (.const 16) fun _ => by omega
  refine Test.pick (count_mod hx (.const 16) fun _ => by omega) 10
    (P := fun i s => (name (src (f s)) i (x s / 16)).Ok (src (f s))) fun i hi => ?_
  interval_cases i <;> simp only [name, Ok] <;> unary

private theorem edge_test (hf : IsPolyTime f) (hx : PolyCount x) (hy : PolyCount y) (i j : ℕ)
    (hi : i < 10) (hj : j < 10) :
    Test fun s => E (src (f s)) (name (src (f s)) i (x s)) (name (src (f s)) j (y s)) := by
  have hm : PolyCount fun s => (src (f s)).m :=
    count_at (count_div zeros_poly (.const 2) fun _ => by omega) hf
  have ht : PolyCount fun s => x s / 3 := count_div hx (.const 3) fun _ => by omega
  have hu : PolyCount fun s => (src (f s)).u (x s / 3) :=
    count_block hf (((PolyCount.const 2).mul ht).add (.const 1))
  have hv : PolyCount fun s => (src (f s)).v (x s / 3) :=
    count_block hf (((PolyCount.const 2).mul ht).add (.const 2))
  interval_cases i <;> interval_cases j <;>
    simp only [name, E, Att, Node.On, tr, Bool.toNat_false, Bool.toNat_true, reduceCtorEq,
      false_and, true_and] <;>
    unary

private theorem link_test (hf : IsPolyTime f) (hx : PolyCount x) (hy : PolyCount y) :
    Test fun s => Link (src (f s)) (x s) (y s) := by
  have hz : PolyCount fun s => x s / 16 := count_div hx (.const 16) fun _ => by omega
  have hz' : PolyCount fun s => y s / 16 := count_div hy (.const 16) fun _ => by omega
  have key := Test.pick (count_mod hx (.const 16) fun _ => by omega) 10
    (P := fun i s => y s % 16 < 10 ∧ Adj (src (f s)) (name (src (f s)) i (x s / 16))
      (name (src (f s)) (y s % 16) (y s / 16))) fun i hi =>
    Test.pick (count_mod hy (.const 16) fun _ => by omega) 10
      (P := fun j s => Adj (src (f s)) (name (src (f s)) i (x s / 16))
        (name (src (f s)) j (y s / 16))) fun j hj =>
      (edge_test hf hz hz' i j hi hj).or (edge_test hf hz' hz j i hj hi)
  refine (((named_test hf hx).and (named_test hf hy)).and key).congr fun s => ?_
  exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, h.1.1.1, h.1.2.1, h.2⟩⟩

open Classical in
/-- The instance built from the source graph `G`. -/
private noncomputable def output (G : Src) : ℕ × List (ℕ × ℕ) :=
  (size G, pairsBelow (fun x y => decide (Link G x y)) (size G))

private theorem output_poly : IsPolyTime fun s => bitEncode (output (src s)) := by
  classical
  have id_poly : IsPolyTime fun s : Bits => s := polyDecode polyEncode
  have hn : PolyCount fun s => (src s).n := count_block id_poly (.const 0)
  have hm : PolyCount fun s => (src s).m := count_div zeros_poly (.const 2) fun _ => by omega
  have hs : PolyCount fun s => size (src s) := by
    unfold size
    unary
  -- the inner index is the first frame, the outer one the second frame
  have ho : PolyCount fun s => (firstFrame (afterFrame s)).length :=
    count_at index_poly polyAfterFrame
  have hb : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have cell := polyIte (link_test hb index_poly ho).run
    (polyPack (polyPack index_poly.binary ho.binary) (polyConst [])) (polyConst [])
  have rows := polyFlatMapRange
    (f := fun s y => (List.range y).flatMap fun x =>
      if decide (Link (src s) x y) then
        delimit (delimit (bitEncode x) ++ bitEncode y) ++ [] else []) hs
    (polyFlatMapRange (f := fun s x => if decide (Link (src (afterFrame s)) x (firstFrame s).length)
      then delimit (delimit (bitEncode x) ++ bitEncode (firstFrame s).length) ++ [] else [])
      index_poly cell)
  convert polyPack hs.binary rows using 2 with s
  change delimit (bitEncode (size (src s))) ++ bitEncode (pairsBelow _ _) = _
  rw [bitEncode_eq_flatMap, pairsBelow, List.flatMap_assoc]
  congr 1
  refine List.flatMap_congr fun y _ => ?_
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun x _ => ?_
  split_ifs <;> simp
  rfl

private theorem output_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    balancedTwoIntervalGraphRecognitionDec (bitEncode (output (src (encodeE n es)))) =
      col3Dec (encodeE n es) := by
  classical
  obtain ⟨h1, h2, h3⟩ := src_encodeE n es
  have hget {t : ℕ} (ht : t < es.length) : es.getD t (0, 0) = es[t] := by simp [ht]
  have bound : ∀ t < (src (encodeE n es)).m, (src (encodeE n es)).u t < (src (encodeE n es)).n ∧
      (src (encodeE n es)).v t < (src (encodeE n es)).n := by
    intro t ht
    rw [h2] at ht
    rw [h1, (h3 t).1, (h3 t).2, hget ht]
    exact ⟨(hb _ (List.getElem_mem ht)).1, (hb _ (List.getElem_mem ht)).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [balancedTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [output, feasible_iff (fun x y => by simp) bound]
  constructor
  · rintro ⟨-, c, hc⟩
    refine ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, fun v => ⟨c v, hc.lt v⟩, fun e he heq => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    refine hc.ne t (by rwa [h2]) ?_
    rw [(h3 t).1, (h3 t).2, hget ht]
    simpa using heq
  · rintro ⟨-, c, hc⟩
    refine ⟨wellFormed_pairsBelow _ _, fun v => c v, bound, fun v => (c v).2, fun t ht heq => ?_⟩
    rw [h2] at ht
    rw [(h3 t).1, (h3 t).2, hget ht] at heq
    exact hc _ (List.getElem_mem ht) (Fin.ext heq)

/-- **SAT reduces to BALANCED 2-INTERVAL GRAPH RECOGNITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Gambette and Vialette (2007), Theorem 1. -/
public theorem satDec_polyManyOneRed_balancedTwoIntervalGraphRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec balancedTwoIntervalGraphRecognitionDec := by
  refine ⟨_, isPolyTime_reduceCol.comp output_poly, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, output_correct hb]

end MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition
