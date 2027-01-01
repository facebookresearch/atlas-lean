/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-!
# SAT reduces to binary shortest common supersequence

Compose the Karp reductions to vertex cover with the following construction. A word with
`2n` zeros has `2n + 1` gaps, numbered by the number of preceding zeros. Require the word
`1(001)ⁿ` and a run of `n + 1 + k` ones, with total length at most `3n + 1 + k`. This forces
exactly `2n` zeros and a one in each even gap, leaving at most `k` occupied odd gaps.

For each edge `i < j`, ask for a word with one fewer zero and ones in gaps `2i + 1` and
`2j`. If the first one shifts right a gap, the second must also shift. Hence the edge needs
an occupied odd gap at `i` or `j`; conversely either endpoint suffices, by skipping the last
or first zero. This gives a cover of size at most `k`, which can be padded to size `k` when
`k ≤ n`. The reduction rejects larger targets separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open List (replicate)

/-! ### Occupied gaps and the two-one test -/

/-- The gaps containing a one in a binary word. A gap is numbered by the number of zeros
preceding it, starting at zero. Here `true` is one and `false` is zero. -/
@[expose] public def occupied : List Bool → Finset ℕ
  | [] => ∅
  | true :: w => insert 0 (occupied w)
  | false :: w => (occupied w).image Nat.succ

private theorem occupied_bound (w : List Bool) : (occupied w).card ≤ w.count true := by
  induction w with
  | nil => simp [occupied]
  | cons b w ih =>
    cases b
    · simpa [occupied, Finset.card_image_of_injective _ Nat.succ_injective] using ih
    · rw [occupied, List.count_cons_self]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

private theorem mem_occupied {w : List Bool} {p : ℕ} :
    p ∈ occupied w ↔ ∃ l r, w = l ++ true :: r ∧ l.count false = p := by
  induction w generalizing p with
  | nil => simp [occupied]
  | cons b w ih =>
    constructor
    · intro h
      cases b with
      | false =>
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨l, r, rfl, rfl⟩ := ih.mp hq
        exact ⟨false :: l, r, rfl, List.count_cons_self⟩
      | true =>
        rcases Finset.mem_insert.mp h with rfl | hp
        · exact ⟨[], w, rfl, rfl⟩
        obtain ⟨l, r, rfl, rfl⟩ := ih.mp hp
        exact ⟨true :: l, r, rfl, by simp⟩
    · rintro ⟨_ | ⟨a, l⟩, r, he, rfl⟩
      · simp at he
        simp [he, occupied]
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        have hm : l.count false ∈ occupied (l ++ true :: r) := ih.mpr ⟨l, r, rfl, rfl⟩
        cases b <;> simp [occupied, hm]

private theorem split_one {u v w : List Bool} (h : (u ++ true :: v).Sublist w) :
    ∃ l r, w = l ++ true :: r ∧ u.Sublist l ∧ v.Sublist r := by
  obtain ⟨l, t, rfl, hu, ht⟩ := List.append_sublist_iff.mp h
  obtain ⟨m, r, rfl, hm, hv⟩ := List.cons_sublist_iff.mp ht
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hm
  exact ⟨l ++ a, b ++ r, by simp, List.sublist_append_of_sublist_left hu,
    hv.trans (List.sublist_append_right _ _)⟩

private theorem occupied_mono {u w : List Bool} (h : u.Sublist w)
    (hz : u.count false = w.count false) : occupied u ⊆ occupied w := by
  intro p hp
  obtain ⟨a, b, rfl, rfl⟩ := mem_occupied.mp hp
  obtain ⟨l, r, rfl, ha, hb⟩ := split_one h
  refine mem_occupied.mpr ⟨l, r, rfl, ?_⟩
  have := ha.count_le false
  have := hb.count_le false
  simp at hz
  omega

/-- The binary word with two ones and `a`, `b`, and `c` zeros before, between, and after them,
respectively. -/
@[expose] public def twoOnes (a b c : ℕ) : List Bool :=
  replicate a false ++ true :: (replicate b false ++ true :: replicate c false)

private theorem twoOnes_of_gaps {a b c p q : ℕ} {w : List Bool}
    (hp : p ∈ occupied w) (hq : q ∈ occupied w) (hpq : p < q)
    (ha : a ≤ p) (hb : p + b ≤ q) (hc : q + c ≤ w.count false) :
    (twoOnes a b c).Sublist w := by
  obtain ⟨l, r, he, rfl⟩ := mem_occupied.mp hp
  obtain ⟨u, v, rfl, rfl⟩ := mem_occupied.mp hq
  rcases List.append_eq_append_iff.mp he with ⟨d, hd, -⟩ | ⟨d, rfl, ht⟩
  · rw [hd, List.count_append] at hpq
    omega
  cases d with
  | nil => simp at hpq
  | cons t d =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj ht
    simp at hb hc
    rw [show (l ++ true :: d) ++ true :: v = l ++ true :: (d ++ true :: v) by simp]
    exact (List.replicate_sublist_iff.mpr ha).append (.cons_cons _
      ((List.replicate_sublist_iff.mpr (by omega : b ≤ d.count false)).append
        (.cons_cons _ (List.replicate_sublist_iff.mpr (by omega : c ≤ v.count false)))))

/-- If `w` contains `twoOnes a b c` as a subsequence and has exactly one more zero than that
word, then gap `a` or gap `a + b + 1` of `w` contains a one. -/
public theorem gaps_of_twoOnes {a b c : ℕ} {w : List Bool}
    (h : (twoOnes a b c).Sublist w) (hz : w.count false = a + b + c + 1) :
    a ∈ occupied w ∨ a + b + 1 ∈ occupied w := by
  obtain ⟨l, r, rfl, hl, hr⟩ := split_one h
  obtain ⟨m, t, rfl, hm, ht⟩ := split_one hr
  rw [List.replicate_sublist_iff] at hl hm ht
  simp at hz
  by_cases ha : l.count false = a
  · exact .inl (mem_occupied.mpr ⟨l, _, rfl, ha⟩)
  · exact .inr (mem_occupied.mpr ⟨l ++ true :: m, t, by simp, by simp; omega⟩)

/-! ### The spine and the optional gaps -/

/-- The binary word `spine s n` has `2n` zeros, a one in each even gap, and a one in odd gap
`2i + 1` precisely when `i < n` and `i ∈ s`. -/
@[expose] public def spine (s : Finset ℕ) : ℕ → List Bool
  | 0 => [true]
  | i + 1 => spine s i ++ (if i ∈ s then [false, true, false, true] else [false, false, true])

private theorem spine_zeros (s : Finset ℕ) (n : ℕ) : (spine s n).count false = 2 * n := by
  induction n with
  | zero => simp [spine]
  | succ n ih => rw [spine, List.count_append, ih]; split <;> simp <;> omega

private theorem spine_ones (s : Finset ℕ) (n : ℕ) :
    (spine s n).count true = n + 1 + ((Finset.range n).filter (· ∈ s)).card := by
  induction n with
  | zero => simp [spine]
  | succ n ih =>
    rw [spine, List.count_append, ih, Finset.range_add_one, Finset.filter_insert]
    split <;> simp <;> omega

/-- Adding the ones selected by `s` in odd gaps preserves the empty-selection spine as a
subsequence. -/
public theorem spine_sublist (s : Finset ℕ) (n : ℕ) : (spine ∅ n).Sublist (spine s n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [spine, spine, ite_eq_right (Finset.notMem_empty _)]
    refine ih.append ?_
    split
    · exact .cons_cons _ (.cons _ (.refl _))
    · exact .refl _

private theorem spine_gaps (s : Finset ℕ) (n : ℕ) :
    (∀ i ≤ n, 2 * i ∈ occupied (spine s n)) ∧
    (∀ i < n, i ∈ s → 2 * i + 1 ∈ occupied (spine s n)) := by
  induction n with
  | zero => simp [spine, occupied]
  | succ n ih =>
    rw [spine]
    generalize he : (if n ∈ s then [false, true, false, true] else [false, false, true]) = d
    have keep : occupied (spine s n) ⊆ occupied (spine s n ++ d) := by
      intro p hp
      obtain ⟨l, r, h, rfl⟩ := mem_occupied.mp hp
      exact mem_occupied.mpr ⟨l, r ++ d, by simp [h], rfl⟩
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · subst d
        split
        · exact mem_occupied.mpr ⟨spine s n ++ [false, true, false], [], by simp,
            by simp [spine_zeros]; omega⟩
        · exact mem_occupied.mpr ⟨spine s n ++ [false, false], [], by simp,
            by simp [spine_zeros]; omega⟩
      · exact keep (ih.1 i (by omega))
    · intro i hi hs
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
      · rw [ite_eq_left hs] at he
        subst d
        exact mem_occupied.mpr ⟨spine s i ++ [false], [false, true], by simp,
          by simp [spine_zeros]⟩
      · exact keep (ih.2 i hi hs)

private theorem word_length (w : List Bool) : w.length = w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih] <;> omega

/-- The two-one demand for an edge. For `i < j < n` it has `2n - 1` zeros and ones in gaps
`2i + 1` and `2j`. The definition uses truncated subtraction for all natural inputs. -/
@[expose] public def edgeWord (n i j : ℕ) :=
  twoOnes (2 * i + 1) (2 * (j - i - 1) + 1) (2 * (n - j - 1) + 1)

/-- For `i < j < n`, selecting either endpoint in `s` makes the edge word a subsequence of
`spine s n`. -/
public theorem edge_fits {n i j : ℕ} {s : Finset ℕ} (h : i < j) (hj : j < n)
    (hs : i ∈ s ∨ j ∈ s) : (edgeWord n i j).Sublist (spine s n) := by
  obtain ⟨even, odd⟩ := spine_gaps s n
  have := spine_zeros s n
  rcases hs with hi | hj'
  · apply twoOnes_of_gaps (odd i (by omega) hi) (even j hj.le) <;> omega
  · apply twoOnes_of_gaps (even (i + 1) (by omega)) (odd j hj hj') <;> omega

private def demands (n : ℕ) (f : ℕ × ℕ → Bool) (ps : List (ℕ × ℕ)) :=
  ps.flatMap fun p => if f p then [edgeWord n p.1 p.2] else []

private def problem (k n : ℕ) (f : ℕ × ℕ → Bool) : ShortestCommonSupersequenceInstance :=
  (spine ∅ n :: replicate (n + 1 + k) true :: demands n f (pairs n), 3 * n + 1 + k)

private theorem mem_demands {n : ℕ} {f : ℕ × ℕ → Bool} {w : List Bool} :
    w ∈ demands n f (pairs n) ↔ ∃ i j, i < j ∧ j < n ∧ f (i, j) = true ∧ w = edgeWord n i j := by
  simp [demands, List.mem_flatMap, Prod.exists, and_assoc]

/-- A binary word with exactly `2n` zeros and at most `n + 1 + k` ones that contains
`spine ∅ n` as a subsequence has at most `k` occupied odd gaps among `2i + 1` for `i < n`. -/
public theorem odd_budget {n k : ℕ} {w : List Bool} (hz : w.count false = 2 * n)
    (ho : w.count true ≤ n + 1 + k) (hs : (spine ∅ n).Sublist w) :
    (Finset.univ.filter fun i : Fin n => 2 * i.val + 1 ∈ occupied w).card ≤ k := by
  let s := Finset.univ.filter fun i : Fin n => 2 * i.val + 1 ∈ occupied w
  let even := (Finset.range (n + 1)).image (fun i => 2 * i)
  let odd := s.image (fun i => 2 * i.val + 1)
  have hd : Disjoint even odd := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hq
    omega
  have hu : even ∪ odd ⊆ occupied w := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact occupied_mono hs ((spine_zeros ∅ n).trans hz.symm)
        ((spine_gaps ∅ n).1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  have h := (Finset.card_le_card hu).trans ((occupied_bound w).trans ho)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (by
    intro i j hij; dsimp at hij; omega), Finset.card_range, Finset.card_image_of_injective _ (by
    intro i j hij; dsimp at hij; apply Fin.ext; omega)] at h
  exact Nat.le_of_add_le_add_left h

private theorem cover_iff {k n : ℕ} (hk : k ≤ n) (f : ℕ × ℕ → Bool) :
    vertexCoverDec (encodeKG k n ((pairs n).map f)) = true ↔
      ShortestCommonSupersequenceFeasible (problem k n f) := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true]
  simp only [List.length_map, true_and, ShortestCommonSupersequenceFeasible, problem,
    List.forall_mem_cons, List.replicate_sublist_iff]
  constructor
  · rintro ⟨s, hcard, hcover⟩
    let t := s.image Fin.val
    have ht : ((Finset.range n).filter (· ∈ t)) = t := by
      ext i
      rw [Finset.mem_filter, and_iff_right_iff_imp]
      intro hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr v.isLt
    have ho := spine_ones t n
    rw [ht, Finset.card_image_of_injective _ Fin.val_injective, hcard] at ho
    refine ⟨spine t n, ?_, spine_sublist t n, ho.ge, ?_⟩
    · rw [word_length, spine_zeros, ho]; omega
    · intro w hw
      obtain ⟨i, j, hij, hj, he, rfl⟩ := mem_demands.mp hw
      have hc := hcover (v := ⟨i, hij.trans hj⟩) (w := ⟨j, hj⟩)
        ⟨by simp [hij.ne], (adjBits_map_pairs f hij hj).trans he⟩
      exact edge_fits hij hj (hc.imp (fun h => Finset.mem_image_of_mem Fin.val h)
        (fun h => Finset.mem_image_of_mem Fin.val h))
  · rintro ⟨w, hlen, hs, ho, hd⟩
    have hmin := hs.count_le false
    rw [spine_zeros] at hmin
    rw [word_length] at hlen
    have hz : w.count false = 2 * n := by omega
    obtain ⟨s, hsub, hcard⟩ := Finset.exists_superset_card_eq
      (odd_budget (k := k) hz (by omega) hs) (by simpa using hk)
    have ordered (i j : Fin n) (hij : i.val < j.val)
        (he : adjBits n ((pairs n).map f) i j = true) : i ∈ s ∨ j ∈ s := by
      rw [adjBits_map_pairs f hij j.isLt] at he
      have hw := hd _ (mem_demands.mpr ⟨i.val, j.val, hij, j.isLt, he, rfl⟩)
      unfold edgeWord at hw
      have hg := gaps_of_twoOnes hw (by omega)
      rw [show 2 * i.val + 1 + (2 * (j.val - i.val - 1) + 1) + 1 = 2 * j.val + 1 by omega] at hg
      exact hg.imp (fun hi => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        (fun hj => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    refine ⟨s, hcard, ?_⟩
    intro i j h
    rcases lt_or_gt_of_ne h.1 with hij | hij
    · exact ordered i j hij h.2
    · exact (ordered j i hij ((adjBits_comm _ _ _ _).trans h.2)).symm

/-! ### Polynomial-time operations on the wire format -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap bitEncode_list encSnd)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private abbrev Word := List Bool

private theorem polyExpand (g : Bool → Word) : IsPolyTime (fun w : Word => w.flatMap g) := by
  have he (w : Word) : scan (fun (_ : Unit) b => ((), g b)) (fun _ => []) () w = w.flatMap g := by
    induction w <;> simp_all [scan]
  rw [← funext he]
  exact polyScan _ _ _

private theorem polySelf : IsPolyTime (fun w : Word => w) := by
  simpa using polyExpand (fun b => [b])

private theorem polyEncodeWord : IsPolyTime (fun w : Word => bitEncode w) := by
  simp only [bitEncode_list, encSnd]
  exact polyExpand _

private theorem polyFill (b : Bool) : IsPolyTime (fun w : Word => replicate w.length b) := by
  have he (w : Word) : w.flatMap (fun _ => [b]) = replicate w.length b := by
    induction w <;> simp_all [List.replicate_succ]
  simpa only [he] using polyExpand (fun _ => [b])

-- Split the unary fields of an encoded graph at the first zero.
private def unaryPart (front : Bool) :=
  scan (fun (inside : Bool) b => (inside && b,
    if inside then (if front && b then [true] else []) else (if front then [] else [b])))
    (fun _ => []) true

private theorem polyUnaryPart (front : Bool) : IsPolyTime (unaryPart front) := polyScan _ _ _

private theorem unaryPart_eq (front : Bool) (n : ℕ) (r : Word) :
    unaryPart front (replicate n true ++ false :: r) = if front then replicate n true else r := by
  unfold unaryPart
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    cases front <;> induction r <;> simp_all [scan]
  | succ n ih =>
    cases front <;> simp_all [List.replicate_succ, scan]

-- A graph with no vertices has no pair digits, so the first SUBSET-SUM frame is
-- exactly the binary representation of the unary target. This uses the existing
-- polynomial-time counter without building a second Turing machine.
private theorem polyBinaryLength :
    IsPolyTime (fun w : Word => Computability.encodeNat w.length) := by
  have he (w : Word) : firstFrame (reduceSS (replicate w.length true ++ [false, false])) =
      Computability.encodeNat w.length := by
    change firstFrame (reduceSS (encodeKG w.length 0 [])) = _
    rw [reduceSS, decodeKG_eq_some_iff.mpr (rfl : encodeKG w.length 0 [] = _)]
    simp [pairs, encodeSS, ssTarget]
  simp_rw [← he]
  exact ((polyAppend (polyFill true) (polyConst [false, false])).comp isPolyTime_reduceSS).comp
    polyFirstFrame

-- Store a delimited state in a fixed-size buffer. XOR against zeros truncates to
-- the buffer length even on malformed states, as required by `IsPolyTime.iterate`.
private def boundedStep (step : Word → Word) (w : Word) :=
  let z := replicate w.length false
  List.zipWith xor (delimit (step (firstFrame w)) ++ z) z

private theorem boundedStep_length (step : Word → Word) (w : Word) :
    (boundedStep step w).length = w.length := by
  simp [boundedStep]

private theorem boundedStep_read {step : Word → Word} {w : Word}
    (h : 2 * (step (firstFrame w)).length + 1 ≤ w.length) :
    firstFrame (boundedStep step w) = step (firstFrame w) := by
  let p := delimit (step (firstFrame w))
  have hp : p.length ≤ w.length := by simpa [p] using h
  have he (l : Word) : List.zipWith xor l (replicate l.length false) = l := by
    induction l <;> simp_all [List.replicate_succ]
  change firstFrame (List.zipWith xor (p ++ replicate w.length false)
    (replicate w.length false)) = _
  conv =>
    lhs; arg 1; arg 3
    rw [← Nat.add_sub_of_le hp, List.replicate_add]
  rw [List.zipWith_append (by simp), he]
  exact firstFrame_delimit _ _

private def runBuffer (step : Word → Word) (w : Word) : Word :=
  firstFrame ((boundedStep step)^[(bitEncode w).length + 1] w)

private theorem polyRunBuffer {step : Word → Word} (h : IsPolyTime step) :
    IsPolyTime (runBuffer step) := by
  have hs : IsPolyTime (boundedStep step) :=
    (polyPair (polyPack (polyFirstFrame.comp h) (polyFill false)) (polyFill false)).comp
      Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor
  exact (hs.iterate 0 (fun w => by simp [length_bitEncode_bits, boundedStep_length])).comp
    polyFirstFrame

/-! ### Enumerating the edge words

At pair `(i,j)`, three unary counters give the number of vertices before `i`, between `i`
and `j`, and after `j`. In encoding order, `j` decreases until it reaches `i + 1`, then
`i` increases and `j` resets to `n - 1`. One pass consumes one pair bit.
-/

private def packState (bits a b c out : Word) : Word :=
  delimit bits ++ (delimit a ++ (delimit b ++ (delimit c ++ out)))

private def zeros (x : Word) := x.flatMap (fun _ => [false, false]) ++ [false]

private def edgeStep (w : Word) : Word :=
  let bits := firstFrame w
  let a := firstFrame (afterFrame w)
  let b := firstFrame (afterFrame (afterFrame w))
  let c := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let out := afterFrame (afterFrame (afterFrame (afterFrame w)))
  let edge := zeros a ++ ([true] ++ (zeros b ++ ([true] ++ zeros c)))
  let emit := if bits.headD false then delimit (bitEncode edge) else []
  if bits.isEmpty then w else
    packState bits.tail (if b.isEmpty then [true] ++ a else a)
      (if b.isEmpty then c.tail else b.tail) (if b.isEmpty then [] else [true] ++ c) (out ++ emit)

private theorem polyEdgeStep : IsPolyTime edgeStep := by
  have h₁ := polyAfterFrame
  have h₂ := h₁.comp h₁
  have h₃ := h₂.comp h₁
  have ha := h₁.comp polyFirstFrame
  have hb := h₂.comp polyFirstFrame
  have hc := h₃.comp polyFirstFrame
  have hz : IsPolyTime zeros := polyAppend (polyExpand _) (polyConst _)
  have he := polyAppend (ha.comp hz) (polyAppend (polyConst [true])
    (polyAppend (hb.comp hz) (polyAppend (polyConst [true]) (hc.comp hz))))
  have ht := hb.comp polyIsEmpty
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp polyTail)
      (polyPack (polyIte ht (polyAppend (polyConst [true]) ha) ha)
        (polyPack (polyIte ht (hc.comp polyTail) (hb.comp polyTail))
          (polyPack (polyIte ht (polyConst []) (polyAppend (polyConst [true]) hc))
            (polyAppend (h₃.comp h₁) (polyIte (polyHead polyFirstFrame)
              ((he.comp polyEncodeWord).comp polyDelimit) (polyConst [])))))))

private def state (bits : Word) (a b c : ℕ) (out : Word) :=
  packState bits (replicate a true) (replicate b true) (replicate c true) out

private theorem state_length (bits : Word) (a b c : ℕ) (out : Word) :
    (state bits a b c out).length = 2 * (bits.length + a + b + c) + 4 + out.length := by
  simp [state, packState]; omega

private theorem zeros_eq (n : ℕ) : zeros (replicate n true) = replicate (2 * n + 1) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, List.replicate_succ,
      List.replicate_succ, List.replicate_succ (n := 2 * n + 1), ← ih]
    rfl

private theorem step_state (t : Bool) (bits : Word) (a b c : ℕ) (out : Word) :
    edgeStep (state (t :: bits) a b c out) =
      state bits (if b = 0 then a + 1 else a) (if b = 0 then c - 1 else b - 1)
        (if b = 0 then 0 else c + 1) (out ++ if t then
          delimit (bitEncode (twoOnes (2 * a + 1) (2 * b + 1) (2 * c + 1))) else []) := by
  simp only [state, packState, edgeStep, firstFrame_delimit, afterFrame_delimit, zeros_eq,
    List.isEmpty_cons, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte]
  cases b <;> simp [twoOnes, List.replicate_succ]

private def row (i d : ℕ) := (List.range' (i + 1) d).reverse.map (i, ·)

private def rows (n i : ℕ) := (List.range' i (n - i)).flatMap fun v => row v (n - (v + 1))

private theorem rows_eq (n : ℕ) : rows n 0 = pairs n := by
  simp only [rows, pairs, row, Nat.sub_zero, List.filter_reverse, EmitSS.filter_range_lt]
  rw [List.range_eq_range']

private theorem rows_cons {n i : ℕ} (h : i < n) :
    rows n i = row i (n - (i + 1)) ++ rows n (i + 1) := by
  unfold rows
  rw [show n - i = n - (i + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]

private theorem row_cons (i d : ℕ) : row i (d + 1) = (i, i + 1 + d) :: row i d := by
  simp [row, List.range'_1_concat]

private def Aligned (n a b c : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ps = [] ∨ (n = a + b + c + 2 ∧ ps = row a (b + 1) ++ rows n (a + 1))

private theorem aligned_start (n : ℕ) : Aligned n 0 (n - 2) 0 (pairs n) := by
  rw [← rows_eq]
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inl rfl
  | n + 2 =>
    refine .inr ⟨by omega, ?_⟩
    rw [rows_cons (by omega : 0 < n + 2)]
    simp

private theorem aligned_next {n a b c : ℕ} {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (h : Aligned n a b c (p :: ps)) :
    n = a + b + c + 2 ∧ p = (a, a + 1 + b) ∧
    Aligned n (if b = 0 then a + 1 else a) (if b = 0 then c - 1 else b - 1)
      (if b = 0 then 0 else c + 1) ps := by
  rcases h with h | ⟨hn, he⟩
  · contradiction
  rw [row_cons, List.cons_append, List.cons.injEq] at he
  refine ⟨hn, he.1, ?_⟩
  rw [he.2]
  cases b with
  | succ b => exact .inr ⟨by simp; omega, by simp⟩
  | zero =>
    rw [show row a 0 = [] by rfl, List.nil_append, rows_cons (by omega : a + 1 < n)]
    cases c with
    | zero =>
      left
      rw [show n - (a + 1 + 1) = 0 by omega, show row (a + 1) 0 = [] by rfl]
      simp [rows, show n - (a + 1 + 1) = 0 by omega]
    | succ c =>
      right
      simp only [↓reduceIte, Nat.add_sub_cancel]
      exact ⟨by omega, by rw [show n - (a + 1 + 1) = c + 1 by omega]⟩

private def outputOf (w : Word) := afterFrame (afterFrame (afterFrame (afterFrame w)))

-- Charge each remaining pair for two copies (the frame expansion) of its encoded edge
-- word: `2 * (3 * (2n + 1) * 2 + 1)` bits. The counters never grow in total.
private theorem walk_edges (n : ℕ) (f : ℕ × ℕ → Bool) (ps : List (ℕ × ℕ))
    (a b c : ℕ) (out w : Word) (fuel : ℕ) (ha : Aligned n a b c ps)
    (hw : firstFrame w = state (ps.map f) a b c out) (hf : ps.length ≤ fuel)
    (hb : 2 * (firstFrame w).length + 1 + (24 * n + 14) * ps.length ≤ w.length) :
    outputOf (firstFrame ((boundedStep edgeStep)^[fuel] w)) =
      out ++ bitEncode (demands n f ps) := by
  induction fuel generalizing ps a b c out w with
  | zero =>
    have : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, hw, outputOf, state, packState, demands, bitEncode_eq_flatMap]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil =>
      have hfix : edgeStep (firstFrame w) = firstFrame w := by
        simp [hw, state, packState, edgeStep]
      have hread : firstFrame (boundedStep edgeStep w) = firstFrame w := by
        rw [boundedStep_read (by rw [hfix]; simpa using hb), hfix]
      exact ih [] a b c out _ ha (hread.trans hw) (by simp) (by
        rw [boundedStep_length, hread]; exact hb)
    | cons p ps =>
      obtain ⟨hn, rfl, hnext⟩ := aligned_next ha
      let e := edgeWord n a (a + 1 + b)
      let block := if f (a, a + 1 + b) then delimit (bitEncode e) else []
      have he : e = twoOnes (2 * a + 1) (2 * b + 1) (2 * c + 1) := by
        unfold e edgeWord
        rw [show a + 1 + b - a - 1 = b by omega, show n - (a + 1 + b) - 1 = c by omega]
      have hsize : block.length ≤ 12 * n + 7 := by
        unfold block
        split
        · rw [length_delimit, length_bitEncode_bits, he]
          simp [twoOnes]; omega
        · simp
      have hstep : edgeStep (firstFrame w) = state (ps.map f)
          (if b = 0 then a + 1 else a) (if b = 0 then c - 1 else b - 1)
          (if b = 0 then 0 else c + 1) (out ++ block) := by
        rw [hw, List.map_cons, step_state]
        simp only [block, he]
      have hspace : 2 * (edgeStep (firstFrame w)).length + 1 + (24 * n + 14) * ps.length ≤
          w.length := by
        rw [hstep]
        rw [hw] at hb
        simp only [state_length, List.length_map, List.length_cons, List.length_append,
          Nat.mul_succ] at hb ⊢
        split <;> omega
      have hread := boundedStep_read (step := edgeStep) (w := w) (by omega)
      rw [ih ps _ _ _ (out ++ block) _ hnext (hread.trans hstep) (by simp at hf; omega)
        (by rw [hread, boundedStep_length]; exact hspace)]
      simp only [demands, List.flatMap_cons, bitEncode_eq_flatMap, List.flatMap_append,
        List.append_assoc]
      unfold block e
      split <;> simp [bitEncode_eq_flatMap]

-- In the existing SUBSET-SUM reduction each of the n vertex numbers carries
-- a four-bit block for every pair. Six copies of this space plus fourteen bits
-- per pair suffice for the entire output, even on a complete graph.
private theorem padding_bound (k n : ℕ) (bits : Word) (hb : bits.length = (pairs n).length) :
    4 * n * bits.length ≤ (reduceSS (encodeKG k n bits)).length := by
  have hv (v : ℕ) : (delimit (Computability.encodeNat (vtxNum n bits v))).length =
      (pairs n).length * 4 + 3 := by
    rw [EmitSS.delimit_vtx, List.length_append, List.length_flatMap]
    simp [EmitSS.blk, Function.comp_def, List.map_const']
  rw [reduceSS, decodeKG_eq_some_iff.mpr (rfl : encodeKG k n bits = _)]
  simp only [hb, ↓reduceIte, encodeSS, ssNums, List.flatMap_append, List.length_append,
    List.flatMap_map, List.length_flatMap, hv, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]
  rw [Nat.mul_add, show n * ((pairs n).length * 4) = 4 * n * (pairs n).length by ring]
  omega

private def stretch (d : ℕ) (x : Word) := x.flatMap fun _ => replicate d false

private theorem stretch_length (d : ℕ) (x : Word) : (stretch d x).length = x.length * d := by
  simp [stretch, List.length_flatMap, List.map_const']

private def startBuffer (x : Word) :=
  let vs := unaryPart true (unaryPart false x)
  let bits := unaryPart false (unaryPart false x)
  delimit (packState bits [] vs.tail.tail [] []) ++ (stretch 6 (reduceSS x) ++ stretch 14 bits)

private def edgeOutput (x : Word) := outputOf (runBuffer edgeStep (startBuffer x))

private theorem polyEdgeOutput : IsPolyTime edgeOutput := by
  have hv := (polyUnaryPart false).comp (polyUnaryPart true)
  have hb := (polyUnaryPart false).comp (polyUnaryPart false)
  have hs (d : ℕ) : IsPolyTime (stretch d) := polyExpand _
  have hinit : IsPolyTime startBuffer :=
    polyPack (polyPack hb (polyPack (polyConst []) (polyPack ((hv.comp polyTail).comp polyTail)
      (polyPack (polyConst []) (polyConst [])))))
      (polyAppend (isPolyTime_reduceSS.comp (hs 6)) (hb.comp (hs 14)))
  have h₂ := polyAfterFrame.comp polyAfterFrame
  exact (hinit.comp (polyRunBuffer polyEdgeStep)).comp (h₂.comp h₂)

private theorem edgeOutput_eq (k n : ℕ) (f : ℕ × ℕ → Bool) :
    edgeOutput (encodeKG k n ((pairs n).map f)) = bitEncode (demands n f (pairs n)) := by
  let bits := (pairs n).map f
  let x := encodeKG k n bits
  let w := startBuffer x
  have hw : w = delimit (state bits 0 (n - 2) 0 []) ++
      (stretch 6 (reduceSS x) ++ stretch 14 bits) := by
    simp [w, startBuffer, x, encodeKG, unaryPart_eq, state, Nat.sub_sub]
  have hread : firstFrame w = state bits 0 (n - 2) 0 [] := by rw [hw, firstFrame_delimit]
  have hlen : bits.length = (pairs n).length := List.length_map f
  have hpad : 4 * n * bits.length ≤ (reduceSS x).length := padding_bound k n bits hlen
  have hspace : 2 * (firstFrame w).length + 1 + (24 * n + 14) * (pairs n).length ≤ w.length := by
    rw [hread, hw, List.length_append, length_delimit, List.length_append, stretch_length,
      stretch_length, ← hlen, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_assoc] at hpad
    omega
  have hf : (pairs n).length ≤ (bitEncode w).length + 1 := by
    rw [length_bitEncode_bits, hw, List.length_append, length_delimit, state_length, hlen]
    omega
  exact (walk_edges n f (pairs n) 0 (n - 2) 0 [] w _ (aligned_start n) hread hf hspace).trans
    (List.nil_append _)

/-! ### The complete map on bit strings -/

private def spineFrom (vs : Word) := [true] ++ vs.flatMap (fun _ => [false, false, true])

private theorem spineFrom_eq (n : ℕ) : spineFrom (replicate n true) = spine ∅ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spine, ite_eq_right (Finset.notMem_empty _), ← ih, List.replicate_succ']
    simp [spineFrom]

private def graphMap (x : Word) : Word :=
  let k := unaryPart true x
  let vs := unaryPart true (unaryPart false x)
  let ones := vs ++ ([true] ++ k)
  let bound := vs ++ (vs ++ ones)
  if decide (k.length ≤ vs.length) then
    delimit (delimit (bitEncode (spineFrom vs)) ++ (delimit (bitEncode ones) ++ edgeOutput x)) ++
      Computability.encodeNat bound.length
  else []

private theorem polyGraphMap : IsPolyTime graphMap := by
  have hk := polyUnaryPart true
  have hv := (polyUnaryPart false).comp hk
  have ho := polyAppend hv (polyAppend (polyConst [true]) hk)
  have hs : IsPolyTime spineFrom := polyAppend (polyConst [true]) (polyExpand _)
  exact polyIte ((polyPair hv hk).comp polyLengthLe)
    (polyPack (polyPack ((hv.comp hs).comp polyEncodeWord)
      (polyPack (ho.comp polyEncodeWord) polyEdgeOutput))
      ((polyAppend hv (polyAppend hv ho)).comp polyBinaryLength)) (polyConst [])

private theorem graphMap_eq (k n : ℕ) (f : ℕ × ℕ → Bool) :
    graphMap (encodeKG k n ((pairs n).map f)) =
      if k ≤ n then bitEncode (problem k n f) else [] := by
  have he := edgeOutput_eq k n f
  unfold encodeKG at he ⊢
  simp only [graphMap, unaryPart_eq, ↓reduceIte, Bool.false_eq_true, List.length_replicate,
    decide_eq_true_eq, spineFrom_eq, he, List.length_append, List.length_cons, List.length_nil]
  split
  · change _ = delimit (bitEncode (spine ∅ n :: replicate (n + 1 + k) true ::
      demands n f (pairs n))) ++ Computability.encodeNat (3 * n + 1 + k)
    rw [bitEncode_cons, bitEncode_cons, List.replicate_add (n + 1) k, List.replicate_succ',
      List.append_assoc, show n + (n + (n + (0 + 1 + k))) = 3 * n + 1 + k by omega]
  · rfl

private theorem graphMap_correct (k n : ℕ) (f : ℕ × ℕ → Bool) :
    vertexCoverDec (encodeKG k n ((pairs n).map f)) =
      shortestCommonSupersequenceDec (graphMap (encodeKG k n ((pairs n).map f))) := by
  rw [graphMap_eq, Bool.eq_iff_iff]
  split
  next hk => rw [cover_iff hk, shortestCommonSupersequenceDec, bitDecode_bitEncode]; simp
  next hk =>
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    change (_ ∧ ∃ s : Finset (Fin n), s.card = k ∧ _) ↔ false = true
    constructor
    · rintro ⟨_, s, rfl, _⟩
      exact (hk (by simpa using Finset.card_le_univ s)).elim
    · simp

private def fromSat (x : Word) := isToVc (flipKG (reduceClique x))

private theorem fromSat_form (x : Word) :
    ∃ k n f, fromSat x = encodeKG k n ((pairs n).map f) := by
  have h : ∃ k n f, reduceClique x = encodeKG k n ((pairs n).map f) := by
    rw [reduceClique]
    split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨1, 0, fun _ => false, rfl⟩
  obtain ⟨k, n, f, he⟩ := h
  rw [fromSat, he, flipKG, decodeKG_eq_some_iff.mpr (rfl : encodeKG k n ((pairs n).map f) = _)]
  simp only [isToVc, List.map_map, decodeKG_eq_some_iff.mpr
    (rfl : encodeKG k n ((pairs n).map (not ∘ f)) = _)]
  split
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨1, 0, fun _ => false, rfl⟩

/-- **SAT reduces to SHORTEST COMMON SUPERSEQUENCE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: K.-J. Räihä and E. Ukkonen, "The shortest common
supersequence problem over binary alphabet is NP-complete", Theoretical Computer Science 16
(1981), 187-198. (D. Maier, "The complexity of some problems on subsequences and supersequences",
JACM 25 (1978), 322-336, proves SCS only for a five- symbol alphabet; the binary case is
Räihä-Ukkonen.) -/
public theorem satDec_polyManyOneRed_shortestCommonSupersequence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shortestCommonSupersequenceDec := by
  have h : IsPolyTime fromSat :=
    (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc
  refine ⟨graphMap ∘ fromSat, h.comp polyGraphMap, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  change vertexCoverDec (fromSat x) = shortestCommonSupersequenceDec (graphMap (fromSat x))
  obtain ⟨k, n, f, he⟩ := fromSat_form x
  rw [he, graphMap_correct]

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
