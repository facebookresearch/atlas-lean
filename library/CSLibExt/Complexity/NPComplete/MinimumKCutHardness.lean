/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumKCutDefs
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SAT reduces to MINIMUM k-CUT

Use the SAT-to-CLIQUE reduction and the CLIQUE-to-DENSEST k-SUBGRAPH encoder. For a requested
clique size `k > 0` on `n` vertices, add one isolated vertex, give each edge weight one and ask
for `n + 2 - k` parts, saving at least `k.choose 2` edges. The isolate allows `k = n`. A
`k`-clique forms one part with every other vertex a singleton. Too few edges to meet the
threshold give an immediate rejection; a valid request for the empty clique always succeeds.

On the original vertices, the part sizes `s` satisfy `∑ (s - 1) ≤ k - 1`. If every part has
size less than `k`, there are too few ordered pairs within parts to meet the savings target
when `k ≥ 2`. A part of size `k` exhausts the excess, so it contains every saved edge.

Source: the reduction from the encoded clique instances and its proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKCut

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open DensestKSubgraph (DensestKSubgraphFeasible)
open Finset

/-! ### The extremal count -/

/-- The list of weighted edges `(u, v, 1)` for the pairs `(u, v)` in `es`, in the same order. -/
@[expose] public def unitEdges (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  es.map fun e => (e.1, e.2, 1)

private def saved (p : ℕ → ℕ) (es : List (ℕ × ℕ)) :=
  es.filter fun e => p e.1 = p e.2

private theorem cut_add_saved (es : List (ℕ × ℕ)) (p : ℕ → ℕ) :
    cutWeight (unitEdges es) p + (saved p es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold cutWeight unitEdges saved at ih ⊢
    by_cases h : p e.1 = p e.2 <;> simp [h] at ih ⊢ <;> omega

-- Each edge contributes two different ordered pairs to the off-diagonal of its part.
private theorem twice_le_pairs (s : Finset ℕ) (t : Finset (ℕ × ℕ))
    (ht : ∀ e ∈ t, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 < e.2) :
    2 * t.card ≤ s.card * (s.card - 1) := by
  have hd : Disjoint t (t.image Prod.swap) := by
    rw [disjoint_left]
    intro e he hs
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hs
    exact (ht f hf).2.2.not_gt (ht _ he).2.2
  have hsub : t ∪ t.image Prod.swap ⊆ s.offDiag := by
    intro e he
    rw [mem_offDiag]
    rcases mem_union.mp he with he | he
    · obtain ⟨hu, hv, h⟩ := ht e he
      exact ⟨hu, hv, h.ne⟩
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      obtain ⟨hu, hv, h⟩ := ht f hf
      exact ⟨hv, hu, h.ne'⟩
  simpa only [card_union_of_disjoint hd, card_image_of_injective _ Prod.swap_injective,
    offDiag_card, Nat.mul_sub_left_distrib, mul_one, two_mul] using card_le_card hsub

private theorem large_part {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (p : ℕ → ℕ)
    (hon : ∀ c < n + 2 - k, ∃ v < n + 1, p v = c)
    (t : Finset (ℕ × ℕ)) (ht : ∀ e ∈ t, e.1 < e.2 ∧ e.2 < n ∧ p e.1 = p e.2)
    (hm : k.choose 2 ≤ t.card) :
    ∃ s : Finset ℕ, (∀ v ∈ s, v < n) ∧ s.card = k ∧ ∀ e ∈ t, e.1 ∈ s ∧ e.2 ∈ s := by
  let colors := (range n).image p
  let part (c : ℕ) := (range n).filter fun v => p v = c
  let excess (c : ℕ) := (part c).card - 1
  have size : n + 2 - k ≤ colors.card + 1 := by
    have h : range (n + 2 - k) ⊆ (range (n + 1)).image p := by
      intro c hc
      obtain ⟨v, hv, he⟩ := hon c (mem_range.mp hc)
      exact mem_image.mpr ⟨v, mem_range.mpr hv, he⟩
    rw [range_add_one, image_insert] at h
    simpa using (card_le_card h).trans (card_insert_le _ _)
  have budget : ∑ c ∈ colors, excess c ≤ k - 1 := by
    have pos (c) (hc : c ∈ colors) : 1 ≤ (part c).card := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
    have hsum : (range n).card = ∑ c ∈ colors, (part c).card :=
      card_eq_sum_card_fiberwise (f := p) (fun _ hv => mem_image_of_mem p hv)
    unfold excess
    rw [sum_tsub_distrib _ pos, ← hsum, card_range, sum_const, smul_eq_mul, mul_one]
    omega
  have big : ∃ c ∈ colors, k ≤ (part c).card := by
    by_contra! hsmall
    have htwo : 1 < k := by
      have h0 : 0 ∈ range n := mem_range.mpr (by omega)
      have h1 := hsmall _ (mem_image_of_mem p h0)
      have h2 : 0 < (part (p 0)).card := card_pos.mpr ⟨0, mem_filter.mpr ⟨h0, rfl⟩⟩
      omega
    let f := fun e : ℕ × ℕ => p e.1
    have hs : t.card = ∑ c ∈ colors, (t.filter fun e => f e = c).card := by
      apply card_eq_sum_card_fiberwise
      intro e he
      obtain ⟨hu, hv, _⟩ := ht e he
      exact mem_image_of_mem p (mem_range.mpr (hu.trans hv))
    have threshold : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, ← length_pairs, two_mul_length_pairs]
    apply (Nat.mul_lt_mul_of_pos_right (show k - 1 < k by omega) (show 0 < k - 1 by omega)).not_ge
    calc
      k * (k - 1) = 2 * k.choose 2 := threshold.symm
      _ ≤ 2 * t.card := Nat.mul_le_mul_left _ hm
      _ ≤ (k - 1) * ∑ c ∈ colors, excess c := by
        rw [hs, mul_sum, mul_sum]
        refine sum_le_sum fun c hc => ?_
        refine (twice_le_pairs (part c) _ ?_).trans
          (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hsmall c hc)))
        intro e he
        obtain ⟨het, rfl⟩ := mem_filter.mp he
        obtain ⟨hu, hv, heq⟩ := ht e het
        exact ⟨mem_filter.mpr ⟨mem_range.mpr (hu.trans hv), rfl⟩,
          mem_filter.mpr ⟨mem_range.mpr hv, heq.symm⟩, hu⟩
      _ ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_left _ budget
  obtain ⟨c, hc, hcard⟩ := big
  rw [← sum_erase_add _ _ hc] at budget
  have hrest : ∑ d ∈ colors.erase c, excess d = 0 := by unfold excess at *; omega
  refine ⟨part c, fun _ hv => mem_range.mp (mem_filter.mp hv).1, by unfold excess at budget; omega,
    fun e he => ?_⟩
  obtain ⟨hu, hv, heq⟩ := ht e he
  have hu' := mem_range.mpr (hu.trans hv)
  have hv' := mem_range.mpr hv
  have hec : p e.1 = c := by
    by_contra hne
    have hmem := mem_erase.mpr ⟨hne, show p e.1 ∈ colors from mem_image_of_mem p hu'⟩
    have hle := single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) hmem
    have hgt : 1 < (part (p e.1)).card := one_lt_card.mpr
      ⟨e.1, mem_filter.mpr ⟨hu', rfl⟩, e.2, mem_filter.mpr ⟨hv', heq.symm⟩, hu.ne⟩
    rw [hrest] at hle
    unfold excess at hle
    omega
  exact ⟨mem_filter.mpr ⟨hu', hec⟩, mem_filter.mpr ⟨hv', heq.symm.trans hec⟩⟩

/-- The MINIMUM k-CUT instance with `n + 1` vertices, the pairs in `es` as edges of weight one,
`n + 2 - k` parts and the bound `es.length - k.choose 2`. Both subtractions are truncated at
zero. -/
@[expose] public def target (n k : ℕ) (es : List (ℕ × ℕ)) : MinimumKCutInstance :=
  (n + 1, unitEdges es, n + 2 - k, es.length - k.choose 2)

private theorem make_cut {n k : ℕ} {es : List (ℕ × ℕ)} (hk : 0 < k)
    (h : DensestKSubgraphFeasible (n, es, k, k.choose 2)) :
    MinimumKCutFeasible (target n k es) := by
  obtain ⟨s, hs, hc, fs, hsub, hm, hf⟩ := h
  change s.card = k at hc
  change k.choose 2 ≤ fs.length at hm
  let rest := range (n + 1) \ s
  have hrest : rest.card = n + 1 - k := by
    rw [card_sdiff_of_subset, card_range, hc]
    exact fun v hv => mem_range.mpr (Nat.lt_succ_of_lt (hs v hv))
  let p (v : ℕ) := if h : v ∈ rest then (rest.equivFin ⟨v, h⟩).val + 1 else 0
  have hp (v) (hv : v ∈ s) : p v = 0 := by simp [p, rest, hv]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro v _
    change p v < n + 2 - k
    unfold p
    split
    · rename_i h
      have := (rest.equivFin ⟨v, h⟩).isLt
      omega
    · have : k ≤ n := hc ▸ (show s.card ≤ n from by
        simpa using card_le_card (show s ⊆ range n from fun x hx => mem_range.mpr (hs x hx)))
      omega
  · intro c h
    change c < n + 2 - k at h
    cases c with
    | zero =>
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
      exact ⟨v, Nat.lt_succ_of_lt (hs v hv), hp v hv⟩
    | succ c =>
      let j : Fin rest.card := ⟨c, by omega⟩
      let w := rest.equivFin.symm j
      refine ⟨w.val, mem_range.mp (mem_sdiff.mp w.property).1, ?_⟩
      rw [show p w.val = (rest.equivFin w).val + 1 from dite_eq_left w.property]
      simp [w, j]
  · have hfilter : saved p fs = fs := by
      apply List.filter_eq_self.mpr
      intro e he
      simp [hp _ (hf e he).1, hp _ (hf e he).2]
    have hle : (saved p fs).length ≤ (saved p es).length := (hsub.filter _).length_le
    rw [hfilter] at hle
    change cutWeight (unitEdges es) p ≤ es.length - k.choose 2
    have := cut_add_saved es p
    omega

private theorem correct_target {n k : ℕ} {es : List (ℕ × ℕ)} (he : es.Sublist (pairs n))
    (hk : 0 < k) (hm : k.choose 2 ≤ es.length) :
    DensestKSubgraphFeasible (n, es, k, k.choose 2) ↔
      WellFormed (target n k es) ∧ MinimumKCutFeasible (target n k es) := by
  have bounds (e : ℕ × ℕ) (h : e ∈ es) : e.1 < e.2 ∧ e.2 < n := mem_pairs.mp (he.subset h)
  have hn := (pairs_nodup n).sublist he
  constructor
  · intro h
    refine ⟨?_, make_cut hk h⟩
    obtain ⟨s, hs, hc, _⟩ := h
    have hkn : k ≤ n := by
      have hsub : s ⊆ range n := fun x hx => mem_range.mpr (hs x hx)
      simpa only [card_range, hc] using card_le_card hsub
    unfold WellFormed target
    refine ⟨?_, ?_, by dsimp; omega, by dsimp; omega⟩
    · simpa [unitEdges, Function.comp_def] using hn
    · intro e h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨hu, hv⟩ := bounds _ ha
      refine ⟨by dsimp; omega, by dsimp; omega, hu.ne, fun e' h' => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h'
      have := (bounds b hb).1
      simp only [ne_eq, Prod.mk.injEq]
      omega
  · rintro ⟨hw, p, _, hon, hcut⟩
    have hkn : k ≤ n := by
      have hmin : 2 ≤ n + 2 - k := hw.2.2.1
      omega
    change cutWeight (unitEdges es) p ≤ es.length - k.choose 2 at hcut
    have hnd : (saved p es).Nodup := hn.filter _
    have hsave : k.choose 2 ≤ (saved p es).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd]
      have := cut_add_saved es p
      omega
    have ht (e) (h : e ∈ (saved p es).toFinset) : e.1 < e.2 ∧ e.2 < n ∧ p e.1 = p e.2 := by
      obtain ⟨he', hpe⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
      exact ⟨(bounds _ he').1, (bounds _ he').2, of_decide_eq_true hpe⟩
    obtain ⟨s, hs, hc, hf⟩ := large_part hk hkn p hon _ ht hsave
    rw [List.toFinset_card_of_nodup hnd] at hsave
    exact ⟨s, hs, hc, saved p es, List.filter_sublist, hsave,
      fun e h => hf e (List.mem_toFinset.mpr h)⟩

/-! ### Subtract a binary number from a unary length -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)

private theorem polyInc : IsPolyTime incBits := by
  let step (c b : Bool) := (c && b, [if c then !b else b])
  let finish (c : Bool) := if c then [true] else []
  have copy (x : Bits) : scan step finish false x = x := by
    induction x <;> simp [scan, step, finish, *]
  have h : scan step finish true = incBits := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => cases b <;> simp [scan, step, incBits, copy, ih]
  rw [← h]
  exact polyScan _ _ _

-- A state consists of the threshold, the number of bits consumed, the number consumed past
-- the threshold, and the remaining input. Each step consumes one bit or stays put at the end.
private def tick (s : Bits) : Bits :=
  let t := firstFrame s
  let i := firstFrame (afterFrame s)
  let j := firstFrame (afterFrame (afterFrame s))
  let r := afterFrame (afterFrame (afterFrame s))
  if r.isEmpty then s else
    delimit t ++ (delimit (incBits i) ++
      (delimit (if decide (decodeNat i < decodeNat t) then j else incBits j) ++ r.tail))

private theorem polyTick : IsPolyTime tick := by
  have hi := polyAfterFrame.comp polyFirstFrame
  have hj := polyAfterFrame.comp hi
  have hr := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have hId : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  exact polyIte (hr.comp polyIsEmpty) hId (polyPack polyFirstFrame (polyPack (hi.comp polyInc)
    (polyPack (polyIte (polyNatLt hi polyFirstFrame) hj (hj.comp polyInc)) (hr.comp polyTail))))

-- Two increments each add at most one bit, doubled by framing. Allow three frame terminators
-- even for malformed inputs. The outer bit-string encoding triples this seven-bit bound.
private theorem tick_bound (s : Bits) :
    (bitEncode (tick s)).length ≤ (bitEncode s).length + 21 := by
  have inc (x : Bits) : (incBits x).length ≤ x.length + 1 := by
    induction x with
    | nil => decide
    | cons b x ih => cases b <;> simp [incBits]; omega
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := inc (firstFrame (afterFrame s))
  have := inc (firstFrame (afterFrame (afterFrame s)))
  rw [length_bitEncode_bits, length_bitEncode_bits]
  simp only [tick]
  split_ifs
  · omega
  all_goals simp only [List.length_append, length_delimit, List.length_tail]; omega

private def countAfter (t r : Bits) : Bits :=
  let s := delimit t ++ (delimit [] ++ (delimit [] ++ r))
  firstFrame (afterFrame (afterFrame (tick^[(bitEncode s).length + 1] s)))

private theorem polyCountAfter {t r : Bits → Bits} (ht : IsPolyTime t) (hr : IsPolyTime r) :
    IsPolyTime fun x => countAfter (t x) (r x) :=
  ((polyPack ht (polyPack (polyConst []) (polyPack (polyConst []) hr))).comp
    (polyTick.iterate 21 tick_bound)).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))

private theorem countAfter_eq (t : ℕ) (r : Bits) :
    countAfter (encodeNat t) r = encodeNat (r.length - t) := by
  let state (i : ℕ) (rs : Bits) := delimit (encodeNat t) ++ (delimit (encodeNat i) ++
    (delimit (encodeNat (i - t)) ++ rs))
  have run (rs : Bits) (i m : ℕ) (h : rs.length ≤ m) :
      tick^[m] (state i rs) = state (i + rs.length) [] := by
    induction rs generalizing i m with
    | nil =>
      have fix : tick (state i []) = state i [] := by
        simp only [tick, state, afterFrame_delimit, List.isEmpty_nil, ite_true]
      exact Function.iterate_fixed fix _
    | cons b rs ih =>
      cases m with
      | zero => simp at h
      | succ m =>
        have step : tick (state i (b :: rs)) = state (i + 1) rs := by
          by_cases hi : i < t
          · simp [tick, state, incBits_encodeNat, hi, show i + 1 - t = i - t by omega]
          · simp [tick, state, incBits_encodeNat, hi, show i + 1 - t = i - t + 1 by omega]
        rw [Function.iterate_succ_apply, step, ih _ _ (by simpa using h)]
        congr 1
        simp only [List.length_cons]
        omega
  let s := state 0 r
  have h : r.length ≤ (bitEncode s).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [s, state, List.length_append]
    omega
  have init : delimit (encodeNat t) ++ (delimit [] ++ (delimit [] ++ r)) = state 0 r := by
    simp only [state, Nat.zero_sub]
    rfl
  simp only [countAfter, init]
  rw [run _ _ _ h]
  simp only [state, afterFrame_delimit, firstFrame_delimit, zero_add]

/-! ### Transforming the two encodings -/

-- Copy the second unary field of the CLIQUE input, ignoring its other fields.
private def vertexStep : Option Bool → Bool → Option Bool × Bits
  | some false, b => (some (!b), [])
  | some true, true => (some true, [true])
  | _, _ => (none, [])

private def vertices := scan vertexStep (fun _ => []) (some false)

private theorem vertices_eq (k n : ℕ) (bs : Bits) :
    vertices (encodeKG k n bs) = List.replicate n true := by
  have tail : scan vertexStep (fun _ => []) none bs = [] := by
    induction bs <;> simp [scan, vertexStep, *]
  have mid : scan vertexStep (fun _ => []) (some true) (List.replicate n true ++ false :: bs) =
      List.replicate n true := by
    induction n <;> simp [List.replicate_succ, scan, vertexStep, *]
  unfold encodeKG vertices
  induction k <;> simp [List.replicate_succ, scan, vertexStep, *]

-- Inside each edge frame copy the delimited first endpoint, frame the second, then write 1.
private def edgeStep : Option Bool → Bool → Option Bool × Bits
  | some false, b => (if b then some true else none, [b])
  | some true, b => (some false, [b])
  | none, b => (none, [true, b])

private def addWeights := frameMap edgeStep (fun _ => [false, true]) (some false)

private theorem addWeights_eq (es : List (ℕ × ℕ)) :
    addWeights (bitEncode es) = bitEncode (unitEdges es) := by
  have one (u v : Bits) : scan edgeStep (fun _ => [false, true]) (some false) (delimit u ++ v) =
      delimit u ++ (delimit v ++ [true]) := by
    have last : scan edgeStep (fun _ => [false, true]) none v = delimit v ++ [true] := by
      induction v <;> simp [delimit, scan, edgeStep, *]
    induction u <;> simp [delimit, scan, edgeStep, *]
  change addWeights ((es.map bitEncode).map delimit).flatten =
    (((unitEdges es).map bitEncode).map delimit).flatten
  rw [addWeights, frameMap_frames, unitEdges, List.map_map, List.map_map, List.map_map]
  congr 2
  funext ⟨u, v⟩
  simp only [Function.comp_apply]
  have pair : bitEncode (u, v) = delimit (encodeNat u) ++ encodeNat v := rfl
  have triple (w : ℕ) : bitEncode (u, v, w) =
      delimit (encodeNat u) ++ (delimit (encodeNat v) ++ encodeNat w) := rfl
  rw [pair, triple, one, show encodeNat 1 = [true] by decide]

-- `x` is the CLIQUE word and `y` the corresponding DENSEST k-SUBGRAPH word, empty on failure.
/-- Convert a CLIQUE input `x` and the corresponding DENSEST k-SUBGRAPH input `y` to a MINIMUM
k-CUT input. An empty `y` maps to the empty bit string; `convert_eq` gives the value on the
encodings of corresponding instances. -/
public def convertInput (x y : Bits) : Bits :=
  let es := firstFrame (afterFrame y)
  let k := firstFrame (afterFrame (afterFrame y))
  let m := afterFrame (afterFrame (afterFrame y))
  let marks := frameMarks es
  if y.isEmpty then [] else
  if decide (decodeNat k = 0) then bitEncode ((2, [], 2, 0) : MinimumKCutInstance) else
  if decide (decodeNat (countAfter (encodeNat 0) marks) < decodeNat m) then [] else
  delimit (incBits (firstFrame y)) ++ (delimit (addWeights es) ++
    (delimit (countAfter k ([true, true] ++ vertices x)) ++ countAfter m marks))

/-- The map from CLIQUE inputs to MINIMUM k-CUT inputs: `convertInput` applied to `x` and the
DENSEST k-SUBGRAPH input `cliqueToDensest x`. -/
@[expose] public def reduce (x : Bits) := convertInput x (cliqueToDensest x)

/-- The map `reduce` from CLIQUE inputs to MINIMUM k-CUT inputs is computable in polynomial time. -/
public theorem polyReduce : IsPolyTime reduce := by
  have hy := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hkm := (hy.comp polyAfterFrame).comp polyAfterFrame
  have hk := hkm.comp polyFirstFrame
  have hm := hkm.comp polyAfterFrame
  have hmarks : IsPolyTime (fun x => frameMarks (firstFrame (afterFrame (cliqueToDensest x)))) :=
    he.comp (polyScan marksStep (fun _ => []) false)
  have hv : IsPolyTime vertices := polyScan _ _ _
  have hw : IsPolyTime addWeights := polyFrameMap _ _ _
  have hsize := polyCountAfter (polyConst (encodeNat 0)) hmarks
  have hparts := polyCountAfter hk (polyAppend (polyConst [true, true]) hv)
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatEq hk (polyConst (encodeNat 0))) (polyConst _)
      (polyIte (polyNatLt hsize hm) (polyConst [])
        (polyPack ((hy.comp polyFirstFrame).comp polyInc)
          (polyPack (he.comp hw) (polyPack hparts (polyCountAfter hm hmarks))))))

/-- The value of `convertInput` on the CLIQUE input `encodeKG k n bs` and the encoding of the
DENSEST k-SUBGRAPH instance `(n, es, k, k.choose 2)`, for arbitrary `bs` and `es`. If `k = 0`, it
is the encoding of `(2, [], 2, 0)`. Otherwise it is the empty bit string if `es` has fewer than
`k.choose 2` entries, and the encoding of `target n k es` if not. -/
public theorem convert_eq (k n : ℕ) (bs : Bits) (es : List (ℕ × ℕ)) :
    convertInput (encodeKG k n bs) (bitEncode (n, es, k, k.choose 2)) =
      if k = 0 then bitEncode ((2, [], 2, 0) : MinimumKCutInstance)
      else if es.length < k.choose 2 then [] else bitEncode (target n k es) := by
  have marks : frameMarks (bitEncode es) = List.replicate es.length true := by
    change frameMarks ((es.map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  have ne : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
  change convertInput _ (delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat k) ++ encodeNat (k.choose 2)))) = _
  simp only [convertInput, firstFrame_delimit, afterFrame_delimit, List.isEmpty_append, ne,
    Bool.false_and, Bool.false_eq_true, ite_false, decode_encodeNat, decide_eq_true_eq, marks,
    countAfter_eq, List.length_replicate, Nat.sub_zero, incBits_encodeNat, addWeights_eq,
    vertices_eq, List.length_append, List.length_cons, List.length_nil, Nat.add_comm 2 n]
  rfl

/-- For every bit string `x`, CLIQUE accepts `x` if and only if MINIMUM k-CUT accepts `reduce x`. -/
public theorem reduce_correct (x : Bits) : cliqueDec x = minimumKCutDec (reduce x) := by
  have reject : minimumKCutDec [] = false := rfl
  have empty (x : Bits) : convertInput x [] = [] := rfl
  unfold reduce cliqueToDensest cliqueDec
  cases hx : decodeKG x with
  | none => rw [kgDec_of_decodeKG_eq_none hx]; rfl
  | some data =>
    obtain ⟨k, n, bs⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [kgDec_encodeKG_eq_true]
    by_cases hb : bs.length = (pairs n).length
    · simp only [hb, true_and, ite_true, convert_eq, ← feasible_edges_iff hb]
      by_cases hk : k = 0
      · subst k
        rw [ite_eq_left rfl]
        have hy : MinimumKCutFeasible (2, [], 2, 0) :=
          ⟨id, fun _ h => h, fun c h => ⟨c, h, rfl⟩, le_rfl⟩
        have hw : WellFormed (2, [], 2, 0) := by simp [WellFormed]
        rw [minimumKCutDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq, hw, hy, and_self, iff_true]
        exact ⟨∅, by simp, rfl, [], List.nil_sublist _, by simp, by simp⟩
      rw [ite_eq_right hk]
      split
      · rename_i h
        rw [reject]
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨_, _, _, fs, hsub, hm, _⟩
        exact h.not_ge (hm.trans hsub.length_le)
      · rename_i h
        have he : (edgesOfBits n bs).Sublist (pairs n) := by
          let ps := (pairs n).zip bs
          have hmap : ps.map Prod.fst = pairs n := List.map_fst_zip hb.ge
          have hsel : edgesOfBits n bs = (ps.filter Prod.snd).map Prod.fst := by
            rw [← List.filterMap_eq_filter, List.map_filterMap]
            unfold edgesOfBits Cslib.Complexity.DensestKSubgraph.Internal.markedEdges
            congr 1
            funext q
            rcases q with ⟨e, _ | _⟩ <;> rfl
          rw [hsel, ← hmap]
          exact List.filter_sublist.map _
        rw [minimumKCutDec, bitDecode_bitEncode]
        simpa only [decide_eq_true_eq] using
          correct_target he (Nat.pos_of_ne_zero hk) (le_of_not_gt h)
    · simp [hb, empty, reject]

/-- **SAT reduces to MINIMUM k-CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Goldschmidt and Hochbaum (1994). -/
public theorem satDec_polyManyOneRed_minimumKCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumKCutDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumKCut
