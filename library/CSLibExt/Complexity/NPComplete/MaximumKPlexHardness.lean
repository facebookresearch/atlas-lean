/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumKPlexDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup

/-!
# SAT reduces to MAXIMUM K-PLEX

For a positive target `t`, after the reduction to CLIQUE, replace each vertex by `k` independent
copies and each edge by all edges between its two groups of copies. A clique of size `t` gives
a `k`-plex of size `k * t`. Conversely, selecting a vertex of a plex and keeping just its
neighbors discards at most `k` vertices, so `t` greedy selections give a clique in the original
graph. A zero target instead maps to a singleton request in a nonempty graph. Malformed SAT
inputs go through the fixed CLIQUE no-instance with zero vertices and target one.

The CLIQUE-to-DENSEST k-SUBGRAPH converter supplies a canonical edge list. A fixed binary
prefix on each endpoint identifies its copy, so one finite-state pass per pair of prefixes
suffices. For positive targets even unused labels project back to their original blocks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumKPlex

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap

/-! ### Independent copies -/

private def stride (k : ℕ) := 2 ^ (k + 1)

private def label {k : ℕ} (i : Fin k) (v : ℕ) := stride k * v + (2 ^ k + i.val)

private theorem stride_pos (k : ℕ) : 0 < stride k := Nat.two_pow_pos _

private theorem tag_lt {k : ℕ} (i : Fin k) : 2 ^ k + i.val < stride k := by
  rw [stride, pow_succ]
  have := Nat.lt_two_pow_self (n := k)
  omega

private theorem block_label {k : ℕ} (i : Fin k) (v : ℕ) : label i v / stride k = v := by
  rw [label, Nat.mul_add_div (stride_pos k), Nat.div_eq_of_lt (tag_lt i), Nat.add_zero]

private theorem label_inj {k : ℕ} {i j : Fin k} {v w : ℕ} (h : label i v = label j w) :
    i = j ∧ v = w := by
  have e := congrArg (· / stride k) h
  rw [block_label, block_label] at e
  subst w
  unfold label at h
  exact ⟨Fin.ext (by omega), rfl⟩

private theorem label_lt {k : ℕ} (i : Fin k) {v w : ℕ} (h : v < w) :
    label i v < stride k * w := by
  rw [mul_comm, ← Nat.div_lt_iff_lt_mul (stride_pos k), block_label]
  exact h

private def liftEdge {k : ℕ} (p : (Fin k × Fin k) × ℕ × ℕ) : ℕ × ℕ :=
  (label p.1.1 p.2.1, label p.1.2 p.2.2)

private def expand (k : ℕ) (es : List (ℕ × ℕ)) :=
  ((List.finRange k ×ˢ List.finRange k) ×ˢ es).map liftEdge

private theorem expand_mem {k u v : ℕ} {es : List (ℕ × ℕ)} :
    (u, v) ∈ expand k es ↔ ∃ (i j : Fin k) (a b : ℕ), (a, b) ∈ es ∧
      label i a = u ∧ label j b = v := by
  simp [expand, List.mem_map, List.mem_product, liftEdge]

private theorem expand_good {k n N c : ℕ} (bits : List Bool) (hN : stride k * n ≤ N)
    (hc : 0 < c) : WellFormed (N, expand k (edgesOfBits n bits), c) := by
  have inc {u v : ℕ} (h : (u, v) ∈ expand k (edgesOfBits n bits)) : u < v ∧ v < N := by
    obtain ⟨i, j, a, b, he, rfl, rfl⟩ := expand_mem.mp h
    obtain ⟨hab, hb⟩ := mem_pairs.mp ((edges_sublist n bits).subset he)
    exact ⟨(label_lt i hab).trans_le (Nat.le_add_right _ _), (label_lt j hb).trans_le hN⟩
  refine ⟨⟨?_, ?_⟩, hc⟩
  · have inj : Function.Injective (liftEdge (k := k)) := by
      rintro ⟨⟨i, j⟩, a, b⟩ ⟨⟨i', j'⟩, a', b'⟩ h
      obtain ⟨rfl, rfl⟩ := label_inj (congrArg Prod.fst h)
      obtain ⟨rfl, rfl⟩ := label_inj (congrArg Prod.snd h)
      rfl
    have tags := (List.nodup_finRange k).product (List.nodup_finRange k)
    exact (List.nodup_map_iff inj).mpr (tags.product
      ((pairs_nodup n).sublist (edges_sublist n bits)))
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := inc h
    exact ⟨hu.trans hv, hv, hu.ne, fun hr => hu.not_gt (inc hr).1⟩

private def copyVertex {k n : ℕ} (p : Fin n × Fin k) : Fin (stride k * n) :=
  ⟨label p.2 p.1.val, label_lt _ p.1.isLt⟩

private theorem copy_inj {k n : ℕ} : Function.Injective (copyVertex (k := k) (n := n)) := by
  intro a b h
  have he := label_inj (congrArg Fin.val h)
  exact Prod.ext (Fin.ext he.2) he.1

private theorem lift_adj {k n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    {u v : Fin n} (h : (toGraph n bits).Adj u v) (i j : Fin k) :
    (edgeGraph (stride k * n) (expand k (edgesOfBits n bits))).Adj
      (copyVertex (u, i)) (copyVertex (v, j)) := by
  refine ⟨fun e => h.1 (congrArg Prod.fst (copy_inj e)), ?_⟩
  rcases lt_or_gt_of_ne (show u.val ≠ v.val from fun e => h.1 (Fin.ext e)) with huv | hvu
  · exact Or.inl (expand_mem.mpr ⟨i, j, _, _, (mem_edges hb huv v.isLt).mpr h.2, rfl, rfl⟩)
  · exact Or.inr (expand_mem.mpr ⟨j, i, _, _, (mem_edges hb hvu u.isLt).mpr h.symm.2, rfl, rfl⟩)

private theorem of_clique {n t : ℕ} (k : ℕ) {bits : List Bool}
    (hb : bits.length = (pairs n).length) {s : Finset (Fin n)}
    (hs : (toGraph n bits).IsNClique t s) :
    MaximumKPlexFeasible k (stride k * n, expand k (edgesOfBits n bits), k * t) := by
  classical
  let copies (r : Finset (Fin n)) := (r ×ˢ (Finset.univ : Finset (Fin k))).image copyVertex
  have card (r : Finset (Fin n)) : (copies r).card = k * r.card := by
    simp only [copies, Finset.card_image_of_injective _ copy_inj, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, mul_comm]
  refine ⟨copies s, by rw [card, hs.card_eq], ?_⟩
  intro v hv
  obtain ⟨⟨u, i⟩, hu, rfl⟩ := Finset.mem_image.mp hv
  have hu' : u ∈ s := (Finset.mem_product.mp hu).1
  have hcard : (copies s).card - k = (copies (s.erase u)).card := by
    rw [card, card, Finset.card_erase_of_mem hu', Nat.mul_sub, Nat.mul_one]
  rw [hcard]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨⟨a, j⟩, ha, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hne, has⟩ := Finset.mem_erase.mp (Finset.mem_product.mp ha).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, j),
    Finset.mem_product.mpr ⟨has, Finset.mem_univ _⟩, rfl⟩,
    lift_adj hb (hs.isClique hu' has hne.symm) i j⟩

-- Greedily choose vertices, projecting each choice immediately. The bound on the number
-- of non-neighbors persists in every subset, including the current set of candidates.
private theorem greedy {N n k : ℕ} {G : SimpleGraph (Fin N)} {H : SimpleGraph (Fin n)}
    (f : Fin N → Fin n) (hf : ∀ {u v}, G.Adj u v → H.Adj (f u) (f v))
    (hk : 1 ≤ k) {s : Finset (Fin N)} (hs : IsKPlex G k s) (t : ℕ)
    (r : Finset (Fin N)) (hr : r ⊆ s) (ht : k * t ≤ r.card) :
    ∃ a ⊆ r.image f, H.IsNClique t a := by
  classical
  induction t generalizing r with
  | zero => exact ⟨∅, Finset.empty_subset _, SimpleGraph.isNClique_empty.mpr rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ] at ht
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < r.card by omega)
    let p := G.Adj v
    have bound : k * t ≤ (r.filter p).card := by
      have hdeg : s.card - k ≤ (s.filter p).card := hs v (hr hv)
      have hsub := Finset.card_le_card (Finset.filter_subset_filter (fun u => ¬p u) hr)
      have h₁ := Finset.card_filter_add_card_filter_not (s := s) p
      have h₂ := Finset.card_filter_add_card_filter_not (s := r) p
      omega
    obtain ⟨a, ha, hc⟩ := ih _ ((Finset.filter_subset p r).trans hr) bound
    refine ⟨insert (f v) a, Finset.insert_subset (Finset.mem_image_of_mem f hv)
      (ha.trans (Finset.image_mono f (Finset.filter_subset p r))), hc.insert ?_⟩
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (ha hb)
    exact hf (Finset.mem_filter.mp hu).2

private theorem to_clique {n t k : ℕ} (hk : 1 ≤ k) {bits : List Bool}
    (hb : bits.length = (pairs n).length)
    (h : MaximumKPlexFeasible k (stride k * n, expand k (edgesOfBits n bits), k * t)) :
    ∃ s, (toGraph n bits).IsNClique t s := by
  let f (u : Fin (stride k * n)) : Fin n :=
    ⟨u.val / stride k, (Nat.div_lt_iff_lt_mul (stride_pos k)).mpr
      (u.isLt.trans_eq (mul_comm _ _))⟩
  have edge {u v : Fin (stride k * n)} (he : (u.val, v.val) ∈ expand k (edgesOfBits n bits)) :
      (toGraph n bits).Adj (f u) (f v) := by
    obtain ⟨i, j, a, b, hab, ha, hb'⟩ := expand_mem.mp he
    obtain ⟨hlt, hn⟩ := mem_pairs.mp ((edges_sublist n bits).subset hab)
    have hu : (f u).val = a := by simp only [f, ← ha, block_label]
    have hv : (f v).val = b := by simp only [f, ← hb', block_label]
    refine ⟨fun h' => hlt.ne (hu.symm.trans ((congrArg Fin.val h').trans hv)), ?_⟩
    rw [hu, hv]
    exact (mem_edges hb hlt hn).mp hab
  obtain ⟨s, hs, hp⟩ := h
  obtain ⟨a, -, ha⟩ := greedy f (H := toGraph n bits)
    (G := edgeGraph (stride k * n) (expand k (edgesOfBits n bits)))
    (fun h => h.2.elim (fun e => edge e) (fun e => (edge e).symm)) hk hp t s
    (Finset.Subset.refl s) hs.ge
  exact ⟨a, ha⟩

/-! ### Binary serialization by finite-state scans -/

-- Multiplication by a fixed positive number needs just a bounded carry. The low bit
-- of the carry plus the current partial product is the next output bit.
private def mulStep (m : ℕ) (c : Fin (m + 1)) (b : Bool) : Fin (m + 1) × List Bool :=
  let d := c.val + if b then m else 0
  (⟨d / 2, by unfold d; split <;> omega⟩, [decide (d % 2 = 1)])

private def times (m : ℕ) := scan (mulStep m) (fun c => encodeNat c.val) 0

private theorem times_encode {m : ℕ} (hm : 0 < m) (n : ℕ) :
    times m (encodeNat n) = encodeNat (m * n) := by
  suffices aux : ∀ (a : ℕ) (c : Fin (m + 1)),
      scan (mulStep m) (fun i => encodeNat i.val) c (encodeNat a) = encodeNat (m * a + c.val) by
    simpa [times] using aux n 0
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro c
    by_cases ha : a = 0
    · subst a
      simp [TM2Recursive.encodeNat_zero, scan]
    have hpos := Nat.mul_pos hm (Nat.pos_of_ne_zero ha)
    let d := c.val + if decide (a % 2 = 1) then m else 0
    have he : m * a + c.val = 2 * (m * (a / 2)) + d := by
      have e := congrArg (m * ·) (Nat.mod_add_div a 2)
      rw [Nat.mul_add, mul_left_comm m 2] at e
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [d, h] at * <;> omega
    rw [TM2Recursive.encodeNat_eq_cons ha, TM2Recursive.encodeNat_eq_cons (show m * a + c.val ≠ 0
      by omega), scan, ih _ (Nat.div_lt_self (by omega) (by decide))]
    change decide (d % 2 = 1) :: encodeNat (m * (a / 2) + d / 2) = _
    rw [he, show (2 * (m * (a / 2)) + d) % 2 = d % 2 by omega,
      show (2 * (m * (a / 2)) + d) / 2 = m * (a / 2) + d / 2 by omega]

private def tag {k : ℕ} (i : Fin k) := encodeNat (2 ^ k + i.val)

private theorem encode_label {k : ℕ} (i : Fin k) (v : ℕ) :
    encodeNat (label i v) = tag i ++ encodeNat v := by
  have len : (tag i).length = k + 1 := by
    rw [tag, BinaryNatEncoding.length_encodeNat]
    exact le_antisymm (Nat.size_le.mpr (tag_lt i)) (Nat.lt_size.mpr (Nat.le_add_right _ _))
  have last : (tag i ++ encodeNat v).getLast? ≠ some false := by
    rw [List.getLast?_append]
    have h := EmitSS.encodeNat_getLast v
    cases he : (encodeNat v).getLast? with
    | none => exact EmitSS.encodeNat_getLast _
    | some b => rw [he] at h; exact h
  have e := EmitSS.encodeNat_bitsVal _ last
  rw [EmitSS.bitsVal_append, len, tag, TM2Recursive.bitsVal_encodeNat,
    TM2Recursive.bitsVal_encodeNat, add_comm] at e
  exact e

-- Inside each edge frame, write the first tag at the start and the second immediately
-- after the first number's terminator. States 1 and 2 read a bit and a marker respectively.
private def edgeStep (x y : List Bool) : Fin 4 → Bool → Fin 4 × List Bool
  | 0, b => (if b then 1 else 3,
      x.flatMap (fun a => [true, a]) ++ (if b then [true] else false :: y))
  | 1, b => (2, [b])
  | 2, b => if b then (1, [true]) else (3, false :: y)
  | 3, b => (3, [b])

private theorem edgeStep_eq (x y a b : List Bool) :
    scan (edgeStep x y) (fun _ => []) 0 (delimit a ++ b) = delimit (x ++ a) ++ (y ++ b) := by
  have tail : scan (edgeStep x y) (fun _ => []) 3 b = b := by
    induction b <;> simp_all [scan, edgeStep]
  have rest : ∀ s, scan (edgeStep x y) (fun _ => []) 2 (delimit s ++ b) =
      delimit s ++ (y ++ b) := by
    intro s
    induction s <;> simp_all [delimit, scan, edgeStep]
  rw [delimit_append]
  cases a <;> simp [delimit, scan, edgeStep, tail, rest, List.append_assoc]

private def expandBits {k : ℕ} : List (Fin k × Fin k) → List Bool → List Bool
  | [], _ => []
  | (i, j) :: ps, x => frameMap (edgeStep (tag i) (tag j)) (fun _ => []) 0 x ++ expandBits ps x

private theorem polyExpand {k : ℕ} (ps : List (Fin k × Fin k)) : IsPolyTime (expandBits ps) := by
  induction ps with
  | nil =>
    have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => []) () =
        expandBits (k := k) [] := by
      funext x
      induction x <;> simp_all [scan, expandBits]
    exact h ▸ polyScan _ _ _
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    exact polyAppend (polyFrameMap (edgeStep (tag i) (tag j)) (fun _ => []) 0) ih

private theorem expandBits_eq {k : ℕ} (ps : List (Fin k × Fin k)) (es : List (ℕ × ℕ)) :
    expandBits ps (bitEncode es) = bitEncode ((ps ×ˢ es).map liftEdge) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    have step (e : ℕ × ℕ) : scan (edgeStep (tag i) (tag j)) (fun _ => []) 0 (bitEncode e) =
        bitEncode (liftEdge ((i, j), e)) := by
      change scan _ _ _ (delimit (encodeNat e.1) ++ encodeNat e.2) =
        delimit (encodeNat (label i e.1)) ++ encodeNat (label j e.2)
      rw [edgeStep_eq, encode_label, encode_label]
    rw [expandBits, ih, List.product_cons, List.map_append]
    have frames (l : List (ℕ × ℕ)) : bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl
    rw [frames es, frameMap_frames, frames ((ps ×ˢ es).map liftEdge), frames (_ ++ _)]
    simp [List.map_map, Function.comp_def, step]

/-! ### Assemble the fields and prove correctness -/

-- For a zero clique target, prefix both numbers by one low bit. The resulting target is
-- one and there is always a vertex, even when the original graph is empty.
private def zeroBit := scan (fun (_ : Bool) (_ : Bool) => (true, ([] : List Bool)))
  (fun seen => if seen then [] else [true]) false

private theorem zeroBit_pos {t : ℕ} (ht : 0 < t) : zeroBit (encodeNat t) = [] := by
  have seen (x : List Bool) : scan (fun (_ : Bool) (_ : Bool) => (true, ([] : List Bool)))
      (fun seen => if seen then [] else [true]) true x = [] := by
    induction x <;> simp_all [scan]
  rw [zeroBit, TM2Recursive.encodeNat_eq_cons ht.ne', scan, seen]
  rfl

private def convertFields (k : ℕ) (x : List Bool) : List Bool :=
  let r := field false true x
  let t := field true false (field false true r)
  delimit (zeroBit t ++ times (stride k) (field true false x)) ++
    (delimit (expandBits (List.finRange k ×ˢ List.finRange k) (field true false r)) ++
      (zeroBit t ++ times k t))

private theorem polyConvert (k : ℕ) : IsPolyTime (convertFields k) := by
  have ht := ((polyField false true).comp (polyField false true)).comp (polyField true false)
  have hz := ht.comp (show IsPolyTime zeroBit from polyScan _ _ _)
  have hm (m : ℕ) : IsPolyTime (times m) := polyScan _ _ _
  exact polyAppend ((polyAppend hz ((polyField true false).comp (hm (stride k)))).comp polyDelimit)
    (polyAppend ((((polyField false true).comp (polyField true false)).comp
      (polyExpand (List.finRange k ×ˢ List.finRange k))).comp polyDelimit)
      (polyAppend hz (ht.comp (hm k))))

private theorem convert_eq {k : ℕ} (hk : 1 ≤ k) (n t m : ℕ) (es : List (ℕ × ℕ)) :
    convertFields k (bitEncode (n, es, t, m)) = bitEncode
      (if t = 0 then 2 * (stride k * n) + 1 else stride k * n, expand k es,
        if t = 0 then 1 else k * t) := by
  change convertFields k (delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat t) ++ encodeNat m))) = _
  simp only [convertFields, field_delimit, ite_true, Bool.false_eq_true, ite_false,
    List.nil_append, List.append_nil, times_encode (stride_pos k), times_encode hk, expandBits_eq]
  have tuple (a b : ℕ) (E : List (ℕ × ℕ)) : bitEncode (a, E, b) =
      delimit (encodeNat a) ++ (delimit (bitEncode E) ++ encodeNat b) := rfl
  rw [tuple]
  by_cases h : t = 0
  · subst t
    rw [mul_zero, ite_eq_left rfl, ite_eq_left rfl, Emit3.encodeNat_bit1,
      show encodeNat 1 = true :: encodeNat 0 from Emit3.encodeNat_bit1 0,
      TM2Recursive.encodeNat_zero]
    rfl
  · rw [zeroBit_pos (Nat.pos_of_ne_zero h), ite_eq_right h, ite_eq_right h]
    rfl

private theorem correct {k : ℕ} (hk : 1 ≤ k) (t n : ℕ) (bits : List Bool)
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG t n bits) =
      maximumKPlexDec k (convertFields k (cliqueToDensest (encodeKG t n bits))) := by
  classical
  have hd : decodeKG (encodeKG t n bits) = some (t, n, bits) := decodeKG_eq_some_iff.mpr rfl
  rw [cliqueToDensest, hd]
  simp only [hb, ite_true, convert_eq hk, maximumKPlexDec, bitDecode_bitEncode]
  apply Bool.eq_iff_iff.mpr
  change kgDec _ _ = true ↔ decide _ = true
  rw [kgDec_encodeKG_eq_true, and_iff_right hb, decide_eq_true_eq]
  by_cases ht : t = 0
  · subst t
    rw [ite_eq_left rfl, ite_eq_left rfl]
    refine iff_of_true ⟨∅, SimpleGraph.isNClique_empty.mpr rfl⟩
      ⟨expand_good bits (by omega) (by decide), ?_⟩
    refine ⟨{⟨0, by dsimp; omega⟩}, Finset.card_singleton _, ?_⟩
    intro v _
    rw [Finset.card_singleton, Nat.sub_eq_zero_of_le hk]
    exact Nat.zero_le _
  · rw [ite_eq_right ht, ite_eq_right ht, and_iff_right
      (expand_good bits le_rfl (Nat.mul_pos hk (Nat.pos_of_ne_zero ht)))]
    exact ⟨fun ⟨_, hs⟩ => of_clique k hb hs, to_clique hk hb⟩

/-- **SAT reduces to MAXIMUM K-PLEX for every fixed positive integer `k`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Balasundaram, Butenko and Hicks (2011), Theorem 2. -/
public theorem satDec_polyManyOneRed_maximumKPlex (k : ℕ) (hk : 1 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (maximumKPlexDec k) := by
  have h := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  refine ⟨_, (isPolyTime_reduceClique.comp h).comp (polyConvert k), ?_⟩
  intro x
  rw [satDec_eq_cliqueDec_reduceClique]
  simp only [Function.comp_apply, reduceClique]
  split
  · exact correct hk _ _ _ (by simp [cliqueBits])
  · exact correct hk 1 0 [] rfl

end MetaMathlibExt.Complexity.NPComplete.MaximumKPlex
