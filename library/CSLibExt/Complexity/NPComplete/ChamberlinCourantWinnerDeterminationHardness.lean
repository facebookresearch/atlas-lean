/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceHardness
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.Card

/-!
# SAT reduces to Chamberlin–Courant winner determination

Use exact-size vertex cover. In each of `s` copies of the edge list, a voter ranks the
two endpoints first, then a block of `B` filler candidates, where `B` is the total number
of voters. Blocks are disjoint between copies but shared by all edges of a copy. Since
`s` is the input length and the committee size is smaller, some entire copy has no filler
on the committee. Every edge of that copy must be covered.

The reduction here is independent. Credits inherited from the statement for the underlying
NP-hardness result: Lu and Boutilier (2011), Theorem 8 (not read; unverified), and
Betzler, Slinko, and Uhlmann (2013), Theorem 2 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination

open BitstringEncoding ComplexityTheory Finset
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect

private def block (s B i : ℕ) : List ℕ :=
  (List.range B).map fun j => s + i * B + j

private def vote (s B i : ℕ) (e : ℕ × ℕ) : List ℕ :=
  let top := e.1 :: e.2 :: block s B i
  top ++ (List.range (s + s * B)).filter fun a => !(decide (a ∈ top))

private def votes (s B : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  es.flatMap fun e => (List.range s).map fun i => vote s B i e

private lemma mem_block {s B i a : ℕ} (ha : a ∈ block s B i) :
    s + i * B ≤ a ∧ a < s + (i + 1) * B := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_range] at hj
  rw [Nat.succ_mul]
  omega

-- Each candidate can spoil at most one copy, irrespective of the number of edges.
private lemma untouched {s B : ℕ} (W : Finset (Fin (s + s * B))) (hw : W.card < s) :
    ∃ i < s, ∀ c ∈ W, c.val ∉ block s B i := by
  by_contra! h
  have hex : ∀ i : Fin s, ∃ c ∈ W, c.val ∈ block s B i.val := fun i => h i i.isLt
  choose f hf hg using hex
  have hlt (i j : Fin s) (hij : i < j) : (f i).val < (f j).val := by
    have hm := Nat.mul_le_mul_right B (show i.val + 1 ≤ j.val from hij)
    have hi := (mem_block (hg i)).2
    have hj := (mem_block (hg j)).1
    omega
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hlt i j h).ne (congrArg Fin.val he))
    · exact h
    · exact False.elim ((hlt j i h).ne (congrArg Fin.val he.symm))
  have hcard : (univ : Finset (Fin s)).card ≤ W.card :=
    card_le_card_of_injOn f (fun i _ => hf i) hinj.injOn
  simp only [card_univ, Fintype.card_fin] at hcard
  exact hw.not_ge hcard

private lemma endpoint_of_rank {s B i a : ℕ} {e : ℕ × ℕ}
    (ha : a ∉ block s B i) (hr : (vote s B i e).idxOf a ≤ B) : a = e.1 ∨ a = e.2 := by
  by_contra! hn
  have h : a ∉ e.1 :: e.2 :: block s B i := by simp [hn.1, hn.2, ha]
  unfold vote at hr
  rw [List.idxOf_append_of_notMem h] at hr
  simp only [List.length_cons, block, List.length_map, List.length_range] at hr
  omega

private lemma vote_mem {s B i : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (he : e ∈ es) (hi : i < s) : vote s B i e ∈ votes s B es :=
  List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

private lemma vote_cases {s B : ℕ} {es : List (ℕ × ℕ)} {v : List ℕ}
    (hv : v ∈ votes s B es) : ∃ e ∈ es, ∃ i < s, vote s B i e = v := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨e, he, i, List.mem_range.mp hi, rfl⟩

private lemma votes_length (s B : ℕ) (es : List (ℕ × ℕ)) :
    (votes s B es).length = es.length * s := by
  induction es with
  | nil => simp [votes]
  | cons e es ih =>
    unfold votes at *
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private lemma vote_perm {s i : ℕ} {e : ℕ × ℕ} (B : ℕ) (hi : i < s) (he : e.1 < e.2)
    (hs : e.2 < s) : (vote s B i e).Perm (List.range (s + s * B)) := by
  let top := e.1 :: e.2 :: block s B i
  have hn : (block s B i).Nodup :=
    List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  have hb (a : ℕ) (h : a ∈ block s B i) : s ≤ a ∧ a < s + s * B := by
    have hmul := Nat.mul_le_mul_right B (show i + 1 ≤ s from hi)
    have := mem_block h
    omega
  have ht : top.Nodup := by
    refine List.Nodup.cons ?_ (List.Nodup.cons (fun h => hs.not_ge (hb _ h).1) hn)
    simp only [List.mem_cons, not_or]
    exact ⟨he.ne, fun h => (he.trans hs).not_ge (hb _ h).1⟩
  have hsub (a : ℕ) (h : a ∈ top) : a < s + s * B := by
    rcases List.mem_cons.mp h with rfl | h
    · omega
    rcases List.mem_cons.mp h with rfl | h
    · omega
    exact (hb _ h).2
  change (top ++ (List.range (s + s * B)).filter fun a => !(decide (a ∈ top))).Perm _
  refine (List.perm_ext_iff_of_nodup (ht.append (List.nodup_range.filter _) ?_)
    List.nodup_range).mpr ?_
  · exact List.disjoint_left.mpr fun a ha h => by simpa [ha] using (List.mem_filter.mp h).2
  · intro a
    by_cases h : a ∈ top
    · simp [h, hsub a h]
    · simp [h]

private def election (s k : ℕ) (es : List (ℕ × ℕ)) : ChamberlinCourantWinnerDeterminationInstance :=
  let B := es.length * s
  (s + s * B, votes s B es, k, B)

private lemma from_cover {s k n : ℕ} {bits : List Bool} (hn : n ≤ s)
    (hb : bits.length = (pairs n).length) (S : Finset (Fin n)) (hk : S.card = k)
    (hc : (toGraph n bits).IsVertexCover (S : Set (Fin n))) :
    ChamberlinCourantWinnerDeterminationFeasible (election s k (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  let B := es.length * s
  let emb := Fin.castLEEmb (show n ≤ s + s * B by omega)
  let W := S.map emb
  have hrep (v : List ℕ) (hv : v ∈ votes s B es) : ∃ c ∈ W, v.idxOf c.val ≤ 1 := by
    obtain ⟨e, he, i, _, rfl⟩ := vote_cases hv
    obtain ⟨hlt, hr⟩ := edge_increasing he
    let u : Fin n := ⟨e.1, hlt.trans hr⟩
    let w : Fin n := ⟨e.2, hr⟩
    have hadj : (toGraph n bits).Adj u w :=
      ⟨fun h => hlt.ne (congrArg Fin.val h), (mem_edges hb hlt hr).mp he⟩
    rcases hc hadj with hu | hw
    · refine ⟨emb u, mem_map_of_mem emb hu, ?_⟩
      change (vote s B i e).idxOf e.1 ≤ 1
      simp [vote]
    · refine ⟨emb w, mem_map_of_mem emb hw, ?_⟩
      change (vote s B i e).idxOf e.2 ≤ 1
      simp [vote, hlt.ne]
  choose r hr hcost using fun j : Fin (votes s B es).length =>
    hrep _ ((votes s B es).get_mem j)
  refine ⟨W, (card_map emb).trans hk, r, hr, ?_⟩
  have hsum := sum_le_card_nsmul univ
    (fun j : Fin (votes s B es).length => ((votes s B es).get j).idxOf (r j).val) 1
    (fun j _ => hcost j)
  simp only [card_univ, Fintype.card_fin, smul_eq_mul, mul_one, votes_length] at hsum
  exact hsum

private lemma to_cover {s k n : ℕ} {bits : List Bool} (hs : k < s) (hk : k ≤ n)
    (hb : bits.length = (pairs n).length)
    (h : ChamberlinCourantWinnerDeterminationFeasible (election s k (edgesOfBits n bits))) :
    ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover (S : Set (Fin n)) := by
  let es := edgesOfBits n bits
  let B := es.length * s
  let vs := votes s B es
  obtain ⟨W, hsize, r, hr, htotal⟩ := h
  change W.card = k at hsize
  change (∑ j : Fin vs.length, (vs.get j).idxOf (r j).val) ≤ B at htotal
  obtain ⟨i, hi, hfree⟩ := untouched (s := s) (B := B) W (hsize.trans_lt hs)
  -- The edge-list criterion discards nonvertices and pads up to the exact size.
  apply (TriangleQueryResilience.vertexCover_iff hb hk).mpr
  refine ⟨W.image Fin.val, card_image_le.trans_eq hsize, ?_⟩
  intro e he
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (vote_mem (B := B) he hi)
  have hcost : (vs.get j).idxOf (r j).val ≤ B :=
    (single_le_sum (f := fun l : Fin vs.length => (vs.get l).idxOf (r l).val)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans htotal
  change vs.get j = vote s B i e at hj
  rw [hj] at hcost
  rcases endpoint_of_rank (hfree _ (hr j)) hcost with h | h
  · exact Or.inl (mem_image.mpr ⟨r j, hr j, h⟩)
  · exact Or.inr (mem_image.mpr ⟨r j, hr j, h⟩)

/-! ### Typed conversion and the bit cost -/

-- Keep the original string as a length bound alongside the four fields of the
-- existing graph parser. The last field, the density threshold, is unused.
private abbrev Input := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

private def convert (p : Input) : ChamberlinCourantWinnerDeterminationInstance :=
  let k := p.2.2.2.1
  let es := p.2.2.1
  if p.2.1 < k then (0, [], 0, 0)
  else if k = 0 ∧ es = [] then (1, [], 1, 0)
  else election p.1.length k es

private lemma convert_correct {s : List Bool} {n k q : ℕ} {bits : List Bool}
    (hn : n < s.length) (hb : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bits) = chamberlinCourantWinnerDeterminationDec
      (bitEncode (convert (s, n, edgesOfBits n bits, k, q))) := by
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [chamberlinCourantWinnerDeterminationDec, bitDecode_bitEncode, decide_eq_true_eq,
    convert]
  split_ifs with hk hzero
  · refine iff_of_false ?_ (by simp [WellFormed])
    rintro ⟨S, hs, _⟩
    exact hk.not_ge (hs ▸ (show S.card ≤ n by simpa using S.card_le_univ))
  · -- The empty cover of an edgeless graph is legal, but committees must be nonempty.
    obtain ⟨rfl, he⟩ := hzero
    refine iff_of_true ((TriangleQueryResilience.vertexCover_iff hb (Nat.zero_le n)).mpr ?_) ?_
    · exact ⟨∅, by simp, by simp [he]⟩
    · exact ⟨by simp [WellFormed], {0}, by simp, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  · have hkn := le_of_not_gt hk
    constructor
    · rintro ⟨S, hs, hc⟩
      have hpos : 0 < k := by
        by_contra! hz
        apply hzero
        refine ⟨by omega, List.eq_nil_iff_forall_not_mem.mpr ?_⟩
        intro e he
        obtain ⟨hlt, hlt'⟩ := edge_increasing he
        have hadj : (toGraph n bits).Adj ⟨e.1, hlt.trans hlt'⟩ ⟨e.2, hlt'⟩ :=
          ⟨fun h => hlt.ne (congrArg Fin.val h), (mem_edges hb hlt hlt').mp he⟩
        have hS := card_eq_zero.mp (show S.card = 0 by omega)
        simpa [hS] using hc hadj
      refine ⟨⟨?_, hpos, hkn.trans (hn.le.trans (Nat.le_add_right _ _))⟩,
        from_cover hn.le hb S hs hc⟩
      intro v hv
      obtain ⟨e, he, i, hi, rfl⟩ := vote_cases hv
      have hm := edge_increasing he
      exact vote_perm _ hi hm.1 (hm.2.trans hn)
    · exact fun h => to_cover (hkn.trans_lt hn) hkn hb h.2

-- The binary fields n and k need not be polynomially bounded on arbitrary typed
-- inputs. Only the lengths of the original string and the edge list drive loops.
private theorem poly_convert : PolyRaw convert := by
  have hs : PolyRaw (fun p : Input => p.1.length) := by fun_prop
  have hB : PolyRaw (fun p : Input => p.2.2.1.length * p.1.length) := by fun_prop
  have sizes (p : Input) : p.1.length ≤ (bitEncode p).length ∧
      p.2.2.1.length ≤ (bitEncode p).length :=
    ⟨(PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le p),
     (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le p.2.2).trans
       ((PolyRaw.length_encode_snd_le p.2).trans (PolyRaw.length_encode_snd_le p)))⟩
  have hslots := hB.range (Polynomial.X * Polynomial.X) (by
    intro p
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul (sizes p).2 (sizes p).1)
  have hnames := (hs.natAdd (hs.natMul hB)).range
    (Polynomial.X + Polynomial.X * (Polynomial.X * Polynomial.X)) (by
      intro p
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      obtain ⟨hu, hv⟩ := sizes p
      exact Nat.add_le_add hu (Nat.mul_le_mul hu (Nat.mul_le_mul hv hu)))
  have htable : PolyRaw (fun p : Input =>
      votes p.1.length (p.2.2.1.length * p.1.length) p.2.2.1) := by
    let table := fun (p : Input) (slots names : List ℕ) => p.2.2.1.flatMap fun e =>
      (List.range p.1.length).map fun i =>
        let top := e.1 :: e.2 :: slots.map fun j =>
          p.1.length + i * (p.2.2.1.length * p.1.length) + j
        top ++ names.filter fun a => !(decide (a ∈ top))
    have ht : PolyRaw (fun z : Input × List ℕ × List ℕ => table z.1 z.2.1 z.2.2) := by
      unfold table
      fun_prop
    exact (PolyRaw.id.pair (hslots.pair hnames)).comp ht
  have hk : PolyRaw (fun p : Input => p.2.2.2.1) := by fun_prop
  have hbad : PolyRaw (fun p : Input => decide (p.2.1 < p.2.2.2.1)) := by fun_prop
  have hzero : PolyRaw (fun p : Input => decide (p.2.2.2.1 = 0 ∧ p.2.2.1 = [])) :=
    PolyRaw.decide_and (PolyRaw.decide_eq hk (PolyRaw.const 0))
      (PolyRaw.decide_eq (by fun_prop) (PolyRaw.const []))
  exact PolyRaw.ite_comp hbad (PolyRaw.const (0, [], 0, 0))
    (PolyRaw.ite_comp hzero (PolyRaw.const (1, [], 1, 0))
      ((hs.natAdd (hs.natMul hB)).pair (htable.pair (hk.pair hB))))

/-! ### Reduction on arbitrary strings -/

private theorem from_vertexCover : Cslib.Complexity.PolyManyOneRed vertexCoverDec
    chamberlinCourantWinnerDeterminationDec := by
  obtain ⟨f, hf, he⟩ := poly_convert
  let parse := fun x : List Bool => delimit (bitEncode x) ++ cliqueToDensest x
  have ht := CliqueReduction.isPolyTime_cliqueToDensest
  have hp : IsPolyTime parse :=
    FrameLoop.polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode ht
  -- The raw witness is specified only on encodings. Do not use its result when the
  -- graph parser rejects an invalid header or a wrong number of adjacency bits.
  let reduce := fun x => if (cliqueToDensest x).isEmpty then [] else f (parse x)
  refine ⟨reduce, FrameLoop.polyIte (ht.comp FrameLoop.polyIsEmpty)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) (hp.comp hf), fun x => ?_⟩
  have reject (h : cliqueToDensest x = []) :
      chamberlinCourantWinnerDeterminationDec (reduce x) = false := by
    rw [show reduce x = [] by simp [reduce, h]]
    rfl
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · have hparse : parse (encodeKG k n bits) =
        bitEncode (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2) := by
      simp only [parse, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte, PolyRaw.encode_pair]
    have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
      simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte, PolyRaw.encode_pair]
      cases bitEncode n <;> rfl
    simp only [reduce, hne, Bool.false_eq_true, ↓reduceIte, hparse, he]
    exact convert_correct (by simp [encodeKG]; omega) hb
  · rw [reject (by simp [cliqueToDensest, hb])]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to CHAMBERLIN-COURANT WINNER DETERMINATION (Borda misrepresentation).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lu and Boutilier (2011), Theorem 8; Betzler, Slinko, and
Uhlmann (2013), Theorem 2. -/
public theorem satDec_polyManyOneRed_chamberlinCourantWinnerDetermination :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chamberlinCourantWinnerDeterminationDec :=
  satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans from_vertexCover))

end MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination
