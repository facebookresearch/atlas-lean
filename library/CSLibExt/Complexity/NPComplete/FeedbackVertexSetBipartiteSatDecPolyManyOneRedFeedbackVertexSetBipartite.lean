/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Preimage

/-!
# SAT reduces to bipartite feedback vertex set

`satDec_polyManyOneRed_feedbackVertexSetBipartite` replaces each edge of a vertex cover
instance by two paths of length two. Their internal vertices encode the ordered endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite

section Helpers

open FeedbackVertexSet BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan FrameMap
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ

private def size (n : ℕ) := n + 2 * (n * n)
private def mid (n : ℕ) (e : Edge) := n + 2 * (e.1 * n + e.2)
private def square (n : ℕ) (e : Edge) : List Edge :=
  let a := mid n e
  [(e.1, a), (e.2, a), (e.1, a + 1), (e.2, a + 1)]

private abbrev build (n : ℕ) (es : List Edge) (k : ℕ) : FeedbackVertexSetInstance :=
  (size n, es.flatMap (square n), k)

private def readNat (x : Bits) := decodeNat (firstFrame x)
private def readEdge (x : Bits) : Edge := (readNat x, decodeNat (afterFrame x))
private def table (x : Bits) := firstFrame (afterFrame x)
private def emit (j x : Bits) :=
  bitEncode (square (readNat x) (readEdge (frameAt (encodeNat j.length) (table x))))

private def convertGraph (x : Bits) : Bits :=
  if x.isEmpty then [] else
  let k := readNat (afterFrame (afterFrame x))
  if decide (readNat x < k) then [] else
    delimit (encodeNat (size (readNat x))) ++
      (delimit ((List.range (frameMarks (table x)).length).flatMap fun i =>
        emit (List.replicate i false) x) ++ encodeNat k)

private abbrev Fast (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem Fast.add {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast fun x => f x + g x := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem Fast.mul {f g : Bits → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast fun x => f x * g x := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem fastDecode {f : Bits → Bits} (hf : IsPolyTime f) :
    Fast fun x => decodeNat (f x) := by
  have h := polyEncodeAdd hf
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (encodeNat 0))
  simpa only [decode_encodeNat, Nat.add_zero] using h

private theorem fastConst (n : ℕ) : Fast fun _ => n :=
  MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _

private theorem polyEmit : IsPolyTime fun s => emit (firstFrame s) (afterFrame s) := by
  have hj : Fast fun s => (firstFrame s).length := by
    have h := (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
    have cut (x : Bits) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
    simpa only [Function.comp_def, cut] using h
  have he := polyFrameAt hj (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
  have hu := fastDecode (he.comp polyFirstFrame)
  have hv := fastDecode (he.comp polyAfterFrame)
  have hn := fastDecode (polyAfterFrame.comp polyFirstFrame)
  have ha := hn.add ((fastConst 2).mul ((hu.mul hn).add hv))
  have hb := ha.add (fastConst 1)
  exact polyAppend ((polyPack hu ha).comp polyDelimit)
    (polyAppend ((polyPack hv ha).comp polyDelimit)
      (polyAppend ((polyPack hu hb).comp polyDelimit)
        (polyAppend ((polyPack hv hb).comp polyDelimit)
          (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []))))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hid : IsPolyTime (fun x : Bits => x) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  have ht : IsPolyTime table := polyAfterFrame.comp polyFirstFrame
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have h := polyTabulate (ht.comp hm) hid (f := emit) polyEmit
  have hn := fastDecode polyFirstFrame
  have hk := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  refine polyIte polyIsEmpty (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) ?_
  exact polyIte (polyNatLt polyFirstFrame hk)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])
    (polyPack (hn.add ((fastConst 2).mul (hn.mul hn))) (polyPack h (fastDecode hk)))

private theorem encodeSquares (n : ℕ) (es : List Edge) :
    bitEncode (es.flatMap (square n)) = es.flatMap (fun e => bitEncode (square n e)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    change (((square n e ++ es.flatMap (square n)).map bitEncode).map delimit).flatten = _
    rw [List.map_append, List.map_append, List.flatten_append]
    rfl

private theorem convert_eq (n k : ℕ) (es : List Edge) :
    convertGraph (bitEncode (n, es, k, k.choose 2)) =
      if k ≤ n then bitEncode (build n es k) else [] := by
  let x := bitEncode (n, es, k, k.choose 2)
  have ht : table x = ((es.map bitEncode).map delimit).flatten := by
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
    rfl
  have hn : readNat x = n := by
    change decodeNat (firstFrame (delimit (encodeNat n) ++ bitEncode (es, k, k.choose 2))) = _
    rw [firstFrame_delimit, decode_encodeNat]
  have hk : readNat (afterFrame (afterFrame x)) = k := by
    change readNat (afterFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2)))))) = _
    rw [afterFrame_delimit, afterFrame_delimit, readNat, firstFrame_delimit, decode_encodeNat]
  have hm : (List.range es.length).map (fun i => readEdge
      (frameAt (encodeNat (List.replicate i false).length) (table x))) = es := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.length_replicate, ht, frameAt,
      undelimitBlocks_flatten_delimit, decode_encodeNat, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    change readEdge (delimit (encodeNat es[i].1) ++ encodeNat es[i].2) = _
    simp [readEdge, readNat]
  change convertGraph x = _
  have hx : x.isEmpty = false := by
    change (delimit (encodeNat n) ++ bitEncode (es, k, k.choose 2)).isEmpty = false
    cases encodeNat n <;> rfl
  simp only [convertGraph, hx, Bool.false_eq_true, ite_false, hn, hk,
    decide_eq_true_eq, ht, frameMarks_frames, List.length_map,
    List.length_replicate]
  by_cases h : k ≤ n
  · rw [ite_eq_right (by omega), ite_eq_left h]
    have he : (List.range es.length).flatMap (fun i => emit (List.replicate i false) x) =
        bitEncode (es.flatMap (square n)) := by
      rw [encodeSquares]
      conv_rhs => rhs; rw [← hm]
      simp only [List.flatMap_map, emit, hn]
    rw [he]
    rfl
  · rw [ite_eq_left (by omega), ite_eq_right h]

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private def Valid (n : ℕ) (es : List Edge) :=
  ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

private def source (n z : ℕ) : Edge := ((z - n) / 2 / n, (z - n) / 2 % n)

private theorem recover {e : Edge} {z : ℕ} (h : e.2 < n)
    (hz : z = mid n e ∨ z = mid n e + 1) : source n z = e := by
  have he : (z - n) / 2 = e.1 * n + e.2 := by unfold mid at hz; omega
  rw [source, he, Nat.mul_comm e.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem bounds {e : Edge} (h : e.1 < e.2 ∧ e.2 < n) :
    n ≤ mid n e ∧ mid n e + 1 < size n := by
  have lt := Nat.mul_le_mul_right n (show e.1 + 1 ≤ n by omega)
  rw [Nat.succ_mul] at lt
  unfold size mid
  omega

private theorem incidence {e : Edge} {x z : ℕ} :
    (x, z) ∈ square n e ↔
      (x = e.1 ∨ x = e.2) ∧ (z = mid n e ∨ z = mid n e + 1) := by
  simp only [square, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
  tauto

private theorem sides (hv : Valid n es) {x z : ℕ}
    (h : (x, z) ∈ es.flatMap (square n)) :
    x < n ∧ n ≤ z ∧ z < size n := by
  obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp h
  have := hv e he
  have := bounds (hv e he)
  rw [incidence] at hp
  omega

private theorem formed (hv : Valid n es) (hd : es.Nodup) :
    WellFormed (build n es k) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (es.flatMap (square n)).Nodup
    rw [List.nodup_flatMap]
    refine ⟨?_, List.Pairwise.imp_of_mem ?_ hd⟩
    · intro e he
      have h := (hv e he).1.ne
      simp [square, h, Ne.symm h]
    · intro e f he hf hne
      apply List.disjoint_left.mpr
      rintro ⟨x, z⟩ hx hy
      exact hne ((recover (hv e he).2 (incidence.mp hx).2).symm.trans
        (recover (hv f hf).2 (incidence.mp hy).2))
  · rintro ⟨x, z⟩ h
    have hs := sides hv h
    change x < size n ∧ z < size n ∧ x ≠ z ∧ (z, x) ∉ es.flatMap (square n)
    refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
    have := sides hv h'
    omega
  · refine ⟨SimpleGraph.Coloring.mk (fun i => if i.val < n then 0 else 1) ?_⟩
    intro i j h
    rcases h.2 with h | h
    · have hs := sides hv h
      rw [ite_eq_left hs.1, ite_eq_right (Nat.not_lt.mpr hs.2.1)]
      decide
    · have hs := sides hv h
      rw [ite_eq_left hs.1, ite_eq_right (Nat.not_lt.mpr hs.2.1)]
      decide

private def Covers (es : List Edge) (s : Finset ℕ) :=
  ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s

-- In the remaining graph every auxiliary vertex has at most one neighbor.
private theorem forest (hv : Valid n es) (s : Finset ℕ) (hs : s.card ≤ k)
    (hc : Covers es s) : FeedbackVertexSetFeasible (build n es k) := by
  let d := s.preimage (Fin.val : Fin (size n) → ℕ) Fin.val_injective.injOn
  refine ⟨d, ?_, ?_⟩
  · unfold d
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans hs
  let V := (↑dᶜ : Set (Fin (size n)))
  let G := (edgeGraph (size n) (es.flatMap (square n))).induce V
  let val (v : V) := v.val.val
  have leaf (u v : V) (hu : n ≤ val u) (h : G.Adj u v) :
      val v = (if (source n (val u)).1 ∈ s then (source n (val u)).2
        else (source n (val u)).1) := by
    have hm : (val v, val u) ∈ es.flatMap (square n) :=
      h.2.resolve_left (fun h' => (sides hv h').1.not_ge hu)
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hm
    obtain ⟨hx, hz⟩ := incidence.mp hp
    rw [recover (hv e he).2 hz]
    have out : val v ∉ s := fun h' => Finset.mem_compl.mp v.property
      (Finset.mem_preimage.mpr h')
    have := hc e he
    split <;> grind
  have impossible (u : V) (hu : n ≤ val u) (p : G.Walk u u) (hp : p.IsCycle) : False :=
    hp.snd_ne_penultimate (Subtype.ext (Fin.ext
      ((leaf u _ hu (p.adj_snd hp.not_nil)).trans
        (leaf u _ hu (p.adj_penultimate hp.not_nil).symm).symm)))
  change G.IsAcyclic
  intro u p hp
  by_cases hu : n ≤ val u
  · exact impossible u hu p hp
  have h := p.adj_snd hp.not_nil
  have ht : p.snd ∈ p.support := p.getVert_mem_support _
  exact impossible p.snd (sides hv (h.2.resolve_right (fun h' => hu (sides hv h').2.1))).2.1
    _ (hp.rotate ht)

private theorem noSquare {V : Type} {G : SimpleGraph V} (hg : G.IsAcyclic)
    {u v a b : V} (huv : u ≠ v) (hab : a ≠ b)
    (hua : G.Adj u a) (hva : G.Adj v a) (hub : G.Adj u b) (hvb : G.Adj v b) : False := by
  let p : G.Walk u u := .cons hua (.cons hva.symm (.cons hvb (.cons hub.symm .nil)))
  apply hg p
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [p]⟩
  rw [SimpleGraph.Walk.isPath_def]
  change [a, v, b, u].Nodup
  simp [hva.ne.symm, hab, hua.ne.symm, hvb.ne, huv.symm, hub.ne.symm]

private def charge (n x : ℕ) := if x < n then x else (source n x).1

private theorem extract (hv : Valid n es) (hf : FeedbackVertexSetFeasible (build n es k)) :
    ∃ s : Finset ℕ, s.card ≤ k ∧ Covers es s := by
  obtain ⟨d, hd, hg⟩ := hf
  let s := d.image (fun v => charge n v.val)
  refine ⟨s, Finset.card_image_le.trans hd, ?_⟩
  intro e he
  by_contra! h
  obtain ⟨hlt, hn⟩ := hv e he
  obtain ⟨hl, hr⟩ := bounds ⟨hlt, hn⟩
  let V := (↑dᶜ : Set (Fin (size n)))
  let keep (x : ℕ) (hx : x < size n) (ho : charge n x ∉ s) : V :=
    ⟨⟨x, hx⟩, Finset.mem_compl.mpr fun hm => ho (Finset.mem_image.mpr ⟨_, hm, rfl⟩)⟩
  have aux (z : ℕ) (hz : z = mid n e ∨ z = mid n e + 1) : charge n z ∉ s := by
    rw [charge, ite_eq_right (by omega), recover hn hz]
    exact h.1
  let u := keep e.1 (by omega) (by rw [charge, ite_eq_left (by omega)]; exact h.1)
  let v := keep e.2 (by omega) (by rw [charge, ite_eq_left hn]; exact h.2)
  let a := keep (mid n e) (by omega) (aux _ (.inl rfl))
  let b := keep (mid n e + 1) hr (aux _ (.inr rfl))
  have adj (i j : V) (hi : i.val.val = e.1 ∨ i.val.val = e.2)
      (hj : j.val.val = mid n e ∨ j.val.val = mid n e + 1) :
      ((Graph (build n es k)).induce V).Adj i j := by
    refine ⟨?_, Or.inl (List.mem_flatMap.mpr ⟨e, he, incidence.mpr ⟨hi, hj⟩⟩)⟩
    change i.val ≠ j.val
    omega
  exact noSquare hg (u := u) (v := v) (a := a) (b := b)
    (fun eq => hlt.ne (congrArg (fun i : V => i.val.val) eq))
    (fun eq => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg (fun i : V => i.val.val) eq))
    (adj u a (.inl rfl) (.inl rfl)) (adj v a (.inr rfl) (.inl rfl))
    (adj u b (.inl rfl) (.inr rfl)) (adj v b (.inr rfl) (.inr rfl))

private theorem agreement {bits : Bits} (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      feedbackVertexSetBipartiteDec (bitEncode (build n (edgesOfBits n bits) k)) := by
  classical
  have hv : Valid n (edgesOfBits n bits) := fun _ he => edge_increasing he
  have hw := formed (k := k) hv ((pairs_nodup n).sublist (edges_sublist n bits))
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [feedbackVertexSetBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw]
  constructor
  · rintro ⟨s, rfl, hc⟩
    apply forest hv (s.image Fin.val) Finset.card_image_le
    rintro ⟨x, y⟩ he
    obtain ⟨hxy, hy⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨x, hxy.trans hy⟩ ⟨y, hy⟩ :=
      ⟨fun eq => hxy.ne (congrArg Fin.val eq), (mem_edges hb hxy hy).mp he⟩
    exact (hc ha).imp (fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩)
      (fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩)
  · intro hf
    obtain ⟨s, hs, hc⟩ := extract hv hf
    let t := s.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have ht : t.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hs
    obtain ⟨r, hr, _, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t)
      ht (by simpa using hk)
    have hit {i j : Fin n} (h : (toGraph n bits).Adj i j) (hlt : i < j) :
        i ∈ r ∨ j ∈ r := by
      have he := (mem_edges hb (show i.val < j.val from hlt) j.isLt).mpr h.2
      exact (hc _ he).imp (fun hi => hr (Finset.mem_preimage.mpr hi))
        (fun hj => hr (Finset.mem_preimage.mpr hj))
    refine ⟨r, hcard, ?_⟩
    intro i j h
    exact (lt_or_gt_of_ne h.ne).elim (hit h) (fun hlt => (hit h.symm hlt).symm)

private theorem onKG (k n : ℕ) (bits : Bits) :
    vertexCoverDec (encodeKG k n bits) = feedbackVertexSetBipartiteDec
      (convertGraph (cliqueToDensest (encodeKG k n bits))) := by
  simp only [cliqueToDensest, decodeKG_encodeKG]
  split
  · rename_i hb
    rw [convert_eq]
    split
    · exact agreement hb ‹k ≤ n›
    · rename_i hk
      rw [show feedbackVertexSetBipartiteDec [] = false from rfl, Bool.eq_false_iff,
        ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      rintro ⟨_, s, rfl, _⟩
      exact hk (by simpa using Finset.card_le_univ s)
  · rename_i hb
    rw [show feedbackVertexSetBipartiteDec (convertGraph []) = false from rfl,
      Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    exact fun h => hb h.1

private theorem reduction (x : Bits) :
    vertexCoverDec (isToVc x) =
      feedbackVertexSetBipartiteDec (convertGraph (cliqueToDensest (isToVc x))) := by
  unfold isToVc
  split
  · split
    · apply onKG
    · exact onKG 1 0 []
  · exact onKG 1 0 []

end Helpers

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal

/-- **SAT reduces to FEEDBACK VERTEX SET on bipartite graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Brandstädt, Brito, Klein,
Nogueira and Protti (2013). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetBipartiteDec
    := by
  refine ⟨convertGraph ∘ CliqueCorrect.cliqueToDensest ∘ isToVc ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp
      (CliqueReduction.isPolyTime_cliqueToDensest.comp polyConvert))), fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc, reduction]
  rfl

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
