/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to MAXIMUM EDGE BICLIQUE

Start with the CLIQUE instance on `n` vertices with target `k` from `Karp.reduceClique`.
Put `m = n + k + 1`. Add `2m - k` universal vertices, giving `r = 3n + k + 2` vertices.
The left side has `3m` vertices, the first `r` representing the padded graph. Right vertices
are ordered pairs of left vertices. Join `a` to `(u, v)` if neither endpoint is `a`, both
endpoints are below `r`, and, **when `u < v`**, they are adjacent in the padded graph.
Loops and decreasing pairs need no adjacency test.

If the left side of a biclique omits `s` vertices, at most `s²` pairs are available. The
product `(3m - s)s²` attains its maximum only at `s = 2m`; equality requires all the pairs.
The loops put all omitted vertices below `r`, and the increasing pairs make them a clique
containing at least `k` original vertices. Conversely, a `k`-clique together with the universal
vertices supplies all those pairs. This argument and the construction are derived here.

The map reads only well-formed CLIQUE outputs, including the fixed no-instance for malformed
SAT input. The polynomial-time proof uses the public CLIQUE-to-DENSEST converter to extract
edges and serialize unary integers, and bounded iteration to generate the new edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

-- Only increasing pairs of original vertices need an entry in the oriented edge list.
private def allowed (n : ℕ) (es : Edges) (u v : ℕ) : Bool :=
  decide (v ≤ u) || decide (n ≤ v) || decide ((u, v) ∈ es)

private def label (p : ℕ) (e : ℕ × ℕ) : ℕ := p * e.1 + e.2

private def edges (p r n : ℕ) (es : Edges) : Edges :=
  (((List.range p) ×ˢ ((List.range r) ×ˢ (List.range r))).filter fun t =>
    decide (t.1 ≠ t.2.1) && decide (t.1 ≠ t.2.2) && allowed n es t.2.1 t.2.2).map
      fun t => (t.1, label p t.2)

private def target (m r n : ℕ) (es : Edges) : MaximumEdgeBicliqueInstance :=
  (3 * m, 3 * m * (3 * m), edges (3 * m) r n es, m * (2 * m * (2 * m)))

private theorem label_inj {p : ℕ} {e f : ℕ × ℕ} (he : e.2 < p) (hf : f.2 < p)
    (h : label p e = label p f) : e = f := by
  have aux (t : ℕ × ℕ) (ht : t.2 < p) :
      label p t / p = t.1 ∧ label p t % p = t.2 :=
    (Nat.div_mod_unique (by omega : 0 < p)).mpr ⟨Nat.add_comm _ _, ht⟩
  have h' := aux e he
  rw [h] at h'
  exact Prod.ext (h'.1.symm.trans (aux f hf).1) (h'.2.symm.trans (aux f hf).2)

private theorem label_lt {p : ℕ} {e : ℕ × ℕ} (hu : e.1 < p) (hv : e.2 < p) :
    label p e < p * p := by
  rw [label, Nat.add_comm]
  exact (finProdFinEquiv (⟨e.1, hu⟩, ⟨e.2, hv⟩)).isLt

private theorem mem_edges {a b p r n : ℕ} {es : Edges} :
    (a, b) ∈ edges p r n es ↔ a < p ∧ ∃ u < r, ∃ v < r,
      label p (u, v) = b ∧ a ≠ u ∧ a ≠ v ∧ allowed n es u v = true := by
  simp only [edges, List.mem_map, List.mem_filter, Prod.exists, List.mem_product,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, u, v, ⟨⟨ha, hu, hv⟩, ⟨hau, hav⟩, he⟩, rfl, rfl⟩
    exact ⟨ha, u, hu, v, hv, rfl, hau, hav, he⟩
  · rintro ⟨ha, u, hu, v, hv, rfl, hau, hav, he⟩
    exact ⟨a, u, v, ⟨⟨ha, hu, hv⟩, ⟨hau, hav⟩, he⟩, rfl, rfl⟩

private theorem target_wf {m r : ℕ} (hm : 0 < m) (hr : r ≤ 3 * m) (n : ℕ) (es : Edges) :
    WellFormed (target m r n es) := by
  refine ⟨?_, ?_, Nat.mul_pos hm (Nat.mul_pos (by omega) (by omega))⟩
  · unfold target edges
    apply List.Nodup.map_on _ ((List.nodup_range.product
      (List.nodup_range.product List.nodup_range)).filter _)
    rintro ⟨a, u, v⟩ h ⟨b, w, z⟩ h' heq
    simp only [List.mem_filter, List.mem_product, List.mem_range] at h h'
    exact Prod.ext (Prod.mk.inj heq).1 (label_inj (h.1.2.2.trans_le hr)
      (h'.1.2.2.trans_le hr) (Prod.mk.inj heq).2)
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, u, hu, v, hv, rfl, _⟩ := mem_edges.mp h
    exact ⟨ha, label_lt (e := (u, v)) (hu.trans_le hr) (hv.trans_le hr)⟩

private def square (p : ℕ) (s : Finset ℕ) := (s ×ˢ s).image (label p)

private theorem square_card {s : Finset ℕ} {p : ℕ} (hs : ∀ i ∈ s, i < p) :
    (square p s).card = s.card * s.card := by
  rw [square, Finset.card_image_of_injOn, Finset.card_product]
  intro e he f hf
  exact label_inj (hs _ (Finset.mem_product.mp he).2) (hs _ (Finset.mem_product.mp hf).2)

-- The difference from the proposed maximum factors as (s - 2m)²(s + m).
private theorem peak {m a s : ℕ} (hm : 0 < m) (hs : a + s = 3 * m)
    (h : m * (2 * m * (2 * m)) ≤ a * (s * s)) : s = 2 * m := by
  by_contra hne
  have hp := mul_pos (sq_pos_of_ne_zero (show (s : ℤ) - 2 * m ≠ 0 by omega))
    (show 0 < (s : ℤ) + m by omega)
  have h' : (m : ℤ) * (2 * m * (2 * m)) ≤ (a : ℤ) * (s * s) := by exact_mod_cast h
  rw [show (a : ℤ) = 3 * m - s by omega] at h'
  nlinarith only [hp, h']

private theorem build_biclique {m r n : ℕ} {es : Edges} (hr : r ≤ 3 * m)
    (s : Finset ℕ) (hs : ∀ i ∈ s, i < r) (hc : s.card = 2 * m)
    (he : ∀ u ∈ s, ∀ v ∈ s, allowed n es u v = true) :
    MaximumEdgeBicliqueFeasible (target m r n es) := by
  unfold target
  let A := Finset.range (3 * m) \ s
  have hsp (i) (hi : i ∈ s) := (hs i hi).trans_le hr
  have ha (i) (hi : i ∈ A) := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have hb (b) (h : b ∈ square (3 * m) s) : b < 3 * m * (3 * m) := by
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp he'
    exact label_lt (hsp _ hu) (hsp _ hv)
  refine ⟨A.attachFin ha, (square (3 * m) s).attachFin hb, ?_, ?_⟩
  · intro a h₁ b h₂
    have hnot := (Finset.mem_sdiff.mp ((Finset.mem_attachFin ha).mp h₁)).2
    obtain ⟨⟨u, v⟩, h, hl⟩ := Finset.mem_image.mp ((Finset.mem_attachFin hb).mp h₂)
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp h
    exact mem_edges.mpr ⟨a.isLt, u, hs u hu, v, hs v hv, hl,
      fun e => hnot (e.symm ▸ hu), fun e => hnot (e.symm ▸ hv), he u hu v hv⟩
  · have hA : A.card = m := by
      rw [Finset.card_sdiff_of_subset (show s ⊆ Finset.range (3 * m) from
        fun i hi => Finset.mem_range.mpr (hsp i hi)), Finset.card_range, hc]
      omega
    rw [Finset.card_attachFin, Finset.card_attachFin, hA, square_card hsp, hc]

-- A biclique reaching the bound exhausts the full square of the omitted vertices.
private theorem recover_square {m r n : ℕ} {es : Edges} (hm : 0 < m) (hr : r ≤ 3 * m)
    (h : MaximumEdgeBicliqueFeasible (target m r n es)) :
    ∃ s : Finset ℕ, s.card = 2 * m ∧ ∀ u ∈ s, ∀ v ∈ s, u < r ∧ allowed n es u v = true := by
  obtain ⟨A, B, he, hc⟩ := h
  change m * (2 * m * (2 * m)) ≤ A.card * B.card at hc
  let s := Finset.range (3 * m) \ A.map Fin.valEmbedding
  have hs (i) (hi : i ∈ s) := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have hsum : A.card + s.card = 3 * m := by
    have hsub : A.map Fin.valEmbedding ⊆ Finset.range (3 * m) := by
      intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr a.isLt
    rw [Nat.add_comm]
    simpa only [s, Finset.card_map, Finset.card_range] using Finset.card_sdiff_add_card_eq_card hsub
  have hpos : 0 < A.card * B.card :=
    (Nat.mul_pos hm (Nat.mul_pos (by omega) (by omega))).trans_le hc
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos)
  have readPair (b) (hb : b ∈ B) : ∃ u ∈ s, ∃ v ∈ s,
      label (3 * m) (u, v) = b.val ∧ u < r ∧ allowed n es u v = true := by
    obtain ⟨_, u, hu, v, hv, hl, _, _, hok⟩ := mem_edges.mp (he a ha b hb)
    have avoid (x) (hx : x ∈ A) : x.val ≠ u ∧ x.val ≠ v := by
      obtain ⟨_, w, hw, z, hz, hl', hn, hn', _⟩ := mem_edges.mp (he x hx b hb)
      have eq : (w, z) = (u, v) := label_inj (hz.trans_le hr) (hv.trans_le hr)
        (hl'.trans hl.symm)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨hn, hn'⟩
    refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hu.trans_le hr), ?_⟩,
      v, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hv.trans_le hr), ?_⟩, hl, hu, hok⟩
    · intro hmem
      obtain ⟨x, hx, hval⟩ := Finset.mem_map.mp hmem
      exact (avoid x hx).1 hval
    · intro hmem
      obtain ⟨x, hx, hval⟩ := Finset.mem_map.mp hmem
      exact (avoid x hx).2 hval
  have hsub : B.map Fin.valEmbedding ⊆ square (3 * m) s := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨u, hu, v, hv, hl, _⟩ := readPair b hb
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mk_mem_product hu hv, hl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, square_card hs] at hcard
  have hs' := peak hm hsum (hc.trans (Nat.mul_le_mul_left _ hcard))
  have hA : A.card = m := by omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [square_card hs, Finset.card_map, hs']
    rw [hA] at hc
    exact (Nat.mul_le_mul_left_iff hm).mp hc)
  refine ⟨s, hs', fun u hu v hv => ?_⟩
  have hmem : label (3 * m) (u, v) ∈ square (3 * m) s :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mk_mem_product hu hv, rfl⟩
  obtain ⟨b, hb, hl⟩ := Finset.mem_map.mp (heq.symm ▸ hmem : _ ∈ B.map Fin.valEmbedding)
  obtain ⟨w, hw, z, hz, h, hok⟩ := readPair b hb
  have eq : (w, z) = (u, v) := label_inj (hs z hz) (hs v hv) (h.trans hl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact hok

-- Check increasing pairs by lookup in the public CLIQUE-to-DENSEST edge list.
private theorem allowed_iff {n u v : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (huv : u < v) (hv : v < n) :
    allowed n (edgesOfBits n bits) u v = true ↔ adjBits n bits u v = true := by
  let l := (pairs n).zip bits
  have hd : (l.map Prod.fst).Nodup := by
    rw [show l.map Prod.fst = pairs n from List.map_fst_zip hb.ge]
    exact pairs_nodup n
  have hlookup : (l.lookup (u, v)).getD false = true ↔ ((u, v), true) ∈ l := by
    constructor
    · intro h
      have hh : l.lookup (u, v) = some true := by simpa [Option.getD_eq_iff] using h
      obtain ⟨l₁, l₂, hl, _⟩ := List.lookup_eq_some_iff.mp hh
      rw [hl]
      simp
    · intro h
      rw [KGVerify.lookup_of_mem hd h]
      rfl
  rw [adjBits, min_eq_left huv.le, max_eq_right huv.le, hlookup]
  simp only [allowed, Bool.or_eq_true, decide_eq_true_eq, not_le.mpr huv, not_le.mpr hv, false_or]
  rw [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b⟩, h, he⟩
    cases b with
    | false => cases he
    | true => exact (show p = (u, v) from Option.some.inj he) ▸ h
  · intro h
    exact ⟨((u, v), true), h, rfl⟩

private theorem target_correct (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = maximumEdgeBicliqueDec
      (bitEncode (target (n + k + 1) (3 * n + k + 2) n (edgesOfBits n bits))) := by
  let m := n + k + 1
  let r := 3 * n + k + 2
  have hm : 0 < m := by omega
  have hr : r ≤ 3 * m := by omega
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [maximumEdgeBicliqueDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (target_wf hm hr n (edgesOfBits n bits))]
  constructor
  · rintro ⟨s, hcl⟩
    let t := s.map Fin.valEmbedding
    have ht (i) (hi : i ∈ t) : i < n := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
      exact a.isLt
    have hd : Disjoint t (Finset.Ico n r) := Finset.disjoint_left.mpr fun i hi hi' =>
      (ht i hi).not_ge (Finset.mem_Ico.mp hi').1
    apply build_biclique hr (t ∪ Finset.Ico n r)
    · intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · have := ht i h
        omega
      · exact (Finset.mem_Ico.mp h).2
    · rw [Finset.card_union_of_disjoint hd, Nat.card_Ico, Finset.card_map, hcl.card_eq]
      omega
    · intro u hu v hv
      by_cases huv : u < v
      · by_cases hvn : v < n
        · rw [allowed_iff hb huv hvn]
          have real (i) (hi : i ∈ t ∪ Finset.Ico n r) (hin : i < n) : i ∈ t :=
            (Finset.mem_union.mp hi).resolve_right (fun h => hin.not_ge (Finset.mem_Ico.mp h).1)
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (real u hu (huv.trans hvn))
          obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp (real v hv hvn)
          exact (hcl.isClique ha hb' (fun h => huv.ne (congrArg Fin.val h))).2
        · simp [allowed, le_of_not_gt hvn]
      · simp [allowed, le_of_not_gt huv]
  · intro h
    obtain ⟨s, hs, hp⟩ := recover_square hm hr h
    have hpad : s \ Finset.range n ⊆ Finset.Ico n r := by
      intro i hi
      obtain ⟨his, hin⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt fun h => hin (Finset.mem_range.mpr h),
        (hp i his i his).1⟩
    have hsize := Finset.card_le_card hpad
    rw [Nat.card_Ico] at hsize
    have hcount := Finset.card_sdiff_add_card_inter s (Finset.range n)
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq
      (show k ≤ (s ∩ Finset.range n).card by omega)
    have htn (i) (hi : i ∈ t) := Finset.mem_range.mp (Finset.mem_inter.mp (ht hi)).2
    have hedge (i) (hi : i ∈ t) (j) (hj : j ∈ t) (hij : i < j) : adjBits n bits i j = true :=
      (allowed_iff hb hij (htn j hj)).mp
        (hp i (Finset.mem_inter.mp (ht hi)).1 j (Finset.mem_inter.mp (ht hj)).1).2
    refine ⟨t.attachFin htn, ?_⟩
    rw [SimpleGraph.isNClique_iff, Finset.card_attachFin, hc]
    refine ⟨?_, rfl⟩
    intro a ha b hb' hab
    have ha' := (Finset.mem_attachFin htn).mp ha
    have hb'' := (Finset.mem_attachFin htn).mp hb'
    refine ⟨hab, ?_⟩
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun he => hab (Fin.ext he)) with h' | h'
    · exact hedge _ ha' _ hb'' h'
    · rw [adjBits_comm]
      exact hedge _ hb'' _ ha' h'

/-! ### Polynomial-time generation of the edge list -/

-- Numbers used as loop bounds are available in unary. A loop argument consists of the
-- current index, framed, followed by the original input.
private def Unary (n : Bits → ℕ) : Prop := IsPolyTime (fun x => List.replicate (n x) true)

private def arg (x : Bits) (i : ℕ) : Bits := delimit (List.replicate i true) ++ x

noncomputable section

-- IsPolyTime.iterate requires bounded growth on *every* input. If the body output on
-- arguments of length L has length at most q(L), reserve L q(L) bits in the state. The
-- shorter argument on the next pass frees enough space for that pass's output.
private def tape (q : Polynomial ℕ) (y acc : Bits) : Bits :=
  delimit y ++ (delimit (List.replicate ((Polynomial.X * q).eval y.length) false) ++ acc)

private def advance (q : Polynomial ℕ) (body : Bits → Bits) (s : Bits) : Bits :=
  let y := delimit (firstFrame (firstFrame s)).tail ++ afterFrame (firstFrame s)
  tape q y (body y ++ afterFrame (afterFrame s))

private def step (q : Polynomial ℕ) (body : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame (firstFrame s)).isEmpty then s
  else if (advance q body s).length ≤ s.length then advance q body s else s

private theorem polyStep (q : Polynomial ℕ) {body : Bits → Bits} (hb : IsPolyTime body) :
    IsPolyTime (step q body) := by
  have hid : IsPolyTime (fun x : Bits => x) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  have hy := polyPack ((polyFirstFrame.comp polyFirstFrame).comp polyTail)
    (polyFirstFrame.comp polyAfterFrame)
  have hadv : IsPolyTime (advance q body) := polyPack hy (polyPack
    (hy.comp (polySize (Polynomial.X * q)))
    (polyAppend (hy.comp hb) (polyAfterFrame.comp polyAfterFrame)))
  have hle := (polyPair hid hadv).comp polyLengthLe
  have hif : IsPolyTime (fun s => if (advance q body s).length ≤ s.length then
      advance q body s else s) := by
    simpa only [Function.comp_def, decide_eq_true_eq] using polyIte hle hadv hid
  exact polyIte ((polyFirstFrame.comp polyFirstFrame).comp polyIsEmpty) hid hif

private theorem step_tape {q : Polynomial ℕ} {body : Bits → Bits}
    (hb : ∀ y, (body y).length ≤ q.eval y.length) (x acc : Bits) (i : ℕ) :
    step q body (tape q (arg x (i + 1)) acc) =
      tape q (arg x i) (body (arg x i) ++ acc) := by
  have hlen : (arg x i).length + 1 ≤ (arg x (i + 1)).length := by
    simp only [arg, List.length_append, length_delimit, List.length_replicate]
    omega
  have hres := Nat.mul_le_mul hlen (TM2Composition.eval_mono q
    (show (arg x i).length ≤ (arg x (i + 1)).length by omega))
  have hbound : (tape q (arg x i) (body (arg x i) ++ acc)).length ≤
      (tape q (arg x (i + 1)) acc).length := by
    simp only [tape, List.length_append, length_delimit, List.length_replicate,
      Polynomial.eval_mul, Polynomial.eval_X]
    rw [Nat.add_mul, one_mul] at hres
    have := hb (arg x i)
    omega
  have ha : advance q body (tape q (arg x (i + 1)) acc) =
      tape q (arg x i) (body (arg x i) ++ acc) := by
    simp only [advance, tape, arg, firstFrame_delimit, afterFrame_delimit,
      List.replicate_succ, List.tail_cons]
  rw [step, ha, ite_eq_left hbound]
  simp [tape, arg, List.replicate_succ]

private theorem run_tape {q : Polynomial ℕ} {body : Bits → Bits}
    (hb : ∀ y, (body y).length ≤ q.eval y.length) (x : Bits) (i fuel : ℕ) (hi : i ≤ fuel)
    (acc : Bits) :
    (step q body)^[fuel] (tape q (arg x i) acc) =
      tape q (arg x 0) (((List.range i).flatMap fun j => body (arg x j)) ++ acc) := by
  induction i generalizing fuel acc with
  | zero =>
    have hfix : step q body (tape q (arg x 0) acc) = tape q (arg x 0) acc := by
      simp [step, tape, arg]
    simpa using Function.iterate_fixed hfix fuel
  | succ i ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [Function.iterate_succ_apply, step_tape hb, ih f (by omega)]
      simp [List.range_succ, List.flatMap_append, List.append_assoc]

private theorem polyRange {n : Bits → ℕ} (hn : Unary n) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun y => f (afterFrame y) (firstFrame y).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) := by
  let body := fun y => f (afterFrame y) (firstFrame y).length
  obtain ⟨q, hq⟩ := hf.length_bound
  let init := fun x => tape q (arg x (n x)) []
  have hy : IsPolyTime (fun x => arg x (n x)) :=
    polyPack hn (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst)
  have hinit : IsPolyTime init :=
    polyPack hy (polyPack (hy.comp (polySize (Polynomial.X * q))) (polyConst []))
  have hloop := (polyStep q hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split_ifs <;> omega)
  convert (hinit.comp hloop).comp (polyAfterFrame.comp polyAfterFrame) using 2 with x
  have hlen : n x ≤ (bitEncode (init x)).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [init, tape, arg, List.length_append, length_delimit, List.length_replicate]
    omega
  change _ = afterFrame (afterFrame ((step q body)^[(bitEncode (init x)).length + 1]
    (tape q (arg x (n x)) [])))
  rw [run_tape hq x _ _ hlen]
  simp [tape, arg]

end

private theorem Unary.length {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary fun x => (f x).length := by
  let st := fun (_ : Unit) (_ : Bool) => ((), [true])
  have he (y : Bits) : scan st (fun _ => []) () y = List.replicate y.length true := by
    induction y with
    | nil => rfl
    | cons b y ih => simp [scan, st, List.replicate_succ, ih]
  unfold Unary
  simpa only [Function.comp_def, he] using hf.comp (polyScan st (fun _ => []) ())

private theorem Unary.const (a : ℕ) : Unary fun _ => a := polyConst _

private theorem Unary.lift {a : Bits → ℕ} (ha : Unary a) : Unary fun x => a (afterFrame x) :=
  polyAfterFrame.comp ha

private theorem Unary.add {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x + b x := by
  unfold Unary
  simp only [List.replicate_add]
  exact polyAppend ha hb

private theorem Unary.mul {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary fun x => a x * b x := by
  unfold Unary
  convert polyRange ha (f := fun x _ => List.replicate (b x) true) hb.lift using 2 with x
  change List.replicate (a x * b x) true = _
  induction a x with
  | zero => simp
  | succ i ih =>
    simp [List.range_succ, List.flatMap_append, Nat.succ_mul, List.replicate_add, ih]

-- The public CLIQUE converter serializes the unary target size in binary, including for
-- the graph on zero vertices. Its third field is exactly the payload needed here.
private theorem Unary.binary {a : Bits → ℕ} (ha : Unary a) :
    IsPolyTime (fun x => bitEncode (a x)) := by
  have harg : IsPolyTime (fun x => encodeKG (a x) 0 []) := polyAppend ha (polyConst [false, false])
  convert (harg.comp isPolyTime_cliqueToDensest).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame) using 2 with x
  simp only [Function.comp_apply, cliqueToDensest, decodeKG_encodeKG, show pairs 0 = [] from rfl]
  change _ = firstFrame (afterFrame (afterFrame (delimit (bitEncode (0 : ℕ)) ++
    (delimit (bitEncode (edgesOfBits 0 [])) ++
      (delimit (bitEncode (a x)) ++ bitEncode ((a x).choose 2))))))
  simp

private theorem Unary.le {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime (fun x => decide (a x ≤ b x)) := by
  simpa only [Function.comp_def, List.length_replicate] using (polyPair hb ha).comp polyLengthLe

private theorem Unary.ne {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime (fun x => decide (a x ≠ b x)) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat, ne_eq, decide_not]
    using polyNotB (polyNatEq ha.binary hb.binary)

private def samePair (c e : Bits) : Bool :=
  decide (Computability.decodeNat (firstFrame c) = Computability.decodeNat (firstFrame e)) &&
  decide (Computability.decodeNat (afterFrame c) = Computability.decodeNat (afterFrame e))

private theorem polyMem {u v : Bits → ℕ} {es : Bits → Edges} (hu : Unary u) (hv : Unary v)
    (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => decide ((u x, v x) ∈ es x) := by
  have hp : IsPolyTime fun s => samePair (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine (· && ·)
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  convert polyAnyF hp (polyPack hu.binary hv.binary) he using 2 with x
  rw [anyF_decode (bitDecode_bitEncode (es x)) (Q := fun e => decide ((u x, v x) = e)) ?_]
  · apply Bool.eq_iff_iff.mpr
    simp
  · rintro y ⟨i, j⟩ hy
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hy
    change some (Computability.decodeNat (firstFrame y)) = some i at h₁
    change some (Computability.decodeNat (afterFrame y)) = some j at h₂
    apply Bool.eq_iff_iff.mpr
    simp [samePair, Option.some.inj h₁, Option.some.inj h₂, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat, Prod.mk.injEq]

private theorem polyEdges {p r n : Bits → ℕ} {es : Bits → Edges}
    (hp : Unary p) (hr : Unary r) (hn : Unary n) (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode (edges (p x) (r x) (n x) (es x)) := by
  let emit (x : Bits) (a u v : ℕ) :=
    if decide (a ≠ u) && decide (a ≠ v) && allowed (n x) (es x) u v then
      delimit (delimit (bitEncode a) ++ bitEncode (p x * u + v)) else []
  have hwire (x : Bits) : bitEncode (edges (p x) (r x) (n x) (es x)) =
      (List.range (p x)).flatMap fun a => (List.range (r x)).flatMap fun u =>
        (List.range (r x)).flatMap fun v => emit x a u v := by
    let triples := List.range (p x) ×ˢ (List.range (r x) ×ˢ List.range (r x))
    have hflat : triples.flatMap (fun t => emit x t.1 t.2.1 t.2.2) =
        (List.range (p x)).flatMap fun a => (List.range (r x)).flatMap fun u =>
          (List.range (r x)).flatMap fun v => emit x a u v := by
      simp only [triples, SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]
    rw [← hflat]
    change bitEncode ((triples.filter fun t => decide (t.1 ≠ t.2.1) && decide (t.1 ≠ t.2.2) &&
      allowed (n x) (es x) t.2.1 t.2.2).map fun t => (t.1, label (p x) t.2)) = _
    induction triples with
    | nil => rfl
    | cons t ts ih =>
      rw [List.filter_cons, List.flatMap_cons]
      unfold emit
      split
      · rw [List.map_cons]
        exact congrArg (fun z => delimit (bitEncode (t.1, label (p x) t.2)) ++ z) ih
      · exact ih
  simp_rw [hwire]
  apply polyRange hp
  apply polyRange hr.lift
  apply polyRange hr.lift.lift
  have hv := Unary.length polyFirstFrame
  have hu := hv.lift
  have ha := hu.lift
  have hmem := polyMem hu hv (es := fun y => es (afterFrame (afterFrame (afterFrame y))))
    ((polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)).comp he)
  have hok := IsPolyTime.combine (· || ·) (IsPolyTime.combine (· || ·) (hv.le hu)
    (hn.lift.lift.lift.le hv)) hmem
  have htest := IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· && ·) (ha.ne hu) (ha.ne hv)) hok
  exact polyIte htest ((polyPack ha.binary
    ((hp.lift.lift.lift.mul hu).add hv).binary).comp polyDelimit) (polyConst [])

/-! ### Reading the CLIQUE output and composing the maps -/

-- Turn the first unary number into a frame and leave the suffix alone.
private def headerStep (q b : Bool) : Bool × Bits :=
  (q && b, if q && b then [true, true] else [b])

private def header : Bits → Bits := scan headerStep (fun _ => []) true

private theorem header_unary (k : ℕ) (xs : Bits) :
    header (List.replicate k true ++ false :: xs) = delimit (List.replicate k true) ++ xs := by
  have h (ys : Bits) : scan headerStep (fun _ => []) false ys = ys := by
    induction ys with
    | nil => rfl
    | cons b ys ih => simp [scan, headerStep, ih]
  unfold header
  induction k with
  | zero => simp [scan, headerStep, h, delimit]
  | succ k ih => simp [List.replicate_succ, scan, headerStep, ih, delimit]

private def sourceEdges (x : Bits) : Edges :=
  match decodeKG x with
  | some (_, n, bits) => if bits.length = (pairs n).length then edgesOfBits n bits else []
  | none => []

private theorem polySourceEdges : IsPolyTime fun x => bitEncode (sourceEdges x) := by
  convert isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame) using 2 with x
  simp only [Function.comp_apply, sourceEdges, cliqueToDensest]
  cases decodeKG x with
  | none => rfl
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    by_cases h : bits.length = (pairs n).length
    · simp only [h, ↓reduceIte]
      change _ = firstFrame (afterFrame (delimit (bitEncode n) ++
        (delimit (bitEncode (edgesOfBits n bits)) ++ bitEncode (k, k.choose 2))))
      simp
    · simp only [h, ↓reduceIte]
      rfl

private def convertGraph (x : Bits) : Bits :=
  let k := (firstFrame (header x)).length
  let n := (firstFrame (header (afterFrame (header x)))).length
  bitEncode (target (n + k + 1) (3 * n + k + 2) n (sourceEdges x))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hh : IsPolyTime header := polyScan _ _ _
  have hk := Unary.length (hh.comp polyFirstFrame)
  have hn := Unary.length (((hh.comp polyAfterFrame).comp hh).comp polyFirstFrame)
  have hm := (hn.add hk).add (Unary.const 1)
  have hr := (((Unary.const 3).mul hn).add hk).add (Unary.const 2)
  have hp := (Unary.const 3).mul hm
  have ht := (Unary.const 2).mul hm
  exact polyPack hp.binary (polyPack (hp.mul hp).binary
    (polyPack (polyEdges hp hr hn polySourceEdges) (hm.mul (ht.mul ht)).binary))

private theorem convertGraph_correct (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = maximumEdgeBicliqueDec (convertGraph (encodeKG k n bits)) := by
  simp only [convertGraph, sourceEdges, decodeKG_encodeKG, hb, ↓reduceIte]
  simp only [encodeKG, header_unary, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  exact target_correct k n bits hb

/-- **SAT reduces to MAXIMUM EDGE BICLIQUE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Peeters (2003). -/
public theorem satDec_polyManyOneRed_maximumEdgeBiclique :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumEdgeBicliqueDec := by
  refine ⟨convertGraph ∘ reduceClique, isPolyTime_reduceClique.comp polyConvertGraph, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact convertGraph_correct 1 0 [] rfl
  | some φ =>
    exact convertGraph_correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique
