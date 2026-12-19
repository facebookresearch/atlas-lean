/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumCoverageDefs

import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MAXIMUM COVERAGE

`satDec_polyManyOneRed_maximumCoverage` uses the vertex incidence rows of the
vertex-cover to subset-sum reduction. Each set lists the positions of incident
edges, and the target counts the edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCoverage

section Helpers

open ComplexityTheory BitstringEncoding Computability Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def dropStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have hp : IsPolyTime dropStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hp.iterate 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold dropStep
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  have run (u v : Bits) (i : ℕ) (h : u.length ≤ i) :
      afterFrame (dropStep^[i] (delimit u ++ v)) = v.drop u.length := by
    induction u generalizing v i with
    | nil =>
      have hfix : dropStep (delimit [] ++ v) = delimit [] ++ v := by simp [dropStep]
      rw [iterate_fixed hfix]
      simp
    | cons c u ih =>
      cases i with
      | zero => simp at h
      | succ i =>
        rw [iterate_succ_apply, show dropStep (delimit (c :: u) ++ v) =
          delimit u ++ v.tail by simp [dropStep], ih _ _ (by simpa using h)]
        simp [← List.drop_one, List.drop_drop, Nat.add_comm]
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (run _ _ _ (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

-- The clock limits the number of rows. Each step spends one padding bit per output bit.
private def collect (next emit : Bits → Bits) : ℕ → Bits → Bits
  | 0, _ => []
  | i + 1, d => emit d ++ collect next emit i (next d)

private def state (c d p o : Bits) := delimit c ++ (delimit d ++ (delimit p ++ o))

private def step (next emit : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let d := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let o := afterFrame (afterFrame (afterFrame s))
  if c.isEmpty then s else
    if decide ((emit d).length ≤ p.length) then
      state c.tail (next d) (p.drop (emit d).length) (o ++ emit d)
    else s

private theorem polyCollect {next emit c d : Bits → Bits} (hn : IsPolyTime next)
    (he : IsPolyTime emit) (hc : IsPolyTime c) (hd : IsPolyTime d)
    (hs : ∀ x, (next x).length ≤ x.length) :
    IsPolyTime (fun x => collect next emit (c x).length (d x)) := by
  have ha := polyAfterFrame
  have hf := polyFirstFrame
  have hout := (ha.comp ha).comp ha
  have hp := (ha.comp ha).comp hf
  have hv := (ha.comp hf).comp he
  have ht : IsPolyTime (step next emit) :=
    polyIte (hf.comp polyIsEmpty) polyId
      (polyIte ((polyPair hp hv).comp polyLengthLe)
        (polyPack (hf.comp polyTail) (polyPack ((ha.comp hf).comp hn)
          (polyPack (polyDrop hv hp) (polyAppend hout hv)))) polyId)
  have hi := ht.iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have h₁ := length_frames (afterFrame s)
    have h₂ := length_frames (afterFrame (afterFrame s))
    have h₃ := hs (firstFrame (afterFrame s))
    simp only [step, decide_eq_true_eq]
    split
    · omega
    split
    · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
      omega
    · omega
  obtain ⟨q, hq⟩ := he.length_bound
  have run (m : ℕ) (u v p o : Bits) (i : ℕ) (hv : v.length ≤ m)
      (hl : u.length ≤ i) (hb : u.length * q.eval m ≤ p.length) :
      afterFrame (afterFrame (afterFrame ((step next emit)^[i] (state u v p o)))) =
        o ++ collect next emit u.length v := by
    induction u generalizing v p o i with
    | nil =>
      have hfix : step next emit (state [] v p o) = state [] v p o := by simp [step, state]
      rw [iterate_fixed hfix]
      simp [state, collect]
    | cons b u ih =>
      cases i with
      | zero => simp at hl
      | succ i =>
        have h := (hq v).trans (TM2Composition.eval_mono q hv)
        rw [List.length_cons, Nat.succ_mul] at hb
        have hstep : step next emit (state (b :: u) v p o) =
            state u (next v) (p.drop (emit v).length) (o ++ emit v) := by
          simp [step, state, show (emit v).length ≤ p.length by omega]
        rw [iterate_succ_apply, hstep, ih _ _ _ _ ((hs v).trans hv)
          (by simpa using hl) (by rw [List.length_drop]; omega)]
        simp [collect]
  let pad (x : Bits) := List.replicate ((Polynomial.X * q).eval (delimit (c x) ++ d x).length)
    false
  have hpad : IsPolyTime pad := (polyPack hc hd).comp (polySize _)
  have hinit := polyPack hc (polyPack hd (polyPack hpad (polyConst [])))
  convert (hinit.comp hi).comp hout using 2 with x
  symm
  apply (run (delimit (c x) ++ d x).length (c x) (d x) (pad x) [] _
    (by simp) (by simp [length_bitEncode_bits, length_delimit]; omega) _).trans
  · rfl
  simp only [pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
  exact Nat.mul_le_mul_right _ (by simp [length_delimit]; omega)

private theorem polyFramedLength : IsPolyTime (fun x : Bits => delimit (encodeNat x.length)) := by
  let c := PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_framed x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private def labels : Bits → List ℕ
  | [] => []
  | b :: bs => if b then 2 * (bs.length + 1) :: labels bs else labels bs

private theorem labels_mem (x : ℕ) (bs : Bits) :
    x ∈ labels bs ↔ ∃ q < bs.length, bs.getD q false = true ∧ x = 2 * (bs.length - q) := by
  induction bs with
  | nil => simp [labels]
  | cons b bs ih =>
    rw [show (∃ q < (b :: bs).length, (b :: bs).getD q false = true ∧
        x = 2 * ((b :: bs).length - q)) ↔
        (b = true ∧ x = 2 * (bs.length + 1)) ∨ x ∈ labels bs by
      rw [ih]
      constructor
      · rintro ⟨_ | q, hq, hb, hx⟩
        · exact Or.inl ⟨hb, hx⟩
        · exact Or.inr ⟨q, Nat.lt_of_succ_lt_succ hq, hb, by simpa using hx⟩
      · rintro (⟨hb, hx⟩ | ⟨q, hq, hb, hx⟩)
        · exact ⟨0, by simp, hb, hx⟩
        · exact ⟨q + 1, Nat.succ_lt_succ hq, hb, by simpa using hx⟩]
    cases b <;> simp [labels]

private theorem labels_nodup (bs : Bits) : (labels bs).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    cases b
    · exact ih
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    rw [labels_mem]
    rintro ⟨q, _, _, h⟩
    omega

private def mark (d : Bits) : Bits :=
  if d.tail.isEmpty then [] else if d.headD false then delimit (encodeNat d.tail.length) else []

private def decodeRow (d : Bits) := collect List.tail mark d.length d

private theorem polyRow : IsPolyTime decodeRow :=
  polyCollect polyTail
    (polyIte (polyTail.comp polyIsEmpty) (polyConst [])
      (polyIte (polyHead polyId) (polyTail.comp polyFramedLength) (polyConst [])))
    polyId polyId (fun x => by simp)

private theorem encode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem row_eq (bs : Bits) :
    decodeRow (bs.flatMap (fun b => [b, false]) ++ [true]) = bitEncode (labels bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    let r := bs.flatMap (fun b => [b, false]) ++ [true]
    have hr : r.length = 2 * bs.length + 1 := by
      simp [r, EmitSS.length_flatMap2 (fun b => [b, false]) (fun _ => rfl)]
    have hn : r.isEmpty = false := by simp [r]
    change mark (b :: false :: r) ++ (mark (false :: r) ++ decodeRow r) = _
    rw [show decodeRow r = _ from ih]
    cases b <;> simp [mark, hn, hr, labels, encode_cons, Nat.mul_add, Nat.add_assoc]

private def rows (c d : Bits) :=
  collect afterFrame (fun s => delimit (decodeRow (firstFrame s))) c.length d

private def incidence (n : ℕ) (bits : Bits) (v : ℕ) :=
  labels ((List.range (pairs n).length).map (touches n bits v))

private theorem rows_eq (n : ℕ) (bits : Bits) (vs : List ℕ) (rest : Bits) :
    rows (List.replicate vs.length true)
      (((vs.map (vtxNum n bits)).flatMap fun a => delimit (encodeNat a)) ++ rest) =
        bitEncode (vs.map (incidence n bits)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [rows, List.length_replicate] at ih ⊢
    rw [List.length_cons, List.map_cons, List.flatMap_cons, List.append_assoc, collect,
      firstFrame_delimit, afterFrame_delimit, ih, List.map_cons, encode_cons,
      EmitSS.vtxNum_eq_bitsVal, EmitSS.encodeNat_bitsVal _ (by simp), row_eq]
    rfl

-- Read one unary field and the suffix following its terminator.
private def unary (keep : Bool) := scan (fun active b =>
  (active && b, if active then (if keep && b then [true] else [])
    else if keep then [] else [b])) (fun _ => []) true

private theorem unary_eq (keep : Bool) (n : ℕ) (r : Bits) :
    unary keep (List.replicate n true ++ false :: r) =
      if keep then List.replicate n true else r := by
  unfold unary
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, scan, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, List.nil_append]
    induction r with
    | nil => cases keep <;> rfl
    | cons b r ih => cases keep <;> simp_all [scan]
  | succ n ih => cases keep <;> simp_all [List.replicate_succ, scan]

private def ones := scan (fun (_ : Unit) b => ((), if b then [true] else [])) (fun _ => []) ()

private theorem ones_eq (bs : Bits) : (ones bs).length = (labels bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp_all [ones, scan, labels]

private def translate (s : Bits) : Bits :=
  let k := unary true s
  let n := unary true (unary false s)
  let b := unary false (unary false s)
  if decide (k.length ≤ n.length) then
    delimit (encodeNat (b ++ b ++ [true]).length) ++
      (delimit (rows n (afterFrame (reduceSS s))) ++
        (delimit (encodeNat k.length) ++ encodeNat (ones b).length))
  else []

private theorem polyTranslate : IsPolyTime translate := by
  have hk : IsPolyTime (unary true) := polyScan _ _ _
  have hu : IsPolyTime (unary false) := polyScan _ _ _
  have hn := hu.comp hk
  have hb := hu.comp hu
  have ho : IsPolyTime ones := polyScan _ _ _
  have hr := polyCollect polyAfterFrame ((polyFirstFrame.comp polyRow).comp polyDelimit)
    hn (isPolyTime_reduceSS.comp polyAfterFrame) length_afterFrame_le
  have hl : IsPolyTime (fun x : Bits => encodeNat x.length) := by
    convert polyFramedLength.comp polyFirstFrame using 2 with x
    simpa using (firstFrame_delimit (encodeNat x.length) []).symm
  exact polyIte ((polyPair hn hk).comp polyLengthLe)
    (polyPack ((polyAppend (polyAppend hb hb) (polyConst [true])).comp hl)
      (polyPack hr (polyPack (hk.comp hl) ((hb.comp ho).comp hl)))) (polyConst [])

private def instanceOf (k n : ℕ) (b : Bits) : MaximumCoverageInstance :=
  (2 * b.length + 1, (List.range n).map (incidence n b), k, (labels b).length)

private theorem translate_eq {k n : ℕ} {b : Bits} (h : b.length = (pairs n).length)
    (hk : k ≤ n) :
    translate (encodeKG k n b) = bitEncode (instanceOf k n b) := by
  have hu : unary true (encodeKG k n b) = List.replicate k true := unary_eq true k _
  have ht : unary false (encodeKG k n b) = List.replicate n true ++ false :: b :=
    unary_eq false k _
  simp only [translate, hu, ht, unary_eq, ↓reduceIte, Bool.false_eq_true, List.length_replicate,
    hk, decide_true, reduceSS, decodeKG_encodeKG, h, encodeSS, afterFrame_delimit,
    ssNums, List.flatMap_append, ones_eq, List.length_append, List.length_cons, List.length_nil]
  have hr := rows_eq n b (List.range n)
    (((List.range (pairs n).length).map (edgeNum b)).flatMap fun a => delimit (encodeNat a))
  rw [List.length_range] at hr
  rw [hr, ← two_mul, ← h]
  rfl

private theorem incidence_mem {n : ℕ} {b : Bits} (h : b.length = (pairs n).length)
    (v x : ℕ) :
    x ∈ incidence n b v ↔ ∃ q, ∃ hq : q < (pairs n).length,
      b.getD q false = true ∧ x = 2 * (b.length - q) ∧
        ((pairs n)[q].1 = v ∨ (pairs n)[q].2 = v) := by
  simp only [incidence, labels_mem, List.length_map, List.length_range, h]
  apply exists_congr
  intro q
  by_cases hq : q < (pairs n).length
  · rw [EmitSS.getD_map_range _ hq]
    simp [touches, hq, and_left_comm, and_comm]
  · simp [hq]

private theorem wellFormed {k n : ℕ} {b : Bits} (h : b.length = (pairs n).length) :
    WellFormed (instanceOf k n b) := by
  intro s hs
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
  refine ⟨labels_nodup _, fun x hx => ?_⟩
  obtain ⟨q, _, _, rfl, _⟩ := (incidence_mem h v x).mp hx
  change 2 * (b.length - q) < 2 * b.length + 1
  omega

private theorem feasible {k n : ℕ} {b : Bits} (h : b.length = (pairs n).length) (hk : k ≤ n) :
    MaximumCoverageFeasible (instanceOf k n b) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n b).IsVertexCover (s : Set (Fin n)) := by
  simp only [MaximumCoverageFeasible, instanceOf]
  constructor
  · rintro ⟨t, ht, htlen, l, hl, hlen, hcov⟩
    obtain ⟨vs, hvs, rfl⟩ := List.sublist_map_iff.mp ht
    have hsub : l.toFinset ⊆ (labels b).toFinset := by
      intro x hx
      obtain ⟨s, hs, hxs⟩ := (hcov x (List.mem_toFinset.mp hx)).2
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
      obtain ⟨q, hq, hb, he, _⟩ := (incidence_mem h v x).mp hxs
      exact List.mem_toFinset.mpr ((labels_mem x b).mpr ⟨q, by omega, hb, he⟩)
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hl, List.toFinset_card_of_nodup (labels_nodup b)]
      exact hlen)
    have hvs' : vs.toFinset ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.mpr (List.mem_range.mp (hvs.subset (List.mem_toFinset.mp hv)))
    rw [List.length_map] at htlen
    have hsize : vs.toFinset.card ≤ k := by
      rwa [List.toFinset_card_of_nodup (List.nodup_range.sublist hvs)]
    obtain ⟨S, hvsS, hS, hcard⟩ := Finset.exists_subsuperset_card_eq hvs' hsize (by simpa using hk)
    let s := Finset.univ.filter fun i : Fin n => i.val ∈ S
    have hsS : ∀ i : Fin n, i ∈ s ↔ i.val ∈ S := fun i => by simp [s]
    refine ⟨s, ?_, (isVertexCover_toGraph_iff h hsS).mpr fun q hq hb => ?_⟩
    · have hm : s.map Fin.valEmbedding = S := by
        ext v
        simp only [Finset.mem_map, hsS, Fin.valEmbedding_apply]
        exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hv => ⟨⟨v, Finset.mem_range.mp (hS hv)⟩, hv, rfl⟩⟩
      rw [← Finset.card_map Fin.valEmbedding, hm, hcard]
    · have hx : 2 * (b.length - q) ∈ l := by
        rw [← List.mem_toFinset, heq, List.mem_toFinset, labels_mem]
        exact ⟨q, by omega, hb, rfl⟩
      obtain ⟨a, ha, hxa⟩ := (hcov _ hx).2
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, hr, _, he, hor⟩ := (incidence_mem h v _).mp hxa
      have : r = q := by omega
      subst r
      have hvS := hvsS (List.mem_toFinset.mpr hv)
      rcases hor with e | e
      · exact Or.inl (e.symm ▸ hvS)
      · exact Or.inr (e.symm ▸ hvS)
  · rintro ⟨s, hcard, hcov⟩
    let S := s.map Fin.valEmbedding
    have hsS : ∀ i : Fin n, i ∈ s ↔ i.val ∈ S := fun i => (Finset.mem_map' _).symm
    let vs := (List.range n).filter (· ∈ S)
    have hm (v : ℕ) : v ∈ vs ↔ v ∈ S := by
      simp only [vs, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact i.isLt
    have hvS : vs.toFinset = S := by ext v; simp [hm]
    refine ⟨vs.map (incidence n b), List.filter_sublist.map _, ?_, labels b,
      labels_nodup b, le_rfl, fun x hx => ?_⟩
    · rw [List.length_map, ← List.toFinset_card_of_nodup
        (show vs.Nodup from List.nodup_range.filter _), hvS]
      simp [S, hcard]
    obtain ⟨q, hq, hb, rfl⟩ := (labels_mem _ _).mp hx
    have hq' : q < (pairs n).length := by omega
    refine ⟨by omega, ?_⟩
    have hor := (isVertexCover_toGraph_iff h hsS).mp hcov q hq' hb
    have hv : ∃ v ∈ S, (pairs n)[q].1 = v ∨ (pairs n)[q].2 = v := by
      rcases hor with ha | ha
      · exact ⟨_, ha, Or.inl rfl⟩
      · exact ⟨_, ha, Or.inr rfl⟩
    obtain ⟨v, hv, he⟩ := hv
    exact ⟨_, List.mem_map.mpr ⟨v, (hm v).mpr hv, rfl⟩,
      (incidence_mem h v _).mpr ⟨q, hq', hb, rfl, he⟩⟩

private theorem translate_correct {k n : ℕ} {b : Bits} (h : b.length = (pairs n).length)
    (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n b) = maximumCoverageDec (translate (encodeKG k n b)) := by
  classical
  rw [translate_eq h hk, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
  simp only [maximumCoverageDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed h,
    feasible h hk, and_iff_right h, true_and]

private theorem translate_no :
    vertexCoverDec noKG = maximumCoverageDec (translate noKG) := by
  rw [vertexCoverDec_noKG]
  rfl

private theorem correct (x : Bits) :
    Cslib.CookLevin.satDec x = maximumCoverageDec
      (translate (isToVc (flipKG (reduceClique x)))) := by
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [reduceClique, hd, noKG, flipKG, decodeKG_encodeKG, isToVc]
    exact translate_no
  | some φ =>
    simp only [reduceClique, hd, toClique, flipKG, decodeKG_encodeKG, isToVc]
    split
    · exact translate_correct (by simp [cliqueBits]) (Nat.sub_le _ _)
    · exact translate_no

end Helpers

/-- **SAT reduces to MAXIMUM COVERAGE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET COVER: maximum coverage with target `M = n` is exactly set cover (at
most `K` sets covering all `n` elements). -/
public theorem satDec_polyManyOneRed_maximumCoverage :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumCoverageDec
    := by
  open Cslib.Complexity.Karp in
    exact ⟨fun x => translate (isToVc (flipKG (reduceClique x))),
      ((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_isToVc).comp
        polyTranslate, correct⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumCoverage
