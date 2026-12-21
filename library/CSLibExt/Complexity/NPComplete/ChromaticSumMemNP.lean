/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticSumDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# CHROMATIC SUM belongs to NP

The binary vertex count `n` need not be polynomial in the input length. A sparse table lists
only the endpoints of edges, with each color reduced by one. We charge one for every vertex,
then add the table entries to `n` using the target field of the PARTITION reduction. We check
all pairs of rows, so even if a vertex occurs several times any choice of its row works.

An independent GRAPH COLORING certificate checks the graph format: any feasible coloring uses
colors at most `K`. Both checks operate on the original input, including noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticSum

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring (GraphColoringInstance Graph)
open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- `vs` and `ds` give the vertex and the excess over one in each row. -/
private def Valid (i : GraphColoringInstance) (vs ds : List ℕ) : Prop :=
  0 < i.2.2 ∧ i.1 + ds.sum ≤ i.2.2 ∧ vs.length = ds.length ∧
    (∀ e ∈ i.2.1, e.1 ∈ vs ∧ e.2 ∈ vs) ∧
    ∀ p ∈ vs.zip ds, ∀ q ∈ vs.zip ds, (p.1, q.1) ∈ i.2.1 → p.2 ≠ q.2

private theorem soundTable {n K : ℕ} {es : List (ℕ × ℕ)} {vs ds : List ℕ}
    (h : Valid (n, es, K) vs ds) : ChromaticSumFeasible (n, es, K) := by
  classical
  obtain ⟨-, hsum, hlen, hcover, hsep⟩ := h
  let rows := vs.zip ds
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ vs
  have obtainRow (v : S) : ∃ j : Fin rows.length, (rows.get j).1 = v.val.val := by
    have hv : v.val.val ∈ vs := (Finset.mem_filter.mp v.property).2
    rw [← List.map_fst_zip hlen.le] at hv
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨j, he⟩
  choose idx hid using obtainRow
  let d (v : Fin n) := if hv : v ∈ S then (rows.get (idx ⟨v, hv⟩)).2 else 0
  have row (v : Fin n) (hv : v.val ∈ vs) : (v.val, d v) ∈ rows := by
    have hs : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    refine List.mem_iff_get.mpr ⟨idx ⟨v, hs⟩, Prod.ext (hid ⟨v, hs⟩) ?_⟩
    simp [d, hs]
  have sep (u v : Fin n) (he : (u.val, v.val) ∈ es) : d u ≠ d v :=
    hsep _ (row u (hcover _ he).1) _ (row v (hcover _ he).2) he
  have hinj : Function.Injective idx := by
    intro u v huv
    apply Subtype.ext
    apply Fin.ext
    rw [← hid u, ← hid v, huv]
  have hcost : ∑ v, d v ≤ ds.sum := by
    calc
      ∑ v, d v = ∑ v ∈ S, d v :=
        (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by simp [d, hv]).symm
      _ = ∑ v : S, d v := (Finset.sum_attach S d).symm
      _ ≤ ∑ j, (rows.get j).2 := Finset.sum_le_sum_of_injOn idx hinj.injOn
        (Finset.subset_univ _) (fun v _ => by simp [d, v.property]) (fun _ _ _ => Nat.zero_le _)
      _ = ds.sum := by
        rw [← List.sum_ofFn, ← Function.comp_def (f := Prod.snd) (g := rows.get),
          ← List.map_ofFn, List.ofFn_get, List.map_snd_zip hlen.ge]
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨d v + 1, by omega⟩) ?_, ?_⟩
  · intro u v hadj heq
    change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at hadj
    have hd : d u = d v := Nat.succ.inj (congrArg PNat.val heq)
    exact hadj.2.elim (fun he => sep u v he hd) (fun he => sep v u he hd.symm)
  · change ∑ v, (d v + 1) ≤ K
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    exact (Nat.add_comm _ n).le.trans ((Nat.add_le_add_left hcost n).trans hsum)

/-- Compress the excesses in order on the incident vertices. Their ranks do not exceed the
original excesses, so the cost cannot increase. -/
private theorem shortTable {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, K)) (hw : WellFormed (n, es, K))
    (hf : ChromaticSumFeasible (n, es, K)) :
    ∃ vs ds : List ℕ, Valid (n, es, K) vs ds ∧
      (bitEncode (vs, ds)).length ≤ 30 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := hf
  let ends := es.flatMap fun e => [e.1, e.2]
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ ends
  let a (v : Fin n) := (c v : ℕ) - 1
  have ha_eq (v : Fin n) : 1 + a v = (c v : ℕ) := Nat.add_sub_of_le (c v).property
  let colors := S.image a
  let d (v : Fin n) := (colors.filter (· < a v)).card
  have hS : S.card ≤ 2 * x.length := by
    have hsub : S.image Fin.val ⊆ ends.toFinset := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have hem := decoded_middle_list_length_le hx
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    refine (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans ?_)
    simpa [ends, List.length_flatMap, Nat.mul_comm] using Nat.mul_le_mul_left 2 hem
  have hmono : StrictMonoOn (fun t => (colors.filter (· < t)).card) (colors : Set ℕ) := by
    intro b hb z _ hbz
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ fun _ _ hy => lt_trans hy hbz, fun h => ?_⟩
    exact lt_irrefl b (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hb, hbz⟩))).2
  have hd (v : Fin n) : d v ≤ a v := by
    simpa using Finset.card_le_card (s := colors.filter (· < a v)) (t := Finset.range (a v))
      (fun _ hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
  let vs := S.toList.map Fin.val
  let ds := S.toList.map d
  refine ⟨vs, ds, ⟨hw.2, ?_, by simp [vs, ds], ?_, ?_⟩, ?_⟩
  · have hs : ds.sum ≤ ∑ v, a v := by
      unfold ds
      rw [← List.sum_toFinset d (Finset.nodup_toList S), Finset.toList_toFinset]
      exact (Finset.sum_le_sum fun v _ => hd v).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    calc
      n + ds.sum ≤ n + ∑ v, a v := Nat.add_le_add_left hs n
      _ = ∑ v, (1 + a v) := by simp [Finset.sum_add_distrib]
      _ = ∑ v, (c v : ℕ) := Finset.sum_congr rfl fun v _ => ha_eq v
      _ ≤ K := hc
  · intro e he
    have h := hw.1.2 e he
    have mem (u : ℕ) (hu : u < n) (he' : u ∈ ends) : u ∈ vs := by
      refine List.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_toList.mpr ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
    exact ⟨mem _ h.1 (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
      mem _ h.2.1 (List.mem_flatMap.mpr ⟨e, he, by simp⟩)⟩
  · unfold vs ds
    rw [List.zip_map']
    intro p hp q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    intro he heq
    have ha : a u = a v := hmono.injOn
      (Finset.mem_image_of_mem a (Finset.mem_toList.mp hu))
      (Finset.mem_image_of_mem a (Finset.mem_toList.mp hv)) heq
    have hne := (hw.1.2 _ he).2.2.1
    apply c.valid (v := u) (w := v) ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    exact PNat.eq ((ha_eq u).symm.trans ((congrArg (1 + ·) ha).trans (ha_eq v)))
  · have hn : n.size ≤ x.length + 1 := by
      obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
      rw [← Option.some.inj hp, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
      rw [List.length_append, length_delimit]
      omega
    have hv := list_nat_encode_length_le vs (x.length + 1) (by
      intro u hu
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
      exact (Nat.size_le_size v.isLt.le).trans hn)
    have hd' := list_nat_encode_length_le ds (x.length + 1) (by
      intro b hb
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
      have hdn : d v ≤ n := (Finset.card_filter_le _ _).trans <|
        Finset.card_image_le.trans (by simpa using Finset.card_le_univ S)
      exact (Nat.size_le_size hdn).trans hn)
    have hvlen : vs.length = S.card := by simp [vs]
    have hdlen : ds.length = S.card := by simp [ds]
    rw [hvlen] at hv
    rw [hdlen] at hd'
    change (delimit (bitEncode vs) ++ bitEncode ds).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith [Nat.mul_le_mul_right (2 * (x.length + 1) + 1) hS]

/-! ### Checking the table on raw bit strings -/

private abbrev Bits := List Bool

private def same (u v : Bits) : Bool := decide (decodeNat u = decodeNat v)

private def covered (vs e : Bits) : Bool :=
  anyF same (firstFrame e) vs && anyF same (afterFrame e) vs

/-- `uv` is not the directed edge `e`. -/
private def miss (uv e : Bits) : Bool :=
  !(same (firstFrame uv) (firstFrame e) && same (afterFrame uv) (afterFrame e))

/-- Check row `(v,b)` against a row `(u,a)` and edge list packed as `(u,a,E)`. -/
private def apart (ctx v b : Bits) : Bool :=
  !same (firstFrame (afterFrame ctx)) b ||
    allF miss (delimit (firstFrame ctx) ++ v) (afterFrame (afterFrame ctx))

private def checkRow (ctx u a : Bits) : Bool :=
  all2 apart (delimit u ++ (delimit a ++ firstFrame ctx))
    (firstFrame (afterFrame ctx)) (afterFrame (afterFrame ctx))

private def checkTable (x t : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let total := firstFrame (Partition.reduceToSubsetSum (delimit (firstFrame x) ++ afterFrame t))
  decide (decodeNat [] < decodeNat K) && !decide (decodeNat K < decodeNat total) &&
    allF covered (firstFrame t) E &&
    all2 checkRow (delimit E ++ t) (firstFrame t) (afterFrame t)

private theorem covered_eq {V e : Bits} {vs : List ℕ} {p : ℕ × ℕ}
    (hV : bitDecode V = some vs) (he : bitDecode e = some p) :
    covered V e = decide (p.1 ∈ vs ∧ p.2 ∈ vs) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  have mem (u : Bits) : anyF same u V = decide (decodeNat u ∈ vs) := by
    rw [anyF_decode (Q := fun a => decide (decodeNat u = a)) hV
      (fun _ _ ha => by rw [same, Option.some.inj ha])]
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true]
  rw [covered, mem, mem, Option.some.inj h₁, Option.some.inj h₂, Bool.eq_iff_iff]
  simp

private theorem apart_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (u a v b : Bits) :
    apart (delimit u ++ (delimit a ++ E)) v b =
      decide ((decodeNat u, decodeNat v) ∈ es → decodeNat a ≠ decodeNat b) := by
  have hm : allF miss (delimit u ++ v) E = decide ((decodeNat u, decodeNat v) ∉ es) := by
    rw [allF_decode (Q := fun e => decide ((decodeNat u, decodeNat v) ≠ e)) hE ?_]
    · rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun h he => h _ he rfl, fun h _ he heq => h (heq.symm ▸ he)⟩
    · intro e p hp
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      simp [miss, same, Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]
  simp only [apart, firstFrame_delimit, afterFrame_delimit, hm, same]
  simp [imp_iff_not_or, or_comm]

private theorem row_eq {E t : Bits} {es : List (ℕ × ℕ)} {vs ds : List ℕ}
    (hE : bitDecode E = some es) (ht : bitDecode t = some (vs, ds)) (u a : Bits) :
    checkRow (delimit E ++ t) u a = (decide (vs.length = ds.length) &&
      (vs.zip ds).all fun q => decide ((decodeNat u, q.1) ∈ es → decodeNat a ≠ q.2)) := by
  obtain ⟨hV, hD⟩ := decode_pair_fields ht
  simp only [checkRow, firstFrame_delimit, afterFrame_delimit]
  refine all2_decode (Q := fun v b => decide ((decodeNat u, v) ∈ es → decodeNat a ≠ b)) hV hD ?_
  intro v b _ _ hv hb
  rw [apart_eq hE, Option.some.inj hv, Option.some.inj hb]

private theorem total_eq {N D : Bits} {ds : List ℕ} (hD : bitDecode D = some ds) :
    decodeNat (firstFrame (Partition.reduceToSubsetSum (delimit N ++ D))) =
      decodeNat N + ds.sum := by
  have h : bitDecode (α := List ℕ) (delimit N ++ D) = some (decodeNat N :: ds) := by
    rw [decode_list_nat, blocks_delimit]
    rw [decode_list_nat] at hD
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hD
    rw [hb]
    rfl
  rw [Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private theorem checkTable_iff {x t : Bits} {i : GraphColoringInstance} {vs ds : List ℕ}
    (hx : bitDecode x = some i) (ht : bitDecode t = some (vs, ds)) :
    checkTable x t = true ↔ Valid i vs ds := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hN, hrest⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hrest
  obtain ⟨hV, hD⟩ := decode_pair_fields ht
  simp only [checkTable, total_eq hD, Option.some.inj hN, Option.some.inj hK,
    allF_decode hE fun _ _ he => covered_eq hV he]
  rw [all2_decode (Q := fun u a => decide (vs.length = ds.length) &&
    (vs.zip ds).all fun q => decide ((u, q.1) ∈ es → a ≠ q.2)) hV hD
    (fun _ _ _ _ hu ha => by rw [row_eq hE ht, Option.some.inj hu, Option.some.inj ha])]
  rw [show decodeNat [] = 0 from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, List.all_eq_true, Valid]
  constructor
  · rintro ⟨⟨⟨hk, hsum⟩, hc⟩, hlen, hs⟩
    exact ⟨hk, hsum, hlen, hc, fun p hp => (hs p hp).2⟩
  · rintro ⟨hk, hsum, hlen, hc, hs⟩
    exact ⟨⟨⟨hk, hsum⟩, hc⟩, hlen, fun p hp => ⟨hlen, hs p hp⟩⟩

/-! ### Polynomial time on all inputs -/

private def verify (q : Bits × Bits) : Bool :=
  let t := afterFrame q.2
  gcCheck q.1 (firstFrame q.2) && (bitDecode (α := List ℕ × List ℕ) t).isSome &&
    checkTable q.1 t

private theorem polyTable {X T : Bits → Bits} (hx : IsPolyTime X) (ht : IsPolyTime T) :
    IsPolyTime fun s => checkTable (X s) (T s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have heq : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := polyNatEq F A
  have hcov : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF heq (A.comp F) F) (polyAnyF heq (A.comp A) F)
  have hmiss : IsPolyTime fun s => miss (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A)))
  have hap : IsPolyTime fun s => apart (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq ((F.comp A).comp F) (A.comp A)))
      (polyAllF hmiss (polyPack (F.comp F) (A.comp F)) ((F.comp A).comp A))
  have hr : IsPolyTime fun s => checkRow (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hap (polyPack (A.comp F) (polyPack (A.comp A) (F.comp F)))
      ((F.comp A).comp F) ((F.comp A).comp A)
  have hE := (hx.comp A).comp F
  have hK := (hx.comp A).comp A
  have hV := ht.comp F
  have hD := ht.comp A
  have htotal := ((polyPack (hx.comp F) hD).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp F
  have hpos := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hK
  exact combine Bool.and (combine Bool.and (combine Bool.and hpos (polyNotB (polyNatLt hK htotal)))
    (polyAllF hcov hV hE)) (polyAll2 hr (polyPack hE ht) hV hD)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ht := hw.comp polyAfterFrame
  have hl := polyDecodable_list polyDecodable_nat
  have hgc := (StreamScan.polyPair hx (hw.comp polyFirstFrame)).comp isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and hgc (polyDecodable_prod hl hl _ ht))
    (polyTable hx ht)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem colorable {i : GraphColoringInstance} (hf : ChromaticSumFeasible i) :
    GraphColoring.GraphColoringFeasible i := by
  obtain ⟨c, hsum⟩ := hf
  have hb (v : Fin i.1) : (c v : ℕ) ≤ i.2.2 :=
    (Finset.single_le_sum (f := fun u => (c u : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)).trans hsum
  have he (v : Fin i.1) : 1 + ((c v : ℕ) - 1) = (c v : ℕ) := Nat.add_sub_of_le (c v).property
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v : ℕ) - 1, ?_⟩) ?_⟩
  · exact lt_of_lt_of_le (Nat.sub_lt (c v).property Nat.one_pos) (hb v)
  · intro u v huv h
    exact c.valid huv (PNat.eq ((he u).symm.trans
      ((congrArg (1 + ·) (congrArg Fin.val h)).trans (he v))))

/-- **CHROMATIC SUM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chromaticSum_mem_NP :
    chromaticSumDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 61 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [chromaticSumDec, hx, verify, gcCheck]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [chromaticSumDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨vs, ds, hv, ht⟩ := shortTable hx hw hf
      have hg : GraphColoring.graphColoringDec x = true := by
        simp only [GraphColoring.graphColoringDec, hx, decide_eq_true_eq]
        exact ⟨hw.1, colorable hf⟩
      obtain ⟨g, hlen, hcheck⟩ := (graphColoringDec_iff x).mp hg
      refine ⟨delimit g ++ bitEncode (vs, ds), ?_, ?_⟩
      · rw [eval_witnessBound] at hlen
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have hpos : 0 < (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        omega
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, hcheck, bitDecode_bitEncode,
          Option.isSome_some, Bool.true_and]
        exact (checkTable_iff hx (bitDecode_bitEncode _)).mpr hv
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨hg, ⟨⟨vs, ds⟩, ht⟩⟩, hv⟩ := h
      have hvalid := (checkTable_iff hx ht).mp hv
      unfold gcCheck at hg
      rw [hx] at hg
      cases hc : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [hc] at hg
      | some cs =>
        rw [hc] at hg
        exact ⟨⟨(sound hg).1, hvalid.1⟩, soundTable hvalid⟩

end MetaMathlibExt.Complexity.NPComplete.ChromaticSum
