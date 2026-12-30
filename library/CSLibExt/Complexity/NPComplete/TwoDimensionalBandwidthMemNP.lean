/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# 2-DIMENSIONAL BANDWIDTH belongs to NP

A certificate is a list of triples `(vertex, x, y)` of natural numbers. The verifier checks
that two records have the same vertex exactly when they have the same position and that each
edge has both endpoints recorded at grid distance at most the given bound. Vertices outside
the edge list need no records. A yes-instance encoded by `x` has a certificate of at most
`20 (|x| + 1)²` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Bandwidth (BandwidthInstance WellFormed)
open StatMech.Lattice (Site)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Bits := List Bool

private def site (p : ℕ × ℕ) : Site 2 := fun j => if j = 0 then p.1 else p.2

private def Valid (es : List (ℕ × ℕ)) (k : ℕ) (rs : List Row) : Prop :=
  (∀ a ∈ rs, ∀ b ∈ rs, a.1 = b.1 ↔ a.2 = b.2) ∧
  ∀ e ∈ es, ∃ a ∈ rs, ∃ b ∈ rs, a.1 = e.1 ∧ b.1 = e.2 ∧
    ∑ j, (site a.2 j - site b.2 j).natAbs ≤ k

variable {n k : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}

/-! ### Extending a sparse placement -/

private theorem sound (hr : Valid es k rs) : TwoDimensionalBandwidthFeasible (n, es, k) := by
  classical
  let recorded (v : Fin n) := ∃ p, (v.val, p) ∈ rs
  let f (v : Fin n) : Site 2 :=
    if h : recorded v then site h.choose else fun _ => -((v.val : ℤ) + 1)
  have read (v : Fin n) (a : Row) (ha : a ∈ rs) (hv : a.1 = v.val) : f v = site a.2 := by
    have h : recorded v := ⟨a.2, hv ▸ ha⟩
    simp only [f, h, ↓reduceDIte]
    exact congrArg site ((hr.1 _ h.choose_spec a ha).mp hv.symm)
  have edge (u v : Fin n) (he : (u.val, v.val) ∈ es) :
      ∑ j, (f u j - f v j).natAbs ≤ k := by
    obtain ⟨a, ha, b, hb, hu, hv, h⟩ := hr.2 _ he
    rwa [read u a ha hu, read v b hb hv]
  refine ⟨f, ?_, fun u v h => ?_⟩
  · intro u v huv
    have hx := congrFun huv 0
    have hy := congrFun huv 1
    apply Fin.ext
    by_cases hu : recorded u <;> by_cases hv : recorded v <;>
      simp only [f, hu, hv, ↓reduceDIte, site, one_ne_zero, ↓reduceIte, Nat.cast_inj] at hx hy
    · exact (hr.1 _ hu.choose_spec _ hv.choose_spec).mpr (Prod.ext hx hy)
    all_goals omega
  · rcases h.2 with h | h
    · exact edge u v h
    · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (edge v u h)
      rw [← Int.natAbs_neg, neg_sub]

/-! ### Compressing an arbitrary integer placement -/

private theorem compress (f : Fin n → ℤ) : ∃ g : Fin n → ℕ,
    (∀ u, g u ≤ n) ∧ (∀ u v, g u = g v → f u = f v) ∧
    ∀ u v, ((g u : ℤ) - g v).natAbs ≤ (f u - f v).natAbs := by
  let s := Finset.univ.image f
  let below (u : Fin n) := s.filter (· < f u)
  let g (u : Fin n) := (below u).card
  have step (u v : Fin n) (h : f u < f v) : g u < g v ∧ g v - g u ≤ (f v - f u).toNat := by
    have sub : below u ⊆ below v := fun x hx => by
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs, hl.trans h⟩
    have diff : below v \ below u ⊆ Finset.Ico (f u) (f v) := by
      intro x hx
      obtain ⟨hv, hu⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt fun h' => hu (Finset.mem_filter.mpr ⟨hs, h'⟩), hl⟩
    refine ⟨Finset.card_lt_card ⟨sub, fun back => ?_⟩, ?_⟩
    · have hm : f u ∈ s := Finset.mem_image_of_mem f (Finset.mem_univ u)
      exact lt_irrefl _ (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨hm, h⟩))).2
    · simpa only [Finset.card_sdiff_of_subset sub, Int.card_Ico] using Finset.card_le_card diff
  refine ⟨g, fun u => (Finset.card_filter_le _ _).trans ?_, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := f)
  · intro u v he
    rcases lt_trichotomy (f u) (f v) with h | h | h
    · exact ((step u v h).1.ne he).elim
    · exact h
    · exact ((step v u h).1.ne he.symm).elim
  · intro u v
    by_cases h : f u = f v
    · simp [g, below, h]
    rcases lt_or_gt_of_ne h with h | h
    · have := step u v h
      omega
    · have := step v u h
      omega

private theorem complete (hw : WellFormed (n, es, k))
    (hf : TwoDimensionalBandwidthFeasible (n, es, k)) :
    ∃ rs, Valid es k rs ∧ rs.length = 2 * es.length ∧
      ∀ a ∈ rs, a.1 ≤ n ∧ a.2.1 ≤ n ∧ a.2.2 ≤ n := by
  obtain ⟨f, hinj, hdist⟩ := hf
  obtain ⟨x, bx, ix, dx⟩ := compress (n := n) fun u => f u 0
  obtain ⟨y, by', iy, dy⟩ := compress (n := n) fun u => f u 1
  let pos (v : Fin n) := (x v, y v)
  have inj : Function.Injective pos := by
    intro u v h
    apply hinj
    funext j
    fin_cases j
    · exact ix u v (congrArg Prod.fst h)
    · exact iy u v (congrArg Prod.snd h)
  let vs := es.map Prod.fst ++ es.map Prod.snd
  have bound (v : ℕ) (hv : v ∈ vs) : v < n := by
    rcases List.mem_append.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  let row (v : ℕ) : Row := (v, if h : v < n then pos ⟨v, h⟩ else (0, 0))
  refine ⟨vs.map row, ⟨?_, ?_⟩, by simp [vs, two_mul], ?_⟩
  · simp only [List.forall_mem_map]
    intro u hu v hv
    simp only [row, bound u hu, bound v hv, ↓reduceDIte, inj.eq_iff, Fin.mk.injEq]
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2, hv⟩
    have d := hdist u v ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    refine ⟨row e.1, List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem he)),
      row e.2, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem he)), rfl, rfl, ?_⟩
    rw [Fin.sum_univ_two] at d ⊢
    simpa [row, hu, hv, pos, site, u, v] using (Nat.add_le_add (dx u v) (dy u v)).trans d
  · simp only [List.forall_mem_map]
    intro v hv
    have h := bound v hv
    simp only [row, h, ↓reduceDIte, pos]
    exact ⟨h.le, bx _, by' _⟩

private theorem witness_length {x : Bits} (hx : bitDecode x = some (n, es, k))
    (hl : rs.length = 2 * es.length) (hb : ∀ a ∈ rs, a.1 ≤ n ∧ a.2.1 ≤ n ∧ a.2.2 ≤ n) :
    (bitEncode rs).length ≤ 20 * (x.length + 1) ^ 2 := by
  have hs : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hp : decodeNat p = n), List.length_append, length_delimit]
    exact (MaximumWeightConnectedSubgraph.size_decodeNat_le p).trans (by omega)
  have bl (ls : List Row) (h : ∀ a ∈ ls, a.1 ≤ n ∧ a.2.1 ≤ n ∧ a.2.2 ≤ n) :
      (bitEncode ls).length ≤ ls.length * (10 * x.length + 5) := by
    induction ls with
    | nil => simp; rfl
    | cons a ls ih =>
      obtain ⟨hu, hv, hw⟩ := h a List.mem_cons_self
      have h₁ := (Nat.size_le_size hu).trans hs
      have h₂ := (Nat.size_le_size hv).trans hs
      have h₃ := (Nat.size_le_size hw).trans hs
      have ht := ih fun b hm => h b (List.mem_cons_of_mem _ hm)
      change (delimit (delimit (bitEncode a.1) ++ bitEncode a.2) ++ bitEncode ls).length ≤ _
      rw [List.length_append, length_delimit, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.bitEncode_pair_nat_length,
        List.length_cons, Nat.add_mul]
      omega
  refine (bl rs hb).trans ?_
  rw [hl]
  have := decoded_middle_list_length_le hx
  nlinarith

/-! ### The verifier on framed bit strings -/

private def row (s : Bits) : Row :=
  (decodeNat (firstFrame s), decodeNat (firstFrame (afterFrame s)),
    decodeNat (afterFrame (afterFrame s)))

private theorem row_eq {s : Bits} {a : Row} (h : bitDecode s = some a) : row s = a := by
  obtain ⟨hu, hp⟩ := decode_pair_fields h
  obtain ⟨hx, hy⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj hu) (Prod.ext (Option.some.inj hx) (Option.some.inj hy))

private def agree (a b : Row) : Bool :=
  decide (a.1 = b.1) == (decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2))

private def compatible (w a : Bits) : Bool :=
  allF (fun b c => agree (row b) (row c)) a w

private theorem compatible_iff {w : Bits} (hw : bitDecode w = some rs) :
    allF compatible w w = true ↔ ∀ a ∈ rs, ∀ b ∈ rs, a.1 = b.1 ↔ a.2 = b.2 := by
  rw [allF_decode hw (Q := fun a => rs.all (agree a)) ?_]
  · have ha (a b : Row) : agree a b = true ↔ (a.1 = b.1 ↔ a.2 = b.2) := by
      rw [agree, beq_iff_eq, Bool.eq_iff_iff, Bool.and_eq_true, Prod.ext_iff]
      simp only [decide_eq_true_eq]
    simp only [List.all_eq_true, ha]
  · intro s a ha
    exact allF_decode hw fun t b hb => by rw [row_eq ha, row_eq hb]

private def near (k x y z t : ℕ) : Bool :=
  decide (((x : ℤ) - z).natAbs + ((y : ℤ) - t).natAbs ≤ k)

private def covers (k : ℕ) (e : ℕ × ℕ) (a b : Row) : Bool :=
  decide (a.1 = e.1) && decide (b.1 = e.2) && near k a.2.1 a.2.2 b.2.1 b.2.2

-- The inner scan has the first row, the edge and the bound as its parameters.
private def secondRow (c b : Bits) : Bool :=
  let e := firstFrame (afterFrame c)
  covers (decodeNat (afterFrame (afterFrame c)))
    (decodeNat (firstFrame e), decodeNat (afterFrame e)) (row (firstFrame c)) (row b)

private def firstRow (c a : Bits) : Bool :=
  anyF secondRow (delimit a ++ afterFrame c) (firstFrame c)

private def checkEdge (c e : Bits) : Bool :=
  anyF firstRow (delimit (firstFrame c) ++ (delimit e ++ afterFrame c)) (firstFrame c)

private theorem checkEdges_iff {w E K : Bits} (hw : bitDecode w = some rs)
    (he : bitDecode E = some es) (hk : decodeNat K = k) :
    allF checkEdge (delimit w ++ K) E = true ↔
      ∀ e ∈ es, ∃ a ∈ rs, ∃ b ∈ rs, a.1 = e.1 ∧ b.1 = e.2 ∧
        ∑ j, (site a.2 j - site b.2 j).natAbs ≤ k := by
  rw [allF_decode he (Q := fun e => rs.any fun a => rs.any (covers k e a)) ?_]
  · simp [List.all_eq_true, List.any_eq_true, covers, near, Fin.sum_univ_two, site, and_assoc]
  · intro s e hs
    obtain ⟨hu, hv⟩ := decode_pair_fields hs
    simp only [checkEdge, firstFrame_delimit, afterFrame_delimit]
    apply anyF_decode hw
    intro p a ha
    simp only [firstRow, firstFrame_delimit, afterFrame_delimit]
    apply anyF_decode hw
    intro q b hb
    simp only [secondRow, firstFrame_delimit, afterFrame_delimit, row_eq ha, row_eq hb, hk,
      (Option.some.inj hu : decodeNat (firstFrame s) = e.1),
      (Option.some.inj hv : decodeNat (afterFrame s) = e.2)]

open GraphColoring.Verification (gcCheck ok isPolyTime_gcCheck)

-- Use the vertex numbers as colors, so the coloring verifier checks just the graph format.
private def fields (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (bitDecode (α := List Row) w).isSome && gcCheck (delimit N ++ (delimit E ++ N)) E &&
    allF compatible w w && allF checkEdge (delimit w ++ K) E

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BandwidthInstance) q.1).isSome && fields q.1 q.2

private theorem verify_iff {x w : Bits} (hx : bitDecode x = some (n, es, k))
    (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ WellFormed (n, es, k) ∧ Valid es k rs := by
  obtain ⟨hn, h⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields h
  have hg : ok n n es es = true ↔ WellFormed (n, es, k) := by
    refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun h => ?_⟩
    have recs := GraphColoring.Verification.recs_map es id
    rw [List.map_id] at recs
    simp only [ok, recs, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
      List.all_eq_true, List.forall_mem_map, GraphColoring.Verification.single_iff,
      GraphColoring.Verification.allPairs_iff, List.pairwise_map,
      GraphColoring.Verification.pairOk_iff, id_eq]
    refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e he => ?_⟩, h.1.imp_of_mem fun {a b} ha hb hab => ?_⟩
    · obtain ⟨hu, hv, hne, -⟩ := h.2 e he
      exact ⟨hu, hv, hu, hv, hne, hne⟩
    · exact ⟨fun he => hab (Prod.ext he.1 he.2), fun he =>
        (h.2 a ha).2.2.2 ((Prod.ext he.2 he.1 : (a.2, a.1) = b).symm ▸ hb), id, id, id, id⟩
  simp only [verify, fields, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and,
    gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, Option.map_some, hg, compatible_iff hw,
    checkEdges_iff hw he (Option.some.inj hk), Valid, and_assoc]

/-! ### Polynomial time -/

-- Bound both signs of each coordinate difference using only addition and comparison.
private theorem polyNear {K X Y Z T : Bits → Bits} (hk : IsPolyTime K) (hx : IsPolyTime X)
    (hy : IsPolyTime Y) (hz : IsPolyTime Z) (ht : IsPolyTime T) :
    IsPolyTime fun s => near (decodeNat (K s)) (decodeNat (X s)) (decodeNat (Y s))
      (decodeNat (Z s)) (decodeNat (T s)) := by
  have bound {A B : Bits → Bits} (ha : IsPolyTime A) (hb : IsPolyTime B) :=
    polyNotB (polyNatLt (polyEncodeAdd ha hk) hb)
  have hxy := polyEncodeAdd hx hy
  have hzt := polyEncodeAdd hz ht
  have hxt := polyEncodeAdd hx ht
  have hzy := polyEncodeAdd hz hy
  have h := combine Bool.and (combine Bool.and (bound hxy hzt) (bound hzt hxy))
    (combine Bool.and (bound hxt hzy) (bound hzy hxt))
  convert h using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp only [near, decode_encodeNat, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem polyCompatible :
    IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) := by
  refine polyAllF (P := fun b c => agree (row b) (row c)) ?_ polyAfterFrame polyFirstFrame
  have ha := polyFirstFrame.comp polyAfterFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  exact combine (· == ·) (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (combine Bool.and
      (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
      (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)))

private theorem polyCheckEdge : IsPolyTime fun s => checkEdge (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hw := hf.comp hf
  have he := hf.comp ht
  have h₂ : IsPolyTime fun s => secondRow (firstFrame s) (afterFrame s) := by
    have ha := hw.comp ht
    have hb := ht.comp ht
    have hE := he.comp hf
    exact combine Bool.and (combine Bool.and (polyNatEq (hw.comp hf) (hE.comp hf))
      (polyNatEq (ht.comp hf) (hE.comp ht))) (polyNear (he.comp ht)
        (ha.comp hf) (ha.comp ht) (hb.comp hf) (hb.comp ht))
  have h₁ : IsPolyTime fun s => firstRow (firstFrame s) (afterFrame s) :=
    polyAnyF h₂ (polyPack ht he) hw
  exact polyAnyF h₁ (polyPack hw (polyPack ht he)) hw

private theorem polyVerify : IsPolyTime verify := by
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable BandwidthInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat)
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp unpack
  have hw := polyAfterFrame.comp unpack
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hr := polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck
  have checks := combine Bool.and (combine Bool.and (combine Bool.and (hr _ hw) hg)
    (polyAllF polyCompatible hw hw)) (polyAllF polyCheckEdge (polyPack hw hk) he)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (hi _ hx) checks)
  rintro ⟨x, w⟩
  change verify (StreamScan.unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
    StreamScan.unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = verify (x, w)
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

/-- **2-DIMENSIONAL BANDWIDTH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoDimensionalBandwidth_mem_NP :
    twoDimensionalBandwidthDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BandwidthInstance) x with
  | none => simp [twoDimensionalBandwidthDec, hx, verify]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [twoDimensionalBandwidthDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hr, hl, hb⟩ := complete hw hf
      exact ⟨bitEncode rs, witness_length hx hl hb,
        (verify_iff hx (bitDecode_bitEncode rs)).mpr ⟨hw, hr⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, fields, hw] at hv
      | some rs =>
        obtain ⟨hg, hr⟩ := (verify_iff hx hw).mp hv
        exact ⟨hg, sound hr⟩

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth
