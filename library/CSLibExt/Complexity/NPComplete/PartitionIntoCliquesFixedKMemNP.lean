/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO CLIQUES for a fixed bound belongs to NP

Although the vertex count `n` is binary, a yes-instance with `m` edges has at most `2m + k`
vertices: isolated vertices must be in distinct blocks. Thus we may list all vertices with their
block labels in the certificate. We check that there are `n` records, with strictly increasing
keys below `n`, and that equally labelled distinct vertices are joined. To check the edge list
itself, use the GRAPH COLORING verifier with the identity coloring: the edges are their own
certificate. All loops scan frames of the input or certificate, never a range given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (Graph PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst gcCheck_eq
  keyLtRaw decode_shift)
open GraphColoring.Verification (ok gcCheck)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem vertex_bound {n k : ℕ} {es : List (ℕ × ℕ)}
    (hf : PartitionIntoCliquesFeasible (n, es, k)) : n ≤ 2 * es.length + k := by
  obtain ⟨t, ht, c, hc⟩ := hf
  let ends := (es.map Prod.fst).toFinset ∪ (es.map Prod.snd).toFinset
  let used := fun v : Fin n => v.val ∈ ends
  have hu : (Finset.univ.filter used).card ≤ ends.card :=
    Finset.card_le_card_of_injOn Fin.val (fun _ hv => (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h => Fin.ext h)
  have he : ends.card ≤ 2 * es.length := by
    refine (Finset.card_union_le _ _).trans ?_
    simpa [two_mul] using Nat.add_le_add (List.toFinset_card_le (es.map Prod.fst))
      (List.toFinset_card_le (es.map Prod.snd))
  have hi : (Finset.univ.filter fun v => ¬used v).card ≤ (Finset.univ : Finset (Fin t)).card := by
    refine Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _) ?_
    intro u hu' v _ huv
    by_contra hne
    have ha : (Graph (n, es, k)).Adj u v := hc (c v) huv rfl hne
    apply (Finset.mem_filter.mp hu').2
    rcases ha.2 with h | h
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
  have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) used
  simp only [Finset.card_univ, Fintype.card_fin] at hi total
  exact total ▸ Nat.add_le_add (hu.trans he) (hi.trans ht)

open GraphColoring.Verification in
private theorem identity_ok {n : ℕ} {es : List (ℕ × ℕ)} (hw : GraphColoring.WellFormed (n, es, n)) :
    ok n n es es = true := by
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, true_and, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map]
  refine ⟨⟨eq_or_ne n 0, fun e he => ?_⟩, hw.1.imp_of_mem fun {a b} ha hb hab => ?_⟩
  · obtain ⟨hu, hv, hne, _⟩ := hw.2 e he
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · rw [pairOk_iff]
    refine ⟨fun h => hab (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hw.2 a ha).2.2.2 (by rwa [show (a.2, a.1) = b from Prod.ext h.2 h.1])

private def joins (u v : ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

private def compatible (es : List (ℕ × ℕ)) (a b : ℕ × ℕ) : Bool :=
  decide (a.1 = b.1) || !decide (a.2 = b.2) || es.any (joins a.1 b.1)

private theorem compatible_iff (es : List (ℕ × ℕ)) (a b : ℕ × ℕ) :
    compatible es a b = true ↔
      a.1 = b.1 ∨ a.2 ≠ b.2 ∨ (a.1, b.1) ∈ es ∨ (b.1, a.1) ∈ es := by
  simp only [compatible, joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, or_assoc]
  simp_rw [← Prod.ext_iff (y := (a.1, b.1)), ← Prod.ext_iff (y := (b.1, a.1))]
  simp [and_or_left, exists_or]

private def check (k n K : ℕ) (es rs : List (ℕ × ℕ)) : Bool :=
  decide (K = k) && !decide (n < K) && ok n n es es && decide (rs.length = n) &&
    ascending Prod.fst rs (n, 0) && rs.all (fun r => decide (r.2 < K)) &&
    rs.all fun a => rs.all (compatible es a)

private theorem sound {k n K : ℕ} (hk : 3 ≤ k) {es rs : List (ℕ × ℕ)}
    (h : check k n K es rs = true) :
    WellFormed k (n, es, K) ∧ PartitionIntoCliquesFeasible (n, es, K) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, ascending_iff, compatible_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hK, hn⟩, he⟩, hl⟩, _, hp, hb⟩, hc⟩, hpairs⟩ := h
  have hmem (v : Fin n) : ∃ j : Fin K, (v.val, j.val) ∈ rs := by
    have hv : v.val ∈ rs.map Prod.fst := mem_of_pairwise hp (by simpa using hb)
      (by simpa using hl) v.isLt
    obtain ⟨r, hr, hv'⟩ := List.mem_map.mp hv
    exact ⟨⟨r.2, hc r hr⟩, by rw [← hv']; exact hr⟩
  choose c hmem using hmem
  have hpos : 0 < K := by omega
  refine ⟨⟨⟨(GraphColoring.Verification.sound he).1, hpos, le_of_not_gt hn⟩, hK⟩,
    K, le_rfl, c, ?_⟩
  intro j u hu v hv hne
  have huv : c u = c v := Eq.trans hu (Eq.symm hv)
  exact ⟨hne, ((hpairs _ (hmem u) _ (hmem v)).resolve_left
    (fun h => hne (Fin.ext h))).resolve_left (not_not.mpr (congrArg Fin.val huv))⟩

private theorem complete {n k : ℕ} {es : List (ℕ × ℕ)}
    (hw : PartitionIntoCliques.WellFormed (n, es, k))
    (hf : PartitionIntoCliquesFeasible (n, es, k)) :
    ∃ rs, check k n k es rs = true ∧ (bitEncode rs).length ≤ n * (6 * n + 3) := by
  obtain ⟨t, ht, c, hc⟩ := hf
  let rs := (List.finRange n).map fun v => (v.val, (c v).val)
  have hl : rs.length = n := by simp [rs]
  have hb : ∀ r ∈ rs, r.1 < n ∧ r.2 < k := by
    simp only [rs, List.forall_mem_map]
    exact fun v _ => ⟨v.isLt, (c v).isLt.trans_le ht⟩
  have hn : 0 < n := hw.2.1.trans_le hw.2.2
  refine ⟨rs, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, ascending_iff, List.all_eq_true, compatible_iff]
    refine ⟨⟨⟨⟨⟨⟨True.intro, not_lt.mpr hw.2.2⟩, identity_ok hw.1⟩, hl⟩, ?_, ?_,
      fun r hr => (hb r hr).1⟩, fun r hr => (hb r hr).2⟩, ?_⟩
    · exact List.ne_nil_of_length_pos (by omega)
    · rw [List.pairwise_map, List.pairwise_map]
      exact List.pairwise_lt_finRange n
    · simp only [rs, List.forall_mem_map]
      intro u _ v _
      by_cases huv : u = v
      · exact Or.inl (congrArg Fin.val huv)
      by_cases hcol : c u = c v
      · have ha : (Graph (n, es, k)).Adj u v := hc (c v) hcol rfl huv
        exact Or.inr (Or.inr ha.2)
      exact Or.inr (Or.inl (fun h => hcol (Fin.ext h)))
  · have bound := GraphColoring.Verification.witness_length_le rs n fun r hr =>
      ⟨(hb r hr).1, (hb r hr).2.trans_le hw.2.2⟩
    rwa [hl] at bound

/-! ### Checking the original bit strings -/

-- The context `p` contains the two vertices, and `e` is an edge from the input.
private def joinsRaw (p e : List Bool) : Bool :=
  joins (decodeNat (firstFrame p)) (decodeNat (afterFrame p))
    (decodeNat (firstFrame e), decodeNat (afterFrame e))

-- Compare the record `b` with the record in the first frame of `p`. The remaining frames
-- of `p` are the edges to search when the two block labels agree.
private def compareRaw (p b : List Bool) : Bool :=
  let a := firstFrame p
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    !decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) ||
    anyF joinsRaw (delimit (firstFrame a) ++ firstFrame b) (afterFrame p)

private def rowRaw (p a : List Bool) : Bool :=
  allF compareRaw (delimit a ++ firstFrame p) (afterFrame p)

private def fields (k : ℕ) (N E K R : List Bool) : Bool :=
  decide (decodeNat K = decodeNat (encodeNat k)) && !decide (decodeNat N < decodeNat K) &&
    gcCheck (gcInst N E) E && frameCountEq N R &&
    all2 keyLtRaw [] R (afterFrame R ++ delimit (delimit N ++ [])) &&
    allF (fun d r => decide (decodeNat (afterFrame r) < decodeNat d)) K R &&
    allF rowRaw (delimit E ++ R) R

private def verify (k : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome &&
    fields k (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

private theorem compareRaw_eq {E a b : List Bool} {es : List (ℕ × ℕ)} {r s : ℕ × ℕ}
    (he : bitDecode E = some es) (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    compareRaw (delimit a ++ E) b = compatible es r s := by
  obtain ⟨hu, hi⟩ := decode_pair_fields ha
  obtain ⟨hv, hj⟩ := decode_pair_fields hb
  simp only [compareRaw, compatible, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj hu, Option.some.inj hv, Option.some.inj hi, Option.some.inj hj]
  congr 1
  refine anyF_decode he fun e f hef => ?_
  obtain ⟨hx, hy⟩ := decode_pair_fields hef
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
    Option.some.inj hv, Option.some.inj hx, Option.some.inj hy]

private theorem fields_eq (k : ℕ) {N E K R : List Bool} {n d : ℕ} {es rs : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hd : bitDecode K = some d)
    (hr : bitDecode R = some rs) : fields k N E K R = check k n d es rs := by
  have hs : bitDecode (delimit N ++ []) = some (n, (0 : ℕ)) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hn]
    rfl
  have ha : all2 keyLtRaw [] R (afterFrame R ++ delimit (delimit N ++ [])) =
      ascending Prod.fst rs (n, 0) := by
    unfold ascending
    refine all2_decode (Q := fun r s => decide (r.1 < s.1)) hr (decode_shift hr hs)
      fun a b r s h₁ h₂ => ?_
    rw [keyLtRaw, Option.some.inj (decode_pair_fields h₁).1,
      Option.some.inj (decode_pair_fields h₂).1]
  have hb : allF (fun d r => decide (decodeNat (afterFrame r) < decodeNat d)) K R =
      rs.all (fun r => decide (r.2 < d)) := by
    refine allF_decode hr fun a r h => ?_
    rw [Option.some.inj (decode_pair_fields h).2, Option.some.inj hd]
  simp only [fields, check, decode_encodeNat, gcCheck_eq hn he he, frameCountEq_decode hr,
    ha, hb, Option.some.inj hn, Option.some.inj hd]
  congr 1
  refine allF_decode hr fun a r h₁ => ?_
  rw [rowRaw, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hr fun b s h₂ => compareRaw_eq he h₁ h₂

private theorem verify_eq (k : ℕ) {x w : List Bool} {n K : ℕ} {es rs : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, K)) (hw : bitDecode w = some rs) :
    verify k (x, w) = check k n K es rs := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hK⟩ := decode_pair_fields hrest
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact fields_eq k hn he hK hw

/-! ### Polynomial time on all inputs -/

private theorem polyRows : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hj : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a)))
      (combine Bool.and (polyNatEq (a.comp f) (f.comp a)) (polyNatEq (a.comp a) (f.comp f)))
  have hc : IsPolyTime fun s => compareRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq ((f.comp f).comp f) (a.comp f))
      (polyNotB (polyNatEq ((f.comp f).comp a) (a.comp a))))
      (polyAnyF hj (polyPack ((f.comp f).comp f) (a.comp f)) (f.comp a))
  exact polyAllF hc (polyPack a (f.comp f)) (f.comp a)

private theorem polyFields (k : ℕ) {N E K R : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hd : IsPolyTime K) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields k (N s) (E s) (K s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hg : IsPolyTime fun s => gcCheck (gcInst (N s) (E s)) (E s) :=
    (polyPair (polyAppend (polyPack hn (he.comp polyDelimit)) hn) he).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hlt : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)
  have hasc := polyAll2 hlt (polyConst []) hr
    (polyAppend (hr.comp a) ((polyPack hn (polyConst [])).comp polyDelimit))
  have hb := polyAllF (P := fun d r => decide (decodeNat (afterFrame r) < decodeNat d))
    (polyNatLt (a.comp a) f) hd hr
  have hk := combine Bool.and (polyNatEq hd (polyConst (encodeNat k))) (polyNotB (polyNatLt hn hd))
  have hw := combine Bool.and (combine Bool.and hk hg) (polyFrameCountEq hn hr)
  exact combine Bool.and (combine Bool.and (combine Bool.and hw hasc) hb)
    (polyAllF polyRows (polyPack he hr) hr)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hl := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hl _ hw))
    (polyFields k (hx.comp polyFirstFrame) ((hx.comp polyAfterFrame).comp polyFirstFrame)
      ((hx.comp polyAfterFrame).comp polyAfterFrame) hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **PARTITION INTO CLIQUES belongs to NP for every fixed `K ≥ 3`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesFixedK_mem_NP (k : ℕ) (_hk : 3 ≤ k) :
    partitionIntoCliquesFixedKDec k ∈ Cslib.Complexity.NP := by
  classical
  let b : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C k
  refine ⟨b * (Polynomial.C 6 * b + Polynomial.C 3), verify k, polyVerify k, fun x => ?_⟩
  unfold partitionIntoCliquesFixedKDec
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hK⟩, hf⟩
      change K = k at hK
      subst K
      obtain ⟨rs, hcheck, hlen⟩ := complete hw hf
      refine ⟨bitEncode rs, hlen.trans ?_, (verify_eq k hx (bitDecode_bitEncode rs)).trans hcheck⟩
      have hn := vertex_bound hf
      have he := decoded_middle_list_length_le hx
      have h : n ≤ 2 * x.length + k := by omega
      simp only [b, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 3)
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, hw] at hv
      | some rs =>
        rw [verify_eq k hx hw] at hv
        exact sound _hk hv

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK
