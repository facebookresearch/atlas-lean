/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# H-MATCHING belongs to NP

A certificate lists one row per copy: a table of vertex images followed by a row number.
The verifier compares consecutive row numbers, checks each row against the input edges and
checks that equal images anywhere in the table have equal row and column numbers. Since the
pattern is fixed, the column checks are fixed finite conjunctions. Neither the vertex count
nor the required number of copies is unrolled from its binary encoding. Each copy uses a
different input edge, bounding the number of rows even when most vertices are isolated.

As in `CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP`, we use the GRAPH COLORING
verifier to recognize well-formed edge lists and a shifted frame comparison for strict order.
Here the edges themselves supply the color pairs: every vertex has its own number as its color.
The proof of `identityColors` specializes the record argument of
`GraphColoring.Verification.complete` to this coloring, with no renumbering.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HMatching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (edgeGraph)
open MaximumLeafSpanningTree (gcInst gcCheck_eq ascending ascending_iff)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- A malformed or short table still assigns a number to every column: `frameAt` defaults to
-- the empty string, which decodes to zero. The same checks apply to these numbers.
private def imageAt {m : ℕ} (r : Bits) (a : Fin m) : ℕ :=
  decodeNat (frameAt (encodeNat a.val) (firstFrame r))

private def tag (r : Bits) : ℕ := decodeNat (afterFrame r)

private def matchesEdge {m : ℕ} (a b : Fin m) (r e : Bits) : Bool :=
  (decide (imageAt r a = decodeNat (firstFrame e)) &&
    decide (imageAt r b = decodeNat (afterFrame e))) ||
  (decide (imageAt r b = decodeNat (firstFrame e)) &&
    decide (imageAt r a = decodeNat (afterFrame e)))

private def rowCheck (m : ℕ) (hs : List (ℕ × ℕ)) (x r : Bits) : Bool :=
  let adj : DecidableRel (edgeGraph m hs).Adj := by unfold edgeGraph; infer_instance
  (List.finRange m).all fun a =>
    decide (imageAt r a < decodeNat (firstFrame x)) &&
      (List.finRange m).all fun b =>
        !decide ((edgeGraph m hs).Adj a b) ||
          anyF (matchesEdge a b) r (firstFrame (afterFrame x))

private def apart (m : ℕ) (r s : Bits) : Bool :=
  (List.finRange m).all fun a => (List.finRange m).all fun b =>
    !decide (imageAt r a = imageAt s b) || (decide (tag r = tag s) && decide (a = b))

-- The sentinel carries K as its tag. Comparing to the shifted list also rejects zero rows.
private def verify (m : ℕ) (hs : List (ℕ × ℕ)) (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (bitDecode (α := HMatchingInstance) x).isSome &&
    gcCheck (gcInst (firstFrame x) E) E && frameCountEq K w &&
    all2 (fun _ r s => decide (tag r < tag s)) [] w
      (afterFrame w ++ delimit (delimit [] ++ K)) &&
    allF (rowCheck m hs) x w && allF (fun t r => allF (apart m) r t) w w

/-! ## Polynomial running time -/

-- The list is fixed, not part of the input to the machine.
private theorem polyFixedAll {α : Type} (l : List α) {P : Bits → α → Bool}
    (h : ∀ a, IsPolyTime fun x => P x a) : IsPolyTime fun x => l.all (P x) := by
  induction l with
  | nil => exact polyHead (polyConst [true])
  | cons a l ih => exact combine Bool.and (h a) ih

private theorem polyRowCheck (m : ℕ) (hs : List (ℕ × ℕ)) :
    IsPolyTime fun s => rowCheck m hs (firstFrame s) (afterFrame s) := by
  have hbit (b : Bool) : IsPolyTime fun _ : Bits => b := polyHead (polyConst [b])
  have hp (a : Fin m) := polyFrameAt (polyConst (encodeNat a.val))
    (polyAfterFrame.comp polyFirstFrame)
  have hq (a : Fin m) := polyFrameAt (polyConst (encodeNat a.val))
    (polyFirstFrame.comp polyFirstFrame)
  have he (a b : Fin m) : IsPolyTime fun s => matchesEdge a b (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hq a) (polyAfterFrame.comp polyFirstFrame))
        (polyNatEq (hq b) (polyAfterFrame.comp polyAfterFrame)))
      (combine Bool.and (polyNatEq (hq b) (polyAfterFrame.comp polyFirstFrame))
        (polyNatEq (hq a) (polyAfterFrame.comp polyAfterFrame)))
  unfold rowCheck
  refine polyFixedAll _ fun a => combine Bool.and
    (polyNatLt (hp a) (polyFirstFrame.comp polyFirstFrame)) (polyFixedAll _ fun b => ?_)
  exact combine Bool.or (hbit _)
    (polyAnyF (he a b) polyAfterFrame ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame))

private theorem polyApart (m : ℕ) :
    IsPolyTime fun s => apart m (firstFrame s) (afterFrame s) := by
  unfold apart
  refine polyFixedAll _ fun a => polyFixedAll _ fun b => ?_
  exact combine Bool.or (polyNotB (polyNatEq
    (polyFrameAt (polyConst (encodeNat a.val)) (polyFirstFrame.comp polyFirstFrame))
    (polyFrameAt (polyConst (encodeNat b.val)) (polyAfterFrame.comp polyFirstFrame))))
    (combine Bool.and (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame)) (polyHead (polyConst [decide (a = b)])))

private theorem polyVerify (m : ℕ) (hs : List (ℕ × ℕ)) : IsPolyTime (verify m hs) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hd : PolyDecodable HMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hg : IsPolyTime fun s => gcInst (firstFrame (unframeBits (firstFrame s)))
      (firstFrame (afterFrame (unframeBits (firstFrame s)))) := by
    simpa only [gcInst, List.append_assoc, Function.comp_def] using polyPack hn (polyPack he hn)
  have ht : IsPolyTime fun s => decide (tag (firstFrame (afterFrame s)) <
      tag (afterFrame (afterFrame s))) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  have hp : IsPolyTime fun s => allF (apart m) (afterFrame s) (firstFrame s) :=
    polyAllF (polyApart m) polyAfterFrame polyFirstFrame
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hd _ hx) ((polyPair hg he).comp isPolyTime_gcCheck))
      (polyFrameCountEq hk hw))
      (polyAll2 (P := fun _ r s => decide (tag r < tag s)) ht (polyConst []) hw
        (polyAppend (hw.comp polyAfterFrame) ((polyPack (polyConst []) hk).comp polyDelimit))))
      (polyAllF (polyRowCheck m hs) hx hw))
      (polyAllF (P := fun t r => allF (apart m) r t) hp hw hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ## What the verifier checks -/

open GraphColoring.Verification in
-- Use the identity coloring, without asking for an extra certificate.
private theorem identityColors (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, List.all_eq_true,
    List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map, id_eq, true_and]
  refine ⟨⟨eq_or_ne n 0, fun e he => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := hw e he
    exact ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e f} he hf hne => pairOk_iff _ _ |>.2 ?_
    refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    rintro ⟨h₁, h₂⟩
    exact (hw e he).2.2.2 ((show f = (e.2, e.1) from Prod.ext h₂.symm h₁.symm) ▸ hf)

private theorem matchesEdge_iff {m : ℕ} (a b : Fin m) (r : Bits) {E : Bits}
    {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) :
    anyF (matchesEdge a b) r E = true ↔
      (imageAt r a, imageAt r b) ∈ es ∨ (imageAt r b, imageAt r a) ∈ es := by
  let p (e : ℕ × ℕ) := decide ((imageAt r a, imageAt r b) = e ∨ (imageAt r b, imageAt r a) = e)
  have hp : anyF (matchesEdge a b) r E = es.any p := by
    refine anyF_decode hE fun q e hq => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    rw [Bool.eq_iff_iff]
    simp only [matchesEdge, p, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Option.some.inj hu, Option.some.inj hv, Prod.ext_iff]
  rw [hp]
  simp [List.any_eq_true, p, and_or_left, exists_or]

private theorem verify_iff (m : ℕ) (hs : List (ℕ × ℕ)) {x : Bits} {n K : ℕ}
    {es : List (ℕ × ℕ)} (hx : bitDecode x = some (n, es, K)) (rs : List Bits) :
    verify m hs (x, (rs.map delimit).flatten) = true ↔
      GraphColoring.WellFormed (n, es, n) ∧ rs.length = K ∧ rs ≠ [] ∧
      (rs.map tag).Pairwise (· < ·) ∧ (∀ r ∈ rs, tag r < K) ∧
      (∀ r ∈ rs, ∀ a : Fin m, imageAt r a < n ∧ ∀ b, (edgeGraph m hs).Adj a b →
        (imageAt r a, imageAt r b) ∈ es ∨ (imageAt r b, imageAt r a) ∈ es) ∧
      (∀ r ∈ rs, ∀ s ∈ rs, ∀ a b : Fin m, imageAt r a = imageAt s b →
        tag r = tag s ∧ a = b) := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  let last := delimit [] ++ afterFrame (afterFrame x)
  have htag : tag last = K := by simp only [tag, last, afterFrame_delimit, Option.some.inj hk]
  have hshift : afterFrame (rs.map delimit).flatten ++ delimit last =
      ((rs.tail ++ [last]).map delimit).flatten := by cases rs <;> simp
  have hasc : all2 (fun _ r s => decide (tag r < tag s)) [] (rs.map delimit).flatten
      (afterFrame (rs.map delimit).flatten ++ delimit last) = ascending tag rs last := by
    rw [hshift, all2_frames]
    rfl
  dsimp only [last] at hasc htag
  simp only [verify, hx, Option.isSome_some, gcCheck_eq hn he he, frameCountEq,
    undelimitBlocks_flatten_delimit, hasc, allF, Bool.and_eq_true, true_and, identityColors,
    decide_eq_true_eq, Option.some.inj hk, ascending_iff, htag, rowCheck, apart,
    List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Option.some.inj hn, matchesEdge_iff _ _ _ he,
    ← imp_iff_not_or, and_assoc]

/-! ## Recovering the copies -/

private theorem verify_sound {m : ℕ} {hs : List (ℕ × ℕ)} {x w : Bits} {n K : ℕ}
    {es : List (ℕ × ℕ)} (hx : bitDecode x = some (n, es, K))
    (hv : verify m hs (x, w) = true) :
    WellFormed (n, es, K) ∧ HMatchingFeasible m hs (n, es, K) := by
  obtain ⟨rs, rfl⟩ : ∃ rs, w = (List.map delimit rs).flatten := by
    cases hb : undelimitBlocks w with
    | none => simp [verify, frameCountEq, hb] at hv
    | some rs => exact ⟨rs, blocks_decode_sound hb⟩
  obtain ⟨hg, hlen, hne, hsort, -, hrow, hapart⟩ := (verify_iff m hs hx rs).mp hv
  subst K
  refine ⟨⟨hg, List.length_pos_iff.mpr hne⟩, ?_⟩
  let v (i : Fin rs.length) (a : Fin m) : Fin n :=
    ⟨imageAt (rs.get i) a, (hrow _ (rs.get_mem i) a).1⟩
  have heq {i j : Fin rs.length} {a b : Fin m} (h : v i a = v j b) : i = j ∧ a = b := by
    obtain ⟨ht, hab⟩ := hapart _ (rs.get_mem i) _ (rs.get_mem j) a b (congrArg Fin.val h)
    rw [List.pairwise_map, List.pairwise_iff_get] at hsort
    refine ⟨?_, hab⟩
    exact le_antisymm (not_lt.mp (fun hji => (hsort j i hji).ne ht.symm))
      (not_lt.mp (fun hij => (hsort i j hij).ne ht))
  have hcopy (i : Fin rs.length) {a b : Fin m} (h : (edgeGraph m hs).Adj a b) :
      (edgeGraph n es).Adj (v i a) (v i b) :=
    ⟨fun he => h.ne (heq he).2, (hrow _ (rs.get_mem i) a).2 b h⟩
  refine ⟨fun i => ⟨⟨v i, hcopy i⟩, fun _ _ h => (heq h).2⟩, fun i j hij =>
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact hij (heq hb.symm).1

/-! ## A short certificate -/

-- A component of size at least three contains an edge. Choose one occurrence of its image
-- in the input per copy. Even with either orientation allowed, equal positions would give
-- the two copies a common vertex, the first endpoint of that edge.
private theorem copies_le_edges {m : ℕ} {hs : List (ℕ × ℕ)} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hH : PerfectHPacking.ValidPattern m hs) (hf : HMatchingFeasible m hs (n, es, K)) :
    K ≤ es.length := by
  obtain ⟨c, hc⟩ := hH.2
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (s := c.supp)).mp (by omega)
  obtain ⟨d, had⟩ := SimpleGraph.mem_support_of_reachable hab (c.reachable_of_mem_supp ha hb)
  obtain ⟨f, hdisj⟩ := hf
  have pick (j : Fin K) : ∃ i : Fin es.length, ∃ u, (f j u).val = (es.get i).1 := by
    have hj : (edgeGraph n es).Adj (f j a) (f j d) := (f j).toHom.map_adj had
    rcases hj.2 with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
      exact ⟨i, a, congrArg Prod.fst hi.symm⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
      exact ⟨i, d, congrArg Prod.fst hi.symm⟩
  choose pos u hu using pick
  have hinj : Function.Injective pos := by
    intro i j h
    by_contra hij
    have he : f i (u i) = f j (u j) := Fin.ext (by rw [hu, hu, h])
    exact Set.disjoint_left.mp (hdisj hij) ⟨_, rfl⟩ ⟨_, he.symm⟩
  simpa using Fintype.card_le_of_injective pos hinj

private def copyRow {m n K : ℕ} (v : Fin m → Fin n) (j : Fin K) : Bits :=
  delimit (bitEncode (List.ofFn fun a => (v a).val)) ++ encodeNat j.val

private theorem imageAt_copyRow {m n K : ℕ} (v : Fin m → Fin n) (j : Fin K) (a : Fin m) :
    imageAt (copyRow v j) a = (v a).val := by
  let vs := List.ofFn fun b => (v b).val
  have h : decodeNat (encodeNat a.val) < vs.length := by simp [vs]
  have hget := frameAt_decode (bitDecode_bitEncode vs) h
  simp only [imageAt, copyRow, firstFrame_delimit]
  simpa [vs] using Option.some.inj hget

private theorem tag_copyRow {m n K : ℕ} (v : Fin m → Fin n) (j : Fin K) :
    tag (copyRow v j) = j.val := by simp [tag, copyRow]

private theorem copyRow_length {m n K L : ℕ} (v : Fin m → Fin n) (j : Fin K)
    (hn : n.size ≤ L + 1) (hk : K ≤ L) :
    (delimit (copyRow v j)).length ≤ (8 * m + 2) * L + (12 * m + 3) := by
  have htable := list_nat_encode_length_le (List.ofFn fun a => (v a).val) (L + 1) fun a ha => by
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp ha
    exact (Nat.size_le_size (v b).isLt.le).trans hn
  rw [List.length_ofFn] at htable
  have hj : j.val.size ≤ L := Nat.size_le.mpr ((j.isLt.trans_le hk).trans Nat.lt_two_pow_self)
  rw [length_delimit, copyRow, List.length_append, length_delimit,
    BinaryNatEncoding.length_encodeNat]
  calc
    _ ≤ 2 * (2 * (m * (2 * (L + 1) + 1)) + 1 + L) + 1 := by omega
    _ = _ := by ring

private noncomputable def certBound (m : ℕ) : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C (8 * m + 2) * Polynomial.X + Polynomial.C (12 * m + 3))

private theorem verify_complete {m : ℕ} {hs : List (ℕ × ℕ)} {x : Bits} {n K : ℕ}
    {es : List (ℕ × ℕ)} (hH : PerfectHPacking.ValidPattern m hs)
    (hx : bitDecode x = some (n, es, K)) (hw : WellFormed (n, es, K))
    (hf : HMatchingFeasible m hs (n, es, K)) :
    ∃ w : Bits, w.length ≤ (certBound m).eval x.length ∧ verify m hs (x, w) = true := by
  have hk := (copies_le_edges hH hf).trans (decoded_middle_list_length_le hx)
  have hn : n.size ≤ x.length + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Option.some.inj (decode_pair_fields hx).1, BinaryNatEncoding.length_encodeNat] at h
    have := length_frames x
    omega
  obtain ⟨f, hdisj⟩ := hf
  let rs := List.ofFn fun j : Fin K => copyRow (f j) j
  refine ⟨(rs.map delimit).flatten, ?_, (verify_iff m hs hx rs).mpr ?_⟩
  · rw [List.length_flatten]
    have h := List.sum_le_length_nsmul ((rs.map delimit).map List.length)
      ((8 * m + 2) * x.length + (12 * m + 3)) fun d hd => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        exact copyRow_length _ _ hn hk
    simp only [List.length_map, rs, List.length_ofFn, smul_eq_mul] at h
    simp only [certBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact h.trans (Nat.mul_le_mul_right _ hk)
  · refine ⟨hw.1, List.length_ofFn, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun he => (Nat.ne_of_gt hw.2) (List.ofFn_eq_nil_iff.mp he)
    · rw [List.pairwise_map, List.pairwise_ofFn]
      intro i j hij
      simpa only [tag_copyRow] using Fin.lt_def.mp hij
    · intro r hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      rw [tag_copyRow]
      exact j.isLt
    · intro r hr a
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      simp only [imageAt_copyRow]
      refine ⟨(f j a).isLt, fun b hab => ?_⟩
      have he : (edgeGraph n es).Adj (f j a) (f j b) := (f j).toHom.map_adj hab
      exact he.2
    · intro r hr s hs' a b he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs'
      rw [imageAt_copyRow, imageAt_copyRow] at he
      have heq : f i a = f j b := Fin.ext he
      by_cases hij : i = j
      · subst j
        exact ⟨rfl, (f i).injective heq⟩
      · exact (Set.disjoint_left.mp (hdisj hij) ⟨a, rfl⟩ ⟨b, heq.symm⟩).elim

/-- **H-MATCHING belongs to NP for every fixed `H` with a connected component of at least 3
vertices.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hMatching_mem_NP (m : ℕ) (hs : List (ℕ × ℕ))
    (_hH : PerfectHPacking.ValidPattern m hs) :
    hMatchingDec m hs ∈ Cslib.Complexity.NP := by
  refine ⟨certBound m, verify m hs, polyVerify m hs, fun x => ?_⟩
  cases hx : bitDecode (α := HMatchingInstance) x with
  | none => simp [hMatchingDec, hx, verify]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [hMatchingDec, hx, decide_eq_true_eq]
    exact ⟨fun h => verify_complete _hH hx h.1 h.2, fun ⟨_, _, hv⟩ => verify_sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.HMatching
