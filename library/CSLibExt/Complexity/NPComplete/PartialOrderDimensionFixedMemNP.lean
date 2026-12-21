/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Sqrt

/-!
# PARTIAL ORDER DIMENSION with a fixed bound belongs to NP

The certificate supplies the matrix size `n`, the interior of the chain `0 < ⋯ < n`,
and a nonempty list of at most `K` rank tables. The chain gives the verifier a loop over
all vertices. Each table must assign distinct ranks below `n`, and the strict comparisons
common to the tables must agree with every matrix entry. This also certifies transitivity
and acyclicity. The test for `K ≤ n²` compares `n` with the constant `√(K - 1)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open PartialOrderDimension (Arc PartialOrderDimensionFeasible)

private abbrev Certificate := ℕ × List ℕ × List (List ℕ)

/-! ### Rank tables -/

private def matchesPair (M : List (List Bool)) (R : List (List ℕ)) (u v : Fin M.length) : Prop :=
  (∀ r ∈ R, r.getD u 0 < M.length ∧ (r.getD u 0 = r.getD v 0 → u = v)) ∧
    ((M.getD u []).getD v false = true ↔ ∀ r ∈ R, r.getD u 0 < r.getD v 0)

private def realizes (K : ℕ) (M : List (List Bool)) (R : List (List ℕ)) : Prop :=
  K ≤ M.length ^ 2 ∧ (∀ row ∈ M, row.length = M.length) ∧
    0 < R.length ∧ R.length ≤ K ∧ (∀ r ∈ R, r.length = M.length) ∧
    ∀ u v : Fin M.length, matchesPair M R u v

private theorem sound {K : ℕ} {M : List (List Bool)} {R : List (List ℕ)}
    (h : realizes K M R) : WellFormed K M ∧ PartialOrderDimensionFeasible (M, K) := by
  obtain ⟨hsq, hM, hpos, hK, -, hp⟩ := h
  let f (j : Fin R.length) (u : Fin M.length) : Fin M.length :=
    ⟨(R.get j).getD u 0, ((hp u u).1 _ (R.get_mem j)).1⟩
  have hinj (j : Fin R.length) : Function.Injective (f j) := fun u v huv =>
    ((hp u v).1 _ (R.get_mem j)).2 (congrArg Fin.val huv)
  let σ (j : Fin R.length) : Equiv.Perm (Fin M.length) :=
    Equiv.ofBijective (f j) ⟨hinj j, Finite.surjective_of_injective (hinj j)⟩
  have he (u v : Fin M.length) : Arc (M, K) u v ↔ ∀ j, σ j u < σ j v :=
    (hp u v).2.trans List.forall_mem_iff_get
  have ht (u v w : Fin M.length) (a : Arc (M, K) u v) (b : Arc (M, K) v w) : Arc (M, K) u w :=
    (he u w).2 fun j => lt_trans ((he u v).1 a j) ((he v w).1 b j)
  have path {u v : Fin M.length} (p : Relation.TransGen (Arc (M, K)) u v) : Arc (M, K) u v := by
    induction p with
    | single a => exact a
    | tail _ b ih => exact ht _ _ _ ih b
  exact ⟨⟨hM, fun v p => lt_irrefl _ ((he v v).1 (path p) ⟨0, hpos⟩), ht,
    hpos.trans_le hK, hsq⟩, R.length, hK, σ, he⟩

private def tables {n k : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun u => (σ j u).val

private theorem complete {K : ℕ} {M : List (List Bool)} (hw : WellFormed K M)
    {k : ℕ} (hk : k ≤ K) (σ : Fin k → Equiv.Perm (Fin M.length))
    (he : ∀ u v, Arc (M, K) u v ↔ ∀ j, σ j u < σ j v) : realizes K M (tables σ) := by
  obtain ⟨hM, hac, -, hpos, hsq⟩ := hw
  change 0 < K at hpos
  change K ≤ M.length ^ 2 at hsq
  have hn : 0 < M.length := Nat.pos_of_ne_zero fun h => by simp [h] at hsq; omega
  -- Zero orders would make every diagonal entry true, contradicting acyclicity.
  have hkpos : 0 < k := by
    by_contra! hz
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hz
    let v : Fin M.length := ⟨0, hn⟩
    exact hac v (.single ((he v v).2 fun j => j.elim0))
  have get (j : Fin k) (u : Fin M.length) :
      (List.ofFn fun v => (σ j v).val).getD u 0 = (σ j u).val := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [realizes, tables, List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨hsq, hM, hkpos, hk, fun _ => trivial, fun u v => ?_⟩
  simp only [matchesPair, List.forall_mem_ofFn_iff, get]
  exact ⟨fun j => ⟨(σ j u).isLt, fun h => (σ j).injective (Fin.ext h)⟩, he u v⟩

/-! ### Loops over the supplied vertices -/

-- Unlike `allF_decode`, the predicate may use the fact that a decoded item occurs in the list.
private theorem allFrames {α : Type} [BitstringEncoding α] {x c : List Bool} {xs : List α}
    {P : List Bool → List Bool → Bool} {Q : α → Prop} (hx : bitDecode x = some xs)
    (h : ∀ b a, a ∈ xs → bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ xs, Q a := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have rel := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb, List.all_eq_true]
  rw [List.forall_mem_iff_getElem, List.forall_mem_iff_getElem]
  constructor
  · intro hall i hi
    have hi' : i < bs.length := rel.length_eq.symm ▸ hi
    exact (h _ _ (List.getElem_mem hi) (rel.get hi' hi)).1 (hall i hi')
  · intro hall i hi
    have hi' : i < xs.length := rel.length_eq ▸ hi
    exact (h _ _ (List.getElem_mem hi') (rel.get hi hi')).2 (hall i hi')

private theorem allVertices {n : ℕ} {x c : List Bool} {P : List Bool → List Bool → Bool}
    {Q : Fin n → Prop} (hx : bitDecode x = some (List.range n))
    (h : ∀ b (u : Fin n), decodeNat b = u.val → (P c b = true ↔ Q u)) :
    allF P c x = true ↔ ∀ u, Q u := by
  have H := allFrames (P := P) (c := c) (Q := fun a => ∀ ha : a < n, Q ⟨a, ha⟩) hx
    (fun b a ha hb => by
      have lt := List.mem_range.mp ha
      rw [h b ⟨a, lt⟩ (Option.some.inj hb)]
      exact ⟨fun hp _ => hp, fun hp => hp lt⟩)
  rw [H]
  exact ⟨fun hp u => hp u (List.mem_range.mpr u.isLt) u.isLt, fun hp a _ ha => hp ⟨a, ha⟩⟩

private def increasing (N V : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] (delimit [] ++ V) (V ++ delimit N)

private theorem interior_iff {N V : List Bool} {n : ℕ} {vs : List ℕ}
    (hn : decodeNat N = n) (hv : bitDecode V = some vs) :
    (frameCountEq N (delimit [] ++ V) && increasing N V) = true ↔ 0 :: vs = List.range n := by
  have left : bitDecode (α := List ℕ) (delimit [] ++ V) = some (0 :: vs) := by
    rw [decode_list_delimit, hv]; rfl
  have right : bitDecode (α := List ℕ) (V ++ delimit N) = some (vs ++ [n]) := by
    rw [decode_list_nat] at hv ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hv
    have he : V ++ delimit N = ((bs ++ [N]).map delimit).flatten := by
      simp [blocks_decode_sound hb]
    rw [he, undelimitBlocks_flatten_delimit]
    simp [hn]
  have he : increasing N V = true ↔ ((0 :: vs) ++ [n]).Pairwise (· < ·) := by
    rw [increasing, all2_decode (Q := fun a b => decide (a < b)) left right,
      ← List.isChain_iff_pairwise, List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip]
    · simp
    · intro a b u v ha hb
      rw [Option.some.inj ha, Option.some.inj hb]
  rw [Bool.and_eq_true, he, frameCountEq_decode left, hn, decide_eq_true_eq]
  constructor
  · rintro ⟨hl, hp⟩
    obtain ⟨hord, -, hlt⟩ := List.pairwise_append.mp hp
    have sub : 0 :: vs ⊆ List.range n := fun a ha => List.mem_range.mpr (hlt a ha n (by simp))
    have perm := (List.subperm_of_subset (hord.imp ne_of_lt) sub).perm_of_length_le
      (by rw [hl, List.length_range])
    exact perm.eq_of_pairwise (fun _ _ _ _ a b => (lt_asymm a b).elim) hord List.pairwise_lt_range
  · intro e
    rw [e, List.length_range, ← List.range_succ]
    exact ⟨rfl, List.pairwise_lt_range⟩

/-! ### The bit-string verifier -/

-- With context `(x, a, b)`, check that the rank of `a` is in range and that
-- equality of ranks forces equality of vertices.
private def rankOk (c r : List Bool) : Bool :=
  let a := firstFrame (afterFrame c)
  let b := afterFrame (afterFrame c)
  frameLt (frameAt a r) (firstFrame c) &&
    (!decide (decodeNat (frameAt a r) = decodeNat (frameAt b r)) ||
      decide (decodeNat a = decodeNat b))

private def precedes (c r : List Bool) : Bool :=
  decide (decodeNat (frameAt (firstFrame c) r) < decodeNat (frameAt (afterFrame c) r))

-- Context `(x, R, a)`, where `x` is the matrix and `R` the rank tables.
private def pairOk (c b : List Bool) : Bool :=
  let x := firstFrame c
  let R := firstFrame (afterFrame c)
  let a := afterFrame (afterFrame c)
  allF rankOk (delimit x ++ (delimit a ++ b)) R &&
    ((frameAt b (frameAt a x)).headD false == allF precedes (delimit a ++ b) R)

private def rowOk (c a : List Bool) : Bool :=
  allF pairOk (delimit (firstFrame c) ++ (delimit (firstFrame (afterFrame c)) ++ a))
    (afterFrame (afterFrame c))

private def check (K : ℕ) (x N V R : List Bool) : Bool :=
  let U := delimit [] ++ V
  frameCountEq N x && (frameCountEq N U && increasing N V) &&
    frameLt (bitEncode (Nat.sqrt (K - 1))) x && allF frameCountEq N x &&
    frameLt [] R && !frameLt (bitEncode K) R && allF frameCountEq N R &&
    allF rowOk (delimit x ++ (delimit R ++ U)) U

private def verify (K : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := List (List Bool)) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    check K q.1 (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem pairOk_iff {x W a b : List Bool} {M : List (List Bool)} {R : List (List ℕ)}
    (hx : bitDecode x = some M) (hw : bitDecode W = some R)
    (hm : ∀ row ∈ M, row.length = M.length) (hr : ∀ r ∈ R, r.length = M.length)
    {u v : Fin M.length} (ha : decodeNat a = u.val) (hb : decodeNat b = v.val) :
    pairOk (delimit x ++ (delimit W ++ a)) b = true ↔ matchesPair M R u v := by
  have rank {s : List Bool} {r : List ℕ} (h : r ∈ R) (hs : bitDecode s = some r)
      {p : List Bool} {i : Fin M.length} (hi : decodeNat p = i.val) :
      decodeNat (frameAt p s) = r.getD i 0 := by
    have lt : decodeNat p < r.length := by rw [hi, hr r h]; exact i.isLt
    rw [Option.some.inj (frameAt_decode hs lt), List.getD_eq_getElem _ _ (by rw [hr r h]; simp)]
    simp only [hi]
  have hrow : bitDecode (frameAt a x) = some M[u.val] := by
    simpa only [ha] using frameAt_decode hx (j := a) (by rw [ha]; simp)
  have hl : v.val < M[u.val].length := by rw [hm _ (List.getElem_mem _)]; simp
  have cell : (frameAt b (frameAt a x)).headD false = (M.getD u []).getD v false := by
    rw [bool_eq_of_decode (frameAt_decode hrow (j := b) (by rw [hb]; exact hl)),
      List.getD_eq_getElem _ _ u.isLt, List.getD_eq_getElem _ _ hl]
    simp [hb]
  simp only [pairOk, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, beq_iff_eq,
    matchesPair, cell]
  refine and_congr (allFrames hw ?_) ?_
  · intro s r h hs
    simp only [rankOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hx,
      rank h hs ha, rank h hs hb, ha, hb, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, Fin.val_inj, imp_iff_not_or]
  · rw [Bool.eq_iff_iff]
    refine iff_congr Iff.rfl (allFrames hw ?_)
    intro s r h hs
    simp only [precedes, firstFrame_delimit, afterFrame_delimit, rank h hs ha, rank h hs hb,
      decide_eq_true_eq]

private theorem check_iff {K : ℕ} (hK : 3 ≤ K) {x N V W : List Bool} {M : List (List Bool)}
    {n : ℕ} {vs : List ℕ} {R : List (List ℕ)} (hx : bitDecode x = some M)
    (hn : decodeNat N = n) (hv : bitDecode V = some vs) (hw : bitDecode W = some R) :
    check K x N V W = true ↔ M.length = n ∧ 0 :: vs = List.range n ∧ realizes K M R := by
  have enc (m : ℕ) : decodeNat (bitEncode m) = m := Option.some.inj (bitDecode_bitEncode m)
  have sizes {α : Type} [BitstringEncoding α] {s : List Bool} {L : List (List α)}
      (hs : bitDecode s = some L) :
      allF frameCountEq N s = true ↔ ∀ l ∈ L, l.length = n := by
    refine allFrames hs fun p l _ hp => ?_
    rw [frameCountEq_decode hp, hn, decide_eq_true_eq]
  have sq : (K - 1).sqrt < M.length ↔ K ≤ M.length ^ 2 := by rw [Nat.sqrt_lt']; omega
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, interior_iff hn hv,
    frameCountEq_decode hx, hn, frameLt_decode hx, enc, sizes hx, frameLt_decode hw,
    Bool.not_eq_true', frameLt_decode hw, enc, sizes hw]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, show decodeNat [] = 0 from rfl,
    not_lt, sq, and_assoc, realizes]
  refine and_congr_right fun hlen => ?_
  rw [← hlen]
  refine and_congr_right fun hvs => and_congr_right fun _ => and_congr_right fun hm =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hr => ?_
  have hu : bitDecode (delimit [] ++ V) = some (List.range M.length) := by
    rw [← hvs, decode_list_delimit, hv]; rfl
  refine allVertices hu fun a u ha => ?_
  simp only [rowOk, firstFrame_delimit, afterFrame_delimit]
  exact allVertices hu fun b v hb => pairOk_iff hx hw hm hr ha hb

private theorem verify_iff {K : ℕ} (hK : 3 ≤ K) {x w : List Bool} {M : List (List Bool)}
    {n : ℕ} {vs : List ℕ} {R : List (List ℕ)} (hx : bitDecode x = some M)
    (hw : bitDecode w = some (n, vs, R)) :
    verify K (x, w) = true ↔ M.length = n ∧ 0 :: vs = List.range n ∧ realizes K M R := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hw
  obtain ⟨hv, hr⟩ := decode_pair_fields ht
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact check_iff hK hx (Option.some.inj hn) hv hr

/-! ### Polynomial running time -/

private theorem polyRowOk : IsPolyTime fun s => rowOk (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have ha := (F.comp A).comp F
  have hb := (F.comp A).comp A
  have hRank : IsPolyTime fun s => rankOk (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (polyFrameAt ha A) (F.comp F))
      (combine Bool.or (polyNotB (polyNatEq (polyFrameAt ha A) (polyFrameAt hb A)))
        (polyNatEq ha hb))
  have hLt : IsPolyTime fun s => precedes (firstFrame s) (afterFrame s) :=
    polyNatLt (polyFrameAt (F.comp F) A) (polyFrameAt (F.comp A) A)
  have hPair : IsPolyTime fun s => pairOk (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAllF hRank (polyPack (F.comp F) (polyPack hb A)) ha)
      (combine (· == ·) (polyHead (polyFrameAt A (polyFrameAt hb (F.comp F))))
        (polyAllF hLt (polyPack hb A) ha))
  exact polyAllF hPair (polyPack (F.comp F) (polyPack ha A)) hb

private theorem polyCheck (K : ℕ) {x n v r : List Bool → List Bool}
    (hx : IsPolyTime x) (hn : IsPolyTime n) (hv : IsPolyTime v) (hr : IsPolyTime r) :
    IsPolyTime fun s => check K (x s) (n s) (v s) (r s) := by
  have hu := polyPack (polyConst []) hv
  have hInc : IsPolyTime fun s => increasing (n s) (v s) :=
    polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
      (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
      (polyConst []) hu (polyAppend hv (hn.comp polyDelimit))
  have hCount : IsPolyTime fun s => frameCountEq (firstFrame s) (afterFrame s) :=
    polyFrameCountEq polyFirstFrame polyAfterFrame
  have hVertices := combine Bool.and (polyFrameCountEq hn hx)
    (combine Bool.and (polyFrameCountEq hn hu) hInc)
  have hMatrix := combine Bool.and (combine Bool.and hVertices
    (polyFrameLt (polyConst (bitEncode (Nat.sqrt (K - 1)))) hx)) (polyAllF hCount hn hx)
  have hTables := combine Bool.and (combine Bool.and (combine Bool.and hMatrix
    (polyFrameLt (polyConst []) hr)) (polyNotB (polyFrameLt (polyConst (bitEncode K)) hr)))
    (polyAllF hCount hn hr)
  exact combine Bool.and hTables (polyAllF polyRowOk (polyPack hx (polyPack hr hu)) hu)

private theorem polyVerify (K : ℕ) : IsPolyTime (verify K) := by
  have hBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hBits
  have hw := polyAfterFrame.comp hBits
  have hm := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hl := polyDecodable_list polyDecodable_nat
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl (polyDecodable_list hl))
  have ht := hw.comp polyAfterFrame
  have hp := combine Bool.and (combine Bool.and (hm _ hx) (hc _ hw))
    (polyCheck K hx (hw.comp polyFirstFrame) (ht.comp polyFirstFrame) (ht.comp polyAfterFrame))
  refine polyFromRaw hp fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Size and membership -/

private theorem certificate_size {n k K m : ℕ} (hn : n ≤ m) (hk : k ≤ K)
    (σ : Fin k → Equiv.Perm (Fin n)) :
    (bitEncode (n, (List.range n).tail, tables σ)).length ≤
      2 * m + 1 + (2 * (m * (2 * m + 1)) + 1) + K * (2 * (m * (2 * m + 1)) + 1) := by
  have hsize : n.size ≤ m := Nat.size_le.mpr (hn.trans_lt (Nat.lt_two_pow_self))
  have hvs := bounded_nat_list_encode_length_le (List.range n).tail m (by simp; omega)
    (fun a ha => (List.mem_range.mp (List.mem_of_mem_tail ha)).trans_le hn)
  have hrows : (bitEncode (tables σ)).length ≤ K * (2 * (m * (2 * m + 1)) + 1) := by
    change ((tables σ |>.map bitEncode |>.map delimit).flatten).length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (2 * (m * (2 * m + 1)) + 1) ?_).trans ?_
    · simp only [List.forall_mem_map, tables, List.forall_mem_ofFn_iff, length_delimit]
      intro j
      have h := bounded_nat_list_encode_length_le (List.ofFn fun i => (σ j i).val) m
        (by simpa using hn) (List.forall_mem_ofFn_iff.mpr fun i => (σ j i).isLt.trans_le hn)
      omega
    · simp only [smul_eq_mul, List.length_map, tables, List.length_ofFn]
      exact Nat.mul_le_mul_right _ hk
  change (delimit (bitEncode n) ++
    (delimit (bitEncode (List.range n).tail) ++ bitEncode (tables σ))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **PARTIAL ORDER DIMENSION (fixed K >= 3) belongs to NP.** For every fixed `K ≥ 3`, the question
is whether a partial order has dimension at most `K`. A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partialOrderDimensionFixed_mem_NP (K : ℕ) (_hK : 3 ≤ K) :
    partialOrderDimensionFixedDec K ∈ Cslib.Complexity.NP := by
  let b : Polynomial ℕ := 2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1
  refine ⟨2 * Polynomial.X + 1 + b + Polynomial.C K * b, verify K, polyVerify K, fun x => ?_⟩
  cases hx : bitDecode (α := List (List Bool)) x with
  | none => simp [partialOrderDimensionFixedDec, hx, verify]
  | some M =>
    simp only [partialOrderDimensionFixedDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, k, hk, σ, he⟩
      have hr := complete hw hk σ he
      have hn : M.length ≠ 0 := by
        intro h
        have hs := hr.1
        simp [h] at hs
        omega
      have hv : 0 :: (List.range M.length).tail = List.range M.length := by
        cases hl : M.length with
        | zero => contradiction
        | succ n => rw [List.range_succ_eq_map]; rfl
      refine ⟨bitEncode (M.length, (List.range M.length).tail, tables σ), ?_, ?_⟩
      · simpa [b] using certificate_size (decoded_list_length_le hx) (K := K) hk σ
      · exact (verify_iff _hK hx (bitDecode_bitEncode _)).2 ⟨rfl, hv, hr⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨n, vs, R⟩ := c
        exact sound ((verify_iff _hK hx hw).1 h).2.2

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed
