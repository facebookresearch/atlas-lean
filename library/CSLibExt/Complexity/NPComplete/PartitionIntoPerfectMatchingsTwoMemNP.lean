/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# PARTITION INTO PERFECT MATCHINGS with K = 2 belongs to NP

Besides a colour bit per vertex, the witness supplies a list of indices. Starting at zero,
this list must be closed under successor while either a vertex or an edge remains. Thus we
can scan both ranges without ever looping up to an untrusted binary number. In a solution
every vertex occurs on an edge, so twice the edge count suffices for both ranges.

The reduction from SAT is in
`CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

open PartitionIntoPerfectMatchings (PartitionIntoPerfectMatchingsInstance
  PartitionIntoPerfectMatchingsFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

open Classical in
private noncomputable def test (p : Prop) : Bool := decide p

@[simp] private lemma test_true {p : Prop} : test p = true ↔ p := by simp [test]

private def Fast (p : Bits → Prop) := IsPolyTime fun s => test (p s)
private def Num (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem Fast.and {p q : Bits → Prop} (hp : Fast p) (hq : Fast q) :
    Fast fun s => p s ∧ q s := by
  unfold Fast at *
  convert IsPolyTime.combine Bool.and hp hq using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp

private theorem Fast.neg {p : Bits → Prop} (hp : Fast p) : Fast fun s => ¬p s := by
  unfold Fast at *
  convert polyNotB hp using 2 with s
  simp [test]

private theorem Fast.imp {p q : Bits → Prop} (hp : Fast p) (hq : Fast q) :
    Fast fun s => p s → q s := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem Fast.or {p q : Bits → Prop} (hp : Fast p) (hq : Fast q) :
    Fast fun s => p s ∨ q s := by
  simpa only [imp_iff_not_or, not_not] using hp.neg.imp hq

private theorem fastBool {f : Bits → Bool} (h : IsPolyTime f) : Fast fun s => f s := by
  unfold Fast
  convert h using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp

private theorem numRead {f : Bits → Bits} (hf : IsPolyTime f) : Num fun s => decodeNat (f s) := by
  unfold Num
  simpa only [show decodeNat [] = 0 from rfl, Nat.add_zero] using polyEncodeAdd hf (polyConst [])

private theorem Num.const (n : ℕ) : Num fun _ => n := polyConst _

private theorem Num.succ {f : Bits → ℕ} (hf : Num f) : Num fun s => f s + 1 := by
  unfold Num at *
  simpa using polyEncodeAdd hf (polyConst (encodeNat 1))

private theorem Num.eq {f g : Bits → ℕ} (hf : Num f) (hg : Num g) :
    Fast fun s => f s = g s := by
  unfold Num at *
  simpa using fastBool (polyNatEq hf hg)

private theorem Num.lt {f g : Bits → ℕ} (hf : Num f) (hg : Num g) :
    Fast fun s => f s < g s := by
  unfold Num at *
  simpa using fastBool (polyNatLt hf hg)

-- A malformed index field supplies no indices, so cannot pass the zero check.
private def indices (b : Bits) := ((undelimitBlocks b).getD []).map decodeNat

private theorem fastSome {b : Bits → Bits} (hb : IsPolyTime b) {p : Bits → ℕ → Prop}
    (hp : Fast fun s => p (firstFrame s) (decodeNat (afterFrame s))) :
    Fast fun s => ∃ i ∈ indices (b s), p s i := by
  have hid : IsPolyTime (id : Bits → Bits) :=
    polyFromRaw (f := unframeBits) (polyBlocks _ _ _) unframeBits_encode
  unfold Fast at *
  convert polyAnyF (P := fun c a => test (p c (decodeNat a))) hp hid hb using 2 with s
  apply Bool.eq_iff_iff.mpr
  cases h : undelimitBlocks (b s) <;> simp [indices, anyF, h]

private theorem fastAll {b : Bits → Bits} (hb : IsPolyTime b) {p : Bits → ℕ → Prop}
    (hp : Fast fun s => p (firstFrame s) (decodeNat (afterFrame s))) :
    Fast fun s => ∀ i ∈ indices (b s), p s i := by
  simpa only [not_exists, not_and, not_not] using (fastSome hb (p := fun s i => ¬p s i) hp.neg).neg

private theorem Num.pre {f : Bits → ℕ} (hf : Num f) : Num fun s => f (firstFrame s) :=
  polyFirstFrame.comp hf

private theorem fastMem {b : Bits → Bits} (hb : IsPolyTime b) {i : Bits → ℕ} (hi : Num i) :
    Fast fun s => i s ∈ indices (b s) := by
  simpa using fastSome hb (p := fun s j => j = i s) ((numRead polyAfterFrame).eq hi.pre)

private def inEdges (es : Bits) (i : ℕ) : Prop := frameLt (encodeNat i) es

private def edge (es : Bits) (i : ℕ) : ℕ × ℕ :=
  let e := frameAt (encodeNat i) es
  (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def occurs (b es : Bits) (u v : ℕ) : Prop :=
  ∃ i ∈ indices b, inEdges es i ∧ edge es i = (u, v)

private def covers (b es : Bits) (n : ℕ) : Prop :=
  0 ∈ indices b ∧ ∀ i ∈ indices b, i < n ∨ inEdges es i → i + 1 ∈ indices b

private def simple (b es : Bits) (n : ℕ) : Prop :=
  ∀ i ∈ indices b, inEdges es i →
    (edge es i).1 < n ∧ (edge es i).2 < n ∧ (edge es i).1 ≠ (edge es i).2 ∧
    ¬occurs b es (edge es i).2 (edge es i).1 ∧
    ∀ j ∈ indices b, inEdges es j → edge es j = edge es i → j = i

private def colour (w : Bits) (u : ℕ) : Bool := (frameAt (encodeNat u) w).headD false

private def mate (b es w : Bits) (u v : ℕ) : Prop :=
  colour w v = colour w u ∧ u ≠ v ∧ (occurs b es u v ∨ occurs b es v u)

private def matched (b es w : Bits) (n : ℕ) : Prop :=
  ∀ u ∈ indices b, u < n → ∃ v ∈ indices b, v < n ∧ mate b es w u v ∧
    ∀ t ∈ indices b, t < n → mate b es w u t → t = v

private def accepts (x cert : Bits) : Prop :=
  let n := decodeNat (firstFrame x)
  let es := firstFrame (afterFrame x)
  let b := firstFrame cert
  (bitDecode (α := PartitionIntoPerfectMatchingsInstance) x).isSome ∧
    decodeNat (afterFrame (afterFrame x)) = 2 ∧ 1 < n ∧
    covers b es n ∧ simple b es n ∧ matched b es (afterFrame cert) n

section

variable {b es w : Bits → Bits} {i j n : Bits → ℕ}

private theorem fastIn (he : IsPolyTime es) (hi : Num i) :
    Fast fun s => inEdges (es s) (i s) := fastBool (polyFrameLt hi he)

private theorem numEdge (he : IsPolyTime es) (hi : Num i) :
    (Num fun s => (edge (es s) (i s)).1) ∧ Num fun s => (edge (es s) (i s)).2 :=
  ⟨numRead ((polyFrameAt hi he).comp polyFirstFrame),
    numRead ((polyFrameAt hi he).comp polyAfterFrame)⟩

private theorem fastOccurs (hb : IsPolyTime b) (he : IsPolyTime es) (hi : Num i) (hj : Num j) :
    Fast fun s => occurs (b s) (es s) (i s) (j s) := by
  unfold occurs
  apply fastSome hb
  have hk := numRead polyAfterFrame
  have h := numEdge (polyFirstFrame.comp he) hk
  simp only [Prod.mk.injEq, edge] at h ⊢
  exact (fastIn (polyFirstFrame.comp he) hk).and ((h.1.eq hi.pre).and (h.2.eq hj.pre))

private theorem fastCovers (hb : IsPolyTime b) (he : IsPolyTime es) (hn : Num n) :
    Fast fun s => covers (b s) (es s) (n s) := by
  unfold covers
  refine (fastMem hb (Num.const 0)).and (fastAll hb ?_)
  have hi := numRead polyAfterFrame
  exact ((hi.lt hn.pre).or (fastIn (polyFirstFrame.comp he) hi)).imp
    (fastMem (polyFirstFrame.comp hb) hi.succ)

private theorem fastSimple (hb : IsPolyTime b) (he : IsPolyTime es) (hn : Num n) :
    Fast fun s => simple (b s) (es s) (n s) := by
  unfold simple
  apply fastAll hb
  have hi := numRead polyAfterFrame
  have he' := polyFirstFrame.comp he
  have hb' := polyFirstFrame.comp hb
  obtain ⟨hu, hv⟩ := numEdge he' hi
  refine (fastIn he' hi).imp ((hu.lt hn.pre).and ((hv.lt hn.pre).and ((hu.eq hv).neg.and
    ((fastOccurs hb' he' hv hu).neg.and (fastAll hb' ?_)))))
  have he'' := polyFirstFrame.comp he'
  obtain ⟨ha, hd⟩ := numEdge he'' hi
  simp only [Prod.ext_iff]
  exact (fastIn he'' hi).imp (((ha.eq hu.pre).and (hd.eq hv.pre)).imp (hi.eq hi.pre))

private theorem fastMate (hb : IsPolyTime b) (he : IsPolyTime es) (hw : IsPolyTime w)
    (hi : Num i) (hj : Num j) : Fast fun s => mate (b s) (es s) (w s) (i s) (j s) := by
  have hc := fastBool (IsPolyTime.combine (fun a b => decide (a = b)) (polyHead (polyFrameAt hj hw))
    (polyHead (polyFrameAt hi hw)))
  simp only [decide_eq_true_eq] at hc
  exact hc.and ((hi.eq hj).neg.and ((fastOccurs hb he hi hj).or (fastOccurs hb he hj hi)))

private theorem fastMatched (hb : IsPolyTime b) (he : IsPolyTime es) (hw : IsPolyTime w)
    (hn : Num n) : Fast fun s => matched (b s) (es s) (w s) (n s) := by
  unfold matched
  have hi := numRead polyAfterFrame
  have hf := polyFirstFrame.comp polyFirstFrame
  have hb' := hf.comp hb
  have he' := hf.comp he
  have hw' := hf.comp hw
  refine fastAll hb ((hi.lt hn.pre).imp (fastSome (polyFirstFrame.comp hb)
    ((hi.lt hn.pre.pre).and ((fastMate hb' he' hw' hi.pre hi).and (fastAll hb' ?_)))))
  exact (hi.lt hn.pre.pre.pre).imp ((fastMate (polyFirstFrame.comp hb')
    (polyFirstFrame.comp he') (polyFirstFrame.comp hw') hi.pre.pre hi).imp (hi.eq hi.pre))

end

private noncomputable def verify (q : Bits × Bits) := test (accepts q.1 q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hb := hw.comp polyFirstFrame
  have hn := numRead (hx.comp polyFirstFrame)
  have hk := numRead ((hx.comp polyAfterFrame).comp polyAfterFrame)
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have h : Fast fun s => accepts (unframeBits (firstFrame s)) (unframeBits (afterFrame s)) :=
    (fastBool (hd _ hx)).and ((hk.eq (Num.const 2)).and (((Num.const 1).lt hn).and
      ((fastCovers hb he hn).and ((fastSimple hb he hn).and
        (fastMatched hb he (hw.comp polyAfterFrame) hn)))))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  change test (accepts (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))) = _
  simp [unframeBits_encode, verify]

/-! ### Correctness of the scans -/

section

variable {b es w : Bits} {n : ℕ} {E : List (ℕ × ℕ)}

private theorem inEdges_iff (he : bitDecode es = some E) (i : ℕ) :
    inEdges es i ↔ i < E.length := by simp [inEdges, frameLt_decode he]

private theorem edge_get (he : bitDecode es = some E) (i : Fin E.length) :
    edge es i = E.get i := by
  have h := frameAt_decode he (j := encodeNat i) (by simp)
  simp only [Computability.decode_encodeNat] at h
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private theorem cover_ranges (he : bitDecode es = some E) (hc : covers b es n) :
    (∀ i : Fin n, i.val ∈ indices b) ∧ (∀ i : Fin E.length, i.val ∈ indices b) := by
  have h (i : ℕ) (hi : i ≤ n ∨ i ≤ E.length) : i ∈ indices b := by
    induction i with
    | zero => exact hc.1
    | succ i ih =>
      apply hc.2 i (ih (by omega))
      rw [inEdges_iff he]
      omega
  exact ⟨fun i => h i (.inl i.isLt.le), fun i => h i (.inr i.isLt.le)⟩

private theorem scanAll (hc : ∀ i : Fin n, i.val ∈ indices b) {p : ℕ → Prop}
    (hp : ∀ i, p i ↔ i < n) (q : ℕ → Prop) :
    (∀ i ∈ indices b, p i → q i) ↔ ∀ i : Fin n, q i :=
  ⟨fun h i => h i (hc i) ((hp i).mpr i.isLt), fun h i _ hi => h ⟨i, (hp i).mp hi⟩⟩

private theorem scanSome (hc : ∀ i : Fin n, i.val ∈ indices b) {p : ℕ → Prop}
    (hp : ∀ i, p i ↔ i < n) (q : ℕ → Prop) :
    (∃ i ∈ indices b, p i ∧ q i) ↔ ∃ i : Fin n, q i := by
  constructor
  · rintro ⟨i, _, hi, h⟩
    exact ⟨⟨i, (hp i).mp hi⟩, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, hc i, (hp i).mpr i.isLt, h⟩

private theorem occurs_iff (he : bitDecode es = some E)
    (hc : ∀ i : Fin E.length, i.val ∈ indices b) (u v : ℕ) :
    occurs b es u v ↔ (u, v) ∈ E := by
  rw [occurs, scanSome hc (inEdges_iff he), List.mem_iff_get]
  simp only [edge_get he]

private theorem simple_iff (he : bitDecode es = some E)
    (hc : ∀ i : Fin E.length, i.val ∈ indices b) :
    simple b es n ↔ E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  unfold simple
  simp only [scanAll hc (inEdges_iff he), edge_get he, occurs_iff he hc]
  constructor
  · intro h
    refine ⟨List.nodup_iff_injective_get.mpr fun i j hij =>
      Fin.ext ((h j).2.2.2.2 i hij), ?_⟩
    intro e hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
    obtain ⟨hu, hv, hne, hr, _⟩ := h i
    exact ⟨hu, hv, hne, hr⟩
  · rintro ⟨hd, h⟩ i
    obtain ⟨hu, hv, hne, hr⟩ := h _ (List.get_mem E i)
    exact ⟨hu, hv, hne, hr, fun j hij => congrArg Fin.val (hd.get_inj_iff.mp hij)⟩

private def paired (G : SimpleGraph (Fin n)) (c : Fin n → Bool) : Prop :=
  ∀ u, ∃! v, c v = c u ∧ G.Adj u v

private theorem matched_iff (he : bitDecode es = some E) (hc : covers b es n) :
    matched b es w n ↔ paired (Cslib.Complexity.Karp.edgeGraph n E) (fun u => colour w u) := by
  obtain ⟨hv, hi⟩ := cover_ranges he hc
  have hlt : ∀ i : ℕ, i < n ↔ i < n := fun _ => Iff.rfl
  simp only [matched, scanAll hv hlt, scanSome hv hlt, mate, occurs_iff he hi,
    paired, ExistsUnique, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    ne_eq, Fin.ext_iff]

private theorem feasible_iff {k : ℕ} (hk : k = 2) :
    PartitionIntoPerfectMatchingsFeasible (n, E, k) ↔
      ∃ c, paired (Cslib.Complexity.Karp.edgeGraph n E) c := by
  subst k
  constructor
  · rintro ⟨l, hl, c, h⟩
    change l ≤ 2 at hl
    let f (a : Fin l) := decide (a.val = 1)
    have hf : Function.Injective f := by
      intro a b hab
      simp [f] at hab
      apply Fin.ext
      omega
    refine ⟨f ∘ c, fun u => ?_⟩
    obtain ⟨v, ⟨_, hv, huv⟩, hu⟩ := h (c u) (v := u) rfl
    exact ⟨v, ⟨congrArg f hv, huv⟩, fun t ht => hu t ⟨rfl, hf ht.1, ht.2⟩⟩
  · rintro ⟨c, h⟩
    let f (a : Bool) : Fin 2 := if a then 1 else 0
    have hf : Function.Injective f := by decide
    refine ⟨2, le_rfl, f ∘ c, fun j u hu => ?_⟩
    change f (c u) = j at hu
    obtain ⟨v, ⟨hv, huv⟩, huniq⟩ := h u
    exact ⟨v, ⟨hu, (congrArg f hv).trans hu, huv⟩, fun t ht =>
      huniq t ⟨hf (Eq.trans ht.2.1 hu.symm), ht.2.2⟩⟩

-- No isolated vertices: the two projections of the edge list cover the entire range.
private theorem vertex_bound {c : Fin n → Bool}
    (h : paired (Cslib.Complexity.Karp.edgeGraph n E) c) : n ≤ 2 * E.length := by
  let ends := E.map Prod.fst ++ E.map Prod.snd
  have hs : Finset.range n ⊆ ends.toFinset := by
    intro u hu
    let a : Fin n := ⟨u, Finset.mem_range.mp hu⟩
    obtain ⟨v, ⟨_, hadj⟩, _⟩ := h a
    rw [List.mem_toFinset, List.mem_append]
    rcases hadj.2 with he | he
    · exact Or.inl (List.mem_map.mpr ⟨(u, v.val), he, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨(v.val, u), he, rfl⟩)
  simpa [ends, two_mul] using (Finset.card_le_card hs).trans ends.toFinset_card_le

private theorem indices_encode (l : List ℕ) : indices (bitEncode l) = l := by
  have h := bitDecode_bitEncode l
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [indices, hb]

private theorem colour_encode (c : Fin n → Bool) (u : Fin n) :
    colour (bitEncode (List.ofFn c)) u = c u := by
  have h := frameAt_decode (bitDecode_bitEncode (List.ofFn c)) (j := encodeNat u) (by simp)
  rw [colour, bool_eq_of_decode h]
  simp

private theorem accepts_iff {x cert : Bits} {k : ℕ}
    (hx : bitDecode x = some (n, E, k)) :
    accepts x cert ↔ WellFormed (n, E, k) ∧
      covers (firstFrame cert) (firstFrame (afterFrame x)) n ∧
      paired (Cslib.Complexity.Karp.edgeGraph n E) (fun u => colour (afterFrame cert) u) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  change some (decodeNat (firstFrame x)) = some n at hn
  change some (decodeNat (afterFrame (afterFrame x))) = some k at hk
  simp only [accepts, hx, Option.isSome_some, true_and, Option.some.inj hn, Option.some.inj hk,
    WellFormed, PartitionIntoPerfectMatchings.WellFormed]
  constructor
  · rintro ⟨rfl, hn', hc, hs, hm⟩
    exact ⟨⟨⟨(simple_iff he (cover_ranges he hc).2).mp hs, by omega, hn'⟩, rfl⟩,
      hc, (matched_iff he hc).mp hm⟩
  · rintro ⟨⟨⟨hs, _, hn'⟩, rfl⟩, hc, hm⟩
    exact ⟨rfl, hn', hc, (simple_iff he (cover_ranges he hc).2).mpr hs,
      (matched_iff he hc).mpr hm⟩

open Polynomial in
private noncomputable def bound : Polynomial ℕ :=
  let m := 2 * X + 1
  2 * (m * (2 * m + 1)) + 1 + 3 * (2 * X)

private theorem complete {x : Bits} {k : ℕ} (hx : bitDecode x = some (n, E, k))
    (hw : WellFormed (n, E, k)) (hf : PartitionIntoPerfectMatchingsFeasible (n, E, k)) :
    ∃ w : Bits, w.length ≤ bound.eval x.length ∧ verify (x, w) := by
  obtain ⟨c, hc⟩ := (feasible_iff hw.2).mp hf
  have hn := vertex_bound hc
  have hm := decoded_middle_list_length_le hx
  let m := 2 * x.length + 1
  let b := bitEncode (List.range m)
  let w := bitEncode (List.ofFn c)
  refine ⟨delimit b ++ w, ?_, ?_⟩
  · have hb : b.length ≤ m * (2 * m + 1) :=
      bounded_nat_list_encode_length_le _ m (by simp) (fun _ hi => List.mem_range.mp hi)
    have hwlen : w.length = 3 * n := by simp [w, length_bitEncode_bits]
    simp only [List.length_append, length_delimit, hwlen, bound, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    unfold m at hb
    omega
  · rw [verify, test_true, accepts_iff hx, firstFrame_delimit, afterFrame_delimit]
    refine ⟨hw, ?_, ?_⟩
    · have he := (decode_pair_fields (decode_pair_fields hx).2).1
      simp only [covers, b, indices_encode, List.mem_range, inEdges_iff he, m]
      exact ⟨by omega, fun i _ hi => by omega⟩
    · simpa only [w, colour_encode] using hc

end

/-- **PARTITION INTO PERFECT MATCHINGS with `K = 2` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoPerfectMatchingsTwo_mem_NP :
    partitionIntoPerfectMatchingsTwoDec ∈ Cslib.Complexity.NP := by
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  unfold partitionIntoPerfectMatchingsTwoDec
  cases hx : bitDecode (α := PartitionIntoPerfectMatchingsInstance) x with
  | none => simp [verify, accepts, hx]
  | some i =>
    classical
    obtain ⟨n, E, k⟩ := i
    rw [decide_eq_true_eq]
    constructor
    · exact fun h => complete hx h.1 h.2
    · rintro ⟨cert, _, hv⟩
      rw [verify, test_true, accepts_iff hx] at hv
      exact ⟨hv.1, (feasible_iff hv.1.2).mpr ⟨_, hv.2.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
