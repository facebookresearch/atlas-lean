/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SHORTEST PATH WITH FORBIDDEN PAIRS belongs to NP

The certificate lists the interior vertices. The verifier checks consecutive pairs by scanning
`s :: p` and `p ++ [f]` in parallel. It allows stationary steps, so the empty certificate works
for `s = f` even without a loop. Erasing repetitions can only shorten the walk and cannot create
a forbidden pair. Conversely, every interior vertex of a simple path occurs among the listed
edge endpoints, giving a certificate bound even when the binary vertex count is large.

For the simple graph check, use the GRAPH COLORING verifier with the edge list itself as its
color list: each vertex has its own index as color. No coloring is needed in the certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private abbrev Edges := List (ℕ × ℕ)

private def adjacent (E : Edges) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- What the verifier checks after decoding. The length test implies positivity of `K`. -/
private def Accepts (i : ShortestPathWithForbiddenPairsInstance) (p : List ℕ) : Prop :=
  let (n, E, C, s, f, K) := i
  GraphColoring.WellFormed (n, E, n) ∧ s < n ∧ f < n ∧ (s :: p).length ≤ K ∧
    ((s :: p) ++ [f]).IsChain (fun u v => u = v ∨ adjacent E u v) ∧
    ∀ c ∈ C, c.1 < n ∧ c.2 < n ∧
      (c.1 ∈ (s :: p) ++ [f] → c.2 ∈ (s :: p) ++ [f] → c.1 = c.2)

/-- Simplify the tail first. If it still visits the start, retain just the suffix from there. -/
private theorem shorten {E : Edges} {s : ℕ} {p : List ℕ}
    (h : (s :: p).IsChain (fun u v => u = v ∨ adjacent E u v)) :
    ∃ q, (s :: q).Sublist (s :: p) ∧ (s :: q).getLast? = (s :: p).getLast? ∧
      (s :: q).Nodup ∧ (s :: q).IsChain (adjacent E) := by
  induction p generalizing s with
  | nil => exact ⟨[], by simp⟩
  | cons a p ih =>
    obtain ⟨ha, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨q, hsub, hlast, hnd, hc⟩ := ih ht
    rw [List.getLast?_cons_cons]
    by_cases hs : s ∈ a :: q
    · obtain ⟨l, r, he⟩ := List.mem_iff_append.mp hs
      have hsr : (s :: r).Sublist (a :: q) := List.IsSuffix.sublist ⟨l, he.symm⟩
      refine ⟨r, (hsr.trans hsub).cons s, ?_, hnd.sublist hsr, ?_⟩
      · rw [← hlast, he, List.getLast?_append_of_ne_nil _ (by simp)]
      · rw [he] at hc
        exact hc.right_of_append
    · exact ⟨a :: q, hsub.cons_cons s, List.getLast?_cons_cons.trans hlast,
        List.nodup_cons.mpr ⟨hs, hnd⟩, hc.cons_cons (ha.resolve_left fun e => hs (by simp [e]))⟩

private theorem sound {i : ShortestPathWithForbiddenPairsInstance} {p : List ℕ}
    (h : Accepts i p) : WellFormed i ∧ ShortestPathWithForbiddenPairsFeasible i := by
  obtain ⟨n, E, C, s, f, K⟩ := i
  obtain ⟨⟨hnd, hE⟩, hs, hf, hK, hc, hp⟩ := h
  obtain ⟨q, hsub, hlast, hq, hchain⟩ := shorten hc
  refine ⟨⟨hnd, hE, fun c h => ⟨(hp c h).1, (hp c h).2.1⟩, hs, hf, Nat.lt_of_lt_of_le
    (Nat.succ_pos _) hK⟩, s :: q, rfl, hlast.trans (List.getLast?_concat (l := s :: p)), hq,
    hchain,
    fun c h hu hv => (hp c h).2.2 (hsub.subset hu) (hsub.subset hv), ?_⟩
  exact hsub.length_le.trans (by simpa using Nat.add_le_add_right hK 1)

/-- Every internal vertex is an endpoint of the edge by which the path leaves it. -/
private theorem interior_subset {E : Edges} {p : List ℕ} {f : ℕ}
    (hc : (p ++ [f]).IsChain (adjacent E)) : p ⊆ E.map Prod.fst ++ E.map Prod.snd := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨b, hb⟩ : ∃ b, adjacent E a b := by
      cases p with
      | nil => exact ⟨f, (List.isChain_cons_cons.mp hc).1⟩
      | cons b p => exact ⟨b, (List.isChain_cons_cons.mp hc).1⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hm
    · rcases hb with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
    · exact ih hc.tail hm

private theorem complete {i : ShortestPathWithForbiddenPairsInstance} (hw : WellFormed i)
    (hf : ShortestPathWithForbiddenPairsFeasible i) :
    ∃ p, Accepts i p ∧ p.Nodup ∧ p ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd := by
  obtain ⟨n, E, C, s, f, K⟩ := i
  obtain ⟨hnd, hE, hC, hs, ht, hK⟩ := hw
  obtain ⟨l, hh, hl, hn, hc, hp, hk⟩ := hf
  dsimp only at hh hl hn hc hp hk hC hs ht hK
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  cases l with
  | nil =>
    obtain rfl : f = s := Option.some.inj hh
    refine ⟨[], ⟨⟨hnd, hE⟩, hs, ht, hK, by simp, ?_⟩, by simp, by simp⟩
    intro c h
    exact ⟨(hC c h).1, (hC c h).2, by simp; grind⟩
  | cons a p =>
    obtain rfl : a = s := Option.some.inj hh
    refine ⟨p, ⟨⟨hnd, hE⟩, hs, ht, ?_, hc.imp (fun {_ _} h => Or.inr h),
      fun c h => ⟨(hC c h).1, (hC c h).2, hp c h⟩⟩, ?_, interior_subset hc.tail⟩
    · simpa using hk
    · exact (List.nodup_append.mp hn).1.tail

open GraphColoring.Verification in
private theorem self_coloring (n : ℕ) (E : Edges) :
    ok n n E E = true ↔ GraphColoring.WellFormed (n, E, n) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, ?_⟩
  rintro ⟨hnd, he⟩
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, id_eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, fun e h => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hab, -⟩ := he e h
    exact ⟨ha, hb, ha, hb, hab, hab⟩
  · refine List.Pairwise.imp_of_mem (p := hnd) fun {a b} ha hb hne => ?_
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (he a ha).2.2.2 ?_,
      id, id, id, id⟩
    exact (Prod.ext h.2 h.1 : (a.2, a.1) = b).symm ▸ hb

/-! ### Checks on framed bit strings -/

private abbrev Bits := List Bool

private def sameEdge (uv e : Bits) : Bool :=
  decide (decodeNat (firstFrame uv) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame uv) = decodeNat (afterFrame e))

private def step (es u v : Bits) : Bool :=
  decide (decodeNat u = decodeNat v) ||
    (anyF sameEdge (delimit u ++ v) es || anyF sameEdge (delimit v ++ u) es)

private def visits (p v : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) v p

private def allowed (np c : Bits) : Bool :=
  let a := firstFrame c
  let b := afterFrame c
  decide (decodeNat a < decodeNat (firstFrame np)) &&
    (decide (decodeNat b < decodeNat (firstFrame np)) &&
      (!(visits (afterFrame np) a && visits (afterFrame np) b) ||
        decide (decodeNat a = decodeNat b)))

private def check (n es cs s f k w : Bits) : Bool :=
  let left := delimit s ++ w
  let right := w ++ delimit f
  GraphColoring.Verification.gcCheck (delimit n ++ (delimit es ++ n)) es &&
    (decide (decodeNat s < decodeNat n) && (decide (decodeNat f < decodeNat n) &&
      (!frameLt k left && (all2 step es left right &&
        allF allowed (delimit n ++ (delimit s ++ right)) cs))))

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let y := afterFrame x
  let z := afterFrame y
  let t := afterFrame z
  let r := afterFrame t
  (bitDecode (α := ShortestPathWithForbiddenPairsInstance) x).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    check (firstFrame x) (firstFrame y) (firstFrame z) (firstFrame t) (firstFrame r)
      (afterFrame r) q.2

private theorem edge_iff {es : Bits} {E : Edges} (he : bitDecode es = some E) (u v : Bits) :
    anyF sameEdge (delimit u ++ v) es = true ↔ (decodeNat u, decodeNat v) ∈ E := by
  rw [anyF_decode he (Q := fun e => decide ((decodeNat u, decodeNat v) = e))]
  · simp
  · rintro e ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    simp only [sameEdge, firstFrame_delimit, afterFrame_delimit,
      (Option.some.inj ha : decodeNat (firstFrame e) = a),
      (Option.some.inj hb : decodeNat (afterFrame e) = b), Prod.mk.injEq, Bool.decide_and]

private theorem chain_iff {es l r : Bits} {E : Edges} {p : List ℕ} {s f : ℕ}
    (he : bitDecode es = some E) (hl : bitDecode l = some (s :: p))
    (hr : bitDecode r = some (p ++ [f])) :
    all2 step es l r = true ↔ ((s :: p) ++ [f]).IsChain (fun u v => u = v ∨ adjacent E u v) := by
  let Q (a b : ℕ) := decide (a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E)
  rw [all2_decode hl hr (Q := Q), Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  · apply and_congr_right
    intro _
    simp only [Q, decide_eq_true_eq, adjacent, Prod.forall]
  · intro u v a b hu hv
    rw [Bool.eq_iff_iff, step, Bool.or_eq_true, Bool.or_eq_true, edge_iff he, edge_iff he,
      decide_eq_true_eq, (Option.some.inj hu : decodeNat u = a),
      (Option.some.inj hv : decodeNat v = b)]
    simp only [Q, decide_eq_true_eq]

private theorem visits_iff {w : Bits} {p : List ℕ} (hw : bitDecode w = some p) (v : Bits) :
    visits w v = true ↔ decodeNat v ∈ p := by
  rw [visits, anyF_decode hw (Q := fun a => decide (decodeNat v = a))]
  · simp
  · intro b a h
    rw [(Option.some.inj h : decodeNat b = a)]

private theorem allowed_iff {cs w : Bits} {C : Edges} {p : List ℕ}
    (hc : bitDecode cs = some C) (hw : bitDecode w = some p) (n : Bits) :
    allF allowed (delimit n ++ w) cs = true ↔
      ∀ c ∈ C, c.1 < decodeNat n ∧ c.2 < decodeNat n ∧ (c.1 ∈ p → c.2 ∈ p → c.1 = c.2) := by
  let Q (c : ℕ × ℕ) := decide (c.1 < decodeNat n ∧ c.2 < decodeNat n ∧
    (c.1 ∈ p → c.2 ∈ p → c.1 = c.2))
  rw [allF_decode hc (Q := Q)]
  · simp only [Q, List.all_eq_true, decide_eq_true_eq]
  · rintro c ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    rw [Bool.eq_iff_iff]
    simp only [allowed, Q, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, visits_iff hw,
      decide_eq_true_eq,
      (Option.some.inj ha : decodeNat (firstFrame c) = a),
      (Option.some.inj hb : decodeNat (afterFrame c) = b)]
    tauto

private theorem with_endpoints {w : Bits} {p : List ℕ} (hw : bitDecode w = some p) (s f : Bits) :
    bitDecode (delimit s ++ w) = some (decodeNat s :: p) ∧
      bitDecode (w ++ delimit f) = some (p ++ [decodeNat f]) ∧
      bitDecode (delimit s ++ (w ++ delimit f)) = some ((decodeNat s :: p) ++ [decodeNat f]) := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hw
  have frames (xs : List Bits) : bitDecode (α := List ℕ) (xs.map delimit).flatten =
      some (xs.map decodeNat) := by rw [decode_list_nat, undelimitBlocks_flatten_delimit]; rfl
  rw [blocks_decode_sound hbs]
  refine ⟨frames (s :: bs), ?_, ?_⟩
  · simpa using frames (bs ++ [f])
  · simpa using frames (s :: (bs ++ [f]))

private theorem check_iff {x w : Bits} {i : ShortestPathWithForbiddenPairsInstance} {p : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some p) :
    verify (x, w) = true ↔ Accepts i p := by
  obtain ⟨n, E, C, s, f, K⟩ := i
  obtain ⟨hn, hy⟩ := decode_pair_fields hx
  obtain ⟨he, hz⟩ := decode_pair_fields hy
  obtain ⟨hc, ht⟩ := decode_pair_fields hz
  obtain ⟨hs, hr⟩ := decode_pair_fields ht
  obtain ⟨hf, hk⟩ := decode_pair_fields hr
  let t := afterFrame (afterFrame (afterFrame x))
  obtain ⟨hl, hri, hall⟩ := with_endpoints hw (firstFrame t) (firstFrame (afterFrame t))
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check,
    GraphColoring.Verification.gcCheck, hg, he, Bool.and_eq_true, self_coloring,
    frameLt_decode hl, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    chain_iff he hl hri, allowed_iff hc hall, decide_eq_true_eq,
    (Option.some.inj hn : decodeNat (firstFrame x) = n),
    (Option.some.inj hs : decodeNat (firstFrame t) = s),
    (Option.some.inj hf : decodeNat (firstFrame (afterFrame t)) = f),
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame t)) = K), Accepts, t]

/-! ### Running time and certificate length -/

private theorem polyStep : IsPolyTime fun x =>
    step (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have h : IsPolyTime fun x => sameEdge (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  have U := A.comp F
  have V := A.comp A
  exact combine Bool.or (polyNatEq U V) (combine Bool.or (polyAnyF h (polyPack U V) F)
    (polyAnyF h (polyPack V U) F))

private theorem polyAllowed : IsPolyTime fun x => allowed (firstFrame x) (afterFrame x) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := A.comp F
  have b := A.comp A
  have n := F.comp F
  have p := F.comp A
  have mem {v : Bits → Bits} (hv : IsPolyTime v) :
      IsPolyTime fun x => visits (afterFrame (firstFrame x)) (v x) :=
    polyAnyF (P := fun u w => decide (decodeNat u = decodeNat w)) (polyNatEq F A) hv p
  exact combine Bool.and (polyNatLt a n) (combine Bool.and (polyNatLt b n)
    (combine Bool.or (polyNotB (combine Bool.and (mem a) (mem b))) (polyNatEq a b)))

private theorem polyCheck {n es cs s f k w : Bits → Bits}
    (hn : IsPolyTime n) (he : IsPolyTime es) (hc : IsPolyTime cs) (hs : IsPolyTime s)
    (hf : IsPolyTime f) (hk : IsPolyTime k) (hw : IsPolyTime w) :
    IsPolyTime fun x => check (n x) (es x) (cs x) (s x) (f x) (k x) (w x) := by
  have graph := (polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have left := polyPack hs hw
  have right := polyAppend hw (hf.comp polyDelimit)
  exact combine Bool.and graph (combine Bool.and (polyNatLt hs hn)
    (combine Bool.and (polyNatLt hf hn) (combine Bool.and (polyNotB (polyFrameLt hk left))
      (combine Bool.and (polyAll2 polyStep he left right)
        (polyAllF polyAllowed (polyPack hn (polyPack hs right)) hc)))))

private theorem polyVerify : IsPolyTime verify := by
  have nums := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have pairs := polyDecodable_list nums
  have inst : PolyDecodable ShortestPathWithForbiddenPairsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs (polyDecodable_prod pairs
      (polyDecodable_prod polyDecodable_nat nums)))
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have y := x.comp polyAfterFrame
  have z := y.comp polyAfterFrame
  have t := z.comp polyAfterFrame
  have r := t.comp polyAfterFrame
  have h := polyCheck (x.comp polyFirstFrame) (y.comp polyFirstFrame) (z.comp polyFirstFrame)
    (t.comp polyFirstFrame) (r.comp polyFirstFrame) (r.comp polyAfterFrame) w
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x)
    (polyDecodable_list polyDecodable_nat _ w)) h) ?_
  rintro ⟨a, b⟩
  have hab : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [Function.comp_apply, hab, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem short {i : ShortestPathWithForbiddenPairsInstance} {x : Bits} {p : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hnd : p.Nodup)
    (hp : p ⊆ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) :
    (bitEncode p).length ≤ (Polynomial.C 2 * Polynomial.X *
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)).eval x.length := by
  obtain ⟨n, E, C, s, f, K⟩ := i
  obtain ⟨-, he, -⟩ := hw
  have hlen := (hnd.subperm hp).length_le
  simp only [List.length_append, List.length_map] at hlen
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have hn' : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn',
      BinaryNatEncoding.length_encodeNat] at h
    have := length_frames x
    omega
  have hsize : ∀ v ∈ p, v.size ≤ n.size := by
    intro v hv
    apply Nat.size_le_size
    rcases List.mem_append.mp (hp hv) with h | h
    · obtain ⟨e, hem, rfl⟩ := List.mem_map.mp h
      exact (he e hem).1.le
    · obtain ⟨e, hem, rfl⟩ := List.mem_map.mp h
      exact (he e hem).2.1.le
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add]
  exact (list_nat_encode_length_le p n.size hsize).trans (Nat.mul_le_mul (by omega) (by omega))

/-- **SHORTEST PATH WITH FORBIDDEN PAIRS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem shortestPathWithForbiddenPairs_mem_NP :
    shortestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ShortestPathWithForbiddenPairsInstance) x with
  | none => simp [shortestPathWithForbiddenPairsDec, hx, verify]
  | some i =>
    simp only [shortestPathWithForbiddenPairsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨p, h, hnd, hp⟩ := complete hw hf
      exact ⟨bitEncode p, short hx hw hnd hp, (check_iff hx (bitDecode_bitEncode p)).mpr h⟩
    · rintro ⟨w, -, h⟩
      have hd : (bitDecode (α := List ℕ) w).isSome := by
        simp only [verify, Bool.and_eq_true] at h
        exact h.1.2
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
      exact sound ((check_iff hx hp).mp h)

end MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs
