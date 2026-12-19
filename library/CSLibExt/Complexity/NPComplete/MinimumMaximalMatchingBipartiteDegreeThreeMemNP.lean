/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import MathlibExt.Combinatorics.SimpleGraph.RandomlyMatchable

/-!
# Verifying small maximal matchings in subcubic bipartite graphs

The certificate gives a sparse two-coloring and a list of indices of dominating edges.
The latter need not form a matching: edge domination yields a maximal matching of no
larger size. The degree test looks for four distinct edges with a common endpoint.
All loops range over lists in the input or certificate, never the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

open MinimumMaximalMatching (Graph MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible)
open SimpleGraph

private abbrev Edge := ℕ × ℕ

private def unordered (p : Edge) : Sym2 ℕ := s(p.1, p.2)

private abbrev label {n : ℕ} : Sym2 (Fin n) → Sym2 ℕ := Sym2.map Fin.val

variable {n k : ℕ} {es : List Edge}

private theorem listed {e : Sym2 (Fin n)} (he : e ∈ (Graph (n, es, k)).edgeSet) :
    ∃ p ∈ es, unordered p = label e := by
  obtain ⟨⟨u, v⟩⟩ := e
  change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at he
  rcases he.2 with h | h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, Sym2.eq_swap⟩

private theorem realized (hw : GraphColoring.WellFormed (n, es, 2)) {p : Edge} (hp : p ∈ es) :
    ∃ e ∈ (Graph (n, es, k)).edgeSet, label e = unordered p := by
  obtain ⟨ha, hb, hab, -⟩ := hw.2 p hp
  let a : Fin n := ⟨p.1, ha⟩
  let b : Fin n := ⟨p.2, hb⟩
  exact ⟨s(a, b), (Graph _).mem_edgeSet.mpr ⟨fun h => hab (congrArg Fin.val h), .inl hp⟩, rfl⟩

private def fan (v : ℕ) (b c d : Edge) : Bool :=
  decide (v ∈ unordered b) && decide (v ∈ unordered c) && decide (v ∈ unordered d)

private def safe (a b c d : Edge) : Bool :=
  let same := fun p q => decide (unordered p = unordered q)
  same a b || same a c || same a d || same b c || same b d || same c d ||
    !(fan a.1 b c d || fan a.2 b c d)

private theorem unsafe_iff (a b c d : Edge) : safe a b c d = false ↔
    (unordered a ≠ unordered b ∧ unordered a ≠ unordered c ∧ unordered a ≠ unordered d ∧
      unordered b ≠ unordered c ∧ unordered b ≠ unordered d ∧ unordered c ≠ unordered d) ∧
    ∃ v ∈ unordered a, v ∈ unordered b ∧ v ∈ unordered c ∧ v ∈ unordered d := by
  simp only [safe, fan, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [show (∃ v ∈ unordered a, v ∈ unordered b ∧ v ∈ unordered c ∧ v ∈ unordered d) ↔
      (a.1 ∈ unordered b ∧ a.1 ∈ unordered c ∧ a.1 ∈ unordered d) ∨
      (a.2 ∈ unordered b ∧ a.2 ∈ unordered c ∧ a.2 ∈ unordered d) by
    simp only [unordered, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]]

private def subcubic (es : List Edge) : Bool :=
  es.all fun a => es.all fun b => es.all fun c => es.all (safe a b c)

open Classical in
private theorem subcubic_iff (hw : GraphColoring.WellFormed (n, es, 2)) :
    subcubic es = true ↔ ∀ v, (Graph (n, es, k)).degree v ≤ 3 := by
  let G := Graph (n, es, k)
  have liftEdge {v : Fin n} {p : Edge} (hp : p ∈ es) (hv : v.val ∈ unordered p) :
      unordered p ∈ label '' G.incidenceSet v := by
    obtain ⟨e, he, eq⟩ := realized (k := k) hw hp
    rw [← eq, Sym2.mem_map] at hv
    obtain ⟨w, hw', hwv⟩ := hv
    exact ⟨e, ⟨he, Fin.ext hwv ▸ hw'⟩, eq⟩
  have lower {v : Fin n} {e : Sym2 (Fin n)} (he : e ∈ G.incidenceSet v) :
      ∃ p ∈ es, unordered p = label e ∧ v.val ∈ unordered p := by
    obtain ⟨p, hp, eq⟩ := listed (k := k) he.1
    exact ⟨p, hp, eq, eq.symm ▸ Sym2.mem_map.mpr ⟨v, he.2, rfl⟩⟩
  simp only [subcubic, List.all_eq_true]
  constructor
  · intro h v
    rw [← G.ncard_incidenceSet v]
    by_contra! bad
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
      (Set.three_lt_ncard_iff (Set.toFinite _)).mp bad
    obtain ⟨p, hp, ep, vp⟩ := lower ha
    obtain ⟨q, hq, eq, vq⟩ := lower hb
    obtain ⟨r, hr, er, vr⟩ := lower hc
    obtain ⟨t, ht, et, vt⟩ := lower hd
    have hinj : Function.Injective (@label n) := Sym2.map.injective Fin.val_injective
    have fail : safe p q r t = false := by
      refine (unsafe_iff ..).mpr ⟨?_, v.val, vp, vq, vr, vt⟩
      simp only [ep, eq, er, et, ne_eq, hinj.eq_iff]
      exact ⟨hab, hac, had, hbc, hbd, hcd⟩
    exact Bool.noConfusion ((h p hp q hq r hr t ht).symm.trans fail)
  · intro h a ha b hb c hc d hd
    by_contra! bad
    obtain ⟨hne, x, xa, xb, xc, xd⟩ := (unsafe_iff ..).mp (Bool.eq_false_iff.mpr bad)
    have hx : x < n := by
      rcases Sym2.mem_iff.mp xa with rfl | rfl
      · exact (hw.2 a ha).1
      · exact (hw.2 a ha).2.1
    let v : Fin n := ⟨x, hx⟩
    have large : 3 < (label '' G.incidenceSet v).ncard :=
      (Set.three_lt_ncard_iff ((Set.toFinite _).image _)).mpr
        ⟨_, _, _, _, liftEdge (v := v) ha xa, liftEdge (v := v) hb xb,
          liftEdge (v := v) hc xc, liftEdge (v := v) hd xd, hne⟩
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective),
      G.ncard_incidenceSet] at large
    exact (h v).not_gt large

private def hits (p q : Edge) : Bool := decide (p.1 ∈ unordered q) || decide (p.2 ∈ unordered q)

private theorem hits_iff (p q : Edge) : hits p q = true ↔ ∃ x ∈ unordered p, x ∈ unordered q := by
  simp only [hits, unordered, Bool.or_eq_true, decide_eq_true_eq, Sym2.mem_iff, or_and_right,
    exists_or, exists_eq_left]

private def dominates (es : List Edge) (js : List ℕ) : Bool :=
  es.all fun p => js.any fun j => decide (j < es.length) && hits p (es.getD j (0, 0))

private theorem dominating_sound (hw : GraphColoring.WellFormed (n, es, 2)) {js : List ℕ}
    (hsize : js.length ≤ k) (hd : dominates es js = true) :
    MinimumMaximalMatchingFeasible (n, es, k) := by
  classical
  let G := Graph (n, es, k)
  let keys := js.map fun j => unordered (es.getD j (0, 0))
  let D := Finset.univ.filter fun e : G.edgeSet => label e.val ∈ keys
  have small : D.card ≤ k := by
    have hinj : Function.Injective (fun e : G.edgeSet => label e.val) :=
      (Sym2.map.injective Fin.val_injective).comp Subtype.val_injective
    refine (Finset.card_le_card_of_injOn _ (t := keys.toFinset) ?_ hinj.injOn).trans
      ((List.toFinset_card_le _).trans ?_)
    · exact fun _ he => List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
    · simpa [keys] using hsize
  have dom : G.lineGraph.IsDominating D := by
    intro e
    obtain ⟨p, hp, eq⟩ := listed (k := k) e.property
    simp only [dominates, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hits_iff] at hd
    obtain ⟨j, hj, hlt, x, hx, hy⟩ := hd p hp
    rw [eq, Sym2.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hq : es.getD j (0, 0) ∈ es := by rw [List.getD_eq_getElem _ _ hlt]; simp
    obtain ⟨f, hf, ef⟩ := realized (k := k) hw hq
    have hD : (⟨f, hf⟩ : G.edgeSet) ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, List.mem_map.mpr ⟨j, hj, ef.symm⟩⟩
    by_cases he : (⟨f, hf⟩ : G.edgeSet) = e
    · exact .inl (he ▸ hD)
    rw [← ef, Sym2.mem_map] at hy
    obtain ⟨w, hw', hval⟩ := hy
    exact .inr ⟨_, hD, lineGraph_adj_iff_exists.mpr ⟨he, v, Fin.ext hval ▸ hw', hv⟩⟩
  obtain ⟨M, hmax, -, hcard⟩ := G.exists_maximal_matching_of_edge_dominating dom
    (Finset.empty_subset D) (by simp [SimpleGraph.IsIndepSet])
  rw [← Set.coe_ncard_eq_encard] at hcard
  refine ⟨M, hmax.1, le_trans (by exact_mod_cast hcard : M.edgeSet.ncard ≤ D.card) small, ?_⟩
  intro u v huv _
  by_cases hu : u ∈ M.verts
  · obtain ⟨w, hw', -⟩ := hmax.1 hu
    exact ⟨w, .inl hw'⟩
  have hv : v ∈ M.verts := by
    by_contra hn
    exact (RandomMatching.maximal_iff_no_free_edge hmax.1).mp hmax hu hn huv
  obtain ⟨w, hw', -⟩ := hmax.1 hv
  exact ⟨w, .inr hw'⟩

private theorem dominating_complete (hw : GraphColoring.WellFormed (n, es, 2))
    (hf : MinimumMaximalMatchingFeasible (n, es, k)) :
    ∃ js : List ℕ, js.length ≤ k ∧ (∀ j ∈ js, j < es.length) ∧ dominates es js = true := by
  classical
  obtain ⟨M, -, hsize, hmax⟩ := hf
  have index (e : M.edgeSet) : ∃ j : ℕ, j < es.length ∧
      unordered (es.getD j (0, 0)) = label e.val := by
    obtain ⟨p, hp, eq⟩ := listed (k := k) (M.edgeSet_subset e.property)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨j, hj, by rwa [List.getD_eq_getElem _ _ hj]⟩
  choose idx hlt heq using index
  let js := (Finset.univ : Finset M.edgeSet).toList.map idx
  refine ⟨js, ?_, ?_, ?_⟩
  · simpa only [js, List.length_map, Finset.length_toList, Finset.card_univ,
      Set.fintypeCard_eq_ncard] using hsize
  · intro j hj
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hj
    exact hlt e
  · simp only [dominates, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hits_iff]
    intro p hp
    obtain ⟨⟨⟨u, v⟩⟩, huv, eq⟩ := realized (k := k) hw hp
    have hit : ∃ e : M.edgeSet, ∃ z ∈ s(u, v), z ∈ e.val := by
      by_cases hm : M.Adj u v
      · exact ⟨⟨s(u, v), hm⟩, u, Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩
      obtain ⟨w, hw' | hw'⟩ := hmax u v huv hm
      · exact ⟨⟨s(u, w), hw'⟩, u, Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩
      · exact ⟨⟨s(v, w), hw'⟩, v, Sym2.mem_mk_right .., Sym2.mem_mk_left ..⟩
    obtain ⟨e, z, hz, hz'⟩ := hit
    refine ⟨idx e, List.mem_map.mpr ⟨e, by simp, rfl⟩, hlt e, z.val, ?_, ?_⟩
    · rw [← eq]; exact Sym2.mem_map.mpr ⟨z, hz, rfl⟩
    · rw [heq]; exact Sym2.mem_map.mpr ⟨z, hz', rfl⟩

/-! ## Scans of the given edge list -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

private abbrev Bits := List Bool

private def endpoints (p : Bits) : Edge := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem endpoints_eq {p : Bits} {e : Edge} (hp : bitDecode p = some e) :
    endpoints p = e := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

-- At each level the context stack holds the edges already chosen and the input list.
private def fourth (ctx d : Bits) : Bool :=
  safe (endpoints (firstFrame (afterFrame (afterFrame ctx))))
    (endpoints (firstFrame (afterFrame ctx))) (endpoints (firstFrame ctx)) (endpoints d)

private def third (ctx c : Bits) : Bool :=
  allF fourth (delimit c ++ ctx) (afterFrame (afterFrame ctx))

private def second (ctx b : Bits) : Bool :=
  allF third (delimit b ++ ctx) (afterFrame ctx)

private def first (E a : Bits) : Bool := allF second (delimit a ++ E) E

private theorem subcubic_scan {E : Bits} (he : bitDecode E = some es) :
    allF first E E = subcubic es := by
  apply allF_decode he
  intro a p ha
  unfold first
  apply allF_decode he
  intro b q hb
  rw [second, afterFrame_delimit]
  apply allF_decode he
  intro c r hc
  rw [third, afterFrame_delimit, afterFrame_delimit]
  apply allF_decode he
  intro d t hd
  simp only [fourth, firstFrame_delimit, afterFrame_delimit, endpoints_eq ha, endpoints_eq hb,
    endpoints_eq hc, endpoints_eq hd]

-- A candidate index must be in range before its edge can witness domination.
private def indexedHit (ctx j : Bits) : Bool :=
  frameLt j (afterFrame ctx) &&
    hits (endpoints (firstFrame ctx)) (endpoints (frameAt j (afterFrame ctx)))

private def covered (ctx p : Bits) : Bool :=
  anyF indexedHit (delimit p ++ afterFrame ctx) (firstFrame ctx)

private theorem dominates_scan {E J : Bits} {js : List ℕ} (he : bitDecode E = some es)
    (hj : bitDecode J = some js) : allF covered (delimit J ++ E) E = dominates es js := by
  apply allF_decode he
  intro p q hp
  rw [covered, firstFrame_delimit, afterFrame_delimit]
  apply anyF_decode hj
  intro j i hi
  have hij : decodeNat j = i := Option.some.inj hi
  subst i
  rw [indexedHit, firstFrame_delimit, afterFrame_delimit, frameLt_decode he, endpoints_eq hp]
  by_cases h : decodeNat j < es.length
  · rw [endpoints_eq (frameAt_decode he h), List.getD_eq_getElem _ _ h]
  · simp [h]

private theorem polyInc {v p : Bits → Bits} (hv : IsPolyTime v) (hp : IsPolyTime p) :
    IsPolyTime fun s => decide (decodeNat (v s) ∈ unordered (endpoints (p s))) := by
  have h := combine Bool.or (polyNatEq hv (hp.comp polyFirstFrame))
    (polyNatEq hv (hp.comp polyAfterFrame))
  convert h using 1
  funext s
  simp [endpoints, unordered, Sym2.mem_iff]

private theorem polySame {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => decide (unordered (endpoints (p s)) = unordered (endpoints (q s))) := by
  have a := hp.comp polyFirstFrame
  have b := hp.comp polyAfterFrame
  have c := hq.comp polyFirstFrame
  have d := hq.comp polyAfterFrame
  have h := combine Bool.or (combine Bool.and (polyNatEq a c) (polyNatEq b d))
    (combine Bool.and (polyNatEq a d) (polyNatEq b c))
  convert h using 1
  funext s
  simp [endpoints, unordered]

private theorem polySubcubic {E : Bits → Bits} (he : IsPolyTime E) :
    IsPolyTime fun s => allF first (E s) (E s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have a := ((f.comp r).comp r).comp f
  have b := (f.comp r).comp f
  have c := f.comp f
  have fanTime {v : Bits → Bits} (hv : IsPolyTime v) : IsPolyTime fun s =>
      fan (decodeNat (v s)) (endpoints (firstFrame (afterFrame (firstFrame s))))
        (endpoints (firstFrame (firstFrame s))) (endpoints (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyInc hv b) (polyInc hv c)) (polyInc hv r)
  have h4 : IsPolyTime fun s => fourth (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (combine Bool.or (polySame a b) (polySame a c)) (polySame a r)) (polySame b c))
      (polySame b r)) (polySame c r))
      (polyNotB (combine Bool.or (fanTime (a.comp f)) (fanTime (a.comp r))))
  have h3 : IsPolyTime fun s => third (firstFrame s) (afterFrame s) :=
    polyAllF h4 (polyPack r f) ((f.comp r).comp r)
  have h2 : IsPolyTime fun s => second (firstFrame s) (afterFrame s) :=
    polyAllF h3 (polyPack r f) (f.comp r)
  have h1 : IsPolyTime fun s => first (firstFrame s) (afterFrame s) :=
    polyAllF h2 (polyPack r f) f
  exact polyAllF h1 he he

private theorem polyDominates {E J : Bits → Bits} (he : IsPolyTime E) (hj : IsPolyTime J) :
    IsPolyTime fun s => allF covered (delimit (J s) ++ E s) (E s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have target := polyFrameAt r (f.comp r)
  have hi : IsPolyTime fun s => indexedHit (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt r (f.comp r)) (combine Bool.or
      (polyInc ((f.comp f).comp f) target) (polyInc ((f.comp f).comp r) target))
  have hc : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    polyAnyF hi (polyPack r (f.comp r)) (f.comp f)
  exact polyAllF hc (polyPack hj he) he

/-! ## The verifier on bit strings -/

-- The first frame holds the indices. The remaining bits are the coloring certificate.
private def verify (q : Bits × Bits) : Bool :=
  let N := firstFrame q.1
  let E := firstFrame (afterFrame q.1)
  let K := afterFrame (afterFrame q.1)
  let J := firstFrame q.2
  (bitDecode (α := MinimumMaximalMatchingInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) J).isSome &&
    gcCheck (delimit N ++ (delimit E ++ bitEncode (2 : ℕ))) (afterFrame q.2) &&
    decide (decodeNat [] < decodeNat K) && (frameLt K E || frameCountEq K E) &&
    !frameLt K J && allF first E E && allF covered (delimit J ++ E) E

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have N := x.comp polyFirstFrame
  have E := (x.comp polyAfterFrame).comp polyFirstFrame
  have K := (x.comp polyAfterFrame).comp polyAfterFrame
  have J := w.comp polyFirstFrame
  have valid := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    polyDecodable_nat)
  have coloring := (StreamScan.polyPair (polyPack N (polyPack E (polyConst (bitEncode (2 : ℕ)))))
    (w.comp polyAfterFrame)).comp isPolyTime_gcCheck
  have bounds := combine Bool.or (polyFrameLt K E) (polyFrameCountEq K E)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (valid _ x)
      (polyDecodable_list polyDecodable_nat _ J)) coloring) (polyNatLt (polyConst []) K))
    bounds) (polyNotB (polyFrameLt K J))) (polySubcubic E)) (polyDominates E J)
  apply polyFromRaw h
  rintro ⟨s, t⟩
  rw [show bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem verify_iff {x w : Bits} {js : List ℕ} (hx : bitDecode x = some (n, es, k))
    (hj : bitDecode (firstFrame w) = some js) : verify (x, w) = true ↔
    (∃ cs, bitDecode (afterFrame w) = some cs ∧ GraphColoring.Verification.ok n 2 es cs = true) ∧
      0 < k ∧ k ≤ es.length ∧ js.length ≤ k ∧ subcubic es = true ∧ dominates es js = true := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hK : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have hc : bitDecode (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ bitEncode (2 : ℕ))) = some (n, es, 2) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]
  simp only [verify, hx, hj, Option.isSome_some, gcCheck, hc, frameLt_decode he,
    frameCountEq_decode he, frameLt_decode hj, hK, subcubic_scan he, dominates_scan he hj,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, and_assoc, true_and, show decodeNat [] = 0 from rfl]
  rw [show (k < es.length ∨ es.length = k) ↔ k ≤ es.length by omega]
  cases bitDecode (α := List Edge) (afterFrame w) <;> simp

/-- **MINIMUM MAXIMAL MATCHING belongs to NP on bipartite graphs of maximum degree 3.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumMaximalMatchingBipartiteDegreeThree_mem_NP :
    minimumMaximalMatchingBipartiteDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  unfold minimumMaximalMatchingBipartiteDegreeThreeDec
  cases hx : bitDecode (α := MinimumMaximalMatchingInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hw, hk, hke⟩, hb, hd⟩, hf⟩
      obtain ⟨js, hjs, hj, dom⟩ := dominating_complete (n := n) (es := es) (k := k) hw hf
      obtain ⟨cs, hc, hlen, hcol⟩ := GraphColoring.Verification.complete (n := n) (es := es)
        (K := 2) hw hb
      refine ⟨delimit (bitEncode js) ++ bitEncode cs, ?_, ?_⟩
      · have hE := decoded_middle_list_length_le hx
        have hJ := bounded_nat_list_encode_length_le js es.length (hjs.trans hke) hj
        have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcol
        rw [hlen] at hC
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · apply (verify_iff (js := js) hx (by rw [firstFrame_delimit, bitDecode_bitEncode])).mpr
        exact ⟨⟨cs, by rw [afterFrame_delimit, bitDecode_bitEncode], hc⟩, hk, hke, hjs,
          (subcubic_iff (k := k) hw).mpr hd, dom⟩
    · rintro ⟨w, -, hv⟩
      cases hj : bitDecode (α := List ℕ) (firstFrame w) with
      | none => simp [verify, hj] at hv
      | some js =>
        obtain ⟨⟨cs, -, hc⟩, hk, hke, hjs, hd, dom⟩ := (verify_iff hx hj).mp hv
        obtain ⟨hw, hb⟩ := GraphColoring.Verification.sound hc
        exact ⟨⟨⟨hw, hk, hke⟩, hb, (subcubic_iff hw).mp hd⟩, dominating_sound hw hjs dom⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree
