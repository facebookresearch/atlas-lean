/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# CYCLIC BANDWIDTH belongs to NP

A graph on `n` vertices may have exponentially many isolated vertices relative to the bit length
of its encoding. Instead of sending a permutation, the certificate lists the two positions of
each edge and the lengths of the two arcs between them. It has quadratic bit length.

Run the GRAPH COLORING verifier twice: once with vertices as vertices and positions as colors,
then with positions as vertices and vertices as colors. Together the two checks enforce a partial
bijection, which extends to a permutation. The arc lengths let us check the distance bound using
only comparisons and addition tests on binary numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth

open Bandwidth (BandwidthInstance)

/-- The distance between positions `a` and `b` on a cycle of `n > 0` positions `0, …, n - 1`, the
shorter way around. Positions are taken modulo `n`, so every pair of naturals denotes two cycle
positions; for `a, b < n` this is `min(|a - b|, n - |a - b|)`. -/
def cyclicDist (n a b : ℕ) : ℕ :=
  min (Nat.dist (a % n) (b % n)) (n - Nat.dist (a % n) (b % n))

/-- Well-formedness of an instance: a well-formed BANDWIDTH instance (simple edge list) with
`0 < K ≤ n`. -/
def WellFormed (i : BandwidthInstance) : Prop :=
  Bandwidth.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

/-- A circular layout in which the endpoints of every edge are at cyclic distance at most `K`. -/
def CyclicBandwidthFeasible (i : BandwidthInstance) : Prop :=
  ∃ perm : List ℕ, perm.Perm (List.range i.1) ∧
    ∀ e ∈ i.2.1, cyclicDist i.1 (perm.idxOf e.1) (perm.idxOf e.2) ≤ i.2.2

open Classical in
/-- CYCLIC BANDWIDTH as a decision problem over bitstrings. -/
noncomputable def cyclicBandwidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := BandwidthInstance) x with
  | some i => decide (WellFormed i ∧ CyclicBandwidthFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd)

/-! ### Two colorings give a partial bijection -/

/-- Lists of ordered pairs of natural numbers, used for edges and for endpoint positions. -/
abbrev Pairs := List (ℕ × ℕ)

-- A passing coloring certificate is obtained by applying one function to all endpoints.
private theorem map_of_ok {n : ℕ} {es cs : Pairs} (h : ok n n es cs = true) :
    ∃ f : ℕ → ℕ, cs = es.map (Prod.map f f) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, -⟩, hs⟩, hp⟩ := h
  refine ⟨colorOf (recs es cs), List.ext_getElem (by simp [hlen]) ?_⟩
  intro j hj _
  have hj' : j < (recs es cs).length := by simp [recs, hlen, hj]
  have he := colorOf_rec hs hp (List.getElem_mem hj')
  simp only [recs, List.getElem_zipWith] at he
  rw [List.getElem_map]
  exact Prod.ext he.1.symm he.2.symm

/-- For a well-formed BANDWIDTH instance `(n, es, K)` and a permutation of `0, …, n - 1`,
the endpoint positions in edge order pass the GRAPH COLORING check with `n` colors against
`es`, both as colors and with the roles of positions and vertices exchanged. -/
theorem ok_of_layout {n K : ℕ} {es : Pairs} (hw : Bandwidth.WellFormed (n, es, K))
    {l : List ℕ} (hl : l.Perm (List.range n)) :
    let cs := es.map (Prod.map l.idxOf l.idxOf)
    ok n n es cs = true ∧ ok n n cs es = true := by
  obtain ⟨hnd, hw⟩ := hw
  dsimp only at hnd hw ⊢
  have mem : ∀ {v}, v < n → v ∈ l := fun hv => hl.mem_iff.mpr (List.mem_range.mpr hv)
  have lt : ∀ {v}, v < n → l.idxOf v < n := fun hv => by
    simpa only [hl.length_eq, List.length_range] using List.idxOf_lt_length_of_mem (mem hv)
  have hrev : recs (es.map (Prod.map l.idxOf l.idxOf)) es =
      es.map fun e => (l.idxOf e.1, l.idxOf e.2, e.1, e.2) := by
    clear hnd hw
    induction es with
    | nil => rfl
    | cons e es ih => simpa [recs, List.zipWith_cons_cons] using ih
  have distinct : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      ¬(e.1 = e'.1 ∧ e.2 = e'.2) ∧ ¬(e.1 = e'.2 ∧ e.2 = e'.1) := by
    intro e he e' he' hne
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hw e' he').2.2.2
      ((show e = (e'.2, e'.1) from Prod.ext h.1 h.2) ▸ he)⟩
  simp only [ok, recs_map, hrev, Bool.and_eq_true, beq_iff_eq, List.length_map,
    Bool.or_eq_true, bne_iff_ne, ne_eq, em, true_and, List.all_eq_true, allPairs_iff,
    List.pairwise_map]
  constructor
  · constructor
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hu, hv, hne, -⟩ := hw e he
      exact (single_iff ..).mpr ⟨hu, hv, lt hu, lt hv, hne, mt (List.idxOf_inj (mem hu)).mp hne⟩
    · refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
      obtain ⟨h₁, h₂⟩ := distinct e he e' he' hne
      exact (pairOk_iff ..).mpr ⟨h₁, h₂, congrArg l.idxOf, congrArg l.idxOf,
        congrArg l.idxOf, congrArg l.idxOf⟩
  · constructor
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hu, hv, hne, -⟩ := hw e he
      exact (single_iff ..).mpr ⟨lt hu, lt hv, hu, hv, mt (List.idxOf_inj (mem hu)).mp hne, hne⟩
    · refine hnd.imp_of_mem fun {e e'} he he' hne => ?_
      obtain ⟨h₁, h₂⟩ := distinct e he e' he' hne
      rw [pairOk_iff]
      simp only [List.idxOf_inj (mem (hw e he).1), List.idxOf_inj (mem (hw e he).2.1)]
      exact ⟨h₁, h₂, id, id, id, id⟩

/-- If `es` and `cs` each pass the GRAPH COLORING check with `n` vertices and `n` colors
using the other list as colors, some permutation of `0, …, n - 1` gives exactly the endpoint
positions `cs` for the edges `es`, in order. -/
theorem exists_layout_of_ok {n : ℕ} {es cs : Pairs} (h : ok n n es cs = true)
    (hr : ok n n cs es = true) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ cs = es.map (Prod.map l.idxOf l.idxOf) := by
  obtain ⟨f, hf⟩ := map_of_ok h
  obtain ⟨g, hg⟩ := map_of_ok hr
  have inv : ∀ e ∈ es, (g (f e.1), g (f e.2)) = e := by
    rw [hf, List.map_map] at hg
    exact List.map_inj_left.mp (hg.symm.trans (List.map_id es).symm)
  let S := {v : Fin n // f v.val < n ∧ g (f v.val) = v.val}
  let F : S → Fin n := fun v => ⟨f v.val.val, v.property.1⟩
  have hi : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    exact Fin.ext (a.property.2.symm.trans ((congrArg g (congrArg Fin.val hab)).trans b.property.2))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun v : S => v.val) F
    Subtype.val_injective hi
  let l := List.ofFn (Fin.val ∘ σ.symm)
  have hl : l.Perm (List.range n) := by
    have he : List.ofFn (@Fin.val n) = List.range n := by
      apply List.ext_getElem (by simp)
      intro j hj hj'
      rw [List.getElem_ofFn, List.getElem_range]
    rw [← he]
    exact Equiv.Perm.ofFn_comp_perm σ.symm Fin.val
  have pos (v : ℕ) (hv : v < n) (hp : f v < n) (hinv : g (f v) = v) : l.idxOf v = f v := by
    have he : σ ⟨v, hv⟩ = ⟨f v, hp⟩ := hσ ⟨⟨v, hv⟩, hp, hinv⟩
    have hj : f v < l.length := by simp [l, hp]
    have ha : l[f v] = v := by
      simp only [l, List.getElem_ofFn, Function.comp_apply]
      exact congrArg Fin.val (σ.symm_apply_eq.mpr he.symm)
    simpa only [ha] using (hl.nodup_iff.mpr List.nodup_range).idxOf_getElem (f v) hj
  refine ⟨l, hl, hf.trans (List.map_congr_left fun e he => ?_)⟩
  have hc : (f e.1, f e.2) ∈ cs := hf.symm ▸ List.mem_map_of_mem (f := Prod.map f f) he
  have hv := (sound h).1.2 e he
  have hp := (sound hr).1.2 _ hc
  exact Prod.ext (pos _ hv.1 hp.1 (congrArg Prod.fst (inv e he))).symm
    (pos _ hv.2.1 hp.2.1 (congrArg Prod.snd (inv e he))).symm

private theorem layout_of_ok {n K : ℕ} {es cs : Pairs} (h : ok n n es cs = true)
    (hr : ok n n cs es = true) (hd : ∀ c ∈ cs, cyclicDist n c.1 c.2 ≤ K) :
    CyclicBandwidthFeasible (n, es, K) := by
  obtain ⟨l, hl, rfl⟩ := exists_layout_of_ok h hr
  exact ⟨l, hl, fun e he => hd _ (List.mem_map_of_mem he)⟩

/-! ### The two arc lengths -/

private def arcs (n : ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.dist c.1 c.2, n - Nat.dist c.1 c.2)

private def arcTest (n K : ℕ) (c d : ℕ × ℕ) : Bool :=
  (decide (c.1 + d.1 = c.2) || decide (c.2 + d.1 = c.1)) &&
    decide (d.1 + d.2 = n) && (!decide (K < d.1) || !decide (K < d.2))

private theorem arcTest_iff {n K : ℕ} {c d : ℕ × ℕ} (ha : c.1 < n) (hb : c.2 < n) :
    arcTest n K c d = true ↔ d = arcs n c ∧ cyclicDist n c.1 c.2 ≤ K := by
  simp only [arcTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, arcs, Prod.ext_iff, cyclicDist, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.dist]
  omega

private def check (n K : ℕ) (es cs ds : Pairs) : Bool :=
  decide (0 < K) && !decide (n < K) && ok n n es cs && ok n n cs es &&
    (decide (cs.length = ds.length) && (cs.zip ds).all fun p => arcTest n K p.1 p.2)

private theorem check_sound {n K : ℕ} {es cs ds : Pairs} (h : check n K es cs ds = true) :
    WellFormed (n, es, K) ∧ CyclicBandwidthFeasible (n, es, K) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hk, hkn⟩, hf⟩, hr⟩, hlen, hd⟩ := h
  refine ⟨⟨(sound hf).1, hk, hkn⟩, layout_of_ok hf hr fun c hc => ?_⟩
  have hlt := (sound hr).1.2 c hc
  rw [← List.map_fst_zip hlen.le] at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact ((arcTest_iff hlt.1 hlt.2.1).mp (hd p hp)).2

private theorem check_complete {n K : ℕ} {es : Pairs} (hw : WellFormed (n, es, K))
    (hf : CyclicBandwidthFeasible (n, es, K)) :
    ∃ cs : Pairs, check n K es cs (cs.map (arcs n)) = true := by
  obtain ⟨hw, hk, hkn⟩ := hw
  obtain ⟨l, hl, hd⟩ := hf
  obtain ⟨h, hr⟩ := ok_of_layout hw hl
  let cs := es.map (Prod.map l.idxOf l.idxOf)
  refine ⟨cs, ?_⟩
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.length_map, List.all_eq_true]
  refine ⟨⟨⟨⟨hk, hkn⟩, h⟩, hr⟩, trivial, ?_⟩
  have hz : cs.zip (cs.map (arcs n)) = cs.map fun c => (c, arcs n c) := by
    symm
    apply List.zip_of_prod <;> simp [Function.comp_def]
  rw [hz]
  intro p hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  have hlt := (sound hr).1.2 c hc
  refine (arcTest_iff hlt.1 hlt.2.1).mpr ⟨rfl, ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact hd e he

/-! ### Verification on the actual encodings -/

/-- Frame the raw vertex count and edge list as a GRAPH COLORING input, using the same
vertex count as the number of colors. -/
def gcInput (n es : List Bool) : List Bool := delimit n ++ (delimit es ++ n)

private def arcRaw (x c d : List Bool) : Bool :=
  arcTest (decodeNat (firstFrame x)) (decodeNat (afterFrame (afterFrame x)))
    (decodeNat (firstFrame c), decodeNat (afterFrame c))
    (decodeNat (firstFrame d), decodeNat (afterFrame d))

private def raw (x w : List Bool) : Bool :=
  let n := firstFrame x
  let es := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let cs := firstFrame w
  decide (decodeNat [] < decodeNat k) && !decide (decodeNat n < decodeNat k) &&
    gcCheck (gcInput n es) cs && gcCheck (gcInput n cs) es && all2 arcRaw x cs (afterFrame w)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BandwidthInstance) q.1).isSome &&
    (bitDecode (α := Pairs × Pairs) q.2).isSome && raw q.1 q.2

/-- When the three payloads decode to `n`, `es` and `cs`, the raw GRAPH COLORING test of
`gcInput` with certificate `cs` agrees with the decoded test on `n` vertices and `n` colors. -/
theorem gcInput_eq {a b c : List Bool} {n : ℕ} {es cs : Pairs}
    (ha : bitDecode a = some n) (hb : bitDecode b = some es) (hc : bitDecode c = some cs) :
    gcCheck (gcInput a b) c = ok n n es cs := by
  simp only [gcCheck, gcInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, ha, hb, hc, Option.bind_some, Option.map_some]

private theorem raw_eq {x w : List Bool} {n K : ℕ} {es cs ds : Pairs}
    (hx : bitDecode x = some (n, es, K)) (hw : bitDecode w = some (cs, ds)) :
    raw x w = check n K es cs ds := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hc, hd⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
  have heq : all2 arcRaw x (firstFrame w) (afterFrame w) =
      (decide (cs.length = ds.length) && (cs.zip ds).all fun p => arcTest n K p.1 p.2) := by
    refine all2_decode hc hd (Q := arcTest n K) ?_
    rintro a b ⟨u, v⟩ ⟨d, z⟩ ha hb
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    obtain ⟨hd', hz⟩ := decode_pair_fields hb
    rw [arcRaw, en, ek, (Option.some.inj hu : decodeNat (firstFrame a) = u),
      (Option.some.inj hv : decodeNat (afterFrame a) = v),
      (Option.some.inj hd' : decodeNat (firstFrame b) = d),
      (Option.some.inj hz : decodeNat (afterFrame b) = z)]
  simp only [raw, gcInput_eq hn he hc, gcInput_eq hn hc he, en, ek, heq, check]
  rfl

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hArc : IsPolyTime fun s =>
      arcRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hn := hF.comp hF
    have hk := (hF.comp hA).comp hA
    have hu := (hA.comp hF).comp hF
    have hv := (hA.comp hF).comp hA
    have hd := (hA.comp hA).comp hF
    have hz := (hA.comp hA).comp hA
    exact combine Bool.and (combine Bool.and
      (combine Bool.or (polyNatAdd hu hd hv) (polyNatAdd hv hd hu)) (polyNatAdd hd hz hn))
      (combine Bool.or (polyNotB (polyNatLt hk hd)) (polyNotB (polyNatLt hk hz)))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hn := hx.comp hF
  have he := (hx.comp hA).comp hF
  have hk := (hx.comp hA).comp hA
  have hc := hw.comp hF
  have hd := hw.comp hA
  have hgc := (StreamScan.polyPair (polyPack hn (polyPack he hn)) hc).comp isPolyTime_gcCheck
  have hrev := (StreamScan.polyPair (polyPack hn (polyPack hc hn)) he).comp isPolyTime_gcCheck
  have hr := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (polyConst []) hk) (polyNotB (polyNatLt hn hk))) hgc) hrev) (polyAll2 hArc hx hc hd)
  have hp : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable BandwidthInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (polyDecodable_prod hp hp _ hw)) hr
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, raw, gcInput]

/-! ### Certificate length and NP membership -/

/-- If both entries of every pair in `ps` are at most `n`, the framed binary encoding of `ps`
uses at most `6 * n.size + 3` bits per pair. -/
theorem pairs_bound {n : ℕ} {ps : Pairs} (h : ∀ p ∈ ps, p.1 ≤ n ∧ p.2 ≤ n) :
    (bitEncode ps).length ≤ ps.length * (6 * n.size + 3) := by
  rw [encoded_pairs_length]
  have hs := List.sum_le_length_nsmul (ps.map fun p => 4 * p.1.size + 2 * p.2.size + 3)
    (6 * n.size + 3) fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have := Nat.size_le_size (h p hp).1
      have := Nat.size_le_size (h p hp).2
      omega
  simpa only [List.length_map, smul_eq_mul] using hs

private theorem certificate_bound {x : List Bool} {n K : ℕ} {es cs : Pairs}
    (hx : bitDecode x = some (n, es, K)) (h : check n K es cs (cs.map (arcs n)) = true) :
    (bitEncode (cs, cs.map (arcs n))).length ≤
      (Polynomial.C 28 * (Polynomial.X + 1) ^ 2).eval x.length := by
  simp only [check, Bool.and_eq_true] at h
  have hr := h.1.2
  have hc := (sound hr).1.2
  have hl : cs.length ≤ x.length := by
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at hr
    exact hr.1.1.1.le.trans (decoded_middle_list_length_le hx)
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have he : decodeNat p = n := Option.some.inj hp
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [List.length_append, length_delimit]
    omega
  have h₁ := pairs_bound (ps := cs) (n := n) fun c hmem =>
    ⟨(hc c hmem).1.le, (hc c hmem).2.1.le⟩
  have h₂ := pairs_bound (ps := cs.map (arcs n)) (n := n) fun d hmem => by
    obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hmem
    have ha : c.1 < n := (hc c hm).1
    have hb : c.2 < n := (hc c hm).2.1
    simp only [arcs, Nat.dist]
    omega
  rw [List.length_map] at h₂
  have hm : cs.length * (6 * n.size + 3) ≤ x.length * (6 * (x.length + 1) + 3) :=
    Nat.mul_le_mul hl (by omega)
  change (delimit (bitEncode cs) ++ bitEncode (cs.map (arcs n))).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **CYCLIC BANDWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cyclicBandwidth_mem_NP :
    cyclicBandwidthDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 28 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BandwidthInstance) x with
  | none => simp [cyclicBandwidthDec, verify, hx]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [cyclicBandwidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, h⟩ := check_complete hw hf
      refine ⟨bitEncode (cs, cs.map (arcs n)), certificate_bound hx h, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
        raw_eq hx (bitDecode_bitEncode _), h]
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨⟨cs, ds⟩, hw⟩ := Option.isSome_iff_exists.mp hv.1
      exact check_sound ((raw_eq hx hw).symm.trans hv.2)

end MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth
