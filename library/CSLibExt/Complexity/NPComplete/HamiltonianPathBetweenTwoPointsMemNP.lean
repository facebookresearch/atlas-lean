/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Hamiltonian paths with prescribed endpoints belong to NP

A certificate lists the vertices twice: in increasing order and in path order. Requiring both
lists to have length `n` and the first to be a subset of the second forces the second to be a
permutation. The verifier never enumerates the vertices from the binary count. On a yes-instance,
every vertex except the start is an endpoint of a listed edge, so `n ≤ 2 |E| + 1`.

We use the GRAPH COLORING verifier to check the graph, with the edge list itself as the colors
of the endpoints. A shifted scan of the path checks adjacency; a final sentinel `n` checks the
last vertex, even for a path of length zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MaximumLeafSpanningTree (ascending ascending_iff gcInst natLtRaw natLtRaw_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The certificate and the decoded check -/

private abbrev Certificate := List ℕ × List ℕ

open GraphColoring.Verification in
private theorem identity_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, n)) : ok n n es es = true := by
  have he := recs_map es id
  simp only [List.map_id, id_eq] at he
  simp only [ok, he, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e h => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hne, -⟩ := hw.2 e h
    exact ⟨ha, hb, ha, hb, hne, hne⟩
  · refine List.Pairwise.imp_of_mem (fun {e f} he hf hne => ?_) hw.1
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hw.2 e he).2.2.2 ?_, id, id, id, id⟩
    rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1]

private def follows (n v : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  if decide (b = n) then decide (a = v) else
    es.any fun e => (decide (e.1 = a) && decide (e.2 = b)) ||
      (decide (e.1 = b) && decide (e.2 = a))

private theorem follows_iff {n v a b : ℕ} {es : List (ℕ × ℕ)} (hb : b < n) :
    follows n v es a b = true ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  simp only [follows, ne_of_lt hb, decide_false, Bool.false_eq_true, ↓reduceIte,
    List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

private def check (i : HamiltonianPathBetweenTwoPointsInstance) (c : Certificate) : Bool :=
  let (n, es, u, v) := i
  let (s, p) := c
  GraphColoring.Verification.ok n n es es && decide (u < n) && decide (v < n) &&
    decide (s.length = n) && decide (p.length = n) && ascending id s n &&
    s.all (fun a => p.any fun b => decide (a = b)) && decide (p.headD 0 = u) &&
    (decide (p.length = (p.tail ++ [n]).length) &&
      (p.zip (p.tail ++ [n])).all fun e => follows n v es e.1 e.2)

/-- Reconstruct a walk by consuming the checked pairs, including the final sentinel. -/
private theorem walk_of_scan {n : ℕ} {es : List (ℕ × ℕ)} (v : Fin n) (t : List ℕ)
    (u : Fin n) (hb : ∀ a ∈ t, a < n) (hd : (u.val :: t).Nodup)
    (hs : (((u.val :: t).zip (t ++ [n])).all fun e => follows n v es e.1 e.2) = true) :
    ∃ p : (edgeGraph n es).Walk u v, p.support.map Fin.val = u.val :: t := by
  induction t generalizing u with
  | nil =>
    have huv : u = v := Fin.ext (by simpa [follows] using hs)
    subst u
    exact ⟨.nil, rfl⟩
  | cons a t ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hs
    let w : Fin n := ⟨a, hb a (by simp)⟩
    obtain ⟨q, hq⟩ := ih w (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hd.tail hs.2
    have hadj : (edgeGraph n es).Adj u w := by
      refine ⟨fun h => (List.nodup_cons.mp hd).1 ?_, (follows_iff w.isLt).mp hs.1⟩
      exact List.mem_cons.mpr (.inl (congrArg Fin.val h))
    exact ⟨.cons hadj q, by simp [hq, w]⟩

private theorem check_sound {n u v : ℕ} {es : List (ℕ × ℕ)} {s p : List ℕ}
    (h : check (n, es, u, v) (s, p) = true) :
    WellFormed (n, es, u, v) ∧ HamiltonianPathBetweenTwoPointsFeasible (n, es, u, v) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hu⟩, hv⟩, hsl⟩, hpl⟩, ha⟩, hsub⟩, hhead⟩, -, hs⟩ := h
  obtain ⟨-, hlt, hb⟩ := ascending_iff.mp ha
  rw [List.map_id] at hlt
  have hnd : s.Nodup := hlt.imp ne_of_lt
  have hsp : s ⊆ p := by
    intro a ha
    obtain ⟨b, hbp, hab⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub a ha)
    exact of_decide_eq_true hab ▸ hbp
  have hp := (hnd.subperm hsp).perm_of_length_le (by omega)
  refine ⟨⟨⟨Nat.zero_lt_of_lt hu, (GraphColoring.Verification.sound hg).1⟩, hu, hv⟩, hu, hv, ?_⟩
  cases p with
  | nil => simp at hpl; omega
  | cons a t =>
    simp only [List.headD_cons] at hhead
    subst a
    obtain ⟨q, hq⟩ := walk_of_scan (es := es) ⟨v, hv⟩ t ⟨u, hu⟩
      (fun x hx => hb x (hp.symm.subset (List.mem_cons_of_mem _ hx)))
      (hp.nodup_iff.mp hnd) hs
    refine ⟨q, ?_⟩
    change q.IsHamiltonian
    refine SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      apply List.Nodup.of_map Fin.val
      rw [hq]
      exact hp.nodup_iff.mp hnd
    · have hl := congrArg List.length hq
      rw [List.length_map, SimpleGraph.Walk.length_support, hpl] at hl
      simp only [Fintype.card_fin]
      omega

private theorem scan_of_walk {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n}
    (p : (edgeGraph n es).Walk u v) :
    ∃ t : List ℕ, p.support.map Fin.val = u.val :: t ∧
      (((u.val :: t).zip (t ++ [n])).all fun e => follows n v es e.1 e.2) = true := by
  induction p with
  | nil => exact ⟨[], rfl, by simp [follows]⟩
  | @cons a b c h q ih =>
    obtain ⟨t, ht, hs⟩ := ih
    refine ⟨b.val :: t, by simp [ht], ?_⟩
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨(follows_iff b.isLt).mpr h.2, hs⟩

/-- A spanning walk bounds the binary vertex count by the size of the explicit edge list. -/
private theorem vertex_bound {n : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n}
    {p : (edgeGraph n es).Walk u v} (hp : p.IsHamiltonian) : n ≤ 2 * es.length + 1 := by
  let endpoints := u.val :: (es.map Prod.fst ++ es.map Prod.snd)
  have h : ∀ w ∈ p.support, w.val ∈ endpoints := by
    refine p.isChain_adj_support.induction (fun w => w.val ∈ endpoints) _ ?_ ?_
    · intro a b hab _
      apply List.mem_cons_of_mem
      rcases hab.2 with h | h
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, h, rfl⟩))
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, h, rfl⟩))
    · intro _
      simp [endpoints]
  have sub : List.range n ⊆ endpoints := fun a ha =>
    h ⟨a, List.mem_range.mp ha⟩ (hp.mem_support _)
  simpa [endpoints, two_mul] using (List.nodup_range.subperm sub).length_le

private theorem check_complete {x : List Bool} {n u v : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, u, v) : HamiltonianPathBetweenTwoPointsInstance))
    (hw : WellFormed (n, es, u, v)) (hf : HamiltonianPathBetweenTwoPointsFeasible (n, es, u, v)) :
    ∃ c : Certificate, check (n, es, u, v) c = true ∧
      (bitEncode c).length ≤ 32 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨hn, hg⟩, hu, hv⟩ := hw
  obtain ⟨_, _, p, hp⟩ := hf
  change (edgeGraph n es).Walk ⟨u, hu⟩ ⟨v, hv⟩ at p
  let l := p.support.map Fin.val
  change p.IsHamiltonian at hp
  have hl : l.length = n := by simp only [l, List.length_map, hp.length_support, Fintype.card_fin]
  refine ⟨(List.range n, l), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨identity_coloring hg, hu⟩, hv⟩, List.length_range⟩, hl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine ascending_iff.mpr ⟨?_, by simpa using (List.pairwise_lt_range (n := n)),
        fun _ h => List.mem_range.mp h⟩
      exact List.ne_nil_of_length_pos (by simpa using hn)
    · refine List.all_eq_true.mpr fun a ha => List.any_eq_true.mpr ⟨a, ?_, by simp⟩
      exact List.mem_map.mpr ⟨⟨a, List.mem_range.mp ha⟩, hp.mem_support _, rfl⟩
    · obtain ⟨t, ht, -⟩ := scan_of_walk p
      simp [l, ht]
    · obtain ⟨t, ht, hs⟩ := scan_of_walk p
      simp only [l, ht, List.tail_cons]
      exact ⟨by simp, hs⟩
  · have hs := bounded_nat_list_encode_length_le (List.range n) n (by simp)
      fun _ h => List.mem_range.mp h
    have ht := bounded_nat_list_encode_length_le l n hl.le fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact b.isLt
    have he := decoded_middle_list_length_le hx
    have hvb := vertex_bound hp
    change (delimit (bitEncode (List.range n)) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit]
    have hb : n ≤ 2 * x.length + 1 := by omega
    nlinarith [Nat.mul_le_mul hb (show 2 * n + 1 ≤ 4 * x.length + 3 by omega)]

/-! ### Checking the raw frames -/

private def matchesEdge (pair e : List Bool) : Bool :=
  let a := decodeNat (firstFrame pair)
  let b := decodeNat (afterFrame pair)
  let x := decodeNat (firstFrame e)
  let y := decodeNat (afterFrame e)
  (decide (x = a) && decide (y = b)) || (decide (x = b) && decide (y = a))

private def nextFrame (i a b : List Bool) : Bool :=
  if decide (decodeNat b = decodeNat (firstFrame i)) then
    decide (decodeNat a = decodeNat (afterFrame (afterFrame (afterFrame i))))
  else anyF matchesEdge (delimit a ++ b) (firstFrame (afterFrame i))

private def containsFrame (p a : List Bool) : Bool :=
  anyF (fun x y => decide (decodeNat x = decodeNat y)) a p

private def checkFrames (i s p : List Bool) : Bool :=
  let n := firstFrame i
  let es := firstFrame (afterFrame i)
  let u := firstFrame (afterFrame (afterFrame i))
  let v := afterFrame (afterFrame (afterFrame i))
  GraphColoring.Verification.gcCheck (gcInst n es) es &&
    decide (decodeNat u < decodeNat n) && decide (decodeNat v < decodeNat n) &&
    frameCountEq n s && frameCountEq n p && all2 natLtRaw [] s (afterFrame s ++ delimit n) &&
    allF containsFrame p s && decide (decodeNat (firstFrame p) = decodeNat u) &&
    all2 nextFrame i p (afterFrame p ++ delimit n)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HamiltonianPathBetweenTwoPointsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkFrames q.1 (firstFrame q.2) (afterFrame q.2)

/-- The first value and the shifted scan are read from the actual frames of the list. -/
private theorem scan_frames {x : List Bool} {l : List ℕ} (h : bitDecode x = some l)
    (z : List Bool) : decodeNat (firstFrame x) = l.headD 0 ∧
    bitDecode (α := List ℕ) (afterFrame x ++ delimit z) = some (l.tail ++ [decodeNat z]) := by
  rw [decode_list_nat] at h ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  cases bs with
  | nil =>
    have hz : undelimitBlocks (delimit z) = some [z] := by
      simpa using undelimitBlocks_flatten_delimit [z]
    exact ⟨rfl, by simp [hz]⟩
  | cons a bs =>
    have he : (bs.map delimit).flatten ++ delimit z = ((bs ++ [z]).map delimit).flatten := by
      simp
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
      List.headD_cons, List.tail_cons, he, undelimitBlocks_flatten_delimit]
    simp

private theorem nextFrame_eq {i : List Bool} {n u v a b : ℕ} {es : List (ℕ × ℕ)}
    (hi : bitDecode i = some ((n, es, u, v) : HamiltonianPathBetweenTwoPointsInstance))
    {x y : List Bool} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    nextFrame i x y = follows n v es a b := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hi
  obtain ⟨he, huv⟩ := decode_pair_fields hrest
  obtain ⟨-, hv⟩ := decode_pair_fields huv
  simp only [nextFrame, follows, Option.some.inj hn, Option.some.inj hv, Option.some.inj hx,
    Option.some.inj hy]
  split
  · rfl
  · refine anyF_decode he fun e f hf => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hf
    simp only [matchesEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
      Option.some.inj h₂, Option.some.inj hx, Option.some.inj hy]

private theorem checkFrames_eq {x s p : List Bool} {n u v : ℕ} {es : List (ℕ × ℕ)}
    {l r : List ℕ}
    (hx : bitDecode x = some ((n, es, u, v) : HamiltonianPathBetweenTwoPointsInstance))
    (hs : bitDecode s = some l) (hp : bitDecode p = some r) :
    checkFrames x s p = check (n, es, u, v) (l, r) := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, huv⟩ := decode_pair_fields hrest
  obtain ⟨hu, hv⟩ := decode_pair_fields huv
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame x) (firstFrame (afterFrame x))) = some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  obtain ⟨-, hls⟩ := scan_frames hs (firstFrame x)
  obtain ⟨hh, hrs⟩ := scan_frames hp (firstFrame x)
  have hsub : allF containsFrame p s = l.all (fun a => r.any fun b => decide (a = b)) := by
    refine allF_decode hs fun a m ha => anyF_decode hp fun b k hb => ?_
    simp only [Option.some.inj ha, Option.some.inj hb]
  simp only [checkFrames, check, GraphColoring.Verification.gcCheck, hg, he,
    frameCountEq_decode hs, frameCountEq_decode hp, hsub, hh, Option.some.inj hu,
    Option.some.inj hv, all2_decode hs hls (fun a b _ _ ha hb => natLtRaw_eq [] ha hb),
    all2_decode hp hrs (fun a b _ _ ha hb => nextFrame_eq hx ha hb), Option.some.inj hn]
  rfl

private theorem verify_eq {x w : List Bool} {i : HamiltonianPathBetweenTwoPointsInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  obtain ⟨n, es, u, v⟩ := i
  obtain ⟨s, p⟩ := c
  obtain ⟨hs, hp⟩ := decode_pair_fields hw
  simp [verify, hx, hw, checkFrames_eq hx hs hp]

/-! ### Polynomial running time on the encoded pair -/

open StreamScan MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private theorem polyNextFrame : IsPolyTime fun s =>
    nextFrame (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hedge : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g)))
      (combine Bool.and (polyNatEq (g.comp f) (f.comp g)) (polyNatEq (g.comp g) (f.comp f)))
  exact polyIteB (polyNatEq (g.comp g) (f.comp f))
    (polyNatEq (g.comp f) (((f.comp g).comp g).comp g))
    (polyAnyF hedge (polyAppend ((g.comp f).comp polyDelimit) (g.comp g)) ((f.comp g).comp f))

private theorem polyCheckFrames {i s p : List Bool → List Bool}
    (hi : IsPolyTime i) (hs : IsPolyTime s) (hp : IsPolyTime p) :
    IsPolyTime fun x => checkFrames (i x) (s x) (p x) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hn := hi.comp f
  have he := (hi.comp g).comp f
  have huv := (hi.comp g).comp g
  have hd := hn.comp polyDelimit
  have hgc := (polyPair (polyAppend (polyAppend hd (he.comp polyDelimit)) hn) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hends := combine Bool.and (combine Bool.and hgc (polyNatLt (huv.comp f) hn))
    (polyNatLt (huv.comp g) hn)
  have hcounts := combine Bool.and (combine Bool.and hends (polyFrameCountEq hn hs))
    (polyFrameCountEq hn hp)
  have hlt : IsPolyTime fun x =>
      natLtRaw (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) :=
    polyNatLt (g.comp f) (g.comp g)
  have hsort := polyAll2 hlt (polyConst []) hs (polyAppend (hs.comp g) hd)
  have hmem : IsPolyTime fun x => containsFrame (firstFrame x) (afterFrame x) :=
    polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b)) (polyNatEq f g) g f
  have hperm := combine Bool.and (combine Bool.and hcounts hsort) (polyAllF hmem hp hs)
  exact combine Bool.and (combine Bool.and hperm (polyNatEq (hp.comp f) (huv.comp f)))
    (polyAll2 polyNextFrame hi hp (polyAppend (hp.comp g) hd))

private theorem polyVerify : IsPolyTime verify := by
  have hunframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hunframe
  have hw := polyAfterFrame.comp hunframe
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable HamiltonianPathBetweenTwoPointsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pair) pair)
  have list := polyDecodable_list polyDecodable_nat
  have cert : PolyDecodable Certificate := polyDecodable_prod list list
  have h := combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw))
    (polyCheckFrames hx (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-- **HAMILTONIAN PATH BETWEEN TWO POINTS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem hamiltonianPathBetweenTwoPoints_mem_NP :
    hamiltonianPathBetweenTwoPointsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathBetweenTwoPointsInstance) x with
  | none => simp [hamiltonianPathBetweenTwoPointsDec, hx, verify]
  | some i =>
    obtain ⟨n, es, u, v⟩ := i
    simp only [hamiltonianPathBetweenTwoPointsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        rw [verify_eq hx hw] at h
        exact check_sound h

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints
