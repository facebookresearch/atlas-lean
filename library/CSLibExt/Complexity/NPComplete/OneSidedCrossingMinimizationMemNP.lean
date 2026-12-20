/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ONE-SIDED CROSSING MINIMIZATION belongs to NP

A certificate gives the order of the free layer, a table of pairs of positions and a list
covering the crossings. For each ordered pair of edges the verifier asks for either a place in
the cover or two positions witnessing a failed strict inequality. It checks the positions
against the actual lists, so omissions from the table cannot hide a crossing. Since the edge
list has no duplicates, a cover of length at most `K` bounds the count with multiplicity.

For completeness take all pairs of positions below the input bit length and just the crossing
pairs. There are at most quadratically many of each, with linear bit length per entry even
when a vertex name or `K` is exponentially large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OneSidedCrossingMinimization

/-- An instance: the vertices of `U` in their fixed order, the vertices of `W`, the edges
`(u, w)`, and the bound `K`. -/
abbrev OneSidedCrossingMinimizationInstance := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ

/-- The number of crossings of the two-layer drawing with `U` in the order `U` and `W` in the
order `order`: ordered pairs of edges `((u₁, w₁), (u₂, w₂))` with `u₁` before `u₂` and `w₂` before
`w₁`. -/
def crossings (U order : List ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  (E.product E).countP fun p =>
    U.idxOf p.1.1 < U.idxOf p.2.1 ∧ order.idxOf p.2.2 < order.idxOf p.1.2

/-- Well-formedness of an instance: `U` and `W` are listed without repetition, and the edges are
listed without repetition and join a vertex of `U` to a vertex of `W`. -/
def WellFormed (i : OneSidedCrossingMinimizationInstance) : Prop :=
  i.1.Nodup ∧ i.2.1.Nodup ∧ i.2.2.1.Nodup ∧ ∀ e ∈ i.2.2.1, e.1 ∈ i.1 ∧ e.2 ∈ i.2.1

/-- Some linear order of `W` gives a two-layer drawing with at most `K` crossings. -/
def OneSidedCrossingMinimizationFeasible (i : OneSidedCrossingMinimizationInstance) : Prop :=
  ∃ order : List ℕ, order.Perm i.2.1 ∧ crossings i.1 order i.2.2.1 ≤ i.2.2.2

open Classical in
/-- ONE-SIDED CROSSING MINIMIZATION as a decision problem over bitstrings. -/
noncomputable def oneSidedCrossingMinimizationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := OneSidedCrossingMinimizationInstance) x with
  | some i => decide (WellFormed i ∧ OneSidedCrossingMinimizationFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open BanksWinner (natEqRaw arcEqRaw nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)

private abbrev Edge := ℕ × ℕ
private abbrev Certificate := List ℕ × List (ℕ × ℕ) × List (Edge × Edge)

/-! ### A cover of the crossing pairs -/

private def positions (n : ℕ) := (List.range n).product (List.range n)

private def cover (U V : List ℕ) (E : List Edge) :=
  (E.product E).filter fun p =>
    U.idxOf p.1.1 < U.idxOf p.2.1 ∧ V.idxOf p.2.2 < V.idxOf p.1.2

-- A witness that `a` is no later than `b` in `L`.
private def precedes (L : List ℕ) (D : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  D.any fun p => decide (p.1 ≤ p.2) && decide (L[p.1]? = some a) && decide (L[p.2]? = some b)

private def accounted (U : List ℕ) (t : Certificate) (e f : Edge) : Bool :=
  precedes U t.2.1 f.1 e.1 || precedes t.1 t.2.1 e.2 f.2 || decide ((e, f) ∈ t.2.2)

private def check (i : OneSidedCrossingMinimizationInstance) (t : Certificate) : Bool :=
  decide i.1.Nodup && decide i.2.1.Nodup && decide i.2.2.1.Nodup &&
    i.2.2.1.all (fun e => decide (e.1 ∈ i.1) && decide (e.2 ∈ i.2.1)) &&
    decide t.1.Nodup && t.1.all (fun a => decide (a ∈ i.2.1)) &&
    i.2.1.all (fun a => decide (a ∈ t.1)) && decide (t.2.2.length ≤ i.2.2.2) &&
    i.2.2.1.all fun e => i.2.2.1.all (accounted i.1 t e)

private theorem precedes_sound {L : List ℕ} {D : List (ℕ × ℕ)} {a b : ℕ}
    (hL : L.Nodup) (h : precedes L D a b = true) : L.idxOf a ≤ L.idxOf b := by
  simp only [precedes, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.getElem?_eq_some_iff] at h
  obtain ⟨⟨j, k⟩, -, ⟨hjk, hj, rfl⟩, hk, rfl⟩ := h
  rw [hL.idxOf_getElem _ hj, hL.idxOf_getElem _ hk]
  exact hjk

private theorem precedes_complete {L : List ℕ} {n a b : ℕ} (hl : L.length ≤ n)
    (ha : a ∈ L) (hb : b ∈ L) (hab : L.idxOf a ≤ L.idxOf b) :
    precedes L (positions n) a b = true := by
  have h₁ := List.idxOf_lt_length_of_mem ha
  have h₂ := List.idxOf_lt_length_of_mem hb
  simp only [precedes, List.any_eq_true, positions, Bool.and_eq_true, decide_eq_true_eq,
    List.getElem?_eq_some_iff]
  exact ⟨(L.idxOf a, L.idxOf b), List.mem_product.mpr
    ⟨List.mem_range.mpr (h₁.trans_le hl), List.mem_range.mpr (h₂.trans_le hl)⟩,
    ⟨hab, h₁, List.getElem_idxOf h₁⟩, h₂, List.getElem_idxOf h₂⟩

private theorem check_sound {i : OneSidedCrossingMinimizationInstance} {t : Certificate}
    (h : check i t = true) : WellFormed i ∧ OneSidedCrossingMinimizationFeasible i := by
  obtain ⟨U, W, E, K⟩ := i
  obtain ⟨V, D, C⟩ := t
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hu, hw⟩, he⟩, hm⟩, hv⟩, hsub⟩, hsup⟩, hk⟩, hall⟩ := h
  refine ⟨⟨hu, hw, he, hm⟩, V, (List.perm_ext_iff_of_nodup hv hw).2
    (fun a => ⟨hsub a, hsup a⟩), ?_⟩
  rw [crossings, List.countP_eq_length_filter]
  have hn : (cover U V E).Nodup := (he.product he).filter _
  refine le_trans (hn.subperm ?_).length_le hk
  rintro ⟨e, f⟩ hp
  simp only [cover, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨hm', h₁, h₂⟩ := hp
  obtain ⟨he', hf⟩ := List.mem_product.mp hm'
  have ha := hall e he' f hf
  simp only [accounted, Bool.or_eq_true, decide_eq_true_eq] at ha
  rcases ha with (h | h) | h
  · exact (h₁.not_ge (precedes_sound hu h)).elim
  · exact (h₂.not_ge (precedes_sound hv h)).elim
  · exact h

private theorem check_complete {U W V : List ℕ} {E : List Edge} {K n : ℕ}
    (hw : WellFormed (U, W, E, K)) (hp : V.Perm W) (hk : crossings U V E ≤ K)
    (hu : U.length ≤ n) (hv : W.length ≤ n) :
    check (U, W, E, K) (V, positions n, cover U V E) = true := by
  obtain ⟨hu', hw', he, hm⟩ := hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  rw [crossings, List.countP_eq_length_filter] at hk
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hu', hw'⟩, he⟩, hm⟩, hp.symm.nodup hw'⟩,
    fun _ => hp.mem_iff.mp⟩, fun _ => hp.mem_iff.mpr⟩, hk⟩, ?_⟩
  intro e h₁ f h₂
  simp only [accounted, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_or_ge (U.idxOf e.1) (U.idxOf f.1) with h | h
  · rcases lt_or_ge (V.idxOf f.2) (V.idxOf e.2) with h' | h'
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_product.mpr ⟨h₁, h₂⟩, decide_eq_true ⟨h, h'⟩⟩)
    · exact Or.inl (Or.inr (precedes_complete (hp.length_eq.le.trans hv)
        (hp.mem_iff.mpr (hm e h₁).2) (hp.mem_iff.mpr (hm f h₂).2) h'))
  · exact Or.inl (Or.inl (precedes_complete hu (hm f h₂).1 (hm e h₁).1 h))

/-! ### The verifier on bit strings -/

local notation "F" => firstFrame
local notation "A" => afterFrame

private def hit (l j a : List Bool) : Bool :=
  frameLt j l && natEqRaw a (frameAt j l)

-- The context contains the layer and two vertex names. The frame gives two positions.
private def positionTest (c p : List Bool) : Bool :=
  !decide (decodeNat (A p) < decodeNat (F p)) && hit (F c) (F p) (F (A c)) &&
    hit (F c) (A p) (A (A c))

private def precedesRaw (l d a b : List Bool) : Bool :=
  anyF positionTest (delimit l ++ (delimit a ++ b)) d

private def samePair (c p : List Bool) : Bool :=
  arcEqRaw (F c) (F p) && arcEqRaw (A c) (A p)

-- Inner loop: context `(e, U, t)`; outer loop: context `(E, U, t)`.
private def cell (c f : List Bool) : Bool :=
  let e := F c
  let t := A (A c)
  precedesRaw (F (A c)) (F (A t)) (F f) (F e) ||
    precedesRaw (F t) (F (A t)) (A e) (A f) || anyF samePair (delimit e ++ f) (A (A t))

private def row (c e : List Bool) : Bool := allF cell (delimit e ++ A c) (F c)

private def containsName (l a : List Bool) : Bool := anyF natEqRaw a l

private def endpoints (x e : List Bool) : Bool :=
  containsName (F x) (F e) && containsName (F (A x)) (A e)

private def checkRaw (x t : List Bool) : Bool :=
  let u := F x
  let w := F (A x)
  let es := F (A (A x))
  nodupRaw true u && nodupRaw true w && nodupRaw false es && allF endpoints x es &&
    nodupRaw true (F t) && allF containsName w (F t) && allF containsName (F t) w &&
    !frameLt (A (A (A x))) (A (A t)) && allF row (delimit es ++ (delimit u ++ t)) es

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := OneSidedCrossingMinimizationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem hit_eq {l : List Bool} {L : List ℕ} (hl : bitDecode l = some L) (j a : List Bool) :
    hit l j a = decide (L[decodeNat j]? = some (decodeNat a)) := by
  rw [hit, frameLt_decode hl]
  by_cases hj : decodeNat j < L.length
  · have he : decodeNat (frameAt j l) = L[decodeNat j] := Option.some.inj (frameAt_decode hl hj)
    simp [hj, natEqRaw, he]
  · simp [hj]

private theorem precedesRaw_eq {l d : List Bool} {L : List ℕ} {D : List (ℕ × ℕ)}
    (hl : bitDecode l = some L) (hd : bitDecode d = some D) (a b : List Bool) :
    precedesRaw l d a b = precedes L D (decodeNat a) (decodeNat b) := by
  rw [precedesRaw, precedes, anyF_decode hd]
  intro p v hp
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  simp only [positionTest, firstFrame_delimit, afterFrame_delimit, hit_eq hl,
    Option.some.inj h₁, Option.some.inj h₂, ← decide_not, not_lt]

private theorem arcEqRaw_eq {p q : List Bool} {e f : Edge}
    (hp : bitDecode p = some e) (hq : bitDecode q = some f) :
    arcEqRaw p q = decide (f = e) := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [arcEqRaw, Option.some.inj hp₁, Option.some.inj hp₂, Option.some.inj hq₁,
    Option.some.inj hq₂, Prod.ext_iff, Bool.decide_and]

private theorem inCover_eq {p q c : List Bool} {e f : Edge} {C : List (Edge × Edge)}
    (hp : bitDecode p = some e) (hq : bitDecode q = some f) (hc : bitDecode c = some C) :
    anyF samePair (delimit p ++ q) c = decide ((e, f) ∈ C) := by
  rw [anyF_decode hc (Q := fun v => decide (v = (e, f))) fun r v hr => by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hr
    rw [samePair, firstFrame_delimit, afterFrame_delimit, arcEqRaw_eq hp h₁,
      arcEqRaw_eq hq h₂]
    simp only [Prod.ext_iff, Bool.decide_and]]
  rw [Bool.eq_iff_iff]
  simp

private theorem row_eq {es u t p : List Bool} {E : List Edge} {U : List ℕ} {T : Certificate}
    {e : Edge} (he : bitDecode es = some E) (hu : bitDecode u = some U)
    (ht : bitDecode t = some T) (hp : bitDecode p = some e) :
    row (delimit es ++ (delimit u ++ t)) p = E.all (accounted U T e) := by
  obtain ⟨hv, hr⟩ := decode_pair_fields ht
  obtain ⟨hd, hc⟩ := decode_pair_fields hr
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  rw [row, firstFrame_delimit, afterFrame_delimit, allF_decode he]
  intro q f hq
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [cell, firstFrame_delimit, afterFrame_delimit, precedesRaw_eq hu hd,
    precedesRaw_eq hv hd, inCover_eq hp hq hc, Option.some.inj hp₁, Option.some.inj hp₂,
    Option.some.inj hq₁, Option.some.inj hq₂, accounted]

private theorem containsName_eq {l : List Bool} {L : List ℕ} (hl : bitDecode l = some L)
    (a : List Bool) : containsName l a = decide (decodeNat a ∈ L) := by
  rw [containsName, anyF_decode hl (Q := fun v => decide (v = decodeNat a)) fun p v hp => by
    rw [natEqRaw, Option.some.inj hp]]
  rw [Bool.eq_iff_iff]
  simp

private theorem checkRaw_eq {x t : List Bool} {i : OneSidedCrossingMinimizationInstance}
    {T : Certificate} (hx : bitDecode x = some i) (ht : bitDecode t = some T) :
    checkRaw x t = check i T := by
  obtain ⟨hu, hr⟩ := decode_pair_fields hx
  obtain ⟨hw, hs⟩ := decode_pair_fields hr
  obtain ⟨he, hk⟩ := decode_pair_fields hs
  obtain ⟨hv, hdc⟩ := decode_pair_fields ht
  obtain ⟨-, hc⟩ := decode_pair_fields hdc
  dsimp only [checkRaw, check]
  rw [nodupRaw_nat hu, nodupRaw_nat hw, nodupRaw_pair he, nodupRaw_nat hv,
    allF_decode he (Q := fun e => decide (e.1 ∈ i.1) && decide (e.2 ∈ i.2.1)) fun p e hp => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
      rw [endpoints, containsName_eq hu, containsName_eq hw,
        Option.some.inj h₁, Option.some.inj h₂],
    allF_decode hv (Q := fun a => decide (a ∈ i.2.1)) fun p a hp => by
      rw [containsName_eq hw, Option.some.inj hp],
    allF_decode hw (Q := fun a => decide (a ∈ T.1)) fun p a hp => by
      rw [containsName_eq hv, Option.some.inj hp],
    frameLt_decode hc, Option.some.inj hk, allF_decode he fun p e hp => row_eq he hu ht hp]
  simp only [← decide_not, not_lt]

/-! ### Polynomial time, including on malformed words -/

private theorem polyHit {l j a : List Bool → List Bool} (hl : IsPolyTime l)
    (hj : IsPolyTime j) (ha : IsPolyTime a) : IsPolyTime fun s => hit (l s) (j s) (a s) :=
  combine Bool.and (polyFrameLt hj hl) (polyNatEq (polyFrameAt hj hl) ha)

private theorem polyPrecedesRaw {l d a b : List Bool → List Bool} (hl : IsPolyTime l)
    (hd : IsPolyTime d) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => precedesRaw (l s) (d s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp : IsPolyTime fun s => positionTest (F s) (A s) :=
    combine Bool.and (combine Bool.and (polyNotB (polyNatLt (hA.comp hA) (hA.comp hF)))
      (polyHit (hF.comp hF) (hA.comp hF) ((hF.comp hA).comp hF)))
      (polyHit (hF.comp hF) (hA.comp hA) ((hF.comp hA).comp hA))
  exact polyAnyF hp (polyPack hl (polyPack ha hb)) hd

private theorem polyArcEq {p q : List Bool → List Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => arcEqRaw (p s) (q s) :=
  combine Bool.and (polyNatEq (hq.comp polyFirstFrame) (hp.comp polyFirstFrame))
    (polyNatEq (hq.comp polyAfterFrame) (hp.comp polyAfterFrame))

private theorem polyRow : IsPolyTime fun s => row (F s) (A s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s => samePair (F s) (A s) :=
    combine Bool.and (polyArcEq (hF.comp hF) (hA.comp hF)) (polyArcEq (hF.comp hA) (hA.comp hA))
  have hE := hF.comp hF
  have hU := (hF.comp hA).comp hF
  have hT := (hF.comp hA).comp hA
  have hD := (hT.comp hA).comp hF
  have hCell : IsPolyTime fun s => cell (F s) (A s) :=
    combine Bool.or (combine Bool.or (polyPrecedesRaw hU hD (hA.comp hF) (hE.comp hF))
      (polyPrecedesRaw (hT.comp hF) hD (hE.comp hA) (hA.comp hA)))
      (polyAnyF hPair (polyPack hE hA) ((hT.comp hA).comp hA))
  exact polyAllF hCell (polyPack hA (hF.comp hA)) (hF.comp hF)

private theorem polyContainsName {l a : List Bool → List Bool} (hl : IsPolyTime l)
    (ha : IsPolyTime a) : IsPolyTime fun s => containsName (l s) (a s) :=
  polyAnyF (P := natEqRaw) (polyNatEq polyAfterFrame polyFirstFrame) ha hl

private theorem polyCheckRaw {x t : List Bool → List Bool} (hx : IsPolyTime x)
    (ht : IsPolyTime t) : IsPolyTime fun s => checkRaw (x s) (t s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEnds : IsPolyTime fun s => endpoints (F s) (A s) :=
    combine Bool.and (polyContainsName (hF.comp hF) (hA.comp hF))
      (polyContainsName ((hF.comp hA).comp hF) (hA.comp hA))
  have hU := hx.comp hF
  have hW := (hx.comp hA).comp hF
  have hE := ((hx.comp hA).comp hA).comp hF
  have hK := ((hx.comp hA).comp hA).comp hA
  have hV := ht.comp hF
  have hC := (ht.comp hA).comp hA
  have hWF := combine Bool.and (combine Bool.and (combine Bool.and (polyNodupRaw true hU)
    (polyNodupRaw true hW)) (polyNodupRaw false hE)) (polyAllF hEnds hx hE)
  have hOrder := combine Bool.and (combine Bool.and (combine Bool.and hWF (polyNodupRaw true hV))
    (polyAllF (polyContainsName hF hA) hW hV)) (polyAllF (polyContainsName hF hA) hV hW)
  exact combine Bool.and (combine Bool.and hOrder (polyNotB (polyFrameLt hK hC)))
    (polyAllF polyRow (polyPack hE (polyPack hU ht)) hE)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have ht := polyAfterFrame.comp hu
  have hn := polyDecodable_list polyDecodable_nat
  have he := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable OneSidedCrossingMinimizationInstance :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list he) polyDecodable_nat))
  have hc : PolyDecodable Certificate := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list he) (polyDecodable_list (polyDecodable_prod he he)))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ ht)) (polyCheckRaw hx ht)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, t⟩ := q
  have heq : bitEncode (x, t) = delimit (bitEncode x) ++ bitEncode t := rfl
  simp only [heq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Size on binary inputs -/

private theorem length_positions (n : ℕ) :
    (bitEncode (positions n)).length ≤ n * n * (2 * (3 * n + 1) + 1) := by
  have hl : (positions n).length = n * n := by
    exact (List.length_product (List.range n) (List.range n)).trans (by simp)
  rw [← hl]
  apply MaximumLeafSpanningTree.length_encode_list_le
  rintro ⟨j, k⟩ hp
  obtain ⟨hj, hk⟩ := List.mem_product.mp hp
  have hj' : j.size ≤ n := Nat.size_le.mpr ((List.mem_range.mp hj).trans Nat.lt_two_pow_self)
  have hk' : k.size ≤ n := Nat.size_le.mpr ((List.mem_range.mp hk).trans Nat.lt_two_pow_self)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only
  omega

private theorem length_cover {U V : List ℕ} {E : List Edge} {n : ℕ}
    (he : E.length ≤ n) (hs : ∀ e ∈ E, (bitEncode e).length ≤ 9 * n + 1) :
    (bitEncode (cover U V E)).length ≤ n * n * (2 * (27 * n + 4) + 1) := by
  have hl : (cover U V E).length ≤ n * n := by
    refine (List.length_filter_le _ _).trans ?_
    exact (List.length_product E E).le.trans (Nat.mul_le_mul he he)
  refine le_trans (MaximumLeafSpanningTree.length_encode_list_le _ ?_) (Nat.mul_le_mul_right _ hl)
  rintro ⟨e, f⟩ hp
  obtain ⟨he', hf⟩ := List.mem_product.mp (List.mem_filter.mp hp).1
  have := hs e he'
  have := hs f hf
  change (delimit (bitEncode e) ++ bitEncode f).length ≤ _
  rw [List.length_append, length_delimit]
  omega

-- Bound names by their framed input, not the values of the binary labels.
private theorem name_size {u : List Bool} {U : List ℕ} {n : ℕ}
    (hu : bitDecode u = some U) (hl : u.length ≤ n) {a : ℕ} (ha : a ∈ U) : a.size ≤ 3 * n := by
  rw [← BinaryNatEncoding.length_encodeNat]
  exact (GraphColoring.Verification.Check.enc_le_be ha).trans
    ((decoded_list_nat_encode_length_le hu).trans (Nat.mul_le_mul_left _ hl))

private theorem length_certificate {x : List Bool} {U W V : List ℕ} {E : List Edge} {K : ℕ}
    (hx : bitDecode x = some (U, W, E, K)) (hw : WellFormed (U, W, E, K)) (hp : V.Perm W) :
    (bitEncode (V, positions x.length, cover U V E)).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨hu, hr⟩ := decode_pair_fields hx
  obtain ⟨hw', hs⟩ := decode_pair_fields hr
  have h₁ := length_frames x
  have h₂ := length_frames (A x)
  have hU : (F x).length ≤ x.length := by omega
  have hW : (F (A x)).length ≤ x.length := by omega
  have hE : E.length ≤ x.length :=
    (decoded_fst_list_length_le hs).trans (by omega)
  have hV : (bitEncode V).length ≤ x.length * (2 * (3 * x.length) + 1) := by
    have hv := hp.length_eq.le.trans (decoded_middle_list_length_le hx)
    exact (list_nat_encode_length_le V _ fun _ ha => name_size hw' hW (hp.mem_iff.mp ha)).trans
      (Nat.mul_le_mul_right _ hv)
  have hC := length_cover (U := U) (V := V) hE fun e he => by
    obtain ⟨ha, hb⟩ := hw.2.2.2 e he
    have := name_size hu hU ha
    have := name_size hw' hW hb
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hD := length_positions x.length
  change (delimit (bitEncode V) ++ (delimit (bitEncode (positions x.length)) ++
    bitEncode (cover U V E))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **ONE-SIDED CROSSING MINIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem oneSidedCrossingMinimization_mem_NP :
    oneSidedCrossingMinimizationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OneSidedCrossingMinimizationInstance) x with
  | none => simp [oneSidedCrossingMinimizationDec, hx, verify]
  | some i =>
    obtain ⟨U, W, E, K⟩ := i
    simp only [oneSidedCrossingMinimizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, V, hp, hk⟩
      let t : Certificate := (V, positions x.length, cover U V E)
      refine ⟨bitEncode t, ?_, ?_⟩
      · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
          length_certificate hx hw hp
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode t)]
        exact check_complete hw hp hk (decoded_fst_list_length_le hx)
          (decoded_middle_list_length_le hx)
    · rintro ⟨w, -, h⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at h
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h.1
      exact check_sound ((checkRaw_eq hx ht).symm.trans h.2)

end MetaMathlibExt.Complexity.NPComplete.OneSidedCrossingMinimization
