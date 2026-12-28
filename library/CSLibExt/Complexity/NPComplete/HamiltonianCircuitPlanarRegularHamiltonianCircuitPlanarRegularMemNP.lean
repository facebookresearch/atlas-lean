/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.RawArith
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Cslib.Foundations.Data.Polynomial.Monotone
import CSLibExt.Complexity.IntegralWitness
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# NP membership for planar regular Hamiltonian circuits

`hamiltonianCircuitPlanarRegular_mem_NP` combines a regular Hamiltonian circuit certificate
with a straight-line drawing on an integer grid. Moving the vertices to equally spaced vertical
lines preserves the order of disjoint edges. The orientation inequalities at these fixed
abscissae have a solution with polynomially many bits per height.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular

open MetaMathlibExt BitstringEncoding ComplexityTheory
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open HamiltonianCircuitRegular (hamiltonianCircuitRegularDec hamiltonianCircuitRegular_mem_NP)
open MetaMathlibExt.ComplexityTheory (isPolyTime_swap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks polyCombinePair unframeBits
  unframeBits_encode)
open FlipDistancePointSetTriangulation.Internal.RawArith
open FlipDistancePointSetTriangulation.Internal.Geometry
  (GeneralPosition Orient Crosses collinear_iff_cross_eq_zero
    segmentsMeetAtEndpoints_iff_not_crosses orient_point_eq_int)
open MetaMathlibExt.ComplexityTheory.PolyTime (polyId)
open ConstrainedTriangulation (point coord SegmentsMeetAtEndpoints)
open Computability (decodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)


open Classical in
private theorem framedCertificate {L : DecisionProblem} (hL : L ∈ NP)
    {V : (List Bool) × (List Bool) → Bool} (hV : IsPolyTime V) (q : Polynomial ℕ) :
    (fun x => L x && decide (∃ w : (List Bool), w.length ≤ q.eval x.length ∧ V (x, w))) ∈ NP := by
  classical
  obtain ⟨p, R, hR, hspec⟩ := hL
  let bounded (p : Polynomial ℕ) (R : (List Bool) × (List Bool) → Bool)
      (xw : (List Bool) × (List Bool)) :=
    decide (xw.2.length ≤ p.eval xw.1.length) && R xw
  have polynomial (p : Polynomial ℕ) {R : (List Bool) × (List Bool) → Bool} (hR : IsPolyTime R) :
      IsPolyTime (bounded p R) := by
    have hb := (polySize p).map_fst.comp polyLengthLe
    exact polyCombinePair (by simpa [Function.comp_def] using hb) hR
  let split (f : (List Bool) → (List Bool)) (xw : (List Bool) × (List Bool)) := (xw.1, f xw.2)
  have polySplit {f : (List Bool) → (List Bool)} (hf : IsPolyTime f) : IsPolyTime (split f) :=
    (isPolyTime_swap.comp hf.map_fst).comp isPolyTime_swap
  let check (xw : (List Bool) × (List Bool)) :=
    bounded p R (split firstFrame xw) && bounded q V (split afterFrame xw)
  refine ⟨Polynomial.C 2 * p + q + 1, check,
    polyCombinePair ((polySplit polyFirstFrame).comp (polynomial p hR))
      ((polySplit polyAfterFrame).comp (polynomial q hV)), ?_⟩
  intro x
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, v, hv, ha⟩
    obtain ⟨w, hw, hr⟩ := (hspec x).mp hx
    refine ⟨delimit w ++ v, ?_, ?_⟩
    · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_one]
      omega
    · simp [check, bounded, split, firstFrame_delimit, afterFrame_delimit, hw, hv, hr, ha]
  · rintro ⟨w, -, hw⟩
    simp only [check, bounded, split, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨(hspec x).mpr ⟨firstFrame w, hw.1.1, hw.1.2⟩,
      afterFrame w, hw.2.1, hw.2.2⟩

private theorem memNP_of_drawingVerifier (k : ℕ) (hk : 4 ≤ k)
    {V : (List Bool) × (List Bool) → Bool} (hV : IsPolyTime V) (q : Polynomial ℕ)
    (spec : ∀ x (i : HamiltonianCycleUndirectedInstance), bitDecode x = some i →
      HamiltonianCircuitRegular.WellFormed k i → HamiltonianCycleUndirectedFeasible i →
      ((Graph i).IsPlanar ↔ ∃ w : (List Bool), w.length ≤ q.eval x.length ∧ V (x, w))) :
    hamiltonianCircuitPlanarRegularDec k ∈ NP := by
  classical
  have heq : hamiltonianCircuitPlanarRegularDec k =
      fun x => hamiltonianCircuitRegularDec k x &&
        decide (∃ w : (List Bool), w.length ≤ q.eval x.length ∧ V (x, w)) := by
    funext x
    rw [Bool.eq_iff_iff]
    cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
    | none =>
      simp [hamiltonianCircuitPlanarRegularDec, hamiltonianCircuitRegularDec, hx]
    | some i =>
      simp only [hamiltonianCircuitPlanarRegularDec, hamiltonianCircuitRegularDec, hx,
        decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨hw, hp, hr⟩, hf⟩
        exact ⟨⟨⟨hw, hr⟩, hf⟩, (spec x i hx ⟨hw, hr⟩ hf).mp hp⟩
      · rintro ⟨⟨hw, hf⟩, hdraw⟩
        exact ⟨⟨hw.1, (spec x i hx hw hf).mpr hdraw, hw.2⟩, hf⟩
  rw [heq]
  exact framedCertificate (hamiltonianCircuitRegular_mem_NP k hk) hV q


private abbrev pointInput (n : ℕ) (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    FlipDistancePointSetTriangulation.FlipDistancePointSetTriangulationInstance :=
  (n, ps, [], [], 0)

/-- An integer drawing in general position with one point for each vertex and segments meeting
only at shared endpoints. Each coordinate is represented as a difference of two naturals. -/
private def integerDrawing (i : HamiltonianCycleUndirectedInstance)
    (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  let points : ConstrainedTriangulation.ConstrainedTriangulationInstance := (i.1, [], ps)
  ps.length = i.1 ∧ GeneralPosition (point points) ∧ SegmentsMeetAtEndpoints points (Graph i)

private theorem IsDrawing.planar {i : HamiltonianCycleUndirectedInstance}
    {ps : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : integerDrawing i ps) : (Graph i).IsPlanar := by
  let f := point (FlipDistancePointSetTriangulation.pointSet (pointInput i.1 ps))
  refine Or.inr ⟨f, h.2.1.1, fun u v huv => h.2.1.1.ne ((Graph i).ne_of_adj huv), ?_⟩
  intro a b c d hab hcd hne z hz
  refine h.2.2 hab hcd (fun he => ?_) hz
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne rfl
  · exact hne (Set.pair_comm _ _)

private theorem allFrames {α : Type} [BitstringEncoding α] {P : (List Bool) → (List Bool) → Bool}
    {c xs : (List Bool)} {as : List α} (hx : bitDecode xs = some as)
    {Q : ∀ a, a ∈ as → Prop}
    (h : ∀ b a (ha : a ∈ as), bitDecode b = some a → (P c b = true ↔ Q a ha)) :
    allF P c xs = true ↔ ∀ a (ha : a ∈ as), Q a ha := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [allF, hbs, List.all_eq_true]
  obtain ⟨hlen, hrel⟩ := List.forall₂_iff_get.mp hf
  constructor
  · intro hb a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : i < bs.length := hlen.symm ▸ hi
    exact (h _ _ ha (hrel i hi' hi)).mp (hb _ (List.getElem_mem hi'))
  · intro ha b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < as.length := hlen ▸ hi
    exact (h _ _ (List.getElem_mem hi') (hrel i hi hi')).mpr (ha _ (List.getElem_mem hi'))

private def distinctPoints (ps : (List Bool)) : Bool :=
  allSuffixes (fun _ p tail => allF (fun p q => !coordEqRaw p q) p tail) [] ps

private theorem polyDistinctPoints : IsPolyTime distinctPoints := by
  apply polyAllSuffixes _ (polyConst []) polyId
  exact polyAllF (polyNotB (polyCoordEq polyFirstFrame polyAfterFrame))
    (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

private theorem distinctPoints_iff {ps : (List Bool)} {cs : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : bitDecode ps = some cs) :
    distinctPoints ps = true ↔ (cs.map coordOf).Nodup := by
  rw [distinctPoints, allSuffixes_decode h
    (Q := fun p tail => tail.all (fun q => !decide (coordOf p = coordOf q))) (by
      intro p tail a as hp ht
      exact allF_decode ht (fun q b hq => by rw [coordEqRaw_eq hp hq]))]
  clear h
  induction cs with
  | nil => simp [listSuffixCheck]
  | cons a as ih =>
    simp only [listSuffixCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.map_cons, List.nodup_cons, ih, List.mem_map]
    constructor
    · rintro ⟨ha, hrest⟩
      refine ⟨?_, hrest⟩
      rintro ⟨b, hb, he⟩
      exact ha b hb he.symm
    · rintro ⟨ha, hrest⟩
      exact ⟨fun b hb he => ha ⟨b, hb, he.symm⟩, hrest⟩

private def tripleOK (ab c : (List Bool)) : Bool :=
  let a := firstFrame ab
  let b := afterFrame ab
  coordEqRaw a b || coordEqRaw b c || coordEqRaw a c || !orientZeroRaw a b c

private theorem polyTripleOK :
    IsPolyTime (fun s => tripleOK (firstFrame s) (afterFrame s)) := by
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyFirstFrame.comp polyAfterFrame
  have hc := polyAfterFrame
  exact combine Bool.or
    (combine Bool.or (combine Bool.or (polyCoordEq ha hb) (polyCoordEq hb hc))
      (polyCoordEq ha hc)) (polyNotB (polyOrientZero ha hb hc))

private def triplesOK (ps : (List Bool)) : Bool :=
  allF (fun ps a =>
    allF (fun c b => allF tripleOK (delimit (afterFrame c) ++ b) (firstFrame c))
      (delimit ps ++ a) ps) ps ps

private theorem polyTriplesOK : IsPolyTime triplesOK := by
  unfold triplesOK
  apply polyAllF ?_ polyId polyId
  apply polyAllF ?_ (polyPack polyFirstFrame polyAfterFrame) polyFirstFrame
  exact polyAllF polyTripleOK
    (polyPack (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
    (polyFirstFrame.comp polyFirstFrame)

private theorem triplesOK_iff {ps : (List Bool)}
    {cs : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : bitDecode ps = some cs) :
    triplesOK ps = true ↔ ∀ a ∈ cs, ∀ b ∈ cs, ∀ c ∈ cs,
      coordOf a ≠ coordOf b → coordOf b ≠ coordOf c → coordOf a ≠ coordOf c →
      orientInt (coordOf a) (coordOf b) (coordOf c) ≠ 0 := by
  unfold triplesOK
  apply allFrames h
  intro a aa _ ha
  apply allFrames h
  intro b bb _ hb
  simp only [firstFrame_delimit, afterFrame_delimit]
  apply allFrames h
  intro c cc _ hc
  simp only [tripleOK, firstFrame_delimit, afterFrame_delimit, coordEqRaw_eq ha hb,
    coordEqRaw_eq hb hc, coordEqRaw_eq ha hc, orientZeroRaw_eq ha hb hc]
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq]
  tauto

private def noncrossingPair (s d : (List Bool)) : Bool :=
  let ps := firstFrame s
  let e := afterFrame s
  !crossesRaw (frameAt (firstFrame e) ps) (frameAt (afterFrame e) ps)
    (frameAt (firstFrame d) ps) (frameAt (afterFrame d) ps)

set_option maxHeartbeats 1000000 in
-- Composing four frame lookups requires reducing the projections of the encoded edge pair.
private theorem polyNoncrossingPair :
    IsPolyTime (fun s => noncrossingPair (firstFrame s) (afterFrame s)) := by
  have hp := polyFirstFrame.comp polyFirstFrame
  have he := polyFirstFrame.comp polyAfterFrame
  exact polyNotB (polyCrosses (polyFrameAt (he.comp polyFirstFrame) hp)
    (polyFrameAt (he.comp polyAfterFrame) hp)
    (polyFrameAt (polyAfterFrame.comp polyFirstFrame) hp)
    (polyFrameAt (polyAfterFrame.comp polyAfterFrame) hp))

private def noncrossing (es ps : (List Bool)) : Bool :=
  allF (fun c e => allF noncrossingPair (delimit (afterFrame c) ++ e) (firstFrame c))
    (delimit es ++ ps) es

private theorem polyNoncrossing {es ps : (List Bool) → (List Bool)}
    (he : IsPolyTime es) (hp : IsPolyTime ps) :
    IsPolyTime fun s => noncrossing (es s) (ps s) := by
  unfold noncrossing
  apply polyAllF ?_ (polyPack he hp) he
  exact polyAllF polyNoncrossingPair (polyPack (polyFirstFrame.comp polyAfterFrame)
    polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)

private def drawingCheck (x w : (List Bool)) : Bool :=
  let E := afterFrame x
  frameCountEq (firstFrame x) w && distinctPoints w && triplesOK w && noncrossing E w

private def verifyDrawing (q : (List Bool) × (List Bool)) : Bool :=
  (bitDecode (α := List ((ℕ × ℕ) × (ℕ × ℕ))) q.2).isSome && drawingCheck q.1 q.2

private theorem polyVerifyDrawing : IsPolyTime verifyDrawing := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have hnat := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hsyntax := polyDecodable_list (polyDecodable_prod hnat hnat)
  have hcheck := combine Bool.and
    (combine Bool.and (combine Bool.and (polyFrameCountEq (hx.comp polyFirstFrame) hw)
      (hw.comp polyDistinctPoints)) (hw.comp polyTriplesOK))
    (polyNoncrossing (hx.comp polyAfterFrame) hw)
  refine polyFromRaw (combine Bool.and (hsyntax _ hw) hcheck) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, Function.comp_apply,
    verifyDrawing, drawingCheck]

private abbrev drawingPoints (n : ℕ) (ps : List ((ℕ × ℕ) × (ℕ × ℕ))) :=
  FlipDistancePointSetTriangulation.pointSet (pointInput n ps)

private theorem coord_get {n : ℕ} {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : ps.length = n) (v : Fin n) :
    coord (drawingPoints n ps) v = coordOf (ps.get ⟨v.val, h ▸ v.isLt⟩) := by
  unfold coord
  rw [List.getD_eq_getElem _ _ (h ▸ v.isLt)]
  rfl

private theorem orient_get {n : ℕ} {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} (a b c : Fin n) :
    Orient (point (drawingPoints n ps)) a b c =
      (orientInt (coord (drawingPoints n ps) a) (coord (drawingPoints n ps) b)
        (coord (drawingPoints n ps) c) : ℝ) := by
  exact orient_point_eq_int (pointInput n ps) a b c

private theorem castPoint_iff {n : ℕ} {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} (u v : Fin n) :
    point (drawingPoints n ps) u = point (drawingPoints n ps) v ↔
      coord (drawingPoints n ps) u = coord (drawingPoints n ps) v := by
  simp [point, Prod.ext_iff]

private theorem generalPosition_iff {n : ℕ} {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} (h : ps.length = n) :
    GeneralPosition (point (drawingPoints n ps)) ↔
      (ps.map coordOf).Nodup ∧ ∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps,
        coordOf a ≠ coordOf b → coordOf b ≠ coordOf c → coordOf a ≠ coordOf c →
        orientInt (coordOf a) (coordOf b) (coordOf c) ≠ 0 := by
  have hinj : Function.Injective (point (drawingPoints n ps)) ↔ (ps.map coordOf).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    constructor
    · intro hf a b hab
      let a' : Fin n := ⟨a.val, by simpa [← h] using a.isLt⟩
      let b' : Fin n := ⟨b.val, by simpa [← h] using b.isLt⟩
      apply Fin.ext
      apply congrArg Fin.val (hf (a₁ := a') (a₂ := b') ?_)
      exact (castPoint_iff a' b').mpr (by simpa [coord_get h, a', b'] using hab)
    · intro hf a b hab
      let a' : Fin (ps.map coordOf).length := ⟨a.val, by simp [h]⟩
      let b' : Fin (ps.map coordOf).length := ⟨b.val, by simp [h]⟩
      apply Fin.ext
      apply Fin.ext_iff.mp (hf (a₁ := a') (a₂ := b') ?_)
      simpa [coord_get h, a', b'] using (castPoint_iff a b).mp hab
  have hcol (a b c : Fin n) :
      Collinear ℝ ({point (drawingPoints n ps) a, point (drawingPoints n ps) b,
        point (drawingPoints n ps) c} : Set (ℝ × ℝ)) ↔
      orientInt (coord (drawingPoints n ps) a) (coord (drawingPoints n ps) b)
        (coord (drawingPoints n ps) c) = 0 := by
    rw [collinear_iff_cross_eq_zero]
    change Orient (point (drawingPoints n ps)) a b c = 0 ↔ _
    rw [orient_get, Int.cast_eq_zero]
  constructor
  · intro hg
    refine ⟨hinj.mp hg.1, ?_⟩
    intro a ha b hb c hc hab hbc hac
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hc
    let u' : Fin n := ⟨u, h ▸ hu⟩
    let v' : Fin n := ⟨v, h ▸ hv⟩
    let w' : Fin n := ⟨w, h ▸ hw⟩
    have hn (x y : Fin n) (hne : coord (drawingPoints n ps) x ≠
        coord (drawingPoints n ps) y) : x ≠ y := fun e => hne (congrArg _ e)
    have hnot := hg.2 u' v' w'
      (hn _ _ (by simpa [List.get_eq_getElem, coord_get h, u', v'] using hab))
      (hn _ _ (by simpa [List.get_eq_getElem, coord_get h, v', w'] using hbc))
      (hn _ _ (by simpa [List.get_eq_getElem, coord_get h, u', w'] using hac))
    intro he
    apply hnot
    apply (hcol u' v' w').mpr
    simpa [List.get_eq_getElem, coord_get h, u', v', w'] using he
  · rintro ⟨hd, ht⟩
    refine ⟨hinj.mpr hd, fun a b c hab hbc hac hC => ?_⟩
    have hn (u v : Fin n) (hne : u ≠ v) : coord (drawingPoints n ps) u ≠
        coord (drawingPoints n ps) v := fun he => hne (hinj.mpr hd ((castPoint_iff u v).mpr he))
    have hzero := (hcol a b c).mp hC
    rw [coord_get h, coord_get h, coord_get h] at hzero
    exact ht _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)
      (by simpa only [List.get_eq_getElem, coord_get h] using hn a b hab)
      (by simpa only [List.get_eq_getElem, coord_get h] using hn b c hbc)
      (by simpa only [List.get_eq_getElem, coord_get h] using hn a c hac)
      (by simpa only [List.get_eq_getElem] using hzero)

private theorem crossesInt_iff {n : ℕ} {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} (a b c d : Fin n) :
    crossesInt (coord (drawingPoints n ps) a) (coord (drawingPoints n ps) b)
      (coord (drawingPoints n ps) c) (coord (drawingPoints n ps) d) = true ↔
    Crosses (point (drawingPoints n ps)) a b c d := by
  simp only [crossesInt, Crosses, Cslib.Algorithms.Lean.Geometry.Straddles, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, orient_get, Int.cast_pos, Int.cast_lt_zero]

private theorem noncrossing_iff {i : HamiltonianCycleUndirectedInstance} {es w : (List Bool)}
    {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} (he : bitDecode es = some i.2) (hw : bitDecode w = some ps)
    (h : ps.length = i.1) (hi : HamiltonianCycleUndirected.WellFormed i) :
    noncrossing es w = true ↔ ∀ a b c d : Fin i.1, (Graph i).Adj a b → (Graph i).Adj c d →
      ¬ Crosses (point (drawingPoints i.1 ps)) a b c d := by
  have vertex (e : (ℕ × ℕ)) (hm : e ∈ i.2) : e.1 < i.1 ∧ e.2 < i.1 :=
    ⟨(hi.2.2 e hm).1, (hi.2.2 e hm).2.1⟩
  have hpair {p q : (List Bool)} {e d : (ℕ × ℕ)}
      (hp : bitDecode p = some e) (hq : bitDecode q = some d)
      (hE : e ∈ i.2) (hD : d ∈ i.2) :
      noncrossingPair (delimit w ++ p) q = true ↔
        ¬ Crosses (point (drawingPoints i.1 ps))
          ⟨e.1, (vertex e hE).1⟩ ⟨e.2, (vertex e hE).2⟩
          ⟨d.1, (vertex d hD).1⟩ ⟨d.2, (vertex d hD).2⟩ := by
    obtain ⟨hp1, hp2⟩ := decode_pair_fields hp
    obtain ⟨hq1, hq2⟩ := decode_pair_fields hq
    have frame {r : (List Bool)} {a : ℕ} (hr : bitDecode r = some a) (ha : a < i.1) :
        bitDecode (frameAt r w) = some (ps.get ⟨a, h ▸ ha⟩) := by
      have ea : decodeNat r = a := Option.some.inj hr
      have hlt : decodeNat r < ps.length := by rw [ea, h]; exact ha
      have hh := frameAt_decode hw hlt
      simpa [ea, List.get_eq_getElem] using hh
    simp only [noncrossingPair, firstFrame_delimit, afterFrame_delimit, Bool.not_eq_true',
      ← Bool.not_eq_true, crossesRaw_eq (frame hp1 (vertex e hE).1) (frame hp2 (vertex e hE).2)
        (frame hq1 (vertex d hD).1) (frame hq2 (vertex d hD).2)]
    simpa only [coord_get h] using not_congr (crossesInt_iff (ps := ps)
      (⟨e.1, (vertex e hE).1⟩ : Fin i.1) ⟨e.2, (vertex e hE).2⟩
      ⟨d.1, (vertex d hD).1⟩ ⟨d.2, (vertex d hD).2⟩)
  have hr : noncrossing es w = true ↔ ∀ e (hE : e ∈ i.2), ∀ d (hD : d ∈ i.2),
      ¬ Crosses (point (drawingPoints i.1 ps))
        ⟨e.1, (vertex e hE).1⟩ ⟨e.2, (vertex e hE).2⟩
        ⟨d.1, (vertex d hD).1⟩ ⟨d.2, (vertex d hD).2⟩ := by
    unfold noncrossing
    apply allFrames he
    intro p e hE hp
    simp only [firstFrame_delimit, afterFrame_delimit]
    exact allFrames he (fun q d hD hq => hpair hp hq hE hD)
  rw [hr]
  constructor
  · intro hc a b c d ha hb hcross
    change a ≠ b ∧ ((a.val, b.val) ∈ i.2 ∨ (b.val, a.val) ∈ i.2) at ha
    change c ≠ d ∧ ((c.val, d.val) ∈ i.2 ∨ (d.val, c.val) ∈ i.2) at hb
    rcases ha.2 with ha | ha <;> rcases hb.2 with hb | hb
    · exact hc _ ha _ hb hcross
    · exact hc _ ha _ hb hcross.swap_right
    · exact hc _ ha _ hb hcross.swap_left
    · exact hc _ ha _ hb hcross.swap_left.swap_right
  · intro hc e hE d hD hcross
    exact hc _ _ _ _ ⟨fun he => (hi.2.2 e hE).2.2.1 (congrArg Fin.val he), Or.inl hE⟩
      ⟨fun he => (hi.2.2 d hD).2.2.1 (congrArg Fin.val he), Or.inl hD⟩ hcross

private theorem drawingCheck_iff {i : HamiltonianCycleUndirectedInstance} {x w : (List Bool)}
    {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} (hx : bitDecode x = some i) (hw : bitDecode w = some ps)
    (hi : HamiltonianCycleUndirected.WellFormed i) :
    verifyDrawing (x, w) = true ↔ integerDrawing i ps := by
  obtain ⟨hn, he⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
  have hn' : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  simp only [verifyDrawing, drawingCheck, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    frameCountEq_decode hw, hn', decide_eq_true_eq, distinctPoints_iff hw, triplesOK_iff hw]
  unfold integerDrawing
  constructor
  · rintro ⟨⟨⟨hl, hd⟩, ht⟩, hc⟩
    have hp := (generalPosition_iff hl).mpr ⟨hd, ht⟩
    exact ⟨hl, hp, (segmentsMeetAtEndpoints_iff_not_crosses
      (i := pointInput i.1 ps) hp (Graph i)).mpr
      ((noncrossing_iff he hw hl hi).mp hc)⟩
  · rintro ⟨hl, hp, hc⟩
    have ⟨hd, ht⟩ := (generalPosition_iff hl).mp hp
    exact ⟨⟨⟨hl, hd⟩, ht⟩, (noncrossing_iff he hw hl hi).mpr
      ((segmentsMeetAtEndpoints_iff_not_crosses
      (i := pointInput i.1 ps) hp (Graph i)).mp hc)⟩

open Classical in
private theorem vertexCount_le {i : HamiltonianCycleUndirectedInstance} {k : ℕ}
    (hk : 0 < k) (hr : (Graph i).IsRegularOfDegree k) : i.1 ≤ 2 * i.2.length := by
  classical
  let leftEnds := i.2.toFinset.image Prod.fst
  let rightEnds := i.2.toFinset.image Prod.snd
  have hcover : Finset.range i.1 ⊆ leftEnds ∪ rightEnds := by
    intro a ha
    let v : Fin i.1 := ⟨a, Finset.mem_range.mp ha⟩
    have hdeg : 0 < (Graph i).degree v := (hr v).symm ▸ hk
    obtain ⟨u, hadj⟩ := ((Graph i).degree_pos_iff_exists_adj v).mp hdeg
    change v ≠ u ∧ ((a, u.val) ∈ i.2 ∨ (u.val, a) ∈ i.2) at hadj
    rcases hadj.2 with he | he
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr he, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr he, rfl⟩)
  have hEnds := Finset.card_union_le leftEnds rightEnds
  have hleft : leftEnds.card ≤ i.2.length :=
    Finset.card_image_le.trans (List.toFinset_card_le _)
  have hright : rightEnds.card ≤ i.2.length :=
    Finset.card_image_le.trans (List.toFinset_card_le _)
  have hVertices := Finset.card_le_card hcover
  rw [Finset.card_range] at hVertices
  omega

private def pointSize (p : ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  max (max p.1.1.size p.1.2.size) (max p.2.1.size p.2.2.size)

private theorem length_drawing {ps : List ((ℕ × ℕ) × (ℕ × ℕ))} {m : ℕ}
    (hp : ∀ p ∈ ps, pointSize p ≤ m) :
    (bitEncode ps).length ≤ ps.length * (18 * m + 9) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ha := hp a (List.mem_cons_self ..)
    simp only [pointSize, max_le_iff] at ha
    have ht := ih (fun p hm => hp p (List.mem_cons_of_mem _ hm))
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ (as.length + 1) * (18 * m + 9)
    have ha' : (bitEncode a).length ≤ 9 * m + 4 := by
      change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    simp only [List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
    omega

/-- The planar regular Hamiltonian circuit language belongs to NP if every yes-instance has
a general-position integer drawing whose coordinate bits are bounded by a polynomial in the
number of vertices. -/
private theorem hamiltonianCircuitPlanarRegular_mem_NP_of_bounded_drawing (k : ℕ) (hk : 4 ≤ k)
    (q : Polynomial ℕ)
    (shortDrawing : ∀ i : HamiltonianCycleUndirectedInstance,
      WellFormed k i → HamiltonianCycleUndirectedFeasible i →
      ∃ ps : List ((ℕ × ℕ) × (ℕ × ℕ)), integerDrawing i ps ∧
        ∀ p ∈ ps, max (max p.1.1.size p.1.2.size) (max p.2.1.size p.2.2.size) ≤ q.eval i.1) :
    hamiltonianCircuitPlanarRegularDec k ∈ Cslib.Complexity.NP := by
  classical
  let P : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  apply memNP_of_drawingVerifier k hk polyVerifyDrawing
    (P * (Polynomial.C 18 * q.comp P + Polynomial.C 9))
  intro x i hx hi hf
  constructor
  · intro hp
    obtain ⟨ps, hd, hb⟩ := shortDrawing i ⟨hi.1, hp, hi.2⟩ hf
    refine ⟨bitEncode ps, ?_, (drawingCheck_iff hx (bitDecode_bitEncode ps) hi.1).mpr hd⟩
    have hn := (vertexCount_le (by omega : 0 < k) hi.2).trans
      (Nat.mul_le_mul_left 2
        (Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx))
    have hq := Polynomial.eval_mono q hn
    calc
      (bitEncode ps).length ≤ ps.length * (18 * q.eval i.1 + 9) := length_drawing hb
      _ = i.1 * (18 * q.eval i.1 + 9) :=
        congrArg (fun n => n * (18 * q.eval i.1 + 9)) hd.1
      _ ≤ (2 * x.length) * (18 * q.eval (2 * x.length) + 9) :=
        Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _)
      _ = _ := by simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_comp]
  · rintro ⟨w, -, hw⟩
    cases hd : bitDecode (α := List ((ℕ × ℕ) × (ℕ × ℕ))) w with
    | none => simp [verifyDrawing, hd] at hw
    | some ps => exact IsDrawing.planar ((drawingCheck_iff hx hd hi.1).mp hw)

open Filter Set
open scoped Topology
open Cslib.Algorithms.Lean.Geometry (cross Straddles)
open FlipDistancePointSetTriangulation.Internal.Geometry
  (orient_ne_zero orient_swap_bc segment_inter_nonempty_iff_crosses)


private def blend (p q : (ℝ × ℝ)) (t : Set.Icc (0 : ℝ) 1) : (ℝ × ℝ) :=
  (1 - (t : ℝ)) • p + (t : ℝ) • q

private def Separated {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → (ℝ × ℝ)) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∀ t u, blend (p a) (p b) t ≠ blend (p c) (p d) u

private theorem open_separated {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsOpen {p | Separated G p} := by
  classical
  unfold Separated
  simp only [Set.ofPred_forall]
  iterate 10 apply isOpen_iInter_of_finite; intro
  rename_i a b c d _ _ _ _ _ _
  let hit : Set ((Fin n → (ℝ × ℝ)) × (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) :=
    {z | blend (z.1 a) (z.1 b) z.2.1 = blend (z.1 c) (z.1 d) z.2.2}
  have closed : IsClosed hit := by
    apply isClosed_eq <;> unfold blend <;> fun_prop
  convert (isClosedMap_fst_of_compactSpace _ closed).isOpen_compl using 1
  ext p
  simp [hit]
  grind

private def atLevels {n : ℕ} (x y : Fin n → ℝ) (v : Fin n) : (ℝ × ℝ) := (x v, y v)

private def area {R : Type*} [Ring R] {n : ℕ} (x y : Fin n → R) (a b c : Fin n) : R :=
  (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

private theorem orient_atLevels {n : ℕ} (x y : Fin n → ℝ) (a b c : Fin n) :
    Orient (atLevels x y) a b c = area x y a b c := by
  simp [Orient, atLevels, cross, area, mul_comm]

private def Nonflat {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∀ a b c, a ≠ b → b ≠ c → a ≠ c → area x y a b c ≠ 0

private theorem open_good {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    IsOpen {y | Separated G (atLevels x y) ∧ Nonflat x y} := by
  change IsOpen ((atLevels x) ⁻¹' {p | Separated G p} ∩ {y | Nonflat x y})
  apply IsOpen.inter ((open_separated G).preimage (by unfold atLevels; fun_prop))
  unfold Nonflat
  simp only [Set.ofPred_forall]
  iterate 6 apply isOpen_iInter_of_finite; intro
  apply IsOpen.preimage _ isOpen_ne
  unfold area
  fun_prop

private theorem perturb_height {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hs : Separated G (atLevels x y)) :
    ∃ z : Fin n → ℚ, Separated G (atLevels x (fun v => (z v : ℝ))) ∧
      Nonflat x (fun v => (z v : ℝ)) := by
  let shift (t : ℝ) (v : Fin n) := y v + t * (x v) ^ 2
  have hcont : Continuous (fun t => atLevels x (shift t)) := by
    unfold atLevels shift
    fun_prop
  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), Separated G (atLevels x (shift t)) := by
    apply hcont.continuousAt.continuousWithinAt.tendsto.eventually
    exact (open_separated G).mem_nhds (by simpa [shift] using hs)
  have hflat : ∀ᶠ t in 𝓝[>] (0 : ℝ), Nonflat x (shift t) := by
    unfold Nonflat
    iterate 6 rw [Filter.eventually_all]; intro
    rename_i a b c hab hbc hac
    by_cases hz : area x y a b c = 0
    · have factor (t : ℝ) : area x (shift t) a b c =
          area x y a b c + t * ((x b - x a) * (x c - x a) * (x c - x b)) := by
        unfold area shift
        ring
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [factor, hz, zero_add]
      exact mul_ne_zero (ne_of_gt ht) (mul_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr (hx.ne hab.symm)) (sub_ne_zero.mpr (hx.ne hac.symm)))
        (sub_ne_zero.mpr (hx.ne hbc.symm)))
    · have hc : Continuous (fun t => area x (shift t) a b c) := by unfold area shift; fun_prop
      exact hc.continuousAt.continuousWithinAt.tendsto.eventually
        (isOpen_ne.mem_nhds (by simpa [shift] using hz))
  obtain ⟨t, ht⟩ := (hsep.and hflat).exists
  have dense : DenseRange (fun z : Fin n → ℚ => fun v => (z v : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  exact dense.exists_mem_open (open_good G x) ⟨shift t, ht⟩

private def signsAgree {n : ℕ} (x y z : Fin n → ℤ) : Prop :=
  ∀ a b c, 0 < area x y a b c → 0 < area x z a b c

private def heightBits (n : ℕ) : ℕ :=
  (2 * ((n + n * (n * n) + 1) * (3 * n + 1)) + 1) * (n * (n * n))

private theorem compress_heights {n : ℕ} (l : Fin n → Fin n) (y : Fin n → ℤ) :
    ∃ z : Fin n → ℕ, (∀ j, (z j).size ≤ heightBits n) ∧
      signsAgree (fun i => (l i).val) y (fun j => z j) := by
  classical
  let V := Fin n
  let T := V × V × V
  let x (j : V) : ℤ := (l j).val
  let active (t : T) := 0 < area x y t.1 t.2.1 t.2.2
  let row (t : T) (j : V) : ℤ :=
    (if j = t.1 then x t.2.2 - x t.2.1 else 0) +
    (if j = t.2.1 then x t.1 - x t.2.2 else 0) +
    (if j = t.2.2 then x t.2.1 - x t.1 else 0)
  have evalRow (t : T) (v : V → ℤ) :
      ∑ j, row t j * v j = area x v t.1 t.2.1 t.2.2 := by
    simp [row, add_mul, ite_mul, Finset.sum_add_distrib, area]
    ring
  let A (t : T) : V ⊕ T → ℤ := Sum.elim
    (fun j => if active t then row t j else 0) (fun u => if u = t then -1 else 0)
  let rhs (t : T) : ℤ := if active t then 1 else 0
  have evalA (v : V ⊕ T → ℕ) (t : T) :
      ∑ j, A t j * (v j : ℤ) =
        (if active t then area x (fun j => v (.inl j)) t.1 t.2.1 t.2.2 else 0) -
          (v (.inr t) : ℤ) := by
    rw [Fintype.sum_sum_type]
    by_cases h : active t <;> simp [A, h, evalRow, ite_mul, sub_eq_add_neg]
    rfl
  let offset : ℤ := ∑ j, |y j|
  have off (j : V) : 0 ≤ y j + offset := by
    have hh : |y j| ≤ offset := Finset.single_le_sum (fun k _ => abs_nonneg (y k))
      (Finset.mem_univ j)
    exact by linarith [neg_abs_le (y j)]
  let init : V ⊕ T → ℕ := Sum.elim (fun j => (y j + offset).toNat)
    (fun t => (area x y t.1 t.2.1 t.2.2 - 1).toNat)
  have feas (t : T) : (∑ j, A t j * (init j : ℤ)) = rhs t := by
    rw [evalA]
    simp only [init, Sum.elim_inl, Sum.elim_inr, Int.toNat_of_nonneg (off _)]
    have transY : area x (fun j => y j + offset) t.1 t.2.1 t.2.2 = area x y t.1 t.2.1 t.2.2 := by
      simp [area]
    rw [transY]
    by_cases h : active t <;> simp [rhs, h] <;> dsimp [active] at h <;> omega
  have bound (t : T) (j : V ⊕ T) : |A t j| ≤ ((3 * n + 1 : ℕ) : ℤ) := by
    have bounds (i : V) : 0 ≤ x i ∧ x i < n :=
      ⟨Int.natCast_nonneg _, by dsimp [x]; exact_mod_cast (l i).isLt⟩
    rcases j with j | j
    · dsimp [A, row]
      have := bounds t.1
      have := bounds t.2.1
      have := bounds t.2.2
      split_ifs <;> rw [abs_le] <;> constructor <;> omega
    · dsimp [A]
      split_ifs <;> rw [abs_le] <;> constructor <;> omega
  obtain ⟨w, hrow, hsmall⟩ := Cslib.Complexity.IntegralWitness.small_equalities A rhs
    (3 * n + 1) bound (fun t => by dsimp [rhs]; split_ifs <;> norm_num; omega) ⟨init, feas⟩
  refine ⟨fun j => w (.inl j), fun j => Nat.size_le.mpr ?_, ?_⟩
  · have hb := hsmall (.inl j)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, V, T] at hb
    exact hb.trans_le ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul _ _ _).symm)
  · intro a b c hp
    have h := hrow (a, b, c)
    rw [evalA] at h
    have ha : active (a, b, c) := hp
    simp only [rhs, ha, ite_true] at h
    change 0 < area x (fun j => w (.inl j)) a b c
    omega

private theorem nonflat_general {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (h : Nonflat x y) : GeneralPosition (atLevels x y) := by
  refine ⟨fun _ _ h => hx (congrArg Prod.fst h), fun a b c hab hbc hac col => ?_⟩
  apply h a b c hab hbc hac
  rw [← orient_atLevels]
  exact (collinear_iff_cross_eq_zero _ _ _).mp col

private theorem not_cross_of_separated {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → (ℝ × ℝ)}
    (hs : Separated G p) (hg : GeneralPosition p) {a b c d : Fin n}
    (hab : G.Adj a b) (hcd : G.Adj c d) (h : Crosses p a b c d) : False := by
  obtain ⟨_, _, hac, had, hbc, hbd⟩ := h.distinct
  obtain ⟨v, ⟨s, t, hs₀, ht₀, hst, hv⟩, s', t', hs₀', ht₀', hst', hv'⟩ :=
    (segment_inter_nonempty_iff_crosses hg hac had hbc hbd).mpr h
  apply hs a b c d hab hcd hac had hbc hbd ⟨t, ht₀, by linarith⟩ ⟨t', ht₀', by linarith⟩
  simpa only [blend, show 1 - t = s by linarith, show 1 - t' = s' by linarith] using
    hv.trans hv'.symm

private theorem common_scale {n : ℕ} (v : Fin n → ℚ) :
    ∃ (D : ℕ) (z : Fin n → ℤ), 0 < D ∧ ∀ j, (z j : ℝ) = D * (v j : ℝ) := by
  classical
  let D := ∏ j, (v j).den
  have hd : 0 < D := Finset.prod_pos fun j _ => (v j).den_pos
  have divs (j : Fin n) : (v j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose q hq using divs
  refine ⟨D, fun j => (v j).num * q j, hd, fun j => ?_⟩
  have he : (v j : ℚ) * ((v j).den : ℚ) = (v j).num := Rat.mul_den_eq_num _
  rw [hq j]
  push_cast
  exact_mod_cast (by linear_combination (q j : ℚ) * -he :
    ((v j).num : ℚ) * q j = ((v j).den : ℚ) * q j * v j)

private theorem bounded_at_levels {i : HamiltonianCycleUndirectedInstance}
    (l : Fin i.1 → Fin i.1) (hl : Function.Injective l) (y : Fin i.1 → ℝ)
    (hs : Separated (Graph i) (atLevels (fun v => (l v).val) y)) :
    ∃ ps : List ((ℕ × ℕ) × (ℕ × ℕ)), integerDrawing i ps ∧
      ∀ p ∈ ps, pointSize p ≤ i.1 + heightBits i.1 := by
  classical
  let n := i.1
  let xr (v : Fin n) : ℝ := (l v).val
  let xi (v : Fin n) : ℤ := (l v).val
  have hx : Function.Injective xr := by
    intro a b h
    apply hl
    apply Fin.ext
    dsimp [xr] at h
    exact_mod_cast h
  obtain ⟨q, hq, hnon⟩ := perturb_height (Graph i) hx hs
  obtain ⟨D, Y, hD, hY⟩ := common_scale q
  obtain ⟨z, hbits, hz⟩ := compress_heights l Y
  let pack (v : Fin n) : ((ℕ × ℕ) × (ℕ × ℕ)) := (((l v).val, 0), (z v, 0))
  let ps := List.ofFn pack
  let p := point (drawingPoints n ps)
  have coordP (v : Fin n) : coord (drawingPoints n ps) v = (xi v, (z v : ℤ)) := by
    rw [coord_get (by simp [ps])]
    simp [ps, pack, coordOf, xi]
  have pEq (v : Fin n) : p v = (xr v, (z v : ℝ)) := by
    simp [p, point, coordP, xr, xi]
  let r := atLevels xr (fun v => (q v : ℝ))
  have eqY (a b c : Fin n) : ((area xi Y a b c : ℤ) : ℝ) = D * Orient r a b c := by
    simp only [r, orient_atLevels, area, Int.cast_sub, Int.cast_mul, hY, xi, xr,
      Int.cast_natCast]
    ring
  have eqZ (a b c : Fin n) : Orient p a b c =
      ((area xi (fun v => (z v : ℤ)) a b c : ℤ) : ℝ) := by
    simp [Orient, pEq, area, cross, xr, xi, mul_comm]
  have pos {a b c : Fin n} (hr : 0 < Orient r a b c) : 0 < Orient p a b c := by
    have h : 0 < ((area xi Y a b c : ℤ) : ℝ) := (eqY a b c) ▸ mul_pos (by exact_mod_cast hD) hr
    rw [eqZ, Int.cast_pos]
    exact hz a b c (Int.cast_pos.mp h)
  have neg {a b c : Fin n} (hr : Orient r a b c < 0) : Orient p a b c < 0 := by
    have h := pos (a := a) (b := c) (c := b) (by rwa [orient_swap_bc, neg_pos])
    rwa [orient_swap_bc, neg_pos] at h
  have hg := nonflat_general hx hnon
  have nz {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      Orient r a b c ≠ 0 := orient_ne_zero hg hab hbc hac
  have hpg : GeneralPosition p := by
    refine ⟨fun a b h => hx (by simpa [pEq] using congrArg Prod.fst h), ?_⟩
    intro a b c hab hbc hac hc
    have hp : Orient p a b c = 0 := (collinear_iff_cross_eq_zero _ _ _).mp hc
    rcases (nz hab hbc hac).lt_or_gt with h | h
    · exact (neg h).ne hp
    · exact (pos h).ne' hp
  have back {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      (0 < Orient p a b c → 0 < Orient r a b c) ∧
      (Orient p a b c < 0 → Orient r a b c < 0) := by
    rcases (nz hab hbc hac).lt_or_gt with h | h
    · exact ⟨fun hh => (lt_asymm hh (neg h)).elim, fun _ => h⟩
    · exact ⟨fun _ => h, fun hh => (lt_asymm hh (pos h)).elim⟩
  refine ⟨ps, ⟨by simp [ps, n], hpg, ?_⟩, ?_⟩
  · apply (segmentsMeetAtEndpoints_iff_not_crosses (i := pointInput n ps) hpg (Graph i)).mpr
    intro a b c d hab hcd hcr
    obtain ⟨hn, hm, hac, had, hbc, hbd⟩ := hcr.distinct
    have h₁ := back hm had.symm hac.symm
    have h₂ := back hm hbd.symm hbc.symm
    have h₃ := back hn hbc hac
    have h₄ := back hn hbd had
    apply not_cross_of_separated hq hg hab hcd
    exact ⟨hcr.1.imp (fun h => ⟨h₁.1 h.1, h₂.2 h.2⟩) (fun h => ⟨h₁.2 h.1, h₂.1 h.2⟩),
      hcr.2.imp (fun h => ⟨h₃.1 h.1, h₄.2 h.2⟩) (fun h => ⟨h₃.2 h.1, h₄.1 h.2⟩)⟩
  · intro c hc
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hc
    have hv := (l v).isLt
    have hxsize := (Nat.size_le.mpr (hv.trans_le Nat.lt_two_pow_self.le))
    simp only [pack, pointSize, max_le_iff, Nat.size_zero]
    exact ⟨⟨hxsize.trans (Nat.le_add_right ..), Nat.zero_le _⟩,
      (hbits v).trans (Nat.le_add_left ..), Nat.zero_le _⟩

section Sweep

open MetaMathlibExt.FiveColor (Drawing)

variable {V : Type} [LinearOrder V] {G : SimpleGraph V}

-- The two extra horizontal lines enclose the drawing.
private abbrev Strand (G : SimpleGraph V) :=
  Bool ⊕ {e : V × V // G.Adj e.1 e.2 ∧ e.1 < e.2}

private def leftEnd (lo : V) (e : Strand G) : V := e.elim (fun _ => lo) (fun i => i.1.1)
private def rightEnd (hi : V) (e : Strand G) : V := e.elim (fun _ => hi) (fun i => i.1.2)

private def activeAt (lo hi : V) (e : Strand G) (v : V) : Prop :=
  leftEnd lo e ≤ v ∧ v ≤ rightEnd hi e

private def endpoint (e : Strand G) (v : V) : Prop :=
  e.elim (fun _ => False) (fun i => v = i.1.1 ∨ v = i.1.2)

private noncomputable def lineHeight (x y : V → ℝ) (B : ℝ) (e : Strand G) (t : ℝ) : ℝ :=
  e.elim (fun b => if b then B else -B) fun i =>
    y i.1.1 + (t - x i.1.1) * ((y i.1.2 - y i.1.1) / (x i.1.2 - x i.1.1))

private theorem height_at_end {x : V → ℝ} (hx : StrictMono x) (y : V → ℝ) (B : ℝ)
    {e : Strand G} {v : V} (he : endpoint e v) : lineHeight x y B e (x v) = y v := by
  rcases e with b | ⟨⟨a, b⟩, _, hab⟩
  · exact False.elim he
  · rcases he with rfl | rfl
    · simp [lineHeight]
    · simp only [lineHeight, Sum.elim_inr]
      field_simp [sub_ne_zero.mpr (hx hab).ne']
      ring

private theorem affine_height (x y : V → ℝ) (B t u s : ℝ) (e : Strand G) :
    lineHeight x y B e ((1 - s) * t + s * u) =
      (1 - s) * lineHeight x y B e t + s * lineHeight x y B e u := by
  cases e <;> simp only [lineHeight, Sum.elim_inl, Sum.elim_inr] <;> ring

private theorem interpolate {t u r : ℝ} (h : t < u) (hl : t ≤ r) (hr : r ≤ u) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ r = (1 - s) * t + s * u ∧
      (t < r → 0 < s) ∧ (r < u → s < 1) := by
  have hd := sub_pos.mpr h
  refine ⟨(r - t) / (u - t), div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith), ?_, fun hh => div_pos (sub_pos.mpr hh) hd,
    fun hh => (div_lt_one hd).mpr (by linarith)⟩
  field_simp
  ring

private theorem abs_height {x : V → ℝ} (hx : StrictMono x) {y : V → ℝ} {B : ℝ}
    (h : ∀ v, |y v| ≤ B) {lo hi v : V} {e : Strand G} (he : activeAt lo hi e v) :
    |lineHeight x y B e (x v)| ≤ B := by
  have hB := (abs_nonneg (y v)).trans (h v)
  rcases e with b | e
  · cases b <;> simp [lineHeight, abs_of_nonneg hB]
  obtain ⟨s, hs, hs', hxs, -⟩ := interpolate (hx e.2.2)
    (hx.monotone he.1) (hx.monotone he.2)
  rw [hxs, affine_height, height_at_end hx y B (e := .inr e) (Or.inl rfl),
    height_at_end hx y B (e := .inr e) (Or.inr rfl)]
  rw [abs_le]
  have ha := abs_le.mp (h e.1.1)
  have hb := abs_le.mp (h e.1.2)
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha.2),
    mul_nonneg hs (sub_nonneg.mpr hb.2), mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha.1),
    mul_nonneg hs (sub_nonneg.mpr hb.1)]

private theorem meet_strands (D : Drawing G) (hx : StrictMono D.x) {B : ℝ}
    (hB : ∀ v, |D.y v| < B) {lo hi v : V} {e f : Strand G}
    (he : activeAt lo hi e v) (hf : activeAt lo hi f v)
    (eq : lineHeight D.x D.y B e (D.x v) = lineHeight D.x D.y B f (D.x v)) :
    e = f ∨ endpoint e v ∧ endpoint f v := by
  classical
  have hb : 0 < B := (abs_nonneg _).trans_lt (hB v)
  have inside (a : {ij : V × V // G.Adj ij.1 ij.2 ∧ ij.1 < ij.2})
      (ha : activeAt lo hi (.inr a : Strand G) v) :
      |lineHeight D.x D.y B (.inr a : Strand G) (D.x v)| < B := by
    let C := max |D.y a.1.1| |D.y a.1.2|
    obtain ⟨s, hs, hu, hxs, -⟩ := interpolate (hx a.2.2)
      (hx.monotone ha.1) (hx.monotone ha.2)
    rw [hxs, affine_height, height_at_end hx D.y B (e := .inr a) (Or.inl rfl),
      height_at_end hx D.y B (e := .inr a) (Or.inr rfl)]
    apply lt_of_le_of_lt _ (max_lt (hB a.1.1) (hB a.1.2))
    calc
      _ ≤ |(1 - s) * D.y a.1.1| + |s * D.y a.1.2| := abs_add_le ..
      _ = (1 - s) * |D.y a.1.1| + s * |D.y a.1.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg hs]
      _ ≤ (1 - s) * C + s * C := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (le_max_right ..) hs)
      _ = C := by ring
  rcases e with b | e <;> rcases f with b' | f
  · cases b <;> cases b' <;> first | exact Or.inl rfl | exfalso; simp [lineHeight] at eq; linarith
  · have hh := inside f hf
    rw [← eq] at hh
    cases b <;> simp [lineHeight, abs_of_pos hb] at hh
  · have hh := inside e he
    rw [eq] at hh
    cases b' <;> simp [lineHeight, abs_of_pos hb] at hh
  · by_cases same : e = f
    · exact Or.inl (congrArg _ same)
    have hd : e.1.1 ≠ f.1.1 ∨ e.1.2 ≠ f.1.2 := by
      by_contra! hh
      exact same (Subtype.ext (Prod.ext hh.1 hh.2))
    obtain ⟨w, hw, hw', hX⟩ := D.height_eq_imp_shared e.2.1 f.2.1 (hx e.2.2)
      (hx f.2.2) hd (hx.monotone he.1) (hx.monotone he.2) (hx.monotone hf.1)
      (hx.monotone hf.2) eq
    obtain rfl := hx.injective hX
    exact Or.inr ⟨hw, hw'⟩

private theorem strand_order (D : Drawing G) (hx : StrictMono D.x) {B : ℝ}
    (hB : ∀ v, |D.y v| < B) {lo hi u v : V} {e f : Strand G}
    (heu : activeAt lo hi e u) (hfu : activeAt lo hi f u)
    (hev : activeAt lo hi e v) (hfv : activeAt lo hi f v)
    (hu : lineHeight D.x D.y B e (D.x u) < lineHeight D.x D.y B f (D.x u)) :
    lineHeight D.x D.y B e (D.x v) ≤ lineHeight D.x D.y B f (D.x v) := by
  by_contra! hv
  rcases e with b | e <;> rcases f with b' | f
  · exact (lt_asymm hu hv).elim
  · have top (w : V) (h : activeAt lo hi (.inr f : Strand G) w) :=
      abs_le.mp (abs_height hx (fun j => (hB j).le) h)
    cases b <;> simp only [lineHeight, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte] at hu hv
    · exact (not_lt_of_ge (top v hfv).1) hv
    · exact (not_lt_of_ge (top u hfu).2) hu
  · have top (w : V) (h : activeAt lo hi (.inr e : Strand G) w) :=
      abs_le.mp (abs_height hx (fun j => (hB j).le) h)
    cases b' <;> simp only [lineHeight, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte] at hu hv
    · exact (not_lt_of_ge (top u heu).1) hu
    · exact (not_lt_of_ge (top v hev).2) hv
  · change D.height _ _ _ < D.height _ _ _ at hu hv
    have diff : e.1.1 ≠ f.1.1 ∨ e.1.2 ≠ f.1.2 := by
      by_contra! hh
      rw [hh.1, hh.2] at hu
      exact lt_irrefl _ hu
    let g (t : ℝ) := D.height e.1.1 e.1.2 t - D.height f.1.1 f.1.2 t
    have cont : Continuous g := by unfold g Drawing.height; fun_prop
    have between : ∃ t, min (D.x u) (D.x v) < t ∧ t < max (D.x u) (D.x v) ∧ g t = 0 := by
      by_cases huv : D.x u ≤ D.x v
      · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc huv cont.continuousOn
          (show 0 ∈ Icc (g (D.x u)) (g (D.x v)) from ⟨(sub_neg.mpr hu).le, (sub_pos.mpr hv).le⟩)
        refine ⟨t, ?_, ?_, ht'⟩ <;> simp only [min_eq_left huv, max_eq_right huv]
        · exact lt_of_le_of_ne ht.1 (by rintro he; rw [← he] at ht'; exact (sub_neg.mpr hu).ne ht')
        · exact lt_of_le_of_ne ht.2 (by rintro he; rw [he] at ht'; exact (sub_pos.mpr hv).ne' ht')
      · have hvu := le_of_not_ge huv
        obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hvu cont.continuousOn
          (show 0 ∈ Icc (g (D.x u)) (g (D.x v)) from ⟨(sub_neg.mpr hu).le, (sub_pos.mpr hv).le⟩)
        refine ⟨t, ?_, ?_, ht'⟩ <;> simp only [min_eq_right hvu, max_eq_left hvu]
        · exact lt_of_le_of_ne ht.1 (by rintro he; rw [← he] at ht'; exact (sub_pos.mpr hv).ne' ht')
        · exact lt_of_le_of_ne ht.2 (by rintro he; rw [he] at ht'; exact (sub_neg.mpr hu).ne ht')
    obtain ⟨t, ht, ht', ht₀⟩ := between
    have h₁ := (le_min (hx.monotone heu.1) (hx.monotone hev.1)).trans_lt ht
    have h₂ := ht'.trans_le (max_le (hx.monotone heu.2) (hx.monotone hev.2))
    have h₃ := (le_min (hx.monotone hfu.1) (hx.monotone hfv.1)).trans_lt ht
    have h₄ := ht'.trans_le (max_le (hx.monotone hfu.2) (hx.monotone hfv.2))
    obtain ⟨w, hw, -, hw'⟩ := D.height_eq_imp_shared e.2.1 f.2.1 (hx e.2.2) (hx f.2.2)
      diff h₁.le h₂.le h₃.le h₄.le (sub_eq_zero.mp ht₀)
    rcases hw with rfl | rfl
    · exact h₁.ne hw'
    · exact h₂.ne' hw'


private theorem both_max {u v M t : ℝ} (hu : u ≤ M) (hv : v ≤ M)
    (ht : 0 < t) (ht' : t < 1) (he : (1 - t) * u + t * v = M) : u = M ∧ v = M := by
  have z : (1 - t) * (M - u) + t * (M - v) = 0 := by linarith only [he]
  have ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hu))
    (mul_nonneg ht.le (sub_nonneg.mpr hv))).mp z
  constructor
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (sub_pos.mpr ht').ne')).symm
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left ht.ne')).symm

private abbrev Sample (G : SimpleGraph V) := V × Strand G × Strand G

private noncomputable def ordinate (x y : V → ℝ) (B : ℝ) (v : V) (e : Strand G) :=
  lineHeight x y B e (x v)

private def gap (h : V → Strand G → ℝ) (s : Sample G) := h s.1 s.2.2 - h s.1 s.2.1

private def orderedSample (lo hi : V) (h : V → Strand G → ℝ) (s : Sample G) : Prop :=
  activeAt lo hi s.2.1 s.1 ∧ activeAt lo hi s.2.2 s.1 ∧ h s.1 s.2.1 ≤ h s.1 s.2.2

private def worst (ok : Sample G → Prop) (old new : V → Strand G → ℝ) (s : Sample G) : Prop :=
  ok s ∧ (∀ p, ok p → gap new s ≤ gap new p) ∧
    ∀ p, ok p → gap new s = gap new p → gap old p ≤ gap old s

private theorem exists_worst [Finite V] (ok : Sample G → Prop) (old new : V → Strand G → ℝ)
    (hne : ∃ p, ok p) : ∃ s, worst ok old new s := by
  classical
  let finVertices := Fintype.ofFinite V
  let S := Finset.univ.filter ok
  have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using hne
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image (gap new) hS
  let T := S.filter fun p => gap new m = gap new p
  have hT : m ∈ T := Finset.mem_filter.mpr ⟨hm, rfl⟩
  obtain ⟨s, hs, hmax⟩ := T.exists_max_image (gap old) ⟨m, hT⟩
  obtain ⟨hsS, he⟩ := Finset.mem_filter.mp hs
  refine ⟨s, (Finset.mem_filter.mp hsS).2, fun p hp => he ▸ hmin p (by simpa [S] using hp),
    fun p hp h => hmax p (Finset.mem_filter.mpr ⟨by simpa [S] using hp, he.trans h⟩)⟩

private theorem worst_of_equal {ok : Sample G → Prop} {old new : V → Strand G → ℝ}
    {s p : Sample G} (hs : worst ok old new s) (hp : ok p)
    (hn : gap new p = gap new s) (ho : gap old s ≤ gap old p) : worst ok old new p := by
  refine ⟨hp, fun q hq => hn ▸ hs.2.1 q hq, fun q hq h => ?_⟩
  exact (hs.2.2 q hq (hn.symm.trans h)).trans ho

-- Move an extremum of the two height differences to an end of the common horizontal interval.
private theorem endpoint_worst (D : Drawing G) (hx : StrictMono D.x)
    {B : ℝ} (hB : ∀ v, |D.y v| < B) (x y : V → ℝ) (hx' : StrictMono x)
    {lo hi : V} (hlo : ∀ v, lo ≤ v) (hhi : ∀ v, v ≤ hi)
    {s : Sample G} (hs : worst (orderedSample lo hi (ordinate D.x D.y B))
      (ordinate D.x D.y B) (ordinate x y B) s)
    (hpos : 0 < gap (ordinate D.x D.y B) s) (hneg : gap (ordinate x y B) s ≤ 0) :
    ∃ p : Sample G, worst (orderedSample lo hi (ordinate D.x D.y B))
      (ordinate D.x D.y B) (ordinate x y B) p ∧ 0 < gap (ordinate D.x D.y B) p ∧
      (endpoint p.2.1 p.1 ∨ endpoint p.2.2 p.1) := by
  obtain ⟨v, e, f⟩ := s
  let old := @ordinate V _ G D.x D.y B
  let new := @ordinate V _ G x y B
  let ok := orderedSample lo hi old
  let L := max (leftEnd lo e) (leftEnd lo f)
  let R := min (rightEnd hi e) (rightEnd hi f)
  have hLv : L ≤ v := max_le hs.1.1.1 hs.1.2.1.1
  have hvR : v ≤ R := le_min hs.1.1.2 hs.1.2.1.2
  have valid (j : V) (hl : L ≤ j) (hr : j ≤ R) : ok (j, e, f) := by
    have h₁ : activeAt lo hi e j := ⟨(le_max_left ..).trans hl, hr.trans (min_le_left ..)⟩
    have h₂ : activeAt lo hi f j := ⟨(le_max_right ..).trans hl, hr.trans (min_le_right ..)⟩
    exact ⟨h₁, h₂, strand_order D hx hB hs.1.1 hs.1.2.1 h₁ h₂ (sub_pos.mp hpos)⟩
  have atEnd (j : V) (he : j = L ∨ j = R) : endpoint e j ∨ endpoint f j := by
    rcases e with b | e <;> rcases f with b' | f
    · have h₁ : 0 < (if b' then B else -B) - (if b then B else -B) := hpos
      exact False.elim ((not_lt_of_ge hneg) h₁)
    · right
      rcases he with h | h
      · exact Or.inl (h.trans (max_eq_right (hlo _)))
      · exact Or.inr (h.trans (min_eq_right (hhi _)))
    · left
      rcases he with h | h
      · exact Or.inl (h.trans (max_eq_left (hlo _)))
      · exact Or.inr (h.trans (min_eq_left (hhi _)))
    · rcases he with h | h
      · rcases le_total e.1.1 f.1.1 with hh | hh
        · exact Or.inr (Or.inl (h.trans (max_eq_right hh)))
        · exact Or.inl (Or.inl (h.trans (max_eq_left hh)))
      · rcases le_total e.1.2 f.1.2 with hh | hh
        · exact Or.inl (Or.inr (h.trans (min_eq_left hh)))
        · exact Or.inr (Or.inr (h.trans (min_eq_right hh)))
  rcases hLv.eq_or_lt with he | hLv
  · exact ⟨(v, e, f), hs, hpos, atEnd _ (.inl he.symm)⟩
  rcases hvR.eq_or_lt with he | hvR
  · exact ⟨(v, e, f), hs, hpos, atEnd _ (.inr he)⟩
  have hL := valid L le_rfl (hLv.trans hvR).le
  have hR := valid R (hLv.trans hvR).le le_rfl
  have mix (X Y : V → ℝ) (hX : StrictMono X) :
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ gap (ordinate X Y B) (v, e, f) =
        (1 - t) * gap (ordinate X Y B) (L, e, f) + t * gap (ordinate X Y B) (R, e, f) := by
    obtain ⟨t, -, -, h, ht, ht'⟩ := interpolate (hX (hLv.trans hvR)) (hX hLv).le (hX hvR).le
    refine ⟨t, ht (hX hLv), ht' (hX hvR), ?_⟩
    simp only [gap, ordinate, h, affine_height]
    ring
  obtain ⟨t, ht, ht', h⟩ := mix x y hx'
  have heq := both_max (neg_le_neg (hs.2.1 (L, e, f) hL)) (neg_le_neg (hs.2.1 (R, e, f) hR))
    ht ht' (by linarith only [h])
  have nL := neg_inj.mp heq.1
  have nR := neg_inj.mp heq.2
  obtain ⟨u, hu, hu', ho⟩ := mix D.x D.y hx
  by_cases hle : gap old (v, e, f) ≤ gap old (L, e, f)
  · exact ⟨(L, e, f), worst_of_equal hs hL nL hle, hpos.trans_le hle, atEnd L (.inl rfl)⟩
  have hr : gap old (v, e, f) ≤ gap old (R, e, f) := by
    by_contra! hn
    have hl := lt_of_not_ge hle
    change gap old (v, e, f) = _ at ho
    nlinarith [mul_pos (sub_pos.mpr hu') (sub_pos.mpr hl), mul_pos hu (sub_pos.mpr hn)]
  exact ⟨(R, e, f), worst_of_equal hs hR nR hr, hpos.trans_le hr, atEnd R (.inr rfl)⟩


private theorem redraw [Finite V] (D : Drawing G) (hx : StrictMono D.x)
    (x : V → ℝ) (hx' : StrictMono x) (lo hi : V) (hlo : ∀ v, lo ≤ v) (hhi : ∀ v, v ≤ hi)
    (B : ℝ) (hB : ∀ v, |D.y v| < B) :
    ∃ y : V → ℝ, ∀ v (e f : Strand G), activeAt lo hi e v → activeAt lo hi f v →
      ordinate D.x D.y B v e < ordinate D.x D.y B v f →
      ordinate x y B v e < ordinate x y B v f := by
  classical
  let finVertices := Fintype.ofFinite V
  let old := @ordinate V _ G D.x D.y B
  let below (v : V) := Finset.univ.filter (fun e => activeAt lo hi e v ∧ old v e < D.y v)
  let above (v : V) := Finset.univ.filter (fun e => activeAt lo hi e v ∧ D.y v < old v e)
  have h₁ (v : V) : (below v).Nonempty := ⟨.inl false, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨hlo v, hhi v⟩, (abs_lt.mp (hB v)).1⟩⟩
  have h₂ (v : V) : (above v).Nonempty := ⟨.inl true, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨hlo v, hhi v⟩, (abs_lt.mp (hB v)).2⟩⟩
  choose low hmLow hLow using fun v => (below v).exists_max_image (old v) (h₁ v)
  choose up hmUp hUp using fun v => (above v).exists_min_image (old v) (h₂ v)
  have lowSpec (v : V) := (Finset.mem_filter.mp (hmLow v)).2
  have upSpec (v : V) := (Finset.mem_filter.mp (hmUp v)).2
  let step (y : V → ℝ) (v : V) := (ordinate x y B v (low v) + ordinate x y B v (up v)) / 2
  have cont (v : V) (e : Strand G) : Continuous (fun y => ordinate x y B v e) := by
    cases e <;> unfold ordinate lineHeight <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have sc : Continuous step := continuous_pi fun v => ((cont v _).add (cont v _)).div_const _
  let K : Set (V → ℝ) := Icc (fun _ => -B) (fun _ => B)
  have hb : 0 < B := (abs_nonneg _).trans_lt (hB lo)
  have maps : MapsTo step K K := by
    intro y hy
    have bound (v : V) := abs_le.mpr ⟨hy.1 v, hy.2 v⟩
    have h (v : V) : -B ≤ step y v ∧ step y v ≤ B := by
      have hl := abs_le.mp (abs_height hx' bound (lowSpec v).1)
      have hu := abs_le.mp (abs_height hx' bound (upSpec v).1)
      change -B ≤ (_ + _) / 2 ∧ (_ + _) / 2 ≤ B
      dsimp only [ordinate]
      constructor <;> linarith
    exact ⟨fun v => (h v).1, fun v => (h v).2⟩
  have cv : Convex ℝ K := by
    rw [show K = Set.univ.pi (fun _ : V => Icc (-B) B) by ext y; simp [K, Pi.le_def]]
    exact convex_pi fun _ _ => convex_Icc ..
  obtain ⟨y, -, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (K := K) isCompact_Icc cv ⟨0, fun _ => (neg_nonpos.mpr hb.le), fun _ => hb.le⟩
    sc.continuousOn maps
  let new := @ordinate V _ G x y B
  let ok := orderedSample lo hi old
  have midpoint (v : V) : new v (low v) + new v (up v) = 2 * y v := by
    have h : (_ + _) / 2 = y v := congrFun hfix v
    linarith
  refine ⟨y, fun v e f he hf hv => ?_⟩
  by_contra! hfail
  let q : Sample G := (v, e, f)
  have hq : ok q := ⟨he, hf, hv.le⟩
  obtain ⟨s, hs⟩ := exists_worst ok old new ⟨q, hq⟩
  have bad : gap new s ≤ 0 := (hs.2.1 q hq).trans (sub_nonpos.mpr hfail)
  have pos : 0 < gap old s := by
    by_contra! h
    obtain ⟨v', e', f'⟩ := s
    have eq := le_antisymm hs.1.2.2 (sub_nonpos.mp h)
    have same : new v' e' = new v' f' := by
      rcases meet_strands D hx hB hs.1.1 hs.1.2.1 eq with hef | ⟨h₁, h₂⟩
      · exact congrArg (new v') hef
      · exact (height_at_end hx' y B h₁).trans (height_at_end hx' y B h₂).symm
    have z : gap new (v', e', f') = 0 := sub_eq_zero.mpr same.symm
    have gq := hs.2.1 q hq
    have hh := hs.2.2 q hq (le_antisymm gq ((sub_nonpos.mpr hfail).trans_eq z.symm))
    exact (not_lt_of_ge h) ((sub_pos.mpr hv).trans_le hh)
  obtain ⟨⟨v', e', f'⟩, hw, hgap, hend⟩ := endpoint_worst D hx hB x y hx' hlo hhi hs pos bad
  have hl := lowSpec v'
  have hu := upSpec v'
  have mid := midpoint v'
  have orig : old v' e' < old v' f' := sub_pos.mp hgap
  rcases hend with hend | hend
  · have hOld : old v' e' = D.y v' := height_at_end hx D.y B hend
    have hNew : new v' e' = y v' := height_at_end hx' y B hend
    have htop := hUp v' f' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw.1.2.1, hOld ▸ orig⟩)
    have lOK : ok (v', low v', f') := ⟨hl.1, hw.1.2.1, hl.2.le.trans (hOld ▸ orig.le)⟩
    have uOK : ok (v', up v', f') := ⟨hu.1, hw.1.2.1, htop⟩
    have lmin := hw.2.1 _ lOK
    have umin := hw.2.1 _ uOK
    change new v' f' - new v' e' ≤ new v' f' - new v' (low v') at lmin
    change new v' f' - new v' e' ≤ new v' f' - new v' (up v') at umin
    have leq : gap new (v', e', f') = gap new (v', low v', f') := by
      change new v' f' - new v' e' = new v' f' - new v' (low v')
      linarith
    have larger := hw.2.2 _ lOK leq
    change old v' f' - old v' (low v') ≤ old v' f' - old v' e' at larger
    linarith [hl.2]
  · have hOld : old v' f' = D.y v' := height_at_end hx D.y B hend
    have hNew : new v' f' = y v' := height_at_end hx' y B hend
    have hbot := hLow v' e' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw.1.1, hOld ▸ orig⟩)
    have lOK : ok (v', e', low v') := ⟨hw.1.1, hl.1, hbot⟩
    have uOK : ok (v', e', up v') := ⟨hw.1.1, hu.1, (hOld ▸ orig.le).trans hu.2.le⟩
    have lmin := hw.2.1 _ lOK
    have umin := hw.2.1 _ uOK
    change new v' f' - new v' e' ≤ new v' (low v') - new v' e' at lmin
    change new v' f' - new v' e' ≤ new v' (up v') - new v' e' at umin
    have ueq : gap new (v', e', f') = gap new (v', e', up v') := by
      change new v' f' - new v' e' = new v' (up v') - new v' e'
      linarith
    have larger := hw.2.2 _ uOK ueq
    change old v' (up v') - old v' e' ≤ old v' f' - old v' e' at larger
    linarith [hu.2]


private def edgeStrand {a b : V} (hab : G.Adj a b) : Strand G :=
  .inr ⟨(min a b, max a b), by
    rcases (G.ne_of_adj hab).lt_or_gt with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using And.intro hab h
    · simpa [min_eq_right h.le, max_eq_left h.le] using And.intro hab.symm h⟩

private theorem end_edgeStrand {a b v : V} (hab : G.Adj a b) :
    endpoint (edgeStrand hab) v ↔ v = a ∨ v = b := by
  rcases le_total a b with h | h <;> simp [endpoint, edgeStrand, h, or_comm]

private theorem segment_level {a b : V} (hab : G.Adj a b) (x y : V → ℝ) (hx : StrictMono x)
    (B : ℝ) (t : Icc (0 : ℝ) 1) :
    let p := blend (x a, y a) (x b, y b) t
    x (min a b) ≤ p.1 ∧ p.1 ≤ x (max a b) ∧ lineHeight x y B (edgeStrand hab) p.1 = p.2 := by
  have h₁ := hx.monotone (min_le_left a b)
  have h₂ := hx.monotone (min_le_right a b)
  have h₃ := hx.monotone (le_max_left a b)
  have h₄ := hx.monotone (le_max_right a b)
  change _ ≤ (1 - t.val) * x a + t.val * x b ∧ _ ∧ _ = _
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h₁),
      mul_nonneg t.2.1 (sub_nonneg.mpr h₂)]
  · change (1 - t.val) * x a + t.val * x b ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr h₃),
      mul_nonneg t.2.1 (sub_nonneg.mpr h₄)]
  · change lineHeight x y B _ ((1 - t.val) * x a + t.val * x b) = (1 - t.val) * y a + t.val * y b
    rw [affine_height, height_at_end hx y B ((end_edgeStrand hab).mpr (.inl rfl)),
      height_at_end hx y B ((end_edgeStrand hab).mpr (.inr rfl))]

private theorem separated_redraw [Finite V] (D : Drawing G) (hx : StrictMono D.x)
    (x : V → ℝ) (hx' : StrictMono x) [Nonempty V] :
    ∃ y : V → ℝ, ∀ a b c d, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ t u, blend (x a, y a) (x b, y b) t ≠ blend (x c, y c) (x d, y d) u := by
  classical
  let finVertices := Fintype.ofFinite V
  let lo := (Finset.univ : Finset V).min' Finset.univ_nonempty
  let hi := (Finset.univ : Finset V).max' Finset.univ_nonempty
  have hlow (v : V) : lo ≤ v := Finset.min'_le _ _ (Finset.mem_univ v)
  have hhigh (v : V) : v ≤ hi := Finset.le_max' _ _ (Finset.mem_univ v)
  let B := (∑ j, |D.y j|) + 1
  have hB (v : V) : |D.y v| < B :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (D.y j)) (Finset.mem_univ v)).trans_lt
      (lt_add_one _)
  obtain ⟨y, hy⟩ := redraw D hx x hx' lo hi hlow hhigh B hB
  refine ⟨y, fun a b c d hab hcd hac had hbc hbd t u eq => ?_⟩
  let P := blend (x a, y a) (x b, y b) t
  let e := edgeStrand hab
  let f := edgeStrand hcd
  let L := max (min a b) (min c d)
  let R := min (max a b) (max c d)
  have ⟨h₁, h₂, h₃⟩ := segment_level hab x y hx' B t
  have ⟨h₄, h₅, h₆⟩ := segment_level hcd x y hx' B u
  rw [← eq] at h₄ h₅ h₆
  have left : x L ≤ P.1 := by rw [show x L = _ from hx'.monotone.map_max ..]; exact max_le h₁ h₄
  have right : P.1 ≤ x R := by rw [show x R = _ from hx'.monotone.map_min ..]; exact le_min h₂ h₅
  have hLR := hx'.le_iff_le.mp (left.trans right)
  have span (v : V) (hl : L ≤ v) (hr : v ≤ R) : activeAt lo hi e v ∧ activeAt lo hi f v :=
    ⟨⟨(le_max_left ..).trans hl, hr.trans (min_le_left ..)⟩,
      (le_max_right ..).trans hl, hr.trans (min_le_right ..)⟩
  have ne (v : V) (hl : L ≤ v) (hr : v ≤ R) :
      ordinate D.x D.y B v e ≠ ordinate D.x D.y B v f := by
    intro h
    rcases meet_strands D hx hB (span v hl hr).1 (span v hl hr).2 h with hef | ⟨ha, hc⟩
    · have hEnd : endpoint f a := hef ▸ (end_edgeStrand hab).mpr (Or.inl rfl)
      exact ((end_edgeStrand hcd).mp hEnd).elim hac had
    · rcases (end_edgeStrand hab).mp ha with rfl | rfl
      · exact ((end_edgeStrand hcd).mp hc).elim hac had
      · exact ((end_edgeStrand hcd).mp hc).elim hbc hbd
  have hl := span L le_rfl hLR
  have hr := span R hLR le_rfl
  have compare (a b : Strand G) (ha : activeAt lo hi a L) (hb : activeAt lo hi b L)
      (ha' : activeAt lo hi a R) (hb' : activeAt lo hi b R)
      (hl : ordinate D.x D.y B L a < ordinate D.x D.y B L b)
      (hne : ordinate D.x D.y B R a ≠ ordinate D.x D.y B R b) :
      lineHeight x y B a P.1 < lineHeight x y B b P.1 := by
    have gL := hy _ _ _ ha hb hl
    have gR := hy _ _ _ ha' hb' ((strand_order D hx hB ha hb ha' hb' hl).lt_of_ne hne)
    rcases hLR.eq_or_lt with hh | hh
    · have hp : P.1 = x L := le_antisymm (right.trans_eq (congrArg x hh.symm)) left
      simpa only [hp, ordinate] using gL
    obtain ⟨s, hs, hs', hsx, -⟩ := interpolate (hx' hh) left right
    rw [hsx, affine_height, affine_height]
    change lineHeight x y B a (x L) < lineHeight x y B b (x L) at gL
    change lineHeight x y B a (x R) < lineHeight x y B b (x R) at gR
    rcases eq_or_lt_of_le hs with h | h
    · simpa [← h] using gL
    · nlinarith [mul_pos h (sub_pos.mpr gR), mul_nonneg (sub_nonneg.mpr hs') (sub_pos.mpr gL).le]
  have heq : lineHeight x y B e P.1 = lineHeight x y B f P.1 := h₃.trans h₆.symm
  rcases (ne L le_rfl hLR).lt_or_gt with h | h
  · exact (compare e f hl.1 hl.2 hr.1 hr.2 h (ne R hLR le_rfl)).ne heq
  · exact (compare f e hl.2 hl.1 hr.2 hr.1 h (ne R hLR le_rfl).symm).ne heq.symm

end Sweep

private theorem planar_at_levels {i : HamiltonianCycleUndirectedInstance} (hn : 0 < i.1)
    (hp : (Graph i).IsPlanar) :
    ∃ (l : Fin i.1 → Fin i.1) (y : Fin i.1 → ℝ), Function.Injective l ∧
      Separated (Graph i) (atLevels (fun v => (l v).val) y) := by
  classical
  let finNonempty : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  obtain ⟨D⟩ := MetaMathlibExt.FiveColor.drawing_of_planar hp
  let S := Finset.univ.image D.x
  have hS : S.card = i.1 := by simp [S, Finset.card_image_of_injective _ D.xinj]
  let index (v : Fin i.1) : S := ⟨D.x v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  let l (v : Fin i.1) := (S.orderIsoOfFin hS).symm (index v)
  have hli : Function.Injective l := (S.orderIsoOfFin hS).symm.injective.comp
    (fun a b h => D.xinj (congrArg Subtype.val h))
  have hlt (a b : Fin i.1) (h : D.x a < D.x b) : (l a).val < (l b).val :=
    (S.orderIsoOfFin hS).symm.strictMono (show index a < index b from h)
  let vertexOrder := LinearOrder.lift' D.x D.xinj
  obtain ⟨y, hy⟩ := @separated_redraw (Fin i.1) vertexOrder (Graph i) _ D
    (fun _ _ h => h) (fun v => ((l v).val : ℝ))
    (fun a b h => Nat.cast_lt.mpr (hlt a b h)) _
  exact ⟨l, y, hli, hy⟩

/-- **HAMILTONIAN CIRCUIT on planar `k`-regular graphs belongs to NP for `k = 4` and `k = 5`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitPlanarRegular_mem_NP (k : ℕ) (_hk : k = 4 ∨ k = 5) :
    hamiltonianCircuitPlanarRegularDec k ∈ Cslib.Complexity.NP := by
  let X := Polynomial.X (R := ℕ)
  let T := X * (X * X)
  let q := X + (2 * ((X + T + 1) * (3 * X + 1)) + 1) * T
  apply hamiltonianCircuitPlanarRegular_mem_NP_of_bounded_drawing k (by omega) q
  intro i hw _
  obtain ⟨l, y, hl, hy⟩ := planar_at_levels hw.1.1 hw.2.1
  obtain ⟨ps, hd, hb⟩ := bounded_at_levels l hl y hy
  refine ⟨ps, hd, fun c hc => ?_⟩
  simpa [q, X, T, pointSize, heightBits, Polynomial.eval_add, Polynomial.eval_mul] using hb c hc

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular
