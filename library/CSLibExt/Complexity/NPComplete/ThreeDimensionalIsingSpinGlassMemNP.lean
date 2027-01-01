/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlassDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# 3D Ising spin glass ground state belongs to NP

The box dimensions are binary. Rather than enumerate the box, copy just the endpoint frames
of positive spins from the coupling list. The verifier compares decoded coordinates, so a site
has a single spin even if it occurs under different binary encodings. Unlisted sites get the
negative spin. Only the endpoints contribute to the energy.

The same seeded sum over frames counts occurrences of an unordered edge and computes the two
sides of the energy comparison. Opposite spins interchange the two parts of a coupling.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlass

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open UndirectedFlowWithLowerBounds (total polyTotal total_decode)
open MaximumWeightConnectedSubgraph (frames_of_decode)

private abbrev Bits := List Bool
private abbrev Input := ThreeDimensionalIsingSpinGlassInstance
private abbrev Edge := Site × Site × ℕ × ℕ

private def site (b : Bits) : Site :=
  ((decodeNat (firstFrame (firstFrame b)), decodeNat (afterFrame (firstFrame b))),
    decodeNat (afterFrame b))

private def edge (b : Bits) : Edge :=
  let j := afterFrame (afterFrame b)
  (site (firstFrame b), site (firstFrame (afterFrame b)),
    decodeNat (firstFrame j), decodeNat (afterFrame j))

private theorem site_eq {b : Bits} {v : Site} (h : bitDecode b = some v) : site b = v := by
  obtain ⟨hp, hz⟩ := decode_pair_fields h
  obtain ⟨hx, hy⟩ := decode_pair_fields hp
  exact Prod.ext (Prod.ext (Option.some.inj hx) (Option.some.inj hy)) (Option.some.inj hz)

private theorem edge_eq {b : Bits} {e : Edge} (h : bitDecode b = some e) : edge b = e := by
  obtain ⟨hu, ht⟩ := decode_pair_fields h
  obtain ⟨hv, hj⟩ := decode_pair_fields ht
  obtain ⟨hp, hn⟩ := decode_pair_fields hj
  exact Prod.ext (site_eq hu) (Prod.ext (site_eq hv)
    (Prod.ext (Option.some.inj hp) (Option.some.inj hn)))

/-! ### Sparse assignments -/

private def assignment (w : Bits) (v : Site) : Bool :=
  match undelimitBlocks w with
  | some bs => bs.any fun b => decide (v = site b)
  | none => false

private def endpoints (bs : List Bits) :=
  bs.flatMap fun b => [firstFrame b, firstFrame (afterFrame b)]

private theorem endpoints_length (bs : List Bits) :
    ((endpoints bs).map delimit).flatten.length ≤ 2 * (bs.map delimit).flatten.length := by
  induction bs with
  | nil => simp [endpoints]
  | cons b bs ih =>
    have := length_frames b
    have := length_frames (afterFrame b)
    change ((firstFrame b :: firstFrame (afterFrame b) :: endpoints bs).map
      delimit).flatten.length ≤ _
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    omega

private theorem short_assignment {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (s : Site → Bool) : ∃ w : Bits, w.length ≤ x.length ∧ energy i (assignment w) = energy i s := by
  have he := (decode_pair_fields (decode_pair_fields hx).2).1
  obtain ⟨bs, hb, hr⟩ := frames_of_decode he
  have hm : bs.map edge = i.2.1 := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact hr.imp fun _ _ h => edge_eq h
  let positives := (endpoints bs).filter fun b => s (site b)
  let w := (positives.map delimit).flatten
  have agree (b : Bits) (h : b ∈ endpoints bs) : assignment w (site b) = s (site b) := by
    rw [Bool.eq_iff_iff]
    simp only [assignment, w, undelimitBlocks_flatten_delimit, positives, List.any_eq_true,
      List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨_, ⟨_, hs⟩, eq⟩ => eq.symm ▸ hs, fun hs => ⟨b, ⟨h, hs⟩, rfl⟩⟩
  refine ⟨w, ?_, ?_⟩
  · have sub : positives.Sublist (endpoints bs) := List.filter_sublist
    refine (sub.map delimit).flatten.length_le.trans ((endpoints_length bs).trans ?_)
    rw [← hb]
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    omega
  · unfold energy
    congr 2
    refine List.map_congr_left fun e he => ?_
    rw [← hm] at he
    obtain ⟨b, h, rfl⟩ := List.mem_map.mp he
    have hu : firstFrame b ∈ endpoints bs := List.mem_flatMap.mpr ⟨b, h, by simp⟩
    have hv : firstFrame (afterFrame b) ∈ endpoints bs :=
      List.mem_flatMap.mpr ⟨b, h, by simp⟩
    simp only [edge, agree _ hu, agree _ hv]

/-! ### Checking the box and the unordered edges -/

private def key (e : Edge) := s(e.1, e.2.1)

private def uniqueEdge (xs b : Bits) : Bool :=
  decide (decodeNat (total (fun p q => if key (edge q) = key (edge p) then [true] else [])
    b xs []) = 1)

private theorem distinct_iff {xs : Bits} {es : List Edge} (h : bitDecode xs = some es) :
    allF uniqueEdge xs xs = true ↔ (es.map key).Nodup := by
  rw [allF_decode (Q := fun e => decide ((es.map key).count (key e) = 1)) h ?_]
  · simp only [List.all_eq_true, decide_eq_true_eq, List.nodup_iff_count_eq_one,
      List.forall_mem_map]
  intro p e hp
  let f (k : Sym2 Site) : ℕ := if k = key e then 1 else 0
  have hc : ((es.map key).map f).sum = (es.map key).count (key e) := by
    rw [List.sum_map_eq_nsmul_single (key e) f (fun k hk _ => by simp [f, hk])]
    simp [f]
  rw [← hc, List.map_map, uniqueEdge, total_decode h (f := f ∘ key) ?_]
  · simp only [show decodeNat [] = 0 from rfl, Nat.zero_add]
  intro q a hq
  simp only [edge_eq hq, edge_eq hp, Function.comp_apply, f]
  split <;> rfl

private def inside (d p : Bits) :=
  decide ((site p).1.1 < decodeNat (firstFrame d) ∧
    (site p).1.2 < decodeNat (firstFrame (afterFrame d)) ∧
    (site p).2 < decodeNat (afterFrame (afterFrame d)))

private def step (a b : ℕ) := decide (a + 1 = b ∨ b + 1 = a)

private def adjacent (u v : Site) :=
  ((step u.1.1 v.1.1 && decide (u.1.2 = v.1.2) || step u.1.2 v.1.2 && decide (u.1.1 = v.1.1)) &&
    decide (u.2 = v.2)) || (step u.2 v.2 && decide (u.1 = v.1))

private def small (p n : ℕ) := !decide (p + 1 < n) && !decide (n + 1 < p)

private def legal (d b : Bits) :=
  inside d (firstFrame b) && inside d (firstFrame (afterFrame b)) &&
    adjacent (edge b).1 (edge b).2.1 && small (edge b).2.2.1 (edge b).2.2.2

private theorem legal_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    (let xs := firstFrame (afterFrame x)
     allF legal (firstFrame x) xs && allF uniqueEdge xs xs) = true ↔ WellFormed i := by
  classical
  obtain ⟨hd, ht⟩ := decode_pair_fields hx
  obtain ⟨ha, hbc⟩ := decode_pair_fields hd
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  have he := (decode_pair_fields ht).1
  rw [Bool.and_eq_true, distinct_iff he, WellFormed]
  refine and_congr ?_ Iff.rfl
  rw [allF_decode (Q := fun e => decide (InBox i.1 e.1 ∧ InBox i.1 e.2.1 ∧
    lattice.Adj e.1 e.2.1 ∧ -1 ≤ intOf e.2.2 ∧ intOf e.2.2 ≤ 1)) he ?_]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  intro p e hp
  have hsmall (j : ℕ × ℕ) : small j.1 j.2 = true ↔ -1 ≤ intOf j ∧ intOf j ≤ 1 := by
    simp only [small, intOf, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have hin (p : Bits) : inside (firstFrame x) p = true ↔ InBox i.1 (site p) := by
    simp only [inside, decide_eq_true_eq, InBox, Option.some.inj ha,
      Option.some.inj hb, Option.some.inj hc]
  rw [Bool.eq_iff_iff]
  simp only [legal, Bool.and_eq_true, hin, show site (firstFrame p) = e.1 from
    congrArg Prod.fst (edge_eq hp), show site (firstFrame (afterFrame p)) = e.2.1 from
    congrArg (fun a : Edge => a.2.1) (edge_eq hp), edge_eq hp, hsmall, adjacent, step,
    Bool.or_eq_true, decide_eq_true_eq, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
    Nat.covBy_iff_add_one_eq, and_assoc]

/-! ### Signed energy by two natural sums -/

private def part (pos : Bool) (s : Site → Bool) (e : Edge) : ℕ :=
  if (s e.1 == s e.2.1) == pos then e.2.2.1 else e.2.2.2

private def summand (pos : Bool) (w b : Bits) :=
  let j := afterFrame (afterFrame b)
  if (assignment w (edge b).1 == assignment w (edge b).2.1) == pos then
    firstFrame j else afterFrame j

private theorem total_eq (pos : Bool) (w seed : Bits) {xs : Bits} {es : List Edge}
    (h : bitDecode xs = some es) :
    decodeNat (total (summand pos) w xs seed) =
      decodeNat seed + (es.map (part pos (assignment w))).sum := by
  refine total_decode h fun b e hb => ?_
  rw [← edge_eq hb]
  unfold summand part
  split <;> rfl

private theorem split_sum (s : Site → Bool) (es : List Edge) :
    (es.map fun e => intOf e.2.2 * spin (s e.1) * spin (s e.2.1)).sum =
      ((es.map (part true s)).sum : ℤ) - (es.map (part false s)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
    cases ha : s e.1 <;> cases hb : s e.2.1 <;> simp [spin, part, ha, hb, intOf] <;> omega

private def lowEnergy (xs k w : Bits) :=
  !decide (decodeNat (total (summand true) w xs (firstFrame k)) <
    decodeNat (total (summand false) w xs (afterFrame k)))

private def verify (z : Bits × Bits) :=
  let xs := firstFrame (afterFrame z.1)
  (bitDecode (α := Input) z.1).isSome &&
    (allF legal (firstFrame z.1) xs && allF uniqueEdge xs xs) &&
      lowEnergy xs (afterFrame (afterFrame z.1)) z.2

private theorem verify_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) (w : Bits) :
    verify (x, w) = true ↔ WellFormed i ∧ energy i (assignment w) ≤ intOf i.2.2 := by
  obtain ⟨he, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
  obtain ⟨hp, hn⟩ := decode_pair_fields hk
  simp only [verify, hx, Option.isSome_some, Bool.true_and]
  rw [Bool.and_eq_true, legal_iff hx]
  refine and_congr Iff.rfl ?_
  rw [lowEnergy, Bool.not_eq_true', decide_eq_false_iff_not, total_eq _ _ _ he,
    total_eq _ _ _ he, Option.some.inj hp, Option.some.inj hn, energy, split_sum, intOf]
  have cmp (a b p n : ℕ) : ¬ a + p < b + n ↔ -((p : ℤ) - n) ≤ (a : ℤ) - b := by omega
  exact cmp _ _ _ _

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polySiteEq {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide (site (u s) = site (v s)) := by
  simp only [site, Prod.mk.injEq, Bool.decide_and]
  have ha := hu.comp polyFirstFrame
  have hb := hv.comp polyFirstFrame
  exact combine Bool.and (combine Bool.and
    (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)))
    (polyNatEq (hu.comp polyAfterFrame) (hv.comp polyAfterFrame))

private theorem polyAssignment {w u : Bits → Bits} (hw : IsPolyTime w) (hu : IsPolyTime u) :
    IsPolyTime fun s => assignment (w s) (site (u s)) := by
  have h := polyAnyF (P := fun a b => decide (site a = site b))
    (polySiteEq polyFirstFrame polyAfterFrame) hu hw
  convert h using 1
  funext s
  unfold assignment anyF
  cases undelimitBlocks (w s) <;> rfl

private theorem polyKeyEq : IsPolyTime fun s =>
    decide (key (edge (afterFrame s)) = key (edge (firstFrame s))) := by
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyFirstFrame.comp (polyAfterFrame.comp polyFirstFrame)
  convert combine Bool.or (combine Bool.and (polySiteEq hu ha) (polySiteEq hv hb))
    (combine Bool.and (polySiteEq hu hb) (polySiteEq hv ha)) using 1
  funext s
  rw [Bool.eq_iff_iff]
  simp only [key, edge, Sym2.eq_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Function.comp_apply]

private theorem polyUnique : IsPolyTime fun s => uniqueEdge (firstFrame s) (afterFrame s) := by
  unfold uniqueEdge
  change IsPolyTime fun s => decide (_ = decodeNat [true])
  refine polyNatEq (polyTotal ?_ ?_ polyAfterFrame polyFirstFrame (polyConst []))
    (polyConst [true])
  · simpa only [decide_eq_true_eq] using polyIte polyKeyEq (polyConst [true]) (polyConst [])
  intro c b
  split <;> simp

private theorem polyInside {d p : Bits → Bits} (hd : IsPolyTime d) (hp : IsPolyTime p) :
    IsPolyTime fun s => inside (d s) (p s) := by
  have h := hp.comp polyFirstFrame
  have hbc := hd.comp polyAfterFrame
  simp only [inside, Bool.decide_and]
  exact combine Bool.and (polyNatLt (h.comp polyFirstFrame) (hd.comp polyFirstFrame))
    (combine Bool.and (polyNatLt (h.comp polyAfterFrame) (hbc.comp polyFirstFrame))
      (polyNatLt (hp.comp polyAfterFrame) (hbc.comp polyAfterFrame)))

private theorem polyStep {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => step (decodeNat (a s)) (decodeNat (b s)) := by
  simp only [step, Bool.decide_or]
  exact combine Bool.or (MaximumWeightConnectedSubgraph.polyNatAdd ha (polyConst [true]) hb)
    (MaximumWeightConnectedSubgraph.polyNatAdd hb (polyConst [true]) ha)

private theorem polyAdjacent {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => adjacent (site (u s)) (site (v s)) := by
  have ha := hu.comp polyFirstFrame
  have hb := hv.comp polyFirstFrame
  have hx := ha.comp polyFirstFrame
  have hy := ha.comp polyAfterFrame
  have hz := hu.comp polyAfterFrame
  have hx' := hb.comp polyFirstFrame
  have hy' := hb.comp polyAfterFrame
  have hz' := hv.comp polyAfterFrame
  simp only [adjacent, site, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.or (combine Bool.and (combine Bool.or
    (combine Bool.and (polyStep hx hx') (polyNatEq hy hy'))
    (combine Bool.and (polyStep hy hy') (polyNatEq hx hx'))) (polyNatEq hz hz'))
    (combine Bool.and (polyStep hz hz') (combine Bool.and (polyNatEq hx hx') (polyNatEq hy hy')))

private theorem polySmall {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => small (decodeNat (a s)) (decodeNat (b s)) := by
  have h := combine Bool.and (polyNotB (polyNatLt (polyEncodeAdd ha (polyConst [true])) hb))
    (polyNotB (polyNatLt (polyEncodeAdd hb (polyConst [true])) ha))
  simpa only [small, decode_encodeNat, show decodeNat [true] = 1 from rfl] using h

private theorem polyLegal : IsPolyTime fun s => legal (firstFrame s) (afterFrame s) := by
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have hj := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyInside polyFirstFrame hu) (polyInside polyFirstFrame hv)) (polyAdjacent hu hv))
    (polySmall (hj.comp polyFirstFrame) (hj.comp polyAfterFrame))

private theorem polySum (pos : Bool) {w xs seed : Bits → Bits} (hw : IsPolyTime w)
    (hx : IsPolyTime xs) (hs : IsPolyTime seed) :
    IsPolyTime fun s => total (summand pos) (w s) (xs s) (seed s) := by
  refine polyTotal ?_ ?_ hw hx hs
  · have hu := polyAssignment polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
    have hv := polyAssignment polyFirstFrame
      (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
    have hj := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
    exact polyIte (combine (fun a b => (a == b) == pos) hu hv)
      (hj.comp polyFirstFrame) (hj.comp polyAfterFrame)
  intro c b
  have := length_afterFrame_le b
  have := length_afterFrame_le (afterFrame b)
  have := length_frames (afterFrame (afterFrame b))
  simp only [summand]
  split <;> omega

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have he := hx.comp (polyAfterFrame.comp polyFirstFrame)
  have hk := hx.comp (polyAfterFrame.comp polyAfterFrame)
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hv := polyDecodable_prod hp hn
  have hi : PolyDecodable Input := polyDecodable_prod (polyDecodable_prod hn hp)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hv (polyDecodable_prod hv hp))) hp)
  have hvld := combine Bool.and (polyAllF (P := legal) polyLegal (hx.comp polyFirstFrame) he)
    (polyAllF (P := uniqueEdge) polyUnique he he)
  have hle := polyNotB (polyNatLt (polySum true hw he (hk.comp polyFirstFrame))
    (polySum false hw he (hk.comp polyAfterFrame)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) hvld) hle) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, lowEnergy]

/-- **3D ISING SPIN GLASS GROUND STATE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDimensionalIsingSpinGlass_mem_NP :
    threeDimensionalIsingSpinGlassDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [threeDimensionalIsingSpinGlassDec, hx, verify]
  | some i =>
    simp only [threeDimensionalIsingSpinGlassDec, hx, decide_eq_true_eq, verify_iff hx,
      Polynomial.eval_X]
    constructor
    · rintro ⟨hi, s, hs⟩
      obtain ⟨w, hw, he⟩ := short_assignment hx s
      exact ⟨w, hw, hi, he.symm ▸ hs⟩
    · rintro ⟨w, -, hi, h⟩
      exact ⟨hi, assignment w, h⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlass
