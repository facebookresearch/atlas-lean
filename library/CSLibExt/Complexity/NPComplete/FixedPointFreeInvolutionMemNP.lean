/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FixedPointFreeInvolutionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.NumberTheory.DivisorCountParity
import Mathlib.Tactic.Linarith

/-!
# FIXED-POINT-FREE AUTOMORPHISM OF ORDER 2 belongs to NP

The binary vertex count can be exponentially larger than the input. A certificate lists
swaps covering the edge endpoints, not a permutation of all vertices. Each listed edge must
map to a listed edge in one of the two orientations. The vertices left over are isolated:
when the vertex count is even they can be paired by reversing a finite enumeration. The count
must also be positive, since the permutation on no vertices has order one.

The verifier checks well-formedness with the GRAPH COLORING verifier, using each vertex's own
index as its colour. It compares the values of binary fields, not their raw representations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedPointFreeInvolution

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Pairs := List (ℕ × ℕ)

/-- A partial matching, recorded in both directions, that sends every edge to an edge.
Repeated records cause no ambiguity because each argument has a unique image. -/
private def Valid (E P : Pairs) : Prop :=
  (∀ p ∈ P, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ P ∧ ∀ q ∈ P, p.1 = q.1 → p.2 = q.2) ∧
  ∀ e ∈ E, ∃ d ∈ E, ((e.1, d.1) ∈ P ∧ (e.2, d.2) ∈ P) ∨
    ((e.1, d.2) ∈ P ∧ (e.2, d.1) ∈ P)

/-- Extend a partial matching on an even number of vertices by pairing the complement. -/
private theorem extendMatching {n : ℕ} (hn : Even n) (R : Fin n → Fin n → Prop)
    (hs : ∀ x y, R x y → R y x) (hne : ∀ x y, R x y → x ≠ y)
    (hu : ∀ x y z, R x y → R x z → y = z) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧ (∀ x, f x ≠ x) ∧ ∀ x y, R x y → f x = y := by
  classical
  let D (x) := ∃ y, R x y
  let g (x : Subtype D) : Subtype D := ⟨x.property.choose, x, hs _ _ x.property.choose_spec⟩
  have hg (x : Subtype D) : R x (g x) := x.property.choose_spec
  have hgg (x : Subtype D) : g (g x) = x :=
    Subtype.ext (hu _ _ _ (hg (g x)) (hs _ _ (hg x)))
  have hd : Even (Fintype.card (Subtype D)) := by
    rw [← Finset.card_univ]
    exact Finset.even_card_of_involution (f := g) (fun _ _ => Finset.mem_univ _)
      (fun x _ => hgg x) (fun x _ h => hne _ _ (hg x) (congrArg Subtype.val h.symm))
  let C := {x // ¬ D x}
  have hc : Even (Fintype.card C) := by
    rw [Fintype.card_subtype_compl D, Fintype.card_fin]
    exact hn.tsub hd
  let e := Fintype.equivFin C
  let r (x : C) := e.symm (e x).rev
  have hrr (x : C) : r (r x) = x := by simp [r]
  have hr (x : C) : r x ≠ x := by
    intro h
    have hval := congrArg Fin.val (e.symm_apply_eq.mp h)
    rw [Fin.val_rev] at hval
    rw [Nat.even_iff] at hc
    omega
  let f (x : Fin n) := if h : D x then (g ⟨x, h⟩).val else (r ⟨x, h⟩).val
  have fd (x : Subtype D) : f x = (g x).val := dite_eq_left x.property
  have fc (x : C) : f x = (r x).val := dite_eq_right x.property
  refine ⟨f, fun x => ?_, fun x => ?_, fun x y h => ?_⟩
  · by_cases h : D x
    · rw [fd ⟨x, h⟩, fd, hgg]
    · rw [fc ⟨x, h⟩, fc, hrr]
  · by_cases h : D x
    · rw [fd ⟨x, h⟩]
      exact (hne _ _ (hg ⟨x, h⟩)).symm
    · rw [fc ⟨x, h⟩]
      exact fun he => hr ⟨x, h⟩ (Subtype.ext he)
  · rw [fd ⟨x, y, h⟩]
    exact hu _ _ _ (hg ⟨x, y, h⟩) h

private theorem soundMatching {n : ℕ} {E P : Pairs} (hw : WellFormed (n, E))
    (hp : 0 < n) (hn : Even n) (hv : Valid E P) : FixedPointFreeInvolutionFeasible (n, E) := by
  let R (x y : Fin n) := (x.val, y.val) ∈ P
  obtain ⟨f, hi, hf, he⟩ := extendMatching hn R (fun _ _ h => (hv.1 _ h).2.1)
    (fun _ _ h hxy => (hv.1 _ h).1 (congrArg Fin.val hxy))
    (fun _ _ _ h k => Fin.ext ((hv.1 _ h).2.2 _ k rfl))
  have mapped (x y : Fin n) (h : (x.val, y.val) ∈ E) :
      ((f x).val, (f y).val) ∈ E ∨ ((f y).val, (f x).val) ∈ E := by
    obtain ⟨d, hd, hor⟩ := hv.2 _ h
    obtain ⟨ha, hb, -⟩ := hw.2 _ hd
    rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [he x ⟨d.1, ha⟩ h₁, he y ⟨d.2, hb⟩ h₂]
      exact Or.inl hd
    · rw [he x ⟨d.2, hb⟩ h₁, he y ⟨d.1, ha⟩ h₂]
      exact Or.inr hd
  have adj (x y : Fin n) (h : (Graph (n, E)).Adj x y) : (Graph (n, E)).Adj (f x) (f y) :=
    ⟨hi.injective.ne h.1, h.2.elim (mapped x y) fun k => (mapped y x k).symm⟩
  let σ : Graph (n, E) ≃g Graph (n, E) :=
    { toEquiv := hi.toPerm f
      map_rel_iff' := fun {x y} => ⟨fun h => by simpa only [hi x, hi y] using adj (f x) (f y) h,
        adj x y⟩ }
  refine ⟨σ, orderOf_eq_prime ?_ ?_, hf⟩
  · rw [pow_two]
    exact RelIso.ext hi
  · exact fun h => hf ⟨0, hp⟩ (DFunLike.congr_fun h ⟨0, hp⟩)

/-- Four records per edge suffice: each endpoint and its partner, in both directions. -/
private theorem shortMatching {n : ℕ} {E : Pairs} (hw : WellFormed (n, E))
    (hf : FixedPointFreeInvolutionFeasible (n, E)) :
    0 < n ∧ Even n ∧ ∃ P : Pairs, Valid E P ∧ P.length = 4 * E.length ∧
      ∀ p ∈ P, p.1 < n ∧ p.2 < n := by
  obtain ⟨σ, hσ, hm⟩ := hf
  obtain ⟨hsq, hne⟩ := orderOf_eq_prime_iff.mp hσ
  rw [pow_two] at hsq
  have hi (x : Fin n) : σ (σ x) = x := DFunLike.congr_fun hsq x
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    exact hne (RelIso.ext fun x => by have := x.isLt; change x.val < n at this; omega)
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.even_card_of_involution (s := Finset.univ) (f := fun x : Fin n => σ x)
        (fun _ _ => Finset.mem_univ _) (fun x _ => hi x) (fun x _ => hm x)
  let t (a : ℕ) := if h : a < n then (σ ⟨a, h⟩).val else a
  have ht (x : Fin n) : t x.val = (σ x).val := dite_eq_left x.isLt
  let V := E.map Prod.fst ++ E.map Prod.snd
  let L := V.map (fun a => (a, t a))
  let P := L ++ L.map Prod.swap
  have hl (p : ℕ × ℕ) (h : p ∈ L) : ∃ x : Fin n, p = (x.val, (σ x).val) := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have hlt : a < n := by
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 e he).1
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        exact (hw.2 e he).2.1
    exact ⟨⟨a, hlt⟩, Prod.ext rfl (ht ⟨a, hlt⟩)⟩
  have hp (p : ℕ × ℕ) (h : p ∈ P) : ∃ x : Fin n, p = (x.val, (σ x).val) ∧ p.swap ∈ P := by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx⟩ := hl p h
      exact ⟨x, hx, List.mem_append.mpr (Or.inr (List.mem_map_of_mem h))⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨x, rfl⟩ := hl q hq
      exact ⟨σ x, by rw [hi]; rfl, List.mem_append.mpr (Or.inl hq)⟩
  refine ⟨P, ⟨?_, ?_⟩, by simp [P, L, V]; omega, ?_⟩
  · intro p h
    obtain ⟨x, rfl, hs⟩ := hp p h
    refine ⟨fun eq => hm x (Fin.ext eq.symm), hs, fun q hq eq => ?_⟩
    obtain ⟨y, rfl, -⟩ := hp q hq
    exact congrArg (fun a => (σ a).val) (Fin.ext eq)
  · intro e he
    obtain ⟨ha, hb, hab, -⟩ := hw.2 e he
    let x : Fin n := ⟨e.1, ha⟩
    let y : Fin n := ⟨e.2, hb⟩
    have adj : (Graph (n, E)).Adj x y := ⟨fun eq => hab (congrArg Fin.val eq), Or.inl he⟩
    have mem (z : Fin n) (hz : z.val ∈ V) : (z.val, (σ z).val) ∈ P := by
      rw [← ht z]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hz))
    have hx := mem x (List.mem_append.mpr (Or.inl (List.mem_map_of_mem he)))
    have hy := mem y (List.mem_append.mpr (Or.inr (List.mem_map_of_mem he)))
    rcases (σ.map_adj_iff.mpr adj).2 with h | h
    · exact ⟨_, h, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨_, h, Or.inr ⟨hx, hy⟩⟩
  · intro p h
    obtain ⟨x, rfl, -⟩ := hp p h
    exact ⟨x.isLt, (σ x).isLt⟩

/-! ### Checking raw frames -/

private def containsPair (w a b : List Bool) : Bool :=
  anyF (fun k p => decide (decodeNat (firstFrame k) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame k) = decodeNat (afterFrame p))) (delimit a ++ b) w

private def recordOK (w p : List Bool) : Bool :=
  !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)) &&
    (containsPair w (afterFrame p) (firstFrame p) &&
      allF (fun a b => !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
        decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))) p w)

/-- The context packs the matching and the source edge. -/
private def imageOK (c d : List Bool) : Bool :=
  let w := firstFrame c
  let e := afterFrame c
  (containsPair w (firstFrame e) (firstFrame d) && containsPair w (afterFrame e) (afterFrame d)) ||
    (containsPair w (firstFrame e) (afterFrame d) && containsPair w (afterFrame e) (firstFrame d))

private def checkMatching (es w : List Bool) : Bool :=
  allF recordOK w w &&
    allF (fun c e => anyF imageOK (delimit (firstFrame c) ++ e) (afterFrame c)) (delimit w ++ es) es

/-- Use the very same edge list as the list of colour pairs for the identity colouring. -/
private def checkGraph (x : List Bool) : Bool :=
  gcCheck (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) (afterFrame x)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := FixedPointFreeInvolutionInstance) q.1).isSome &&
    ((bitDecode (α := Pairs) q.2).isSome && (checkGraph q.1 &&
      ((! (firstFrame q.1).isEmpty && !(firstFrame q.1).headD false) &&
        checkMatching (afterFrame q.1) q.2)))

private theorem allPairsRead {P : Pairs} {w c : List Bool} (h : bitDecode w = some P)
    {f : List Bool → List Bool → Bool} {Q : ℕ × ℕ → Prop}
    (hf : ∀ p a, bitDecode p = some a → (f c p = true ↔ Q a)) :
    allF f c w = true ↔ ∀ a ∈ P, Q a := by
  classical
  rw [allF_decode h (Q := fun a => decide (Q a)) (fun p a hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hf p a hp])]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem anyPairRead {P : Pairs} {w c : List Bool} (h : bitDecode w = some P)
    {f : List Bool → List Bool → Bool} {Q : ℕ × ℕ → Prop}
    (hf : ∀ p a, bitDecode p = some a → (f c p = true ↔ Q a)) :
    anyF f c w = true ↔ ∃ a ∈ P, Q a := by
  classical
  rw [anyF_decode h (Q := fun a => decide (Q a)) (fun p a hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hf p a hp])]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem coords {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem containsPair_iff {P : Pairs} {w : List Bool} (h : bitDecode w = some P)
    (a b : List Bool) : containsPair w a b = true ↔ (decodeNat a, decodeNat b) ∈ P := by
  unfold containsPair
  rw [anyPairRead h (Q := fun q => (decodeNat a, decodeNat b) = q) (fun p q hp => by
    simp only [firstFrame_delimit, afterFrame_delimit, (coords hp).1, (coords hp).2,
      Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff])]
  simp

private theorem checkMatching_iff {E P : Pairs} {es w : List Bool}
    (he : bitDecode es = some E) (hw : bitDecode w = some P) :
    checkMatching es w = true ↔ Valid E P := by
  rw [checkMatching, Bool.and_eq_true, Valid]
  apply and_congr
  · apply allPairsRead hw
    intro p a hp
    simp only [recordOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      containsPair_iff hw, (coords hp).1, (coords hp).2]
    refine and_congr_right fun _ => and_congr_right fun _ => allPairsRead hw ?_
    intro q b hq
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      (coords hp).1, (coords hp).2, (coords hq).1, (coords hq).2, imp_iff_not_or]
  · apply allPairsRead he
    intro e a ha
    rw [firstFrame_delimit, afterFrame_delimit]
    apply anyPairRead he
    intro d b hb
    simp only [imageOK, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      Bool.and_eq_true, containsPair_iff hw, (coords ha).1, (coords ha).2, (coords hb).1,
      (coords hb).2]

private theorem checkGraph_iff {n : ℕ} {E : Pairs} {x : List Bool}
    (hx : bitDecode x = some (n, E)) : checkGraph x = true ↔ WellFormed (n, E) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hd : bitDecode (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [checkGraph, gcCheck, hd, he]
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  have recEq : recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa only [List.map_id, id_eq] using recs_map E id
  simp only [ok, recEq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map, true_and]
  refine ⟨⟨eq_or_ne n 0, ?_⟩, hw.1.imp_of_mem ?_⟩
  · intro r hr
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he'
    exact (single_iff ..).mpr ⟨ha, hb, ha, hb, hne, hne⟩
  · intro a b ha hb hab
    rw [pairOk_iff]
    refine ⟨fun h => hab (Prod.ext h.1 h.2), fun h => (hw.2 b hb).2.2.2 ?_,
      id, id, id, id⟩
    rwa [show (b.2, b.1) = a from Prod.ext h.1.symm h.2.symm]

private theorem positiveEven_iff (p : List Bool) :
    (!p.isEmpty && !p.headD false) = true ↔ 0 < decodeNat p ∧ Even (decodeNat p) := by
  cases p with
  | nil => simp [decodeNat, decodeNum]
  | cons b p =>
    have hpos := Nat.pos_of_ne_zero (mt (decodeNat_eq_zero_iff (b :: p)).mp (List.cons_ne_nil _ _))
    rw [and_iff_right hpos, Nat.even_iff]
    cases b
    · simp [decodeNat, decodeNum, decodePosNum]; omega
    · simp [decodeNat, decodeNum, decodePosNum, apply_ite]
      split <;> omega

private theorem verify_iff {n : ℕ} {E P : Pairs} {x w : List Bool}
    (hx : bitDecode x = some (n, E)) (hw : bitDecode w = some P) :
    verify (x, w) = true ↔ WellFormed (n, E) ∧ (0 < n ∧ Even n) ∧ Valid E P := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    checkGraph_iff hx, checkMatching_iff he hw]
  have hp := positiveEven_iff (firstFrame x)
  rw [Bool.and_eq_true, show decodeNat (firstFrame x) = n from Option.some.inj hn] at hp
  rw [hp]

/-! ### Polynomial running time and certificate length -/

private theorem polyContainsPair {w a b : List Bool → List Bool} (hw : IsPolyTime w)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => containsPair (w s) (a s) (b s) := by
  unfold containsPair
  refine polyAnyF ?_ (polyPack ha hb) hw
  exact combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
    (polyAfterFrame.comp polyAfterFrame))

private theorem polyMatching {es w : List Bool → List Bool} (he : IsPolyTime es)
    (hw : IsPolyTime w) : IsPolyTime fun s => checkMatching (es s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have recOK : IsPolyTime fun s => recordOK (firstFrame s) (afterFrame s) := by
    unfold recordOK
    refine combine Bool.and (polyNotB (polyNatEq (A.comp F) (A.comp A)))
      (combine Bool.and (polyContainsPair F (A.comp A) (A.comp F)) (polyAllF ?_ A F))
    exact combine Bool.or (polyNotB (polyNatEq (F.comp F) (A.comp F)))
      (polyNatEq (F.comp A) (A.comp A))
  have img : IsPolyTime fun s => imageOK (firstFrame s) (afterFrame s) := by
    have mem {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :=
      polyContainsPair (F.comp F) ha hb
    have u := (F.comp A).comp F
    have v := (F.comp A).comp A
    exact combine Bool.or (combine Bool.and (mem u (A.comp F)) (mem v (A.comp A)))
      (combine Bool.and (mem u (A.comp A)) (mem v (A.comp F)))
  unfold checkMatching
  refine combine Bool.and (polyAllF recOK hw hw) (polyAllF ?_ (polyPack hw he) he)
  exact polyAnyF img (polyPack (F.comp F) A) (F.comp A)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have n := x.comp polyFirstFrame
  have es := x.comp polyAfterFrame
  have pairList : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have graph := (StreamScan.polyPair (polyPack n (polyPack es n)) es).comp isPolyTime_gcCheck
  have evenPos := combine Bool.and (polyNotB (n.comp polyIsEmpty)) (polyNotB (polyHead n))
  have h := combine Bool.and (polyDecodable_prod polyDecodable_nat pairList _ x)
    (combine Bool.and (pairList _ w) (combine Bool.and graph
      (combine Bool.and evenPos (polyMatching es w))))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, checkGraph]

private theorem matchingLength {n : ℕ} {E P : Pairs} {x : List Bool}
    (hx : bitDecode x = some (n, E)) (hl : P.length = 4 * E.length)
    (hr : ∀ p ∈ P, p.1 < n ∧ p.2 < n) :
    (bitEncode P).length ≤ (Polynomial.C 36 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have he := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le a
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
      show decodeNat a = n from Option.some.inj ha] at h
    rw [List.length_append, length_delimit]
    omega
  rw [encoded_pairs_length]
  apply le_trans (List.sum_le_length_nsmul _ (6 * n.size + 3) ?_)
  · simp only [List.length_map, smul_eq_mul, hl, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    calc 4 * E.length * (6 * n.size + 3) ≤ 4 * x.length * (6 * (x.length + 1) + 3) := by gcongr
      _ ≤ _ := by nlinarith
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have ha := Nat.size_le_size (hr p hp).1.le
    have hb := Nat.size_le_size (hr p hp).2.le
    omega

/-- **FIXED-POINT-FREE AUTOMORPHISM OF ORDER 2 belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem fixedPointFreeInvolution_mem_NP :
    fixedPointFreeInvolutionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 36 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FixedPointFreeInvolutionInstance) x with
  | none => simp [fixedPointFreeInvolutionDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [fixedPointFreeInvolutionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hp, hn, P, hv, hl, hr⟩ := shortMatching hw hf
      exact ⟨bitEncode P, matchingLength hx hl hr,
        (verify_iff hx (bitDecode_bitEncode P)).mpr ⟨hw, ⟨hp, hn⟩, hv⟩⟩
    · rintro ⟨w, -, h⟩
      have hd : (bitDecode (α := Pairs) w).isSome := (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp h).2).1
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hw, ⟨hp, hn⟩, hv⟩ := (verify_iff hx hP).mp h
      exact ⟨hw, soundMatching hw hp hn hv⟩

end MetaMathlibExt.Complexity.NPComplete.FixedPointFreeInvolution
