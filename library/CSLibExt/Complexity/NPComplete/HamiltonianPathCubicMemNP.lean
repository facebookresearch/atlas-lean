/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathCubicDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate

/-!
# HAMILTONIAN PATH on cubic graphs belongs to NP

The vertex-order certificate uses the end marker of
`CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open HamiltonianPathUndirected
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open BanksWinner (nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)
open MaximumLeafSpanningTree (decode_shift inListRaw pairEqRaw pairEqRaw_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

private def linked (es : Edges) (a b : ℕ) : Bool :=
  !decide (a = b) && (decide ((a, b) ∈ es) || decide ((b, a) ∈ es))

-- The scan bound m is the certificate's bit length, not the binary number n.
private def neighbors (m n : ℕ) (es : Edges) (a : ℕ) : List ℕ :=
  (List.range m).filter fun j => decide (j < n) && linked es a j

private def check (m n : ℕ) (es : Edges) (p : List ℕ) : Bool :=
  let next := p.tail ++ [n]
  (decide (0 < n) && decide es.Nodup && es.all fun e =>
    decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ es)) &&
    (decide p.Nodup && decide (p.length = n) && p.all fun a => decide (a < n)) &&
    (p.all fun a => decide ((neighbors m n es a).length = 3)) &&
    (decide (p.length = next.length) && (p.zip next).all fun e =>
      decide (e.2 = n) || linked es e.1 e.2)

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := HamiltonianPathUndirectedInstance) q.1, bitDecode (α := List ℕ) q.2 with
  | some (n, es), some p => check q.2.length n es p
  | _, _ => false

private theorem linked_iff {n : ℕ} (es : Edges) (a b : Fin n) :
    linked es a b = true ↔ (Graph (n, es)).Adj a b := by
  change _ ↔ a ≠ b ∧ ((a.val, b.val) ∈ es ∨ (b.val, a.val) ∈ es)
  simp [linked, Fin.val_inj]

open Classical in
private theorem neighbors_length {m n : ℕ} (hm : n ≤ m) (es : Edges) (v : Fin n) :
    (neighbors m n es v).length = (Graph (n, es)).degree v := by
  have h : (neighbors m n es v).toFinset =
      ((Graph (n, es)).neighborFinset v).image Fin.val := by
    ext j
    simp only [neighbors, List.mem_toFinset, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨-, hj, ha⟩
      exact ⟨⟨j, hj⟩, (linked_iff es v ⟨j, hj⟩).mp ha, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isLt.trans_le hm, w.isLt, (linked_iff es v w).mpr hw⟩
  have hd : (neighbors m n es v).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hd, h, Finset.card_image_of_injective _ Fin.val_injective]
  rfl

-- The out-of-range label n can occur only in the last position of the shifted list.
private theorem steps_iff {n : ℕ} (es : Edges) (p : List (Fin n)) :
    (((p.map Fin.val).zip ((p.map Fin.val).tail ++ [n])).all fun e =>
      decide (e.2 = n) || linked es e.1 e.2) = true ↔ p.IsChain (Graph (n, es)).Adj := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      simp only [List.map_cons, List.tail_cons, List.cons_append, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, b.isLt.ne, decide_false, Bool.false_or, linked_iff,
        List.isChain_cons_cons] at ih ⊢
      exact and_congr_right fun _ => ih

private theorem check_iff {m n : ℕ} {es : Edges} {p : List ℕ} (hm : p.length ≤ m) :
    check m n es p = true ↔ CubicWellFormed (n, es) ∧
      ∃ l : List (Fin n), l.map Fin.val = p ∧ l.Nodup ∧ l.length = n ∧ (∀ v, v ∈ l) ∧
        l.IsChain (Graph (n, es)).Adj := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, and_assoc]
  constructor
  · rintro ⟨hn, hd, he, hp, hl, hb, hc, -, hs⟩
    let l : List (Fin n) := p.pmap Fin.mk hb
    have hmap : l.map Fin.val = p := by
      simp only [l, List.map_pmap, List.pmap_eq_map, List.map_id_fun', id_eq]
    have hnd : l.Nodup := List.Nodup.of_map Fin.val (hmap.symm ▸ hp)
    have hlen : l.length = n := by simpa using congrArg List.length hmap |>.trans hl
    have hall (v : Fin n) : v ∈ l := by
      have hu : l.toFinset = Finset.univ := (Finset.card_eq_iff_eq_univ _).mp (by
        rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
      rw [← List.mem_toFinset, hu]
      exact Finset.mem_univ _
    refine ⟨⟨⟨hn, hd, he⟩, fun v => ?_⟩, l, hmap, hnd, hlen, hall, ?_⟩
    · rw [← neighbors_length (hl ▸ hm)]
      exact hc v.val (hmap ▸ List.mem_map_of_mem (hall v))
    · apply (steps_iff es l).mp
      rw [hmap, List.all_eq_true]
      exact hs
  · rintro ⟨⟨⟨hn, hd, he⟩, hc⟩, l, rfl, hp, hl, -, hs⟩
    rw [List.length_map, hl] at hm
    refine ⟨hn, hd, he, hp.map Fin.val_injective, by simp [hl], ?_, ?_, ?_,
      List.all_eq_true.mp ((steps_iff es l).mpr hs)⟩
    · intro a ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact v.isLt
    · intro a ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      rw [neighbors_length hm]
      exact hc v
    · simp only [List.length_map, List.length_append, List.length_tail, List.length_singleton]
      omega

private theorem certificate_length {x : Bits} {n : ℕ} {es : Edges}
    (hx : bitDecode x = some (n, es)) (hw : CubicWellFormed (n, es))
    (l : List (Fin n)) (hl : l.length = n) :
    (bitEncode (l.map Fin.val)).length ≤ 2 * x.length * (2 * (2 * x.length) + 1) := by
  classical
  have hsub : List.range n ⊆ es.map Prod.fst ++ es.map Prod.snd := by
    intro j hj
    let v : Fin n := ⟨j, List.mem_range.mp hj⟩
    obtain ⟨w, -, h | h⟩ := ((Graph (n, es)).degree_pos_iff_exists_adj v).mp
      (by rw [hw.2]; decide)
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, h, rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, h, rfl⟩))
  have hn : n ≤ 2 * x.length := by
    have h := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range, List.length_append, List.length_map] at h
    have := decoded_snd_list_length_le hx
    omega
  apply bounded_nat_list_encode_length_le _ _ (by simpa [hl] using hn)
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
  exact v.isLt.trans_le hn

/-! ### The same checks on frames -/

private def related (E a b : Bits) : Bool :=
  !decide (decodeNat a = decodeNat b) &&
    (inListRaw E (delimit a ++ b) || inListRaw E (delimit b ++ a))

private def validEdge (x e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame x)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame x)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !inListRaw (afterFrame x) (delimit (afterFrame e) ++ firstFrame e)

private def degreeThree (c a : Bits) : Bool :=
  let x := firstFrame c
  decide (((List.range (afterFrame c).length).filter fun j =>
    decide (j < decodeNat (firstFrame x)) && related (afterFrame x) a (encodeNat j)).length = 3)

private def step (x a b : Bits) : Bool :=
  decide (decodeNat b = decodeNat (firstFrame x)) || related (afterFrame x) a b

private def fields (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := afterFrame x
  (decide (0 < decodeNat N) && nodupRaw false E && allF validEdge x E) &&
    (nodupRaw true w && frameCountEq N w &&
      allF (fun u a => decide (decodeNat a < decodeNat u)) N w) &&
    allF degreeThree (delimit x ++ w) w && all2 step x w (afterFrame w ++ delimit N)

private theorem listed_eq {E : Bits} {es : Edges} (he : bitDecode E = some es) (a b : Bits) :
    inListRaw E (delimit a ++ b) = decide ((decodeNat a, decodeNat b) ∈ es) := by
  have hp : bitDecode (delimit a ++ b) = some (decodeNat a, decodeNat b) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  rw [inListRaw, anyF_decode (Q := fun e => decide ((decodeNat a, decodeNat b) = e)) he
    (fun _ _ hf => pairEqRaw_eq hp hf), Bool.eq_iff_iff]
  simp

private theorem related_eq {E : Bits} {es : Edges} (he : bitDecode E = some es) (a b : Bits) :
    related E a b = linked es (decodeNat a) (decodeNat b) := by
  rw [related, listed_eq he, listed_eq he, linked]

private theorem fields_eq {x w : Bits} {n : ℕ} {es : Edges} {p : List ℕ}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some p) :
    fields x w = check w.length n es p := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hedges : allF validEdge x (afterFrame x) = (es.all fun e =>
      decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
        !decide ((e.2, e.1) ∈ es)) := by
    refine allF_decode he fun e f hf => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields hf
    simp only [validEdge, listed_eq he, Option.some.inj ha, Option.some.inj hb, Option.some.inj hn]
  have hdeg : allF degreeThree (delimit x ++ w) w =
      (p.all fun v => decide ((neighbors w.length n es v).length = 3)) := by
    refine allF_decode hw fun a v hv => ?_
    simp only [degreeThree, firstFrame_delimit, afterFrame_delimit, Option.some.inj hn,
      related_eq he, Option.some.inj hv, decode_encodeNat, neighbors]
    rfl
  have hsteps := all2_decode (P := step) (c := x) (Q := fun u v => decide (v = n) || linked es u v)
    hw (decode_shift hw hn) (fun a b u v hu hv => by
      rw [step, related_eq he, Option.some.inj hn, Option.some.inj hu, Option.some.inj hv])
  have hbound : allF (fun u a => decide (decodeNat a < decodeNat u)) (firstFrame x) w =
      (p.all fun v => decide (v < n)) := by
    refine allF_decode hw fun a v hv => ?_
    rw [Option.some.inj hv, Option.some.inj hn]
  simp only [fields, check, nodupRaw_pair he, nodupRaw_nat hw, frameCountEq_decode hw,
    Option.some.inj hn, hedges, hbound, hdeg, hsteps]

/-! ### Polynomial time -/

private theorem polyListed {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => inListRaw (E s) (delimit (a s) ++ b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  exact polyAnyF (P := pairEqRaw) (combine Bool.and (polyNatEq (f.comp f) (g.comp f))
    (polyNatEq (f.comp g) (g.comp g))) (polyPack ha hb) he

private theorem polyRelated {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => related (E s) (a s) (b s) :=
  combine Bool.and (polyNotB (polyNatEq ha hb))
    (combine Bool.or (polyListed he ha hb) (polyListed he hb ha))

private theorem polyDegreeThree :
    IsPolyTime fun s => degreeThree (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have len : IsPolyTime fun s : Bits => encodeNat s.length := by
    have h (b : Bits) : firstFrame (delimit b) = b := by simpa using firstFrame_delimit b []
    simpa only [Function.comp_def, h] using CardinalitySubsetSum.polyFramedLength.comp f
  let hits (s : Bits) (j : ℕ) :=
    let x := firstFrame (firstFrame s)
    decide (j < decodeNat (firstFrame x)) && related (afterFrame x) (afterFrame s) (encodeNat j)
  have hit : IsPolyTime fun s => hits (afterFrame s) (firstFrame s).length := by
    have x := (g.comp f).comp f
    have hlt := polyNatLt (f.comp len) (x.comp f)
    simp only [Function.comp_def, decode_encodeNat] at hlt
    exact combine Bool.and hlt (polyRelated (x.comp g) (g.comp g) (f.comp len))
  -- Emit one bit for each neighbor, scanning only as far as the available certificate bits.
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  have scan := polyTabulate (f.comp g) hid (f := fun i s => if hits s i.length then [false] else [])
    (polyIte hit (polyConst [false]) (polyConst []))
  have count (s : Bits) (l : List ℕ) :
      (l.flatMap fun j => if hits s j then [false] else []).length =
        (l.filter (hits s)).length := by
    induction l with
    | nil => rfl
    | cons a l ih => cases ha : hits s a <;> simp [ha, ih]
  simpa only [Function.comp_def, List.length_replicate, decode_encodeNat, count, degreeThree, hits]
    using polyNatEq (scan.comp len) (polyConst (encodeNat 3))

private theorem polyFields {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => fields (X s) (W s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hn := hx.comp f
  have he := hx.comp g
  have valid : IsPolyTime fun s => validEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (g.comp f) (f.comp f))
      (polyNatLt (g.comp g) (f.comp f))) (polyNotB (polyNatEq (g.comp f) (g.comp g))))
      (polyNotB (polyListed (f.comp g) (g.comp g) (g.comp f)))
  have graph := combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hn)
    (polyNodupRaw false he)) (polyAllF valid hx he)
  have perm := combine Bool.and (combine Bool.and (polyNodupRaw true hw) (polyFrameCountEq hn hw))
    (polyAllF (P := fun u a => decide (decodeNat a < decodeNat u)) (polyNatLt g f) hn hw)
  have next : IsPolyTime fun s => step (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.or (polyNatEq (g.comp g) (f.comp f))
    (polyRelated (f.comp g) (g.comp f) (g.comp g))
  exact combine Bool.and (combine Bool.and (combine Bool.and graph perm)
    (polyAllF polyDegreeThree (polyPack hx hw) hw))
    (polyAll2 next hx hw (polyAppend (hw.comp g) (hn.comp polyDelimit)))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have left := polyFirstFrame.comp unframe
  have right := polyAfterFrame.comp unframe
  have nat := polyDecodable_nat
  have graph : PolyDecodable HamiltonianPathUndirectedInstance :=
    polyDecodable_prod nat (polyDecodable_list (polyDecodable_prod nat nat))
  have valid := combine Bool.and (graph _ left) (polyDecodable_list nat _ right)
  refine polyFromRaw (combine Bool.and valid (polyFields left right)) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    cases hw : bitDecode (α := List ℕ) w with
    | none => simp [verify, hx, hw]
    | some p => simp [verify, hx, hw, fields_eq hx hw]

/-- **HAMILTONIAN PATH on cubic graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hamiltonianPathCubic_mem_NP :
    hamiltonianPathCubicDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨2 * Polynomial.X * (2 * (2 * Polynomial.X) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathCubicDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [hamiltonianPathCubicDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, l, hd, hl, hall, hs⟩
      refine ⟨bitEncode (l.map Fin.val), by simpa using certificate_length hx hw l hl, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode]
      exact (check_iff (decoded_list_length_le (bitDecode_bitEncode _))).mpr
        ⟨hw, l, rfl, hd, hl, hall, List.isChain_iff_getElem.mpr hs⟩
    · rintro ⟨w, -, hv⟩
      cases hp : bitDecode (α := List ℕ) w with
      | none => simp [verify, hp] at hv
      | some p =>
        simp only [verify, hx, hp] at hv
        obtain ⟨hw, l, -, hd, hl, hall, hs⟩ := (check_iff (decoded_list_length_le hp)).mp hv
        exact ⟨hw, l, hd, hl, hall, List.isChain_iff_getElem.mp hs⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubic
