/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoring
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
# STRONG EDGE COLORING belongs to NP

The instance type and well-formedness predicate of GRAPH COLORING are definitionally the
same as for EDGE COLORING. To check the graph, the verifier runs the GRAPH COLORING check
with `n` colors and each vertex as its own color: the edge list itself is the certificate.

The only guessed data are the colors of the listed edges in order. Two lockstep scans of the
edge and color lists compare every pair of colored edges. Since the graph check excludes
repeated edges, distinct edges correspond exactly to distinct positions. A third scan looks
for an edge joining their endpoints. Neither the vertex set nor the palette is enumerated.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring

open MetaMathlibExt.Complexity.NPComplete.EdgeColoring (EdgeColoringInstance WellFormed)

/-- The edges `e` and `f` (vertex pairs) are within distance one in the graph with edge list
`es`: they share an endpoint, or some edge of `es` joins an endpoint of `e` to an endpoint of
`f`. -/
def Near (es : List (ℕ × ℕ)) (e f : ℕ × ℕ) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨
    ∃ g ∈ es, ((g.1 = e.1 ∨ g.1 = e.2) ∧ (g.2 = f.1 ∨ g.2 = f.2)) ∨
      ((g.2 = e.1 ∨ g.2 = e.2) ∧ (g.1 = f.1 ∨ g.1 = f.2))

/-- A strong edge coloring with at most `K` colors: one color below `K` per listed edge, distinct
on any two distinct positions whose edges are `Near`. -/
def StrongEdgeColoringFeasible (i : EdgeColoringInstance) : Prop :=
  ∃ coloring : List ℕ, coloring.length = i.2.1.length ∧ (∀ c ∈ coloring, c < i.2.2) ∧
    ∀ a < i.2.1.length, ∀ b < i.2.1.length, a ≠ b →
      Near i.2.1 (i.2.1.getD a (0, 0)) (i.2.1.getD b (0, 0)) →
        coloring.getD a 0 ≠ coloring.getD b 0

open Classical in
/-- STRONG EDGE COLORING as a decision problem over bitstrings. -/
noncomputable def strongEdgeColoringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EdgeColoringInstance) x with
  | some i => decide (WellFormed i ∧ StrongEdgeColoringFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification

/-! ### Verification on bit strings -/

/-- Does vertex `v` belong to edge `e`? Both arguments are raw payloads. -/
private def onEdge (v e : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame e)) || decide (decodeNat v = decodeNat (afterFrame e))

/-- Does `g` join the two edges packed in `p`, in either orientation? -/
private def bridge (p g : List Bool) : Bool :=
  (onEdge (firstFrame g) (firstFrame p) && onEdge (afterFrame g) (afterFrame p)) ||
    (onEdge (afterFrame g) (firstFrame p) && onEdge (firstFrame g) (afterFrame p))

/-- The distance test for two raw edges in the raw edge list `E`. -/
private def nearRaw (E e f : List Bool) : Bool :=
  onEdge (firstFrame e) f || onEdge (afterFrame e) f || anyF bridge (delimit e ++ f) E

/-- Compare `(f,d)` to the edge and color packed before the edge list in `p`. -/
private def compatible (p f d : List Bool) : Bool :=
  let e := firstFrame p
  let c := firstFrame (afterFrame p)
  let E := afterFrame (afterFrame p)
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))) ||
    !nearRaw E e f || !decide (decodeNat c = decodeNat d)

/-- Compare `(e,c)` with every edge and its color. `p` packs the two lists. -/
private def row (p e c : List Bool) : Bool :=
  all2 compatible (delimit e ++ (delimit c ++ firstFrame p)) (firstFrame p) (afterFrame p)

/-- Check the graph using its identity vertex coloring, the palette bound, and all pairs. -/
private def checkFields (N E K C : List Bool) : Bool :=
  gcCheck (delimit N ++ (delimit E ++ N)) E &&
    allF (fun k c => decide (decodeNat c < decodeNat k)) K C &&
    all2 row (delimit E ++ C) E C

/-- The verifier rejects either decoding failure before checking the graph and coloring. -/
private def verifyStrong (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EdgeColoringInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    checkFields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

/-! ### Correctness -/

/-- The bridge to GRAPH COLORING: its well-formedness predicate has the same body as EDGE
COLORING's, and neither depends on the color bound. -/
private theorem wellFormed_iff (n K K' : ℕ) (es : List (ℕ × ℕ)) :
    GraphColoring.WellFormed (n, es, K') ↔ WellFormed (n, es, K) :=
  Iff.rfl

private theorem identity_iff (n K : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ WellFormed (n, es, K) := by
  rw [← wellFormed_iff n K n es]
  refine ⟨fun h => (sound h).1, fun ⟨hnd, hw⟩ => ?_⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, hr,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, em _⟩, ?_⟩, ?_⟩
  · intro r hr'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨hu, hv, hne, -⟩ := hw e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e f} he _ hne => ?_
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    apply (hw e he).2.2.2
    have hrev : (e.2, e.1) = f := Prod.ext h.2 h.1
    rwa [hrev]

private theorem nearRaw_iff {E e f : List Bool} {es : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hE : bitDecode E = some es) (he : bitDecode e = some a) (hf : bitDecode f = some b) :
    nearRaw E e f = true ↔ Near es a b := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  have hb (g : List Bool) (r : ℕ × ℕ) (hg : bitDecode g = some r) :
      bridge (delimit e ++ f) g =
        ((decide (r.1 = a.1) || decide (r.1 = a.2)) && (decide (r.2 = b.1) || decide (r.2 = b.2)) ||
         (decide (r.2 = a.1) || decide (r.2 = a.2)) &&
           (decide (r.1 = b.1) || decide (r.1 = b.2))) := by
    obtain ⟨hg₁, hg₂⟩ := decode_pair_fields hg
    simp only [bridge, onEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj he₁,
      Option.some.inj he₂, Option.some.inj hf₁, Option.some.inj hf₂, Option.some.inj hg₁,
      Option.some.inj hg₂]
  rw [nearRaw, anyF_decode hE hb]
  simp only [onEdge, Option.some.inj he₁, Option.some.inj he₂, Option.some.inj hf₁,
    Option.some.inj hf₂, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    or_assoc, Near]

private theorem compatible_iff {E e f c d : List Bool} {es : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    {u v : ℕ} (hE : bitDecode E = some es) (he : bitDecode e = some a)
    (hf : bitDecode f = some b) (hc : bitDecode c = some u) (hd : bitDecode d = some v) :
    compatible (delimit e ++ (delimit c ++ E)) f d = true ↔ (a ≠ b → Near es a b → u ≠ v) := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [compatible, firstFrame_delimit, afterFrame_delimit, Option.some.inj he₁,
    Option.some.inj he₂, Option.some.inj hf₁, Option.some.inj hf₂, Option.some.inj hc,
    Option.some.inj hd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, nearRaw_iff hE he hf, ← Prod.ext_iff]
  tauto

/-- A simultaneous scan of edges and colors checks the length and every valid position. -/
private theorem scan_iff {E C p : List Bool} {es : List (ℕ × ℕ)} {cs : List ℕ}
    {P : List Bool → List Bool → List Bool → Bool} {R : ℕ × ℕ → ℕ → Prop}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs)
    (h : ∀ e c a u, bitDecode e = some a → bitDecode c = some u → (P p e c = true ↔ R a u)) :
    all2 P p E C = true ↔ cs.length = es.length ∧
      ∀ j < es.length, R (es.getD j (0, 0)) (cs.getD j 0) := by
  classical
  rw [all2_decode (Q := fun a u => decide (R a u)) hE hC (fun e c a u he hc => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h e c a u he hc]), Bool.and_eq_true,
    decide_eq_true_eq, eq_comm (a := es.length), List.all_eq_true, List.forall_mem_iff_getElem]
  refine and_congr_right fun hl => ?_
  have hz : (es.zip cs).length = es.length := by simp [hl]
  constructor
  · intro jAll j hj
    have hh := jAll j (hz.symm ▸ hj)
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hl.symm ▸ hj)]
    simpa only [List.getElem_zip, decide_eq_true_eq] using hh
  · intro hAll j hj
    have hj' := hz ▸ hj
    have hh := hAll j hj'
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (hl.symm ▸ hj')] at hh
    simpa only [List.getElem_zip, decide_eq_true_eq] using hh

private theorem rows_iff {E C : List Bool} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) (hnd : es.Nodup) :
    all2 row (delimit E ++ C) E C = true ↔ cs.length = es.length ∧
      ∀ a < es.length, ∀ b < es.length, a ≠ b →
        Near es (es.getD a (0, 0)) (es.getD b (0, 0)) → cs.getD a 0 ≠ cs.getD b 0 := by
  have hr (e c : List Bool) (r : ℕ × ℕ) (u : ℕ) (he : bitDecode e = some r)
      (hc : bitDecode c = some u) :
      row (delimit E ++ C) e c = true ↔ cs.length = es.length ∧
        ∀ b < es.length, r ≠ es.getD b (0, 0) → Near es r (es.getD b (0, 0)) →
          u ≠ cs.getD b 0 := by
    rw [row, firstFrame_delimit, afterFrame_delimit]
    exact scan_iff (R := fun s v => r ≠ s → Near es r s → u ≠ v) hE hC
      fun _ _ _ _ hf hd => compatible_iff hE he hf hc hd
  rw [scan_iff hE hC hr]
  refine and_congr_right fun hl => forall_congr' fun a => forall_congr' fun ha => ?_
  rw [and_iff_right hl]
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  simp only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, ne_eq,
    hnd.getElem_inj_iff]

private theorem verifyStrong_iff {x w : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (hx : bitDecode x = some (n, es, K)) (hw : bitDecode w = some cs) :
    verifyStrong (x, w) = true ↔ WellFormed (n, es, K) ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c < K) ∧ ∀ a < es.length, ∀ b < es.length, a ≠ b →
        Near es (es.getD a (0, 0)) (es.getD b (0, 0)) → cs.getD a 0 ≠ cs.getD b 0 := by
  obtain ⟨hN, hrest⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hrest
  have hi : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) = some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hN, hE, Option.map_some]
  simp only [verifyStrong, hx, hw, Option.isSome_some, Bool.true_and, checkFields, gcCheck, hi, hE,
    Bool.and_eq_true, identity_iff n K, and_assoc]
  refine and_congr_right fun h => ?_
  rw [rows_iff hE hw h.1, allF_decode (Q := fun c => decide (c < K)) hw (fun _ _ hc => by
    rw [Option.some.inj hc, Option.some.inj hK]), List.all_eq_true]
  simp only [decide_eq_true_eq, and_left_comm]

/-! ### Polynomial time and certificate size -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyOnEdge {v e : List Bool → List Bool} (hv : IsPolyTime v) (he : IsPolyTime e) :
    IsPolyTime fun s => onEdge (v s) (e s) :=
  combine Bool.or (polyNatEq hv (he.comp polyFirstFrame)) (polyNatEq hv (he.comp polyAfterFrame))

private theorem polyNear {E e f : List Bool → List Bool} (hE : IsPolyTime E) (he : IsPolyTime e)
    (hf : IsPolyTime f) : IsPolyTime fun s => nearRaw (E s) (e s) (f s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hb : IsPolyTime fun s => bridge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyOnEdge (hA.comp hF) (hF.comp hF))
        (polyOnEdge (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyOnEdge (hA.comp hA) (hF.comp hF))
        (polyOnEdge (hA.comp hF) (hF.comp hA)))
  exact combine Bool.or
    (combine Bool.or (polyOnEdge (he.comp hF) hf) (polyOnEdge (he.comp hA) hf))
    (polyAnyF hb (polyPack he hf) hE)

private theorem polyCheckFields {N E K C : List Bool → List Bool}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) :
    IsPolyTime fun s => checkFields (N s) (E s) (K s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hComp : IsPolyTime fun s => compatible (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have he := hF.comp hF
    have hf := hA.comp hF
    have hc := (hF.comp hA).comp hF
    have hd := hA.comp hA
    have hEq := combine Bool.and (polyNatEq (he.comp hF) (hf.comp hF))
      (polyNatEq (he.comp hA) (hf.comp hA))
    exact combine Bool.or (combine Bool.or hEq
      (polyNotB (polyNear ((hF.comp hA).comp hA) he hf))) (polyNotB (polyNatEq hc hd))
  have hRow : IsPolyTime fun s => row (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hComp (polyPack (hA.comp hF) (polyPack (hA.comp hA) (hF.comp hF)))
      (hF.comp hF) (hF.comp hA)
  have hGraph := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hE).comp isPolyTime_gcCheck
  have hColors := polyAllF (P := fun k c => decide (decodeNat c < decodeNat k))
    (polyNatLt hA hF) hK hC
  exact combine Bool.and (combine Bool.and hGraph hColors) (polyAll2 hRow (polyPack hE hC) hE hC)

private theorem polyVerifyStrong : IsPolyTime verifyStrong := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable EdgeColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hFields := polyCheckFields (hx.comp polyFirstFrame)
    ((hx.comp polyAfterFrame).comp polyFirstFrame) ((hx.comp polyAfterFrame).comp polyAfterFrame) hw
  have hDecode := combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _ hw)
  have h := combine Bool.and hDecode hFields
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifyStrong]

private theorem color_length_le {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (hx : bitDecode x = some (n, es, K)) (hl : cs.length = es.length) (hc : ∀ c ∈ cs, c < K) :
    (bitEncode cs).length ≤ 3 * (x.length + 1) ^ 2 := by
  have hlen := decoded_middle_list_length_le hx
  have hsize : K.size ≤ x.length + 1 := by
    have hK := (decode_pair_fields (decode_pair_fields hx).2).2
    rw [← Option.some.inj hK, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)
  calc
    (bitEncode cs).length ≤ cs.length * (2 * (x.length + 1) + 1) :=
      list_nat_encode_length_le _ _ fun c h => (Nat.size_le_size (hc c h).le).trans hsize
    _ ≤ (x.length + 1) * (3 * (x.length + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 3 * (x.length + 1) ^ 2 := by ring

/-- **STRONG EDGE COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem strongEdgeColoring_mem_NP :
    strongEdgeColoringDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verifyStrong, polyVerifyStrong, fun x => ?_⟩
  cases hx : bitDecode (α := EdgeColoringInstance) x with
  | none => simp [strongEdgeColoringDec, hx, verifyStrong]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [strongEdgeColoringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hg, cs, hl, hc, hp⟩
      refine ⟨bitEncode cs, ?_, (verifyStrong_iff hx (bitDecode_bitEncode cs)).mpr ⟨hg, hl, hc, hp⟩⟩
      simpa using color_length_le hx hl hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verifyStrong, hw] at hv
      | some cs =>
        obtain ⟨hg, hcs⟩ := (verifyStrong_iff hx hw).mp hv
        exact ⟨hg, cs, hcs⟩

end MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring
