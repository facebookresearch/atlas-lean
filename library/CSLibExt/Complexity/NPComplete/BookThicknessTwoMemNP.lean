/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BookThicknessTwoDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# BOOK THICKNESS AT MOST 2 belongs to NP

The number of vertices is binary, so a certificate must not list all the isolated vertices.
Instead, each edge gets a row with the vertex and spine rank of each end and the page number.
The verifier checks that every listed edge has a row and tests all pairs of rows in both
orientations. Equal vertices must have equal ranks and conversely; interleaved ends require
different pages. Extra rows do not help: we can choose any covering row for each edge.

A separate GRAPH COLORING certificate for the same graph with as many colours as vertices
checks well-formedness. Both parts are quadratic in the bit length of the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BookThicknessTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

private def revRow (r : Row) : Row := (r.2.1, r.1, r.2.2)

private def covers (e : ℕ × ℕ) (r : Row) : Bool :=
  decide (r.1.1 = e.1) && decide (r.2.1.1 = e.2) && decide (r.2.2 < 2)

private def directed (r t : Row) : Bool :=
  (decide (r.1.1 = t.1.1) == decide (r.1.2 = t.1.2)) &&
    !(decide (r.1.2 < t.1.2) && decide (t.1.2 < r.2.1.2) && decide (r.2.1.2 < t.2.1.2) &&
      decide (r.2.2 = t.2.2))

private theorem directed_iff (r t : Row) : directed r t = true ↔
    (r.1.1 = t.1.1 ↔ r.1.2 = t.1.2) ∧
    (r.1.2 < t.1.2 → t.1.2 < r.2.1.2 → r.2.1.2 < t.2.1.2 → r.2.2 ≠ t.2.2) := by
  rw [directed, Bool.and_eq_true, beq_iff_eq, decide_eq_decide, Bool.not_eq_true',
    ← Bool.not_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, and_imp, ne_eq]

private def compatible (r t : Row) : Bool :=
  (directed r t && directed r (revRow t)) &&
    (directed (revRow r) t && directed (revRow r) (revRow t))

private def check (es : List (ℕ × ℕ)) (rs : List Row) : Bool :=
  es.all (fun e => rs.any (covers e)) && rs.all fun r => rs.all (compatible r)

private def Oriented (rs : List Row) (r : Row) : Prop := r ∈ rs ∨ revRow r ∈ rs

private theorem sound {i : BookThicknessTwoInstance} {rs : List Row}
    (h : check i.2 rs = true) : BookThicknessTwoFeasible i := by
  classical
  simp only [check, List.all_eq_true, List.any_eq_true, covers, compatible, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hcover, hpairs⟩ := h
  have hd : ∀ r t, Oriented rs r → Oriented rs t → directed r t = true := by
    rintro r t (hr | hr) (ht | ht)
    · exact (hpairs _ hr _ ht).1.1
    · exact (hpairs _ hr _ ht).1.2
    · exact (hpairs _ hr _ ht).2.1
    · exact (hpairs _ hr _ ht).2.2
  -- Even positions are reserved for vertices mentioned in the certificate.
  let seen (v : Fin i.1) := ∃ r, Oriented rs r ∧ r.1.1 = v.val
  let pos (v : Fin i.1) := if hv : seen v then 2 * hv.choose.1.2 else 2 * v.val + 1
  have atRow {v : Fin i.1} {r : Row} (hr : Oriented rs r) (he : r.1.1 = v.val) :
      pos v = 2 * r.1.2 := by
    have hv : seen v := ⟨r, hr, he⟩
    simp only [pos, hv, ↓reduceDIte]
    rw [((directed_iff _ _).mp (hd _ _ hv.choose_spec.1 hr)).1.mp (hv.choose_spec.2.trans he.symm)]
  have hinj : Function.Injective pos := by
    intro v w he
    apply Fin.ext
    unfold pos at he
    split at he <;> split at he
    · rename_i hv hw
      rw [← hv.choose_spec.2, ← hw.choose_spec.2]
      exact ((directed_iff _ _).mp (hd _ _ hv.choose_spec.1 hw.choose_spec.1)).1.mpr (by omega)
    all_goals omega
  have rows : ∀ e : ↥(Graph i).edgeSet, ∃ r ∈ rs, r.2.2 < 2 ∧
      s(r.1.1, r.2.1.1) = e.val.map Fin.val := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | mk v w =>
      have ha : (Graph i).Adj v w := he
      change v ≠ w ∧ ((v.val, w.val) ∈ i.2 ∨ (w.val, v.val) ∈ i.2) at ha
      rcases ha.2 with h | h
      · obtain ⟨r, hr, ⟨hv, hw⟩, hb⟩ := hcover _ h
        exact ⟨r, hr, hb, Sym2.eq_iff.mpr (.inl ⟨hv, hw⟩)⟩
      · obtain ⟨r, hr, ⟨hw, hv⟩, hb⟩ := hcover _ h
        exact ⟨r, hr, hb, Sym2.eq_iff.mpr (.inr ⟨hw, hv⟩)⟩
  choose row hmem hpage hends using rows
  have orient (e : ↥(Graph i).edgeSet) (v w : Fin i.1) (hv : v ∈ e.val) (hw : w ∈ e.val)
      (hne : v ≠ w) : ∃ r, Oriented rs r ∧ pos v = 2 * r.1.2 ∧ pos w = 2 * r.2.1.2 ∧
        r.2.2 = (row e).2.2 := by
    have he : e.val = s(v, w) := by
      obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv
      rw [hu, Sym2.mem_iff] at hw
      rw [hu, hw.resolve_left (Ne.symm hne)]
    have hh := hends e
    rw [he, Sym2.map_mk, Sym2.eq_iff] at hh
    have hr : Oriented rs (row e) := .inl (hmem e)
    have ht : Oriented rs (revRow (row e)) := .inr (hmem e)
    rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨_, hr, atRow hr h₁, atRow ht h₂, rfl⟩
    · exact ⟨_, ht, atRow ht h₂, atRow hr h₁, rfl⟩
  refine ⟨pos, hinj, fun e => ⟨_, hpage e⟩, ?_⟩
  rintro e f ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hc⟩ heq
  obtain ⟨r, hr, h₁, h₂, h₃⟩ := orient e v w hv hw hvw
  obtain ⟨t, ht, h₄, h₅, h₆⟩ := orient f x y hx hy hxy
  have he : r.2.2 = t.2.2 := h₃.trans ((congrArg Fin.val heq).trans h₆.symm)
  rcases hc with hc | hc
  · exact ((directed_iff _ _).mp (hd r t hr ht)).2 (by omega) (by omega) (by omega) he
  · exact ((directed_iff _ _).mp (hd t r ht hr)).2 (by omega) (by omega) (by omega) he.symm

private theorem complete {i : BookThicknessTwoInstance} (hw : WellFormed i)
    (hf : BookThicknessTwoFeasible i) :
    ∃ rs, check i.2 rs = true ∧ rs.length = i.2.length ∧
      ∀ r ∈ rs, (bitEncode r).length ≤ 12 * i.1.size + 7 := by
  classical
  obtain ⟨pos, hinj, color, hcolor⟩ := hf
  -- The order isomorphism compresses even very large positions to ranks below n.
  let S := Finset.univ.image pos
  have hS : S.card = i.1 := (Finset.card_image_of_injective _ hinj).trans (by simp)
  let rank (v : Fin i.1) : Fin i.1 :=
    (S.orderIsoOfFin hS).symm ⟨pos v, Finset.mem_image_of_mem pos (Finset.mem_univ v)⟩
  have hlt (v w : Fin i.1) : (rank v).val < (rank w).val ↔ pos v < pos w :=
    (S.orderIsoOfFin hS).symm.lt_iff_lt
  have heq (v w : Fin i.1) : v.val = w.val ↔ (rank v).val = (rank w).val := by
    constructor
    · intro h
      rw [Fin.ext h]
    · intro h
      apply congrArg Fin.val
      apply hinj
      exact le_antisymm (le_of_not_gt fun h' => (hlt w v).mpr h' |>.ne h.symm)
        (le_of_not_gt fun h' => (hlt v w).mpr h' |>.ne h)
  let mk (v w : Fin i.1) (c : Fin 2) : Row := ((v.val, (rank v).val), (w.val, (rank w).val), c.val)
  have good (v w x y : Fin i.1) (a : s(v, w) ∈ (Graph i).edgeSet)
      (b : s(x, y) ∈ (Graph i).edgeSet) :
      directed (mk v w (color ⟨_, a⟩)) (mk x y (color ⟨_, b⟩)) = true := by
    rw [directed_iff]
    refine ⟨heq v x, fun h₁ h₂ h₃ h => ?_⟩
    have hvx := (hlt v x).mp h₁
    have hxw := (hlt x w).mp h₂
    have hwy := (hlt w y).mp h₃
    exact hcolor ⟨_, a⟩ ⟨_, b⟩ ⟨v, w, x, y, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _,
      fun he => (hvx.trans hxw).ne (congrArg pos he), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _,
      fun he => (hxw.trans hwy).ne (congrArg pos he), .inl ⟨hvx, hxw, hwy⟩⟩ (Fin.ext h)
  let left (e : {e // e ∈ i.2}) : Fin i.1 := ⟨e.val.1, (hw.2 _ e.property).1⟩
  let right (e : {e // e ∈ i.2}) : Fin i.1 := ⟨e.val.2, (hw.2 _ e.property).2.1⟩
  have edge (e : {e // e ∈ i.2}) : s(left e, right e) ∈ (Graph i).edgeSet :=
    ⟨fun h => (hw.2 _ e.property).2.2.1 (congrArg Fin.val h), .inl e.property⟩
  let make (e : {e // e ∈ i.2}) := mk (left e) (right e) (color ⟨_, edge e⟩)
  have oriented (e : {e // e ∈ i.2}) (r : Row) (h : r = make e ∨ r = revRow (make e)) :
      ∃ v w : Fin i.1, ∃ a : s(v, w) ∈ (Graph i).edgeSet, r = mk v w (color ⟨_, a⟩) := by
    rcases h with rfl | rfl
    · exact ⟨_, _, edge e, rfl⟩
    · have a : s(right e, left e) ∈ (Graph i).edgeSet := by rw [Sym2.eq_swap]; exact edge e
      have he : (⟨_, edge e⟩ : ↥(Graph i).edgeSet) = ⟨_, a⟩ := Subtype.ext Sym2.eq_swap
      refine ⟨_, _, a, ?_⟩
      unfold make
      rw [he]
      rfl
  refine ⟨i.2.attach.map make, ?_, by simp, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    constructor
    · intro e he
      let a : {e // e ∈ i.2} := ⟨e, he⟩
      refine ⟨make a, List.mem_map_of_mem (List.mem_attach _ a), ?_⟩
      simp only [covers, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨rfl, rfl⟩, (color ⟨_, edge a⟩).isLt⟩
    · intro r hr t ht
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp ht
      have go (r t : Row) (hr : r = make e ∨ r = revRow (make e))
          (ht : t = make f ∨ t = revRow (make f)) : directed r t = true := by
        obtain ⟨v, w, a, rfl⟩ := oriented e r hr
        obtain ⟨x, y, b, rfl⟩ := oriented f t ht
        exact good v w x y a b
      simp only [compatible, Bool.and_eq_true]
      exact ⟨⟨go _ _ (.inl rfl) (.inl rfl), go _ _ (.inl rfl) (.inr rfl)⟩,
        ⟨go _ _ (.inr rfl) (.inl rfl), go _ _ (.inr rfl) (.inr rfl)⟩⟩
  · intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    let p (v : Fin i.1) := (v.val, (rank v).val)
    have hp (v : Fin i.1) : (bitEncode (p v)).length ≤ 3 * i.1.size + 1 := by
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only [p]
      have := Nat.size_le_size v.isLt.le
      have := Nat.size_le_size (rank v).isLt.le
      omega
    let c := color ⟨_, edge e⟩
    have hc : c.val.size ≤ 1 := Nat.size_le.mpr c.isLt
    change (delimit (bitEncode (p (left e))) ++
      (delimit (bitEncode (p (right e))) ++ bitEncode c.val)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hp (left e)
    have := hp (right e)
    omega

/-! ### Reading the certificate on bit strings -/

private def readPair (p : List Bool) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readRow (r : List Bool) : Row :=
  (readPair (firstFrame r), readPair (firstFrame (afterFrame r)),
    decodeNat (afterFrame (afterFrame r)))

private theorem readPair_eq {p : List Bool} {e : ℕ × ℕ} (h : bitDecode p = some e) :
    readPair p = e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem readRow_eq {r : List Bool} {a : Row} (h : bitDecode r = some a) :
    readRow r = a := by
  obtain ⟨u, v, c⟩ := a
  obtain ⟨hu, ht⟩ := decode_pair_fields h
  obtain ⟨hv, hc⟩ := decode_pair_fields ht
  exact Prod.ext (readPair_eq hu) (Prod.ext (readPair_eq hv) (Option.some.inj hc))

private def checkRaw (es rs : List Bool) : Bool :=
  allF (fun s e => anyF (fun p r => covers (readPair p) (readRow r)) e s) rs es &&
    allF (fun s r => allF (fun p t => compatible (readRow p) (readRow t)) r s) rs rs

private theorem checkRaw_eq {es rs : List Bool} {E : List (ℕ × ℕ)} {R : List Row}
    (he : bitDecode es = some E) (hr : bitDecode rs = some R) : checkRaw es rs = check E R := by
  unfold checkRaw check
  congr 1
  · apply allF_decode he
    intro e a ha
    apply anyF_decode hr
    intro r b hb
    rw [readPair_eq ha, readRow_eq hb]
  · apply allF_decode hr
    intro r a ha
    apply allF_decode hr
    intro t b hb
    rw [readRow_eq ha, readRow_eq hb]

private theorem polyDirected {u v c x y d : List Bool → List Bool}
    (hu : IsPolyTime u) (hv : IsPolyTime v) (hc : IsPolyTime c)
    (hx : IsPolyTime x) (hy : IsPolyTime y) (hd : IsPolyTime d) :
    IsPolyTime fun s => directed (readPair (u s), readPair (v s), decodeNat (c s))
      (readPair (x s), readPair (y s), decodeNat (d s)) := by
  have a := hu.comp polyAfterFrame
  have b := hv.comp polyAfterFrame
  have j := hx.comp polyAfterFrame
  have k := hy.comp polyAfterFrame
  exact combine Bool.and (combine (· == ·)
    (polyNatEq (hu.comp polyFirstFrame) (hx.comp polyFirstFrame)) (polyNatEq a j))
    (polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt a j) (polyNatLt j b)) (polyNatLt b k)) (polyNatEq hc hd)))

private theorem polyCheckRaw {es rs : List Bool → List Bool} (he : IsPolyTime es)
    (hr : IsPolyTime rs) : IsPolyTime fun s => checkRaw (es s) (rs s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := f.comp f
  have v := (f.comp a).comp f
  have c := (f.comp a).comp a
  have x := a.comp f
  have y := (a.comp a).comp f
  have d := (a.comp a).comp a
  have hcov : IsPolyTime fun s => covers (readPair (firstFrame s)) (readRow (afterFrame s)) := by
    have hlt := polyNatLt d (polyConst (encodeNat 2))
    simp only [decode_encodeNat] at hlt
    exact combine Bool.and (combine Bool.and (polyNatEq (x.comp f) u)
      (polyNatEq (y.comp f) (f.comp a))) hlt
  have hcmp : IsPolyTime fun s => compatible (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyDirected u v c x y d) (polyDirected u v c y x d))
      (combine Bool.and (polyDirected v u c x y d) (polyDirected v u c y x d))
  exact combine Bool.and (polyAllF (P := fun s e => anyF
    (fun p r => covers (readPair p) (readRow r)) e s)
    (polyAnyF (P := fun p r => covers (readPair p) (readRow r)) hcov a f) hr he)
    (polyAllF (P := fun s r => allF (fun p t => compatible (readRow p) (readRow t)) r s)
      (polyAllF (P := fun p t => compatible (readRow p) (readRow t)) hcmp a f) hr hr)

/-! ### Well-formedness and the combined verifier -/

open GraphColoring.Verification (gcCheck graphColoringDec_iff witnessBound)

private def coloringInput (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)

private theorem coloringInput_decode {x : List Bool} {i : BookThicknessTwoInstance}
    (hx : bitDecode x = some i) :
    bitDecode (coloringInput x) = some (i.1, i.2, i.1) := by
  obtain ⟨n, es⟩ := i
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [coloringInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, Option.map_some]

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BookThicknessTwoInstance) q.1).isSome &&
    gcCheck (coloringInput q.1) (firstFrame q.2) &&
    (bitDecode (α := List Row) (afterFrame q.2)).isSome &&
    checkRaw (afterFrame q.1) (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable BookThicknessTwoInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list pair)
  have cert : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod pair (polyDecodable_prod pair polyDecodable_nat))
  have ci : IsPolyTime coloringInput :=
    polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)
  have gc := (StreamScan.polyPair (x.comp ci) (w.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have raw := combine Bool.and (combine Bool.and (combine Bool.and (inst _ x) gc)
    (cert _ (w.comp polyAfterFrame))) (polyCheckRaw (x.comp polyAfterFrame) (w.comp polyAfterFrame))
  refine polyFromRaw raw fun ⟨a, b⟩ => ?_
  have h : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem short {x : List Bool} {i : BookThicknessTwoInstance}
    (hx : bitDecode x = some i) {rs : List Row} (hlen : rs.length = i.2.length)
    (hb : ∀ r ∈ rs, (bitEncode r).length ≤ 12 * i.1.size + 7) {w : List Bool}
    (hw : w.length ≤ witnessBound.eval (coloringInput x).length) :
    (delimit w ++ bitEncode rs).length ≤
      (Polynomial.C 160 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hrows : ∀ l : List Row, (∀ r ∈ l, (bitEncode r).length ≤ 12 * i.1.size + 7) →
      (bitEncode l).length ≤ l.length * (24 * i.1.size + 15) := by
    intro l h
    induction l with
    | nil => exact Nat.zero_le _
    | cons r l ih =>
      have ht := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
      have hr := h r List.mem_cons_self
      change (delimit (bitEncode r) ++ bitEncode l).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul l.length]
      omega
  have hl : rs.length ≤ x.length := hlen.le.trans (decoded_snd_list_length_le hx)
  have hfields : i.1.size ≤ x.length + 1 ∧ (coloringInput x).length ≤ 2 * x.length := by
    obtain ⟨n, es⟩ := i
    obtain ⟨p, t, rfl, hn, -⟩ := decoded_pair_parts hx
    have hsize : n.size ≤ p.length + 1 := by
      rw [← (Option.some.inj hn : decodeNat p = n), ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    simp only [coloringInput, firstFrame_delimit, afterFrame_delimit, List.length_append,
      length_delimit]
    omega
  have h₁ : (bitEncode rs).length ≤ x.length * (24 * (x.length + 1) + 15) :=
    (hrows rs hb).trans (Nat.mul_le_mul hl (by omega))
  rw [GraphColoring.Verification.eval_witnessBound] at hw
  have h₂ : w.length ≤ 15 * (2 * x.length + 1) ^ 2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith only [h₁, h₂]

/-- **BOOK THICKNESS AT MOST 2 belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bookThicknessTwo_mem_NP :
    bookThicknessTwoDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 160 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BookThicknessTwoInstance) x with
  | none => simp [bookThicknessTwoDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    have he := (decode_pair_fields hx).2
    have hi := coloringInput_decode hx
    simp only [bookThicknessTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hcheck, hlen, hb⟩ := complete hw hf
      have gc : GraphColoring.graphColoringDec (coloringInput x) = true := by
        simp only [GraphColoring.graphColoringDec, hi, decide_eq_true_eq]
        exact ⟨hw, by simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (n, es, n)).colorable_of_fintype⟩
      obtain ⟨w, hbound, hpass⟩ := (graphColoringDec_iff _).mp gc
      refine ⟨delimit w ++ bitEncode rs, short hx hlen hb hbound, ?_⟩
      simp only [verify, hx, firstFrame_delimit, afterFrame_delimit, hpass, bitDecode_bitEncode,
        Option.isSome_some, Bool.true_and, checkRaw_eq he (bitDecode_bitEncode rs), hcheck]
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true, hx, Option.isSome_some, true_and] at h
      obtain ⟨⟨hgc, hr⟩, hc⟩ := h
      obtain ⟨rs, hd⟩ := Option.isSome_iff_exists.mp hr
      rw [checkRaw_eq he hd] at hc
      refine ⟨?_, sound hc⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [gcCheck, hi, hw] at hgc
      | some cs =>
        have hok : GraphColoring.Verification.ok n n es cs = true := by
          simpa [gcCheck, hi, hw] using hgc
        exact (GraphColoring.Verification.sound hok).1

end MetaMathlibExt.Complexity.NPComplete.BookThicknessTwo
