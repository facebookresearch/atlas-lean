/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalGraphSandwichDefs
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Interval graph sandwich belongs to NP

The verifier checks a sparse list of vertex labels and pairs of closed interval endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open IntervalGraphCompletionLineGraphs (Pair meets listed interval_labels intersects)
open MinimumEquivalentDigraph (DAdj arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw pairEqRaw
  polyPairEqRaw exists_polyNodupPairs length_encode_list_le size_decodeNat_le)
open ClosureCertificatesRaw (fstEqRaw polyFstEqRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := ℕ × Pair
private abbrev Bits := List Bool

private def simple (n : ℕ) (E : List Pair) : Bool :=
  decide E.Nodup && E.all fun e => arcOk n e && !DAdj E e.2 e.1

private def edge (E : List Pair) (u v : ℕ) : Bool := DAdj E u v || DAdj E v u

private def compatible (a b : Row) (required allowed : Bool) : Bool :=
  let overlap := !decide (a.2.2 < b.2.1) && !decide (b.2.2 < a.2.1)
  decide (a.1 = b.1) || ((!required || overlap) && (!overlap || allowed))

private def check (n : ℕ) (E F : List Pair) (L : List Row) : Bool :=
  simple n E && simple n F && E.all (fun e => edge F e.1 e.2) &&
    E.all (fun e => L.any (fun a => decide (a.1 = e.1)) && L.any (fun b => decide (b.1 = e.2))) &&
    L.all fun a => !decide (a.2.2 < a.2.1) && L.all fun b =>
      compatible a b (edge E a.1 b.1) (edge F a.1 b.1)

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := IntervalGraphSandwichInstance) q.1, bitDecode (α := List Row) q.2 with
  | some (n, E, F), some L => check n E F L
  | _, _ => false

private theorem compatible_iff (a b : Row) (E F : List Pair) :
    compatible a b (edge E a.1 b.1) (edge F a.1 b.1) = true ↔
      (a.1 ≠ b.1 → (listed E a.1 b.1 → meets a.2 b.2) ∧ (meets a.2 b.2 → listed F a.1 b.1)) := by
  simp only [compatible, meets, listed, edge, DAdj, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, List.contains_iff_mem]
  grind

private theorem check_iff (n : ℕ) (E F : List Pair) (L : List Row) :
    check n E F L = true ↔ WellFormed (n, E, F) ∧
      (∀ e ∈ E, (∃ a ∈ L, a.1 = e.1) ∧ ∃ b ∈ L, b.1 = e.2) ∧
      ∀ a ∈ L, a.2.1 ≤ a.2.2 ∧ ∀ b ∈ L, a.1 ≠ b.1 →
        (listed E a.1 b.1 → meets a.2 b.2) ∧ (meets a.2 b.2 → listed F a.1 b.1) := by
  simp only [check, WellFormed, simple, arcOk, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt,
    compatible_iff, and_assoc]
  simp only [edge, Bool.or_eq_true, DAdj, Bool.eq_false_iff, List.contains_iff_mem, ne_eq]

/-! ### Extending a sparse certificate -/

private theorem sound {n : ℕ} {E F : List Pair} {L : List Row} (h : check n E F L = true) :
    WellFormed (n, E, F) ∧ IntervalGraphSandwichFeasible (n, E, F) := by
  classical
  obtain ⟨hw, hc, hp⟩ := (check_iff ..).mp h
  let present (u : Fin n) := ∃ p : Pair, (u.val, p) ∈ L
  let m := L.toFinset.sup fun a => a.2.2
  let t (u : Fin n) := if h : present u then h.choose else (m + u.val + 1, m + u.val + 1)
  have row (u : Fin n) (hu : present u) : (u.val, t u) ∈ L := by
    simpa only [t, dite_eq_left hu] using hu.choose_spec
  have bound (u : Fin n) (hu : present u) : (t u).2 ≤ m :=
    Finset.le_sup (f := fun a : Row => a.2.2) (List.mem_toFinset.mpr (row u hu))
  have valid (u : Fin n) : (t u).1 ≤ (t u).2 := by
    by_cases hu : present u
    · exact (hp _ (row u hu)).1
    simp [t, hu]
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => u ≠ v ∧ meets (t u) (t v)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  refine ⟨hw, H, ?_, ?_, ?_⟩
  · have ends (u v : Fin n) (he : (u.val, v.val) ∈ E) : present u ∧ present v := by
      obtain ⟨⟨a, ha, hu⟩, b, hb, hv⟩ := hc _ he
      exact ⟨⟨a.2, by rw [← show a.1 = u.val from hu]; exact ha⟩,
        ⟨b.2, by rw [← show b.1 = v.val from hv]; exact hb⟩⟩
    intro u v huv
    obtain ⟨hu, hv⟩ : present u ∧ present v := huv.2.elim (ends u v) fun h => (ends v u h).symm
    exact ⟨huv.ne, ((hp _ (row u hu)).2 _ (row v hv) (Fin.val_ne_of_ne huv.ne)).1 huv.2⟩
  · intro u v huv
    have hn := Fin.val_ne_of_ne huv.ne
    have hm : (t u).1 ≤ (t v).2 ∧ (t v).1 ≤ (t u).2 := huv.2
    refine ⟨huv.ne, ?_⟩
    by_cases hu : present u <;> by_cases hv : present v
    · exact ((hp _ (row u hu)).2 _ (row v hv) hn).2 hm
    · have := bound u hu
      simp only [t, dite_eq_right hv] at hm this
      omega
    · have := bound v hv
      simp only [t, dite_eq_right hu] at hm this
      omega
    · simp only [t, dite_eq_right hu, dite_eq_right hv] at hm
      omega
  · have hr (u : Fin n) : ((t u).1 : ℝ) ≤ (t u).2 := Nat.cast_le.mpr (valid u)
    refine ⟨fun u => (t u).1, fun u => (t u).2, hr, fun u v huv => ?_⟩
    rw [intersects (hr u) (hr v), Nat.cast_le, Nat.cast_le]
    exact and_iff_right huv

/-! ### Restricting a ranked interval model -/

private theorem complete {x : Bits} {n : ℕ} {E F : List Pair} (hx : bitDecode x = some (n, E, F))
    (hw : WellFormed (n, E, F)) (hf : IntervalGraphSandwichFeasible (n, E, F)) :
    ∃ L : List Row, check n E F L = true ∧ (bitEncode L).length ≤ 64 * (x.length + 1) ^ 2 := by
  obtain ⟨H, hlo, hhi, hH⟩ := hf
  obtain ⟨t, ht, ha⟩ := interval_labels hH
  let ends := E.flatMap fun e => [e.1, e.2]
  let row (u : ℕ) : Row := (u, if h : u < n then t ⟨u, h⟩ else (0, 0))
  let L := ends.map row
  have fromVertex (a : Row) (h : a ∈ L) : ∃ u : Fin n, a = (u.val, t u) := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨h₁, h₂, -⟩ := hw.1.2 e he
    have hlt : v < n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> assumption
    exact ⟨⟨v, hlt⟩, by simp [row, hlt]⟩
  refine ⟨L, (check_iff ..).mpr ⟨hw, ?_, ?_⟩, ?_⟩
  · intro e he
    have h₁ : e.1 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
    have h₂ : e.2 ∈ ends := List.mem_flatMap.mpr ⟨e, he, by simp⟩
    exact ⟨⟨_, List.mem_map_of_mem (f := row) h₁, rfl⟩, _, List.mem_map_of_mem (f := row) h₂, rfl⟩
  · intro a h
    obtain ⟨u, rfl⟩ := fromVertex a h
    refine ⟨(ht u).2.2, ?_⟩
    intro b h' hne
    obtain ⟨v, rfl⟩ := fromVertex b h'
    have huv : u ≠ v := fun e => hne (congrArg Fin.val e)
    exact ⟨fun he => (ha u v huv).mp (hlo ⟨huv, he⟩),
      fun hm => (hhi ((ha u v huv).mpr hm)).2⟩
  · have hlen : L.length ≤ 2 * x.length := by
      simpa [L, ends, List.length_flatMap, Nat.mul_comm] using
        Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx)
    have hn : n.size ≤ x.length + 1 := by
      obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
      rw [← (show decodeNat p = n from Option.some.inj hp), List.length_append, length_delimit]
      have := size_decodeNat_le p
      omega
    have small (a : ℕ) (h : a < 2 * n) : a.size ≤ x.length + 2 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      have := Nat.size_le.mp hn
      omega
    refine (length_encode_list_le L (5 * (x.length + 2) + 2) ?_).trans
      ((Nat.mul_le_mul_right _ hlen).trans ?_)
    · intro a h
      obtain ⟨u, rfl⟩ := fromVertex a h
      change (delimit (bitEncode u.val) ++ bitEncode (t u)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      have := Nat.size_le_size u.isLt.le
      have := small _ (ht u).1
      have := small _ (ht u).2.1
      omega
    · nlinarith

/-! ### Running the verifier on arbitrary encodings -/

private def arcRaw (E u v : Bits) := anyF pairEqRaw (delimit u ++ v) E

private def edgeRaw (E u v : Bits) := arcRaw E u v || arcRaw E v u

-- `nd` checks that ordered pairs are distinct. We check reversed edges separately.
private def simpleRaw (nd : Bits → Bool) (N E : Bits) :=
  nd E && allF (fun c e => arcOkRaw (firstFrame c) e &&
    !arcRaw (afterFrame c) (afterFrame e) (firstFrame e)) (delimit N ++ E) E

private def coversRaw (L e : Bits) :=
  anyF fstEqRaw (firstFrame e) L && anyF fstEqRaw (afterFrame e) L

private def readRow (x : Bits) : Row :=
  (decodeNat (firstFrame x), decodeNat (firstFrame (afterFrame x)),
    decodeNat (afterFrame (afterFrame x)))

-- The inner loop receives the two graphs and the first row in its context.
private def compatibleRaw (c y : Bits) :=
  let x := afterFrame c
  let query (E : Bits) := edgeRaw E (firstFrame x) (firstFrame y)
  compatible (readRow x) (readRow y) (query (firstFrame (firstFrame c)))
    (query (afterFrame (firstFrame c)))

private def rowRaw (c x : Bits) :=
  !decide ((readRow x).2.2 < (readRow x).2.1) &&
    allF compatibleRaw (delimit (firstFrame c) ++ x) (afterFrame c)

private def raw (nd : Bits → Bool) (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let F := afterFrame (afterFrame x)
  (bitDecode (α := IntervalGraphSandwichInstance) x).isSome &&
    (bitDecode (α := List Row) w).isSome &&
    (simpleRaw nd N E && simpleRaw nd N F &&
      allF (fun f e => edgeRaw f (firstFrame e) (afterFrame e)) F E && allF coversRaw w E &&
      allF rowRaw (delimit (delimit E ++ F) ++ w) w)

private theorem arcRaw_eq {R : Bits} {E : List Pair} (he : bitDecode R = some E) (p q : Bits) :
    arcRaw R p q = DAdj E (decodeNat p) (decodeNat q) := by
  rw [arcRaw, anyF_decode he (Q := fun a => a == (decodeNat p, decodeNat q))]
  · exact List.any_beq'
  · intro e a ha
    obtain ⟨hu, hv⟩ := decode_pair_fields ha
    simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, beq_eq_decide, Prod.ext_iff, Bool.decide_and]

private theorem simpleRaw_eq {nd : Bits → Bool}
    (spec : ∀ x (E : List Pair), bitDecode x = some E → (nd x = true ↔ E.Nodup))
    {N R : Bits} {n : ℕ} {E : List Pair} (hn : bitDecode N = some n) (he : bitDecode R = some E) :
    simpleRaw nd N R = simple n E := by
  unfold simpleRaw simple
  congr 1
  · exact Bool.eq_iff_iff.mpr ((spec _ _ he).trans decide_eq_true_iff.symm)
  refine allF_decode he fun e a ha => ?_
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  rw [firstFrame_delimit, afterFrame_delimit, arcOkRaw_eq N ha, arcRaw_eq he,
    Option.some.inj hn, Option.some.inj hu, Option.some.inj hv]

private theorem readRow_eq {x : Bits} {a : Row} (hx : bitDecode x = some a) : readRow x = a := by
  obtain ⟨hv, hp⟩ := decode_pair_fields hx
  obtain ⟨hl, hr⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj hv) (Prod.ext (Option.some.inj hl) (Option.some.inj hr))

private theorem raw_eq {nd : Bits → Bool}
    (spec : ∀ x (E : List Pair), bitDecode x = some E → (nd x = true ↔ E.Nodup)) (x w : Bits) :
    raw nd x w = verify (x, w) := by
  cases hx : bitDecode (α := IntervalGraphSandwichInstance) x with
  | none => simp [raw, verify, hx]
  | some i =>
    obtain ⟨n, E, F⟩ := i
    cases hw : bitDecode (α := List Row) w with
    | none => simp [raw, verify, hx, hw]
    | some L =>
      obtain ⟨hn, ht⟩ := decode_pair_fields hx
      obtain ⟨he, hf⟩ := decode_pair_fields ht
      simp only [raw, verify, hx, hw, Option.isSome_some, Bool.true_and, check,
        simpleRaw_eq spec hn he, simpleRaw_eq spec hn hf]
      congr 1
      · congr 1
        · congr 1
          refine allF_decode he fun e a ha => ?_
          obtain ⟨hu, hv⟩ := decode_pair_fields ha
          simp only [edgeRaw, arcRaw_eq hf, Option.some.inj hu, Option.some.inj hv, edge]
        · refine allF_decode he fun e a ha => ?_
          obtain ⟨hu, hv⟩ := decode_pair_fields ha
          unfold coversRaw
          congr 1 <;> refine anyF_decode hw fun z b hb => ?_ <;>
            simp only [fstEqRaw, Option.some.inj (decode_pair_fields hb).1,
              Option.some.inj hu, Option.some.inj hv]
      · refine allF_decode hw fun y a ha => ?_
        simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, readRow_eq ha]
        congr 1
        refine allF_decode hw fun z b hb => ?_
        simp only [compatibleRaw, firstFrame_delimit, afterFrame_delimit, readRow_eq ha,
          readRow_eq hb, edgeRaw, arcRaw_eq he, arcRaw_eq hf, edge,
          Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields hb).1]

/-! ### Polynomial time -/

private theorem polyEdgeRaw {E u v : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => edgeRaw (E s) (u s) (v s) :=
  combine Bool.or (polyAnyF polyPairEqRaw (polyPack hu hv) he)
    (polyAnyF polyPairEqRaw (polyPack hv hu) he)

private theorem polySimpleRaw {nd : Bits → Bool} {N E : Bits → Bits} (hd : IsPolyTime nd)
    (hn : IsPolyTime N) (he : IsPolyTime E) : IsPolyTime fun s => simpleRaw nd (N s) (E s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have rev := polyAnyF polyPairEqRaw (polyPack (g.comp g) (g.comp f)) (f.comp g)
  have arc := (polyPack (f.comp f) g).comp polyArcOkRaw
  have ok : IsPolyTime fun s => arcOkRaw (firstFrame (firstFrame s)) (afterFrame s) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using arc
  exact combine Bool.and (he.comp hd) (polyAllF (P := fun c e => arcOkRaw (firstFrame c) e &&
    !arcRaw (afterFrame c) (afterFrame e) (firstFrame e))
    (combine Bool.and ok (polyNotB rev)) (polyPack hn he) he)

private theorem polyCompatibleRaw :
    IsPolyTime fun s => compatibleRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have x := f.comp g
  have u := x.comp f
  have v := g.comp f
  have req := polyEdgeRaw ((f.comp f).comp f) u v
  have allow := polyEdgeRaw ((f.comp f).comp g) u v
  have a := x.comp g
  have b := g.comp g
  have ov := combine Bool.and (polyNotB (polyNatLt (a.comp g) (b.comp f)))
    (polyNotB (polyNatLt (b.comp g) (a.comp f)))
  exact combine Bool.or (polyNatEq u v) (combine Bool.and (combine Bool.or (polyNotB req) ov)
    (combine Bool.or (polyNotB ov) allow))

private theorem polyRaw {nd : Bits → Bool} {X W : Bits → Bits} (hd : IsPolyTime nd)
    (hx : IsPolyTime X) (hw : IsPolyTime W) : IsPolyTime fun s => raw nd (X s) (W s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have edges := polyDecodable_list pair
  have inst := polyDecodable_prod nat (polyDecodable_prod edges edges)
  have cert := polyDecodable_list (polyDecodable_prod nat pair)
  have n := hx.comp f
  have e := (hx.comp g).comp f
  have a := (hx.comp g).comp g
  have graphs := combine Bool.and (polySimpleRaw hd n e) (polySimpleRaw hd n a)
  have sub := polyAllF (P := fun r p => edgeRaw r (firstFrame p) (afterFrame p))
    (polyEdgeRaw f (g.comp f) (g.comp g)) a e
  have key := polyFstEqRaw f g
  have cov : IsPolyTime fun s => coversRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF key (g.comp f) f) (polyAnyF key (g.comp g) f)
  have p := g.comp g
  have row : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyNatLt (p.comp g) (p.comp f)))
      (polyAllF polyCompatibleRaw (polyPack (f.comp f) g) (f.comp g))
  exact combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw))
    (combine Bool.and (combine Bool.and (combine Bool.and graphs sub) (polyAllF cov hw e))
      (polyAllF row (polyPack (polyPack e a) hw) hw))

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨nd, hd, spec⟩ := exists_polyNodupPairs
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (polyRaw hd (polyFirstFrame.comp hu) (polyAfterFrame.comp hu))
  rintro ⟨x, w⟩
  change raw nd (StreamScan.unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (StreamScan.unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode, raw_eq spec]

/-- **INTERVAL GRAPH SANDWICH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem intervalGraphSandwich_mem_NP :
    intervalGraphSandwichDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  unfold intervalGraphSandwichDec
  cases hx : bitDecode (α := IntervalGraphSandwichInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, E, F⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, h, hb⟩ := complete hx hw hf
      exact ⟨bitEncode L, by simpa using hb, by simpa [verify, hx] using h⟩
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := List Row) w with
      | none => simp [verify, hd] at hw
      | some L => exact sound (L := L) (by simpa [verify, hx, hd] using hw)

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich
