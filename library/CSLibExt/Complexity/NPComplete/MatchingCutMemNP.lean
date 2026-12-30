/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MatchingCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MATCHING CUT belongs to NP

A certificate `(b, R)` for an instance `(n, E)` is a number `b` and a list `R` of numbers; it
describes the coloring that colors red (`true`) the vertices whose numbers are listed in `R`, and
blue (`false`) every other vertex. The check `check (n, E) (b, R)` asks

* that no edge of `E` is repeated or listed in both orders, and that every edge has two distinct
  ends below `n`: this is GRAPH COLORING's sparse check `GraphColoring.Verification.ok n n E E`
  on the instance `(n, E, n)` with the color pairs `E`, which colors every end of an edge by its
  own number;
* that some number listed in `R` is below `n`: some vertex is red;
* that `b < n` and that `b` is not listed in `R`: the vertex `b` is blue;
* that any two edges of `E` whose ends have different colors and that share an end have the
  same other end (`cutOk`): when the first condition holds, this is the last condition of
  `IsDecomposition` for the coloring.

* `check_sound`: a passing certificate `(b, R)` gives a well-formed instance and a decomposition,
  the coloring that colors red exactly the vertices listed in `R`.
* `check_complete`: a well-formed instance with a decomposition has a passing certificate, a
  blue vertex together with a red vertex and the red ends of the edges; for a bit string `x` that
  decodes to the instance it has at most `4 (|x| + 1)²` bits.
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops
  over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and with GRAPH COLORING's
  verifier `GraphColoring.Verification.gcCheck` (`polyCheckRaw`); `checkRaw_eq` relates it to
  `check`.
* `matchingCut_mem_NP`: MATCHING CUT belongs to NP.

The verifier layer (`verify`, `verify_of_decode`, `verify_of_decode_none_left`,
`verify_of_decode_none_right` and `polyVerify`) is adapted from the private declarations of the
same names in `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, whose raw check,
soundness, completeness and certificate bound were also the models of the ones here. The
edge-list conditions are read with `GraphColoring.Verification.gcCheck` on the raw instance
`MaximumLeafSpanningTree.gcInst`, with the edge list as its own colors
(`MaximumLeafSpanningTree.gcCheck_eq`, `InducedPath.ok_self`). Membership of a raw number in a
raw list is `ClosureCertificatesRaw.natMemRaw` (`ClosureCertificatesRaw.natMemRaw_eq`,
`ClosureCertificatesRaw.polyNatMemRaw`), and the binary size of a decoded number is bounded with
`MinimumEquivalentDigraph.size_decodeNat_le`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatchingCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
  (natMemRaw natMemRaw_eq polyNatMemRaw)

/-! ### The check on decoded instances -/

/-- The edges `e` and `f`, for the coloring that colors red the vertices listed in `R`: if the two
ends of `e` have different colors, the two ends of `f` have different colors, and an end of `e` is
an end of `f`, then the other end of `e` is the other end of `f`. -/
private def cutOk (R : List ℕ) (e f : ℕ × ℕ) : Bool :=
  !((R.contains e.1 != R.contains e.2) && (R.contains f.1 != R.contains f.2)) ||
    ((!decide (e.1 = f.1) || decide (e.2 = f.2)) && (!decide (e.1 = f.2) || decide (e.2 = f.1)) &&
      (!decide (e.2 = f.1) || decide (e.1 = f.2)) && (!decide (e.2 = f.2) || decide (e.1 = f.1)))

/-- The check on a decoded instance `(n, E)` and a decoded certificate `(b, R)`. -/
private def check (i : MatchingCutInstance) (c : ℕ × List ℕ) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 i.2 && c.2.any (fun r => decide (r < i.1)) &&
    decide (c.1 < i.1) && !c.2.contains c.1 && i.2.all fun e => i.2.all (cutOk c.2 e)

/-- If `cutOk R` holds for every two edges of `E`, then an edge joining `a` to `b` and an edge
joining `a` to `b'`, each listed in either order, such that `b` and `b'` both have a color
different from that of `a`, have `b = b'`. -/
private theorem eq_of_cutOk {R : List ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, ∀ f ∈ es, cutOk R e f = true) {a b b' : ℕ}
    (hab : (a, b) ∈ es ∨ (b, a) ∈ es) (hab' : (a, b') ∈ es ∨ (b', a) ∈ es)
    (hc : R.contains b ≠ R.contains a) (hc' : R.contains b' ≠ R.contains a) : b = b' := by
  rcases hab with hab | hab <;> rcases hab' with hab' | hab' <;>
    have := h _ hab _ hab' <;>
    simp only [cutOk, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at this <;>
    grind

/-- **Soundness.** A passing certificate `(b, R)` gives a well-formed instance and the
decomposition that colors red exactly the vertices listed in `R`. -/
private theorem check_sound {i : MatchingCutInstance} {c : ℕ × List ℕ} (h : check i c = true) :
    WellFormed i ∧ MatchingCutFeasible i := by
  obtain ⟨n, es⟩ := i
  obtain ⟨b, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hok, r, hrR, hrn⟩, hb⟩, hbR⟩, hcut⟩ := h
  refine ⟨(GraphColoring.Verification.sound hok).1, fun v => R.contains v,
    ⟨⟨r, hrn⟩, List.contains_iff_mem.2 hrR⟩, ⟨⟨b, hb⟩, hbR⟩, fun v w₁ w₂ h₁ h₂ hc₁ hc₂ => ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  exact Fin.ext (eq_of_cutOk hcut h₁.2 h₂.2 hc₁ hc₂)

/-- The certificate built from a coloring `col` of the vertices `0, …, n - 1` and two vertices
`vr` and `vb`: the number of `vb`, and the list of the number of `vr` followed by the ends of the
edges of `E`, in order, that `col` colors red. -/
private def certificateOf (n : ℕ) (es : List (ℕ × ℕ)) (col : Fin n → Bool) (vr vb : Fin n) :
    ℕ × List ℕ :=
  (vb, (vr : ℕ) :: (es.flatMap fun e => [e.1, e.2]).filter
    fun v => if hv : v < n then col ⟨v, hv⟩ else false)

/-- A well-formed instance `(n, E)` with a decomposition `col`, a vertex `vr` that `col` colors
red and a vertex `vb` that `col` colors blue passes the certificate `certificateOf n E col vr vb`.
-/
private theorem check_certificateOf {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    {col : Fin n → Bool} (hdec : IsDecomposition (Graph (n, es)) col) {vr vb : Fin n}
    (hvr : col vr = true) (hvb : col vb = false) :
    check (n, es) (certificateOf n es col vr vb) = true := by
  have hwf := hw.2
  set side : ℕ → Bool := fun v => if hv : v < n then col ⟨v, hv⟩ else false with hside
  set R := (vr : ℕ) :: (es.flatMap fun e => [e.1, e.2]).filter side with hR
  have hcol : ∀ v (hv : v < n), side v = col ⟨v, hv⟩ := fun v hv => by simp [hside, hv]
  have hsr : side vr = true := by rw [hcol _ vr.isLt]; exact hvr
  have hsb : side vb = false := by rw [hcol _ vb.isLt]; exact hvb
  -- On the ends of the edges, being listed in `R` is the color.
  have hend : ∀ e ∈ es, ∀ v, (v = e.1 ∨ v = e.2) → R.contains v = side v := by
    intro e he v hv
    cases hs : side v with
    | true =>
      refine List.contains_iff_mem.2 (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨?_, hs⟩))
      exact List.mem_flatMap.2 ⟨e, he, by rcases hv with rfl | rfl <;> simp⟩
    | false =>
      refine Bool.eq_false_iff.2 fun hc => ?_
      rcases List.mem_cons.1 (List.contains_iff_mem.1 hc) with rfl | hm
      · rw [hsr] at hs; exact absurd hs (by simp)
      · rw [(List.mem_filter.1 hm).2] at hs; exact absurd hs (by simp)
  -- Two edges at a vertex `a` whose other ends `b`, `b'` both have the other color: `b = b'`.
  have key : ∀ a b b', ((a, b) ∈ es ∨ (b, a) ∈ es) → ((a, b') ∈ es ∨ (b', a) ∈ es) →
      side b ≠ side a → side b' ≠ side a → b = b' := by
    intro a b b' h h' hc hc'
    have lt : ∀ {u v}, ((u, v) ∈ es ∨ (v, u) ∈ es) → u < n ∧ v < n := by
      rintro u v (huv | huv)
      · exact ⟨(hwf _ huv).1, (hwf _ huv).2.1⟩
      · exact ⟨(hwf _ huv).2.1, (hwf _ huv).1⟩
    obtain ⟨ha, hb⟩ := lt h
    obtain ⟨-, hb'⟩ := lt h'
    have hadj : ∀ {u v} (hu : u < n) (hv : v < n), ((u, v) ∈ es ∨ (v, u) ∈ es) →
        side v ≠ side u → (Graph (n, es)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v hu hv huv hs
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun hEq => hs (by rw [show v = u from (congrArg Fin.val hEq).symm]), huv⟩
    have := hdec.2.2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨b', hb'⟩ (hadj ha hb h hc) (hadj ha hb' h' hc')
      (by rwa [← hcol, ← hcol]) (by rwa [← hcol, ← hcol])
    exact congrArg Fin.val this
  simp only [check, certificateOf, ← hside, ← hR, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  refine ⟨⟨⟨⟨InducedPath.ok_self (K := n) hw, vr, List.mem_cons_self, vr.isLt⟩, vb.isLt⟩, ?_⟩, ?_⟩
  · refine Bool.eq_false_iff.2 fun hc => ?_
    rcases List.mem_cons.1 (List.contains_iff_mem.1 hc) with h | hm
    · rw [Fin.ext h, hvr] at hvb; exact absurd hvb (by simp)
    · rw [(List.mem_filter.1 hm).2] at hsb; exact absurd hsb (by simp)
  · intro e he f hf
    rw [cutOk, hend e he e.1 (Or.inl rfl), hend e he e.2 (Or.inr rfl), hend f hf f.1 (Or.inl rfl),
      hend f hf f.2 (Or.inr rfl)]
    by_cases hce : side e.1 = side e.2
    · simp [hce]
    by_cases hcf : side f.1 = side f.2
    · simp [hcf]
    have k₁ : e.1 = f.1 → e.2 = f.2 := fun h => key e.1 e.2 f.2 (Or.inl he)
      (by rw [h]; exact Or.inl hf) (Ne.symm hce) (by rw [h]; exact Ne.symm hcf)
    have k₂ : e.1 = f.2 → e.2 = f.1 := fun h => key e.1 e.2 f.1 (Or.inl he)
      (by rw [h]; exact Or.inr hf) (Ne.symm hce) (by rw [h]; exact hcf)
    have k₃ : e.2 = f.1 → e.1 = f.2 := fun h => key e.2 e.1 f.2 (Or.inr he)
      (by rw [h]; exact Or.inl hf) hce (by rw [h]; exact Ne.symm hcf)
    have k₄ : e.2 = f.2 → e.1 = f.1 := fun h => key e.2 e.1 f.1 (Or.inr he)
      (by rw [h]; exact Or.inr hf) hce (by rw [h]; exact hcf)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    right
    grind

-- The vertex count is written in binary, so a list with a color for every vertex need not be
-- polynomially short in the encoding; the certificate lists the red vertices instead. Its red list
-- has at most `2 |E| + 1` numbers, all below `n`, so its length is polynomial in the length of the
-- encoding however large `n` is.
/-- **The certificate is short.** On a bit string `x` that decodes to an instance `(n, E)`, the
certificate built from any coloring and any two vertices has at most `4 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (col : Fin n → Bool) (vr vb : Fin n) :
    (bitEncode (certificateOf n es col vr vb)).length ≤ 4 * (x.length + 1) ^ 2 := by
  obtain ⟨N, E, rfl, hN, hE⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hsize : n.size ≤ N.length + 1 := by
    rw [← (Option.some.inj hN : decodeNat N = n)]
    exact MinimumEquivalentDigraph.size_decodeNat_le N
  have hes : es.length ≤ E.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hE
  set side : ℕ → Bool := fun v => if hv : v < n then col ⟨v, hv⟩ else false with hside
  set R : List ℕ := (vr : ℕ) :: (es.flatMap fun e => [e.1, e.2]).filter side with hR
  have hRlen : R.length ≤ 2 * es.length + 1 := by
    have := List.length_filter_le side (es.flatMap fun e => [e.1, e.2])
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul] at this
    simp only [hR, List.length_cons]
    omega
  have hRsize : ∀ r ∈ R, r.size ≤ n.size := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hm
    · exact Nat.size_le_size vr.isLt.le
    · have hs := (List.mem_filter.1 hm).2
      by_cases hrn : r < n
      · exact Nat.size_le_size hrn.le
      · simp [hside, hrn] at hs
  have hl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le R n.size hRsize
  have hb : (vb : ℕ).size ≤ n.size := Nat.size_le_size vb.isLt.le
  change (delimit (bitEncode (vb : ℕ)) ++ bitEncode R).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have h₁ : R.length * (2 * n.size + 1) ≤ (2 * E.length + 1) * (2 * N.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **Completeness.** A well-formed instance with a decomposition, decoded from a bit string `x`,
has a passing certificate of at most `4 (|x| + 1)²` bits. -/
private theorem check_complete {x : List Bool} {i : MatchingCutInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : MatchingCutFeasible i) :
    ∃ c : ℕ × List ℕ, check i c = true ∧ (bitEncode c).length ≤ 4 * (x.length + 1) ^ 2 := by
  obtain ⟨n, es⟩ := i
  obtain ⟨col, hdec⟩ := hf
  obtain ⟨⟨vr, hvr⟩, ⟨vb, hvb⟩, -⟩ := id hdec
  exact ⟨certificateOf n es col vr vb, check_certificateOf hw hdec hvr hvb,
    length_certificateOf_le hx col vr vb⟩

/-! ### The check on raw bit strings -/

/-- Whether exactly one end of the raw edge `e` has its value listed in the raw list `R`: the two
ends of `e` have different colors. -/
private def crossesRaw (R e : List Bool) : Bool :=
  natMemRaw R (firstFrame e) != natMemRaw R (afterFrame e)

/-- `cutOk` on raw bit strings, read on `delimit (delimit R ++ e) ++ f`. -/
private def cutOkRaw (c f : List Bool) : Bool :=
  !(crossesRaw (firstFrame c) (afterFrame c) && crossesRaw (firstFrame c) f) ||
    ((!decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame f)) ||
        decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame f))) &&
      (!decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame f)) ||
        decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame f))) &&
      (!decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame f)) ||
        decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame f))) &&
      (!decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame f)) ||
        decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (firstFrame f))))

/-- The check on a raw instance `x` and a raw certificate `w`. Its last conjunct takes each edge
`e`, read on `delimit (delimit R ++ E) ++ e`, and runs `cutOkRaw` on it against every edge of `E`.
-/
private def checkRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck
      (MaximumLeafSpanningTree.gcInst (firstFrame x) (afterFrame x)) (afterFrame x) &&
    anyF (fun N r => decide (decodeNat r < decodeNat N)) (firstFrame x) (afterFrame w) &&
    decide (decodeNat (firstFrame w) < decodeNat (firstFrame x)) &&
    !natMemRaw (afterFrame w) (firstFrame w) &&
    allF (fun c e => allF cutOkRaw (delimit (firstFrame c) ++ e) (afterFrame c))
      (delimit (afterFrame w) ++ afterFrame x) (afterFrame x)

/-! ### The raw check reads the decoded instance -/

/-- On a decoded list `rs` and a decoded edge `p`, `crossesRaw` compares the colors of the ends of
`p`. -/
private theorem crossesRaw_eq {R e : List Bool} {rs : List ℕ} {p : ℕ × ℕ}
    (hR : bitDecode R = some rs) (he : bitDecode e = some p) :
    crossesRaw R e = (rs.contains p.1 != rs.contains p.2) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  rw [crossesRaw, natMemRaw_eq hR, natMemRaw_eq hR,
    (Option.some.inj h₁ : decodeNat (firstFrame e) = p₁),
    (Option.some.inj h₂ : decodeNat (afterFrame e) = p₂)]

/-- On a decoded list and decoded edges, `cutOkRaw` is `cutOk`. -/
private theorem cutOkRaw_eq {R e f : List Bool} {rs : List ℕ} {p q : ℕ × ℕ}
    (hR : bitDecode R = some rs) (he : bitDecode e = some p) (hf : bitDecode f = some q) :
    cutOkRaw (delimit R ++ e) f = cutOk rs p q := by
  -- The two frames of a raw edge that decodes to `a` have the values `a.1` and `a.2`.
  have ends : ∀ {g : List Bool} {a : ℕ × ℕ}, bitDecode g = some a →
      decodeNat (firstFrame g) = a.1 ∧ decodeNat (afterFrame g) = a.2 := fun hg =>
    ⟨Option.some.inj (decode_pair_fields hg).1, Option.some.inj (decode_pair_fields hg).2⟩
  rw [cutOkRaw, firstFrame_delimit, afterFrame_delimit, crossesRaw_eq hR he, crossesRaw_eq hR hf,
    (ends he).1, (ends he).2, (ends hf).1, (ends hf).2]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MatchingCutInstance} {c : ℕ × List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, es⟩ := i
  obtain ⟨b, rs⟩ := c
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hB, hR⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eb : decodeNat (firstFrame w) = b := Option.some.inj hB
  rw [checkRaw, check, MaximumLeafSpanningTree.gcCheck_eq hN hE hE,
    natMemRaw_eq hR, eb, en,
    anyF_decode (Q := fun r => decide (r < n)) hR fun b' a hb => by
      rw [(Option.some.inj hb : decodeNat b' = a), en],
    allF_decode (Q := fun e => es.all (cutOk rs e)) hE fun e' e he => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      exact allF_decode hE fun f' f hf => cutOkRaw_eq hR he hf]

/-! ### The raw check is polynomial-time -/

private theorem polyCutOkRaw : IsPolyTime fun s => cutOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- `crossesRaw` scans the red list once for each end of the edge.
  have hcross : ∀ {R E : List Bool → List Bool}, IsPolyTime R → IsPolyTime E →
      IsPolyTime fun s => crossesRaw (R s) (E s) := fun hR hE =>
    combine (· != ·) (polyNatMemRaw hR (hE.comp hF)) (polyNatMemRaw hR (hE.comp hA))
  have he₁ := (hF.comp hA).comp hF
  have he₂ := (hF.comp hA).comp hA
  have hf₁ := hA.comp hF
  have hf₂ := hA.comp hA
  have cl : ∀ {a b c d : List Bool → List Bool}, IsPolyTime a → IsPolyTime b → IsPolyTime c →
      IsPolyTime d → IsPolyTime fun s =>
        !decide (decodeNat (a s) = decodeNat (b s)) || decide (decodeNat (c s) = decodeNat (d s)) :=
    fun ha hb hc hd => combine Bool.or (polyNotB (polyNatEq ha hb)) (polyNatEq hc hd)
  exact combine Bool.or
    (polyNotB (combine Bool.and (hcross (hF.comp hF) (hF.comp hA)) (hcross (hF.comp hF) hA)))
    (combine Bool.and (combine Bool.and (combine Bool.and (cl he₁ hf₁ he₂ hf₂)
      (cl he₁ hf₂ he₂ hf₁)) (cl he₂ hf₁ he₁ hf₂)) (cl he₂ hf₂ he₁ hf₁))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hX.comp hF
  have hE := hX.comp hA
  have hB := hW.comp hF
  have hR := hW.comp hA
  have hinst : IsPolyTime fun s => MaximumLeafSpanningTree.gcInst (firstFrame (X s))
      (afterFrame (X s)) := by
    simpa only [MaximumLeafSpanningTree.gcInst, List.append_assoc, Function.comp_apply] using
      polyPack hN (polyPack hE hN)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hinst hE).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hgc
    (polyAnyF (P := fun N r => decide (decodeNat r < decodeNat N)) (polyNatLt hA hF) hN hR))
    (polyNatLt hB hN))
    (polyNotB (polyNatMemRaw hR hB)))
    (polyAllF (P := fun c e => allF cutOkRaw (delimit (firstFrame c) ++ e) (afterFrame c))
      (polyAllF polyCutOkRaw (polyPack (hF.comp hF) hA) (hF.comp hA)) (polyPack hR hE) hE)

/-! ### The verifier

The declarations of this section are adapted, for this instance and certificate type, from the
private declarations of the same names in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MatchingCutInstance) q.1).isSome &&
    (bitDecode (α := ℕ × List ℕ) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {x w : List Bool} {i : MatchingCutInstance} {c : ℕ × List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Adapted from the private `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MatchingCutInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

-- Adapted from the private `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := ℕ × List ℕ) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MatchingCutInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable (ℕ × List ℕ) :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### MATCHING CUT belongs to NP -/

/-- **MATCHING CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem matchingCut_mem_NP :
    matchingCutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MatchingCutInstance) x with
  | none => simp [matchingCutDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [matchingCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      rw [verify_of_decode hx (bitDecode_bitEncode _)]
      exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := ℕ × List ℕ) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MatchingCut
