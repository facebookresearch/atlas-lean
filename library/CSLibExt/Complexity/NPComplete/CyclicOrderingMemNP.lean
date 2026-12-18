/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CyclicOrderingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fin.Tuple.Sort

/-!
# CYCLIC ORDERING belongs to NP

A certificate is a list `C` of pairs `(v, p)`, each giving the element `v` the position `p`. The
check `check i C` asks that every triple `(a, b, c)` of the instance has three distinct entries
below `n`, that `C` gives each of `a`, `b` and `c` a position, and that any positions `x`, `y`, `z`
that `C` gives `a`, `b`, `c` are in cyclic order: `x < y < z`, `y < z < x` or `z < x < y`. Only
the elements that occur in triples are listed and positions are only compared, so the certificate
stays short when `n` is large. Positions need not be distinct or below `n`, and an element may
be listed more than once.

* `check_sound`: a passing certificate gives a well-formed, feasible instance. Choose for each
  listed element one of its positions (`posOf`) and sort the elements `0, …, n - 1` by position
  with `Tuple.sort`: the inverse of the sorting permutation is a one-to-one map to `Fin n` that
  keeps every strict comparison of positions (`sort_symm_lt`).
* `check_complete`: a well-formed instance with a one-to-one map `f` putting every triple in
  cyclic order passes the certificate that lists each entry `v` of each triple with the position
  `f v` (`certificateOf`), which has at most `27 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `cyclicOrdering_mem_NP`: CYCLIC ORDERING belongs to NP.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CyclicOrdering

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: pairs `(v, p)`, each giving the element `v` the position `p`. -/
private abbrev Certificate := List (ℕ × ℕ)

/-- `x`, `y` and `z` are in cyclic order: `x < y < z`, `y < z < x` or `z < x < y`. -/
private def cyclic (x y z : ℕ) : Bool :=
  decide (x < y) && decide (y < z) || decide (y < z) && decide (z < x) ||
    decide (z < x) && decide (x < y)

/-- The entries of the triple `t` are below `n` and pairwise distinct. -/
private def distinctBelow (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.1 < n) && decide (t.2.1 < n) && decide (t.2.2 < n) &&
    !decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2)

/-- Some pair of `C` gives the element `v` a position. -/
private def hasPos (C : Certificate) (v : ℕ) : Bool :=
  C.any fun p => decide (p.1 = v)

/-- Any positions that `C` gives the three entries of `t` are in cyclic order. -/
private def inCyclicOrder (C : Certificate) (t : ℕ × ℕ × ℕ) : Bool :=
  C.all fun p => !decide (p.1 = t.1) || C.all fun q => !decide (q.1 = t.2.1) ||
    C.all fun r => !decide (r.1 = t.2.2) || cyclic p.2 q.2 r.2

/-- The check of one triple `t` of an instance with `n` elements. -/
private def tripleOk (n : ℕ) (C : Certificate) (t : ℕ × ℕ × ℕ) : Bool :=
  distinctBelow n t && hasPos C t.1 && hasPos C t.2.1 && hasPos C t.2.2 && inCyclicOrder C t

/-- The check of a certificate against a decoded instance. -/
private def check (i : CyclicOrderingInstance) (C : Certificate) : Bool :=
  i.2.all (tripleOk i.1 C)

/-! ### Soundness: sorting by position -/

open Classical in
/-- A position that `C` gives the element `v`, and `0` if it gives none. -/
private noncomputable def posOf (C : Certificate) (v : ℕ) : ℕ :=
  if h : ∃ p, (v, p) ∈ C then Classical.choose h else 0

private theorem posOf_mem {C : Certificate} {v : ℕ} (h : hasPos C v = true) :
    (v, posOf C v) ∈ C := by
  obtain ⟨q, hq, hqv⟩ := List.any_eq_true.mp h
  have hex : ∃ p, (v, p) ∈ C := ⟨q.2, by rw [← of_decide_eq_true hqv]; exact hq⟩
  rw [posOf, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Sorting by `key` keeps every strict comparison: the inverse of the sorting permutation
`Tuple.sort key` sends an element of smaller key to a smaller index. -/
private theorem sort_symm_lt {n : ℕ} {key : Fin n → ℕ} {a b : Fin n} (h : key a < key b) :
    (Tuple.sort key).symm a < (Tuple.sort key).symm b := by
  by_contra hle
  have := Tuple.monotone_sort key (not_lt.mp hle)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  omega

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : CyclicOrderingInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ CyclicOrderingFeasible i := by
  obtain ⟨n, T⟩ := i
  simp only [check, List.all_eq_true] at h
  have hok : ∀ t ∈ T, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 := by
    intro t ht
    have := h t ht
    simp only [tripleOk, distinctBelow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    tauto
  refine ⟨hok, (Tuple.sort fun a : Fin n => posOf C a).symm, Equiv.injective _,
    fun a b c habc => ?_⟩
  have ht := h _ habc
  simp only [tripleOk, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨-, ha⟩, hb⟩, hc⟩, hord⟩ := ht
  simp only [inCyclicOrder, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hord
  have hcyc : cyclic (posOf C a) (posOf C b) (posOf C c) = true := by
    rcases hord _ (posOf_mem ha) with h₁ | h₁
    · exact absurd rfl h₁
    rcases h₁ _ (posOf_mem hb) with h₂ | h₂
    · exact absurd rfl h₂
    rcases h₂ _ (posOf_mem hc) with h₃ | h₃
    · exact absurd rfl h₃
    exact h₃
  simp only [cyclic, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcyc
  rcases hcyc with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩
  · exact Or.inl ⟨sort_symm_lt h₁, sort_symm_lt h₂⟩
  · exact Or.inr (Or.inl ⟨sort_symm_lt h₁, sort_symm_lt h₂⟩)
  · exact Or.inr (Or.inr ⟨sort_symm_lt h₁, sort_symm_lt h₂⟩)

/-! ### Completeness -/

/-- The position that the map `f` gives an element below `n`, and `0` for any other number. -/
private def posBy {n : ℕ} (f : Fin n → Fin n) (v : ℕ) : ℕ :=
  if h : v < n then f ⟨v, h⟩ else 0

/-- The certificate of a map `f`: each entry `v` of each triple with the position `f v`. -/
private def certificateOf {n : ℕ} (T : List (ℕ × ℕ × ℕ)) (f : Fin n → Fin n) : Certificate :=
  T.flatMap fun t => [(t.1, posBy f t.1), (t.2.1, posBy f t.2.1), (t.2.2, posBy f t.2.2)]

private theorem mem_certificateOf {n : ℕ} {T : List (ℕ × ℕ × ℕ)} {f : Fin n → Fin n}
    {p : ℕ × ℕ} (hp : p ∈ certificateOf T f) :
    p.2 = posBy f p.1 ∧ ∃ t ∈ T, p.1 = t.1 ∨ p.1 = t.2.1 ∨ p.1 = t.2.2 := by
  simp only [certificateOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨t, ht, rfl | rfl | rfl⟩ := hp
  · exact ⟨rfl, t, ht, Or.inl rfl⟩
  · exact ⟨rfl, t, ht, Or.inr (Or.inl rfl)⟩
  · exact ⟨rfl, t, ht, Or.inr (Or.inr rfl)⟩

/-- **Completeness.** A well-formed instance with a one-to-one map putting every triple in cyclic
order passes the certificate of that map. -/
private theorem check_complete {i : CyclicOrderingInstance} (hw : WellFormed i)
    {f : Fin i.1 → Fin i.1}
    (hf : ∀ a b c : Fin i.1, ((a : ℕ), (b : ℕ), (c : ℕ)) ∈ i.2 →
      (f a < f b ∧ f b < f c) ∨ (f b < f c ∧ f c < f a) ∨ (f c < f a ∧ f a < f b)) :
    check i (certificateOf i.2 f) = true := by
  obtain ⟨n, T⟩ := i
  simp only [check, List.all_eq_true]
  intro t ht
  obtain ⟨han, hbn, hcn, hab, hac, hbc⟩ := hw t ht
  have hmem : ∀ v, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → (v, posBy f v) ∈ certificateOf T f := by
    intro v hv
    simp only [certificateOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨t, ht, ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp
  have hlisted : ∀ v, (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) → hasPos (certificateOf T f) v = true :=
    fun v hv => List.any_eq_true.mpr ⟨_, hmem v hv, by simp⟩
  have hcyc : cyclic (posBy f t.1) (posBy f t.2.1) (posBy f t.2.2) = true := by
    have h := hf ⟨t.1, han⟩ ⟨t.2.1, hbn⟩ ⟨t.2.2, hcn⟩ (by simpa using ht)
    simp only [Fin.lt_def] at h
    simp only [cyclic, posBy, han, hbn, hcn, dite_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    tauto
  simp only [tripleOk, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, hlisted _ (Or.inl rfl)⟩, hlisted _ (Or.inr (Or.inl rfl))⟩,
    hlisted _ (Or.inr (Or.inr rfl))⟩, ?_⟩
  · simp [distinctBelow, han, hbn, hcn, hab, hac, hbc]
  · simp only [inCyclicOrder, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    intro p hp
    by_cases hpa : p.1 = t.1
    · refine Or.inr fun q hq => ?_
      by_cases hqb : q.1 = t.2.1
      · refine Or.inr fun r hr => ?_
        by_cases hrc : r.1 = t.2.2
        · right
          rw [(mem_certificateOf hp).1, (mem_certificateOf hq).1, (mem_certificateOf hr).1, hpa,
            hqb, hrc]
          exact hcyc
        · exact Or.inl hrc
      · exact Or.inl hqb
    · exact Or.inl hpa

/-! ### The check on raw bit strings -/

/-- The pair `p` gives a position to the element `v`, read on `delimit v ++ p`. -/
private def forRaw (v p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat v)

/-- `x`, `y` and `z` are in cyclic order, on binary payloads. -/
private def cyclicRaw (x y z : List Bool) : Bool :=
  decide (decodeNat x < decodeNat y) && decide (decodeNat y < decodeNat z) ||
    decide (decodeNat y < decodeNat z) && decide (decodeNat z < decodeNat x) ||
    decide (decodeNat z < decodeNat x) && decide (decodeNat x < decodeNat y)

/-- The entries of a triple `t` are below `N` and pairwise distinct, read on `delimit N ++ t`. -/
private def distinctBelowRaw (N t : List Bool) : Bool :=
  decide (decodeNat (firstFrame t) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame t)) < decodeNat N) &&
    decide (decodeNat (afterFrame (afterFrame t)) < decodeNat N) &&
    !decide (decodeNat (firstFrame t) = decodeNat (firstFrame (afterFrame t))) &&
    !decide (decodeNat (firstFrame t) = decodeNat (afterFrame (afterFrame t))) &&
    !decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame (afterFrame t)))

/-- The innermost loop, read on `delimit (delimit c ++ (delimit x ++ y)) ++ r`: a pair `r` for
the element `c`, with position `z`, has `x`, `y` and `z` in cyclic order. -/
private def cycRaw₃ (k r : List Bool) : Bool :=
  !forRaw (firstFrame k) r ||
    cyclicRaw (firstFrame (afterFrame k)) (afterFrame (afterFrame k)) (afterFrame r)

/-- The middle loop, read on `delimit (delimit W ++ (delimit (delimit b ++ c) ++ x)) ++ q`: a pair
`q` for the element `b`, with position `y`, passes the innermost loop over the certificate `W`. -/
private def cycRaw₂ (k q : List Bool) : Bool :=
  !forRaw (firstFrame (firstFrame (afterFrame k))) q ||
    allF cycRaw₃ (delimit (afterFrame (firstFrame (afterFrame k))) ++
      (delimit (afterFrame (afterFrame k)) ++ afterFrame q)) (firstFrame k)

/-- The outer loop, read on `delimit (delimit W ++ t) ++ p`: a pair `p` for the first entry of the
triple `t`, with position `x`, passes the middle loop over the certificate `W`. -/
private def cycRaw₁ (k p : List Bool) : Bool :=
  !forRaw (firstFrame (afterFrame k)) p ||
    allF cycRaw₂ (delimit (firstFrame k) ++
      (delimit (afterFrame (afterFrame k)) ++ afterFrame p)) (firstFrame k)

/-- A triple `t`, read on `delimit (delimit N ++ W) ++ t`. -/
private def tripleRaw (k t : List Bool) : Bool :=
  distinctBelowRaw (firstFrame k) t && anyF forRaw (firstFrame t) (afterFrame k) &&
    anyF forRaw (firstFrame (afterFrame t)) (afterFrame k) &&
    anyF forRaw (afterFrame (afterFrame t)) (afterFrame k) &&
    allF cycRaw₁ (delimit (afterFrame k) ++ t) (afterFrame k)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF tripleRaw (delimit (firstFrame x) ++ w) (afterFrame x)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CyclicOrderingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem forRaw_eq (v p : List Bool) {e : ℕ × ℕ} (hp : bitDecode p = some e) :
    forRaw v p = decide (e.1 = decodeNat v) := by
  rw [forRaw, decodeNat_eq_of_decode (decode_pair_fields hp).1]

private theorem anyF_forRaw_eq (v W : List Bool) {C : Certificate} (hW : bitDecode W = some C) :
    anyF forRaw v W = hasPos C (decodeNat v) :=
  anyF_decode hW fun p _ hp => forRaw_eq v p hp

private theorem cycRaw₃_eq (c x y r : List Bool) {e : ℕ × ℕ} (hr : bitDecode r = some e) :
    cycRaw₃ (delimit c ++ (delimit x ++ y)) r =
      (!decide (e.1 = decodeNat c) || cyclic (decodeNat x) (decodeNat y) e.2) := by
  simp only [cycRaw₃, firstFrame_delimit, afterFrame_delimit, forRaw_eq c r hr, cyclicRaw,
    cyclic, decodeNat_eq_of_decode (decode_pair_fields hr).2]

private theorem cycRaw₂_eq (W bc x q : List Bool) {C : Certificate} {b c : ℕ} {e : ℕ × ℕ}
    (hW : bitDecode W = some C) (hbc : bitDecode bc = some (b, c)) (hq : bitDecode q = some e) :
    cycRaw₂ (delimit W ++ (delimit bc ++ x)) q =
      (!decide (e.1 = b) || C.all fun r => !decide (r.1 = c) || cyclic (decodeNat x) e.2 r.2) := by
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  simp only [cycRaw₂, firstFrame_delimit, afterFrame_delimit, forRaw_eq _ q hq,
    decodeNat_eq_of_decode hb]
  rw [allF_decode hW (fun r f hr => by
    rw [cycRaw₃_eq _ x _ r hr, decodeNat_eq_of_decode hc, decodeNat_eq_of_decode
      (decode_pair_fields hq).2])]

private theorem cycRaw₁_eq (W t p : List Bool) {C : Certificate} {tr : ℕ × ℕ × ℕ}
    {e : ℕ × ℕ} (hW : bitDecode W = some C) (ht : bitDecode t = some tr)
    (hp : bitDecode p = some e) :
    cycRaw₁ (delimit W ++ t) p =
      (!decide (e.1 = tr.1) || C.all fun q => !decide (q.1 = tr.2.1) ||
        C.all fun r => !decide (r.1 = tr.2.2) || cyclic e.2 q.2 r.2) := by
  obtain ⟨ht₁, ht₂⟩ := decode_pair_fields ht
  simp only [cycRaw₁, firstFrame_delimit, afterFrame_delimit, forRaw_eq _ p hp,
    decodeNat_eq_of_decode ht₁]
  rw [allF_decode hW (fun q f hq => by
    rw [cycRaw₂_eq W _ _ q hW ht₂ hq, decodeNat_eq_of_decode (decode_pair_fields hp).2])]

private theorem tripleRaw_eq (N W t : List Bool) {C : Certificate} {tr : ℕ × ℕ × ℕ}
    (hW : bitDecode W = some C) (ht : bitDecode t = some tr) :
    tripleRaw (delimit N ++ W) t = tripleOk (decodeNat N) C tr := by
  obtain ⟨ht₁, ht₂⟩ := decode_pair_fields ht
  obtain ⟨ht₂₁, ht₂₂⟩ := decode_pair_fields ht₂
  simp only [tripleRaw, tripleOk, distinctBelowRaw, distinctBelow, firstFrame_delimit,
    afterFrame_delimit, anyF_forRaw_eq _ W hW, decodeNat_eq_of_decode ht₁,
    decodeNat_eq_of_decode ht₂₁, decodeNat_eq_of_decode ht₂₂]
  rw [allF_decode hW (fun p e hp => cycRaw₁_eq W t p hW ht hp)]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CyclicOrderingInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨n, T⟩ := i
  obtain ⟨hN, hT⟩ := decode_pair_fields hx
  simp only [checkRaw, check]
  rw [allF_decode hT (fun t tr ht => tripleRaw_eq _ w t hw ht), decodeNat_eq_of_decode hN]

private theorem verify_of_decode {x w : List Bool} {i : CyclicOrderingInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

/-! ### The verifier is polynomial-time -/

private theorem polyForRaw {v p : List Bool → List Bool} (hv : IsPolyTime v) (hp : IsPolyTime p) :
    IsPolyTime fun s => forRaw (v s) (p s) :=
  polyNatEq (hp.comp polyFirstFrame) hv

private theorem polyCyclicRaw {x y z : List Bool → List Bool} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (hz : IsPolyTime z) : IsPolyTime fun s => cyclicRaw (x s) (y s) (z s) :=
  combine Bool.or (combine Bool.or (combine Bool.and (polyNatLt hx hy) (polyNatLt hy hz))
    (combine Bool.and (polyNatLt hy hz) (polyNatLt hz hx)))
    (combine Bool.and (polyNatLt hz hx) (polyNatLt hx hy))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- In each loop step `s`, the context is `firstFrame s` and the frame is `afterFrame s`.
  have hFF := hF.comp hF
  have hFA := hF.comp hA
  have hFAF := hFA.comp hF
  have hFAA := hFA.comp hA
  have hAA := hA.comp hA
  have h₃ : IsPolyTime fun s => cycRaw₃ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyForRaw hFF hA)) (polyCyclicRaw hFAF hFAA hAA)
  have h₂ : IsPolyTime fun s => cycRaw₂ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyForRaw (hFAF.comp hF) hA))
      (polyAllF h₃ (polyPack (hFAF.comp hA) (polyPack hFAA hAA)) hFF)
  have h₁ : IsPolyTime fun s => cycRaw₁ (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyForRaw hFAF hA))
      (polyAllF h₂ (polyPack hFF (polyPack hFAA hAA)) hFF)
  have ha := hA.comp hF
  have hb := (hA.comp hA).comp hF
  have hc := (hA.comp hA).comp hA
  have hN := hF.comp hF
  have hok : IsPolyTime fun s => distinctBelowRaw (firstFrame (firstFrame s)) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt ha hN) (polyNatLt hb hN)) (polyNatLt hc hN)) (polyNotB (polyNatEq ha hb)))
      (polyNotB (polyNatEq ha hc))) (polyNotB (polyNatEq hb hc))
  have hFor : IsPolyTime fun s => forRaw (firstFrame s) (afterFrame s) := polyForRaw hF hA
  have hT : IsPolyTime fun s => tripleRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hok
      (polyAnyF hFor ha hFA)) (polyAnyF hFor hb hFA)) (polyAnyF hFor hc hFA))
      (polyAllF h₁ (polyPack hFA hA) hFA)
  exact polyAllF hT (polyPack (hX.comp hF) hW) (hX.comp hA)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable CyclicOrderingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_certificateOf {n : ℕ} (T : List (ℕ × ℕ × ℕ)) (f : Fin n → Fin n) :
    (certificateOf T f).length = 3 * T.length := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- **The certificate is short.** The certificate of a map on the elements of a well-formed
instance has at most `27 (|x| + 1)²` bits on an encoding `x` of the instance. -/
private theorem length_certificateOf_le {x : List Bool} {i : CyclicOrderingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (f : Fin i.1 → Fin i.1) :
    (bitEncode (certificateOf i.2 f)).length ≤ 27 * (x.length + 1) ^ 2 := by
  obtain ⟨n, T⟩ := i
  obtain ⟨Np, Tp, rfl, hNp, hTp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hT : T.length ≤ Tp.length := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hTp
  have hsn : n.size ≤ Np.length + 1 := decodeNat_eq_of_decode hNp ▸ size_decodeNat_le Np
  have hsize : ∀ p ∈ certificateOf T f, p.1.size ≤ n.size ∧ p.2.size ≤ n.size := by
    intro p hp
    obtain ⟨hp₂, t, ht, hv⟩ := mem_certificateOf hp
    obtain ⟨han, hbn, hcn, -⟩ := hw t ht
    have hvn : p.1 < n := by
      rcases hv with h | h | h <;> rw [h] <;> assumption
    have hpos : posBy f p.1 < n := by
      simp only [posBy, hvn, dite_true]
      exact (f _).isLt
    exact ⟨Nat.size_le_size hvn.le, hp₂ ▸ Nat.size_le_size hpos.le⟩
  have hl : (bitEncode (certificateOf T f)).length ≤
      (certificateOf T f).length * (6 * n.size + 3) := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    have := List.sum_le_length_nsmul
      ((certificateOf T f).map fun p => 4 * p.1.size + 2 * p.2.size + 3) (6 * n.size + 3)
      (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        have := hsize p hp
        omega)
    simpa using this
  rw [length_certificateOf] at hl
  simp only [List.length_append, length_delimit]
  have h₁ : 3 * T.length * (6 * n.size + 3) ≤ 3 * Tp.length * (6 * (Np.length + 1) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### CYCLIC ORDERING belongs to NP -/

/-- **CYCLIC ORDERING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cyclicOrdering_mem_NP :
    cyclicOrderingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 27 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CyclicOrderingInstance) x with
  | none => simp [cyclicOrderingDec, hx, verify]
  | some i =>
    simp only [cyclicOrderingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, -, hf⟩
      refine ⟨bitEncode (certificateOf i.2 f), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw f
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hf
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.CyclicOrdering
