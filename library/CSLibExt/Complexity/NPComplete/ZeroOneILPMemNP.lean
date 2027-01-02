/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeroOneILPDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# 0-1 INTEGER PROGRAMMING FEASIBILITY belongs to NP

An instance `(n, A, b)` lists the rows of `A` and the entries of `b` as pairs `(p, q)` of naturals,
read as the integers `p - q`. A certificate is an assignment `x` together with one record
`((b⁺, b⁻), T, s)` per row: a copy of the row's right-hand side entry `(b⁺, b⁻)`, a total `T` and a
slack `s`. For a row with entries `(p₁, q₁), …, (pₙ, qₙ)`, the integer inequality
`∑ⱼ (pⱼ - qⱼ) xⱼ ≤ b⁺ - b⁻` holds exactly when `∑ⱼ pⱼ xⱼ + b⁻ ≤ ∑ⱼ qⱼ xⱼ + b⁺` holds in the
naturals, that is, when some `s` gives `∑ⱼ pⱼ xⱼ + b⁻ + s = T` for `T = ∑ⱼ qⱼ xⱼ + b⁺`. The check
`check i C` asks that every row has `n` entries, that `x` has `n` entries unless there is no row
(a system with no inequality is feasible for every `n`, and its certificate leaves `x` empty, so
that it stays short when `n` is large), that there are as many records as rows and as entries of
`b`, that each record copies the entry of `b` at its position, and that the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` accepts, for each row and its record, the numbers
`q₁, …, qₙ, b⁺` with target `T` and mask `x` followed by `true`, and the numbers
`p₁, …, pₙ, b⁻, s` with target `T` and mask `x` followed by `true, true`. Numbers are only added
through that verifier and compared, never enumerated, so the certificate stays short when the
coefficients are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  a well-formed instance with a feasible assignment passes the certificate of that assignment,
  which has at most `16 (|y| + 1)²` bits on an encoding `y` (`length_certificateOf_le`).
* `polyRowOk` builds the two SUBSET-SUM inputs from the decoded row and record, so every
  number is encoded canonically. `checkPoly` pairs the records with the right-hand sides and
  the rows by equal-length zips.
* `zeroOneILP_mem_NP`: 0-1 INTEGER PROGRAMMING FEASIBILITY belongs to NP.

The decoded check and certificate bound are adapted from
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. The use of the SUBSET-SUM
verifier for sums follows `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ZeroOneILP

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity (isPolyTime_id isPolyTime_const)
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp.SSVerify (pick ssCheck ssCheck_encode sum_pick_cons
  bitEncode_cons_eq_encodeSS)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MinimumEquivalentDigraph (size_decodeNat_le)
open DecodedInputTests

/-! ### Masked sums -/

-- The masked sum of a list, as a sum over the positions of the list.
private theorem sum_pick_eq_sum_range (l : List ℕ) (x : List Bool) :
    ((pick l x).sum : ℤ) =
      ∑ j ∈ Finset.range l.length, (l.getD j 0 : ℤ) * (if x.getD j false then 1 else 0) := by
  induction l generalizing x with
  | nil => simp [pick]
  | cons a l ih =>
    rw [sum_pick_cons, List.length_cons, Finset.sum_range_succ']
    cases x with
    | nil =>
      have := ih []
      simp_all
    | cons c x =>
      have := ih x
      cases c <;> simp_all [add_comm]

-- A mask that selects every number after the first `|l|` positions adds those numbers.
private theorem sum_pick_append (l cs : List ℕ) (x : List Bool) (hx : x.length = l.length) :
    (pick (l ++ cs) (x ++ List.replicate cs.length true)).sum = (pick l x).sum + cs.sum := by
  induction l generalizing x with
  | nil =>
    rw [List.length_eq_zero_iff.mp hx]
    simp [Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, pick]
  | cons a l ih =>
    cases x with
    | nil => simp at hx
    | cons c x =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
      rw [List.cons_append, List.cons_append, sum_pick_cons, sum_pick_cons]
      simp only [List.headD_cons, List.tail_cons]
      rw [ih x hx]
      cases c <;> simp [Nat.add_assoc]

-- The integer sum of a row with a mask is the masked sum of the positive parts minus that of the
-- negative parts.
private theorem row_sum_eq (row : List (ℕ × ℕ)) (x : List Bool) :
    ∑ j ∈ Finset.range row.length, ((((row.getD j (0, 0)).1 : ℤ) -
        ((row.getD j (0, 0)).2 : ℤ)) * (if x.getD j false then (1 : ℤ) else 0)) =
      ((pick (row.map Prod.fst) x).sum : ℤ) - ((pick (row.map Prod.snd) x).sum : ℤ) := by
  rw [sum_pick_eq_sum_range, sum_pick_eq_sum_range, List.length_map, List.length_map,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ : (row.map Prod.fst).getD j 0 = (row.getD j (0, 0)).1 := List.getD_map row (0, 0) _
  have h₂ : (row.map Prod.snd).getD j 0 = (row.getD j (0, 0)).2 := List.getD_map row (0, 0) _
  rw [h₁, h₂, sub_mul]

/-! ### The check on decoded instances -/

/-- A record `((b⁺, b⁻), T, s)`: a copy of a right-hand side entry, a total and a slack. -/
private abbrev Record := (ℕ × ℕ) × ℕ × ℕ

/-- The certificate: an assignment and one record per row. -/
private abbrev Certificate := List Bool × List Record

/-- The row `row` with the assignment `x` against its record: `∑ qⱼ xⱼ + b⁺ = T` and
`∑ pⱼ xⱼ + b⁻ + s = T`, as SUBSET-SUM sums. -/
private def rowOk (x : List Bool) (row : List (ℕ × ℕ)) (t : Record) : Bool :=
  decide ((pick (row.map Prod.snd ++ [t.1.1]) (x ++ [true])).sum = t.2.1) &&
    decide ((pick (row.map Prod.fst ++ [t.1.2, t.2.2]) (x ++ [true, true])).sum = t.2.1)

/-- The record `t` copies the right-hand side entry `e`. -/
private def copyOk (e : ℕ × ℕ) (t : Record) : Bool :=
  decide (t.1.1 = e.1) && decide (t.1.2 = e.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ZeroOneILPInstance) (C : Certificate) : Bool :=
  (decide (i.2.1.length = 0) || decide (C.1.length = i.1)) &&
    i.2.1.all (fun row => decide (row.length = i.1)) &&
    (decide (i.2.2.length = C.2.length) && (i.2.2.zip C.2).all fun p => copyOk p.1 p.2) &&
    (decide (i.2.1.length = C.2.length) && (i.2.1.zip C.2).all fun p => rowOk C.1 p.1 p.2)

-- The integer inequality of a row, from the sums of its record.
private theorem row_le_of_rowOk {x : List Bool} {row : List (ℕ × ℕ)} {t : Record}
    {e : ℕ × ℕ} (hx : x.length = row.length) (hr : rowOk x row t = true)
    (hc : copyOk e t = true) :
    ∑ j ∈ Finset.range row.length, ((((row.getD j (0, 0)).1 : ℤ) -
        ((row.getD j (0, 0)).2 : ℤ)) * (if x.getD j false then (1 : ℤ) else 0)) ≤
      (e.1 : ℤ) - (e.2 : ℤ) := by
  obtain ⟨⟨bp, bm⟩, T, s⟩ := t
  simp only [rowOk, copyOk, Bool.and_eq_true, decide_eq_true_eq] at hr hc
  obtain ⟨h₁, h₂⟩ := hr
  obtain ⟨hbp, hbm⟩ := hc
  have hx₁ : x.length = (row.map Prod.snd).length := by simpa using hx
  have hx₂ : x.length = (row.map Prod.fst).length := by simpa using hx
  rw [show x ++ [true] = x ++ List.replicate [bp].length true from rfl,
    sum_pick_append _ _ _ hx₁] at h₁
  rw [show x ++ [true, true] = x ++ List.replicate [bm, s].length true from rfl,
    sum_pick_append _ _ _ hx₂] at h₂
  rw [row_sum_eq]
  simp only [List.sum_cons, List.sum_nil] at h₁ h₂
  omega

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : ZeroOneILPInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ ZeroOneILPFeasible i := by
  obtain ⟨n, A, b⟩ := i
  obtain ⟨x, R⟩ := C
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨⟨⟨hx, hrows⟩, hbl, hcopy⟩, hAl, hrec⟩ := h
  have hF₁ : List.Forall₂ (fun e t => copyOk e t = true) b R :=
    List.forall₂_iff_zip.mpr ⟨hbl, fun h => hcopy _ h⟩
  have hF₂ : List.Forall₂ (fun row t => rowOk x row t = true) A R :=
    List.forall₂_iff_zip.mpr ⟨hAl, fun h => hrec _ h⟩
  refine ⟨⟨hAl.trans hbl.symm, hrows⟩, ?_⟩
  rcases hx with hA | hx
  · exact ⟨List.replicate n false, by simp, fun r hr => absurd hr (by simp [hA])⟩
  · refine ⟨x, hx, fun r hr => ?_⟩
    dsimp only at hr ⊢
    have hrb : r < b.length := by omega
    rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hrb]
    have hlen : A[r].length = n := hrows _ (List.getElem_mem hr)
    have hc : copyOk b[r] (R[r]'(hbl ▸ hrb)) = true := by
      simpa using (List.forall₂_iff_get.mp hF₁).2 r hrb (hbl ▸ hrb)
    have hk : rowOk x A[r] (R[r]'(hAl ▸ hr)) = true := by
      simpa using (List.forall₂_iff_get.mp hF₂).2 r hr (hAl ▸ hr)
    have := row_le_of_rowOk (hx.trans hlen.symm) hk hc
    rwa [hlen] at this

/-- The total `∑ qⱼ xⱼ + b⁺` of a row with right-hand side entry `e` under the assignment `x`. -/
private def total (x : List Bool) (row : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  (pick (row.map Prod.snd) x).sum + e.1

/-- The record of a row with right-hand side entry `e` under the assignment `x`. -/
private def recordOf (x : List Bool) (row : List (ℕ × ℕ)) (e : ℕ × ℕ) : Record :=
  (e, total x row e, total x row e - ((pick (row.map Prod.fst) x).sum + e.2))

/-- The certificate of an assignment: the assignment, left out when there is no row, and the
record of each row. -/
private def certificateOf (i : ZeroOneILPInstance) (x : List Bool) : Certificate :=
  (if i.2.1 = [] then [] else x, (i.2.1.zip i.2.2).map fun p => recordOf x p.1 p.2)

/-- **Completeness.** A well-formed instance with a feasible assignment passes the certificate of
that assignment. -/
private theorem check_complete {i : ZeroOneILPInstance} (hw : WellFormed i) {x : List Bool}
    (hx : x.length = i.1)
    (hf : ∀ r < i.2.1.length,
      ((Finset.range i.1).sum (fun j =>
        ((((i.2.1.getD r []).getD j (0, 0)).1 : ℤ) -
        (((i.2.1.getD r []).getD j (0, 0)).2 : ℤ)) *
        (if x.getD j false then (1 : ℤ) else 0))) ≤
      (((i.2.2.getD r (0, 0)).1 : ℤ) - ((i.2.2.getD r (0, 0)).2 : ℤ))) :
    check i (certificateOf i x) = true := by
  obtain ⟨hAb, hrows⟩ := hw
  have hRl : (certificateOf i x).2.length = i.2.1.length := by
    simp [certificateOf, hAb]
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, hrows⟩, by rw [hRl, hAb], ?_⟩, hRl.symm, ?_⟩
  · by_cases hA : i.2.1 = []
    · exact Or.inl (by simp [hA])
    · exact Or.inr (by simp [certificateOf, hA, hx])
  · rintro ⟨e, t⟩ hp
    refine (List.forall₂_iff_zip.mp ((List.forall₂_iff_get
      (R := fun e t => copyOk e t = true)).mpr ⟨by rw [hRl, hAb], fun k hk _ => ?_⟩)).2 hp
    simp [certificateOf, copyOk, recordOf]
  · rintro ⟨row, t⟩ hp
    refine (List.forall₂_iff_zip.mp ((List.forall₂_iff_get
      (R := fun row t => rowOk (certificateOf i x).1 row t = true)).mpr
      ⟨hRl.symm, fun k hk _ => ?_⟩)).2 hp
    simp only [List.get_eq_getElem]
    have hkb : k < i.2.2.length := hAb ▸ hk
    have hA : i.2.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen : i.2.1[k].length = i.1 := hrows _ (List.getElem_mem hk)
    have hineq := hf k hk
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkb, ← hlen, row_sum_eq] at hineq
    have hx₁ : x.length = (i.2.1[k].map Prod.snd).length := by simp [hx, hlen]
    have hx₂ : x.length = (i.2.1[k].map Prod.fst).length := by simp [hx, hlen]
    simp only [certificateOf, List.getElem_map, List.getElem_zip, hA, ↓reduceIte, rowOk,
      recordOf, total, Bool.and_eq_true, decide_eq_true_eq]
    rw [show x ++ [true] = x ++ List.replicate [i.2.2[k].1].length true from rfl,
      sum_pick_append _ _ _ hx₁,
      show x ++ [true, true] = x ++ List.replicate
        [i.2.2[k].2, (pick (i.2.1[k].map Prod.snd) x).sum + i.2.2[k].1 -
          ((pick (i.2.1[k].map Prod.fst) x).sum + i.2.2[k].2)].length true from rfl,
      sum_pick_append _ _ _ hx₂]
    simp only [List.sum_cons, List.sum_nil]
    omega

/-! ### Polynomial-time tests on decoded inputs -/

-- Each SUBSET-SUM input encodes the target followed by the list of numbers to select from.
private theorem polyRowOk : IsPolyTime fun z : List Bool × List (ℕ × ℕ) × Record =>
    rowOk z.1 z.2.1 z.2.2 := by
  let Z := List Bool × List (ℕ × ℕ) × Record
  have h : IsPolyTime (fun z : Z => z) := isPolyTime_id
  have hx := polyFst h
  have hr := polyFst (polySnd h)
  have ht := polySnd (polySnd h)
  have hq := polyListMap (g := fun p : Bool × ℕ × ℕ => p.2.2) (isPolyTime_const false) hr
    (polySnd (polySnd isPolyTime_id))
  have hp := polyListMap (g := fun p : Bool × ℕ × ℕ => p.2.1) (isPolyTime_const false) hr
    (polyFst (polySnd isPolyTime_id))
  have masked {f : Z → List ℕ} {g : Z → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime fun z => decide ((pick (f z) (g z)).sum = z.2.2.2.1) := by
    have he := (polyCons (polyFst (polySnd ht)) hf).comp polyEncode
    convert (polyProd he hg).comp Cslib.Complexity.Karp.isPolyTime_ssCheck using 2 with z
    simp only [Function.comp_apply, bitEncode_cons_eq_encodeSS]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ssCheck_encode]
  have hb := polyFst ht
  have hneg := polyListAppend hq (polyCons (polyFst hb) (isPolyTime_const []))
  have hpos := polyListAppend hp (polyCons (polySnd hb)
    (polyCons (polySnd (polySnd ht)) (isPolyTime_const [])))
  exact polyAnd (masked hneg (polyListAppend hx (isPolyTime_const [true])))
    (masked hpos (polyListAppend hx (isPolyTime_const [true, true])))

private theorem checkPoly : Checks (fun z : ZeroOneILPInstance × Certificate =>
    check z.1 z.2 = true) := by
  let Z := ZeroOneILPInstance × Certificate
  have h := Reads.self (α := Z)
  have hn := h.fst.fst
  have hA := h.fst.snd.fst
  have hR := h.snd.snd
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine Checks.and (Checks.and (Checks.and ?_ ?_) ?_) ?_
  · exact (Checks.lengthEq hA (Reads.const 0)).or (Checks.lengthEq h.snd.fst hn)
  · apply Checks.all hA
    exact Checks.lengthEq Reads.self.snd hn.lift
  · have hc := BusRouting.Reads.zip h.fst.snd.snd hR (p := fun _ e t => copyOk e t = true) (by
      have p := (Reads.self (α := Z × (ℕ × ℕ) × Record)).snd
      simp only [copyOk, Bool.and_eq_true, decide_eq_true_eq]
      exact (Checks.eq p.snd.fst.fst p.fst.fst).and (Checks.eq p.snd.fst.snd p.fst.snd))
    simpa only [List.forall₂_iff_zip, Prod.forall] using! hc
  · have hr := BusRouting.Reads.zip hA hR (p := fun z row t => rowOk z.2.1 row t = true) (by
      have p := Reads.self (α := Z × List (ℕ × ℕ) × Record)
      obtain ⟨F, hF, hd⟩ := p.fst.snd.fst.pair p.snd
      refine ⟨_, hF.comp (polyDecodeThen polyRowOk false), ?_⟩
      intro s z hs
      simp [hd hs])
    simpa only [List.forall₂_iff_zip, Prod.forall] using! hr

/-! ### The certificate is short -/

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have := Nat.size_pos.mpr ha
  have := Nat.size_pos.mpr hb
  have := Cslib.Complexity.PolyTimeKit.size_add_le a b
  omega

-- A raw pair of binary naturals is at least as long as the sizes of its two components.
private theorem size_entry_le {y : List Bool} {e : ℕ × ℕ} (h : bitDecode y = some e) :
    e.1.size + e.2.size ≤ y.length := by
  obtain ⟨p, q⟩ := e
  obtain ⟨P, Q, rfl, hP, hQ⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  rw [← Option.some.inj hP, ← Option.some.inj hQ]
  have h₂ := size_decodeNat_le Q
  simp only [List.length_append, length_delimit]
  cases P with
  | nil =>
    rw [show decodeNat [] = 0 from rfl, Nat.size_zero]
    omega
  | cons c P =>
    have h₁ := size_decodeNat_le (c :: P)
    simp only [List.length_cons] at h₁ ⊢
    omega

-- The total of a row is no larger in size than the row's entries and its right-hand side entry.
private theorem size_total_le (x : List Bool) (row : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (total x row e).size ≤ (row.map fun e => e.1.size + e.2.size).sum + e.1.size := by
  have h₁ : (pick (row.map Prod.snd) x).sum ≤ (row.map Prod.snd).sum :=
    (Cslib.Complexity.Karp.SSVerify.pick_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  have h₂ : ((row.map Prod.snd).map Nat.size).sum ≤ (row.map fun e => e.1.size + e.2.size).sum := by
    rw [List.map_map]
    exact List.sum_le_sum fun e _ => by simp
  calc (total x row e).size ≤ ((row.map Prod.snd).sum + e.1).size :=
        Nat.size_le_size (by unfold total; omega)
    _ ≤ ((row.map Prod.snd).sum).size + e.1.size := size_add_le _ _
    _ ≤ _ := by
        have := List.le_sum_of_subadditive Nat.size Nat.size_zero.le size_add_le
          (row.map Prod.snd)
        omega

-- Adapted from the private `length_certificateOf_le_of_decode` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The certificate is short.** On an encoding `y` of a well-formed instance, the certificate of
an assignment is at most `16 (|y| + 1)²` bits long. -/
private theorem length_certificateOf_le {y : List Bool} {i : ZeroOneILPInstance}
    (hy : bitDecode y = some i) (hw : WellFormed i) {x : List Bool} (hx : x.length = i.1) :
    (bitEncode (certificateOf i x)).length ≤ 16 * (y.length + 1) ^ 2 := by
  obtain ⟨n, A, b⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
  obtain ⟨Ap, Bp, rfl, hA, hB⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨-, hrows⟩ := hw
  dsimp only at hrows hx
  have hX : Ap.length + Bp.length ≤ (delimit Np ++ (delimit Ap ++ Bp)).length := by
    simp only [List.length_append, length_delimit]; omega
  generalize (delimit Np ++ (delimit Ap ++ Bp)).length = X at hX
  have hbs : (b.map fun e => e.1.size + e.2.size).sum ≤ Bp.length :=
    sum_le_of_decode _ (fun _ _ he => size_entry_le he) hB
  have hAs : (A.map fun row => (row.map fun e => e.1.size + e.2.size).sum).sum ≤ Ap.length :=
    sum_le_of_decode _ (fun _ _ hr => sum_le_of_decode _ (fun _ _ he => size_entry_le he) hr) hA
  have hAl : A.length ≤ Ap.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hA
  have hxs : (if A = [] then [] else x).length ≤ X := by
    split_ifs with h
    · simp
    · obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil A h
      have hrl : (A.map List.length).sum ≤ Ap.length := sum_le_of_decode _
        (fun _ _ hr => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hr) hA
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hrow)
      have := hrows row hrow
      omega
  have hrec : ∀ r ∈ (A.zip b).map (fun p => recordOf x p.1 p.2),
      (bitEncode r).length ≤ 7 * X + 4 := by
    intro r hr
    obtain ⟨⟨row, e⟩, hp, rfl⟩ := List.mem_map.mp hr
    have he : e.1.size + e.2.size ≤ Bp.length :=
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => e.1.size + e.2.size)
        (List.of_mem_zip hp).2)).trans hbs
    have hrs : (row.map fun e => e.1.size + e.2.size).sum ≤ Ap.length :=
      (List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun row => (row.map fun e => e.1.size + e.2.size).sum)
        (List.of_mem_zip hp).1)).trans hAs
    have hT := size_total_le x row e
    have hs : (total x row e - ((pick (row.map Prod.fst) x).sum + e.2)).size ≤
        (total x row e).size := Nat.size_le_size (Nat.sub_le _ _)
    simp only [recordOf, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hL := length_bitEncode_list_le hrec
  have hlen : ((A.zip b).map fun p => recordOf x p.1 p.2).length ≤ X := by
    simp only [List.length_map, List.length_zip]
    omega
  change (delimit (bitEncode (if A = [] then [] else x)) ++
    bitEncode ((A.zip b).map fun p => recordOf x p.1 p.2)).length ≤ _
  rw [List.length_append, length_delimit, length_bitEncode_bits]
  have hm := Nat.mul_le_mul_right (2 * (7 * X + 4) + 1) hlen
  nlinarith

/-- **0-1 INTEGER PROGRAMMING FEASIBILITY belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem zeroOneILP_mem_NP :
    zeroOneILPDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ ZeroOneILPFeasible i)
    (check := fun i C => check i C = true)
    (fun _ h => h.comp Decodable.isSome) (fun _ h => h.comp Decodable.isSome)
    (Polynomial.C 16 * (Polynomial.X + 1) ^ 2) (fun y => ?_) checkPoly (fun _ _ => check_sound) ?_
  · cases hy : bitDecode (α := ZeroOneILPInstance) y <;> simp [zeroOneILPDec, hy]
  · rintro y i hy ⟨hw, x, hx, hf⟩
    exact ⟨certificateOf i x, check_complete hw hx hf,
      by simpa using length_certificateOf_le hy hw hx⟩

end MetaMathlibExt.Complexity.NPComplete.ZeroOneILP
