/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Tactic.Linarith

/-!
# TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY belongs to NP

The certificate lists the tour in order and the service times in vertex order. The latter fit
in polynomial space because the windows bound them. To check that the path is a permutation,
check its length, its start at zero and closure under successor below the length. We can then
loop over this same list to enumerate both vertices and positions, even for checking the
triangle inequality. All indexing and arithmetic use decoded values, since distinct binary
payloads can name the same natural number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility

/-- An instance: the travel times as `n + 2` rows of `n + 2` entries (`t_ij` is entry `j` of
row `i`), and one time window `(e_i, l_i)` per vertex `i = 0, …, n + 1`. -/
abbrev TspTimeWindowsFeasibilityInstance := List (List ℕ) × List (ℕ × ℕ)

/-- The number of vertices, `n + 2`: one per listed time window. -/
def numVertices (i : TspTimeWindowsFeasibilityInstance) : ℕ := i.2.length

/-- The travel time `t_ab`: entry `b` of row `a` (`0` outside the matrix). -/
def travelTime (i : TspTimeWindowsFeasibilityInstance) (a b : ℕ) : ℕ :=
  (i.1.getD a []).getD b 0

/-- The earliest service time `e_a` of vertex `a`. -/
def earliest (i : TspTimeWindowsFeasibilityInstance) (a : ℕ) : ℕ :=
  (i.2.getD a (0, 0)).1

/-- The latest service time `l_a` of vertex `a`. -/
def latest (i : TspTimeWindowsFeasibilityInstance) (a : ℕ) : ℕ :=
  (i.2.getD a (0, 0)).2

/-- Well-formedness of an instance: there are at least two vertices (the origin `0` and the
destination `n + 1`), the travel-time matrix has one row per vertex and one entry per vertex
in each row, and it is symmetric, `t_ab = t_ba`, and satisfies the triangle inequality,
`t_ac ≤ t_ab + t_bc`. -/
def WellFormed (i : TspTimeWindowsFeasibilityInstance) : Prop :=
  2 ≤ numVertices i ∧ i.1.length = numVertices i ∧
    (∀ row ∈ i.1, row.length = numVertices i) ∧
    (∀ a < numVertices i, ∀ b < numVertices i, travelTime i a b = travelTime i b a) ∧
    ∀ a < numVertices i, ∀ b < numVertices i, ∀ c < numVertices i,
      travelTime i a c ≤ travelTime i a b + travelTime i b c

/-- A feasible tour exists: a path listing every vertex exactly once, from the origin `0` to
the destination `n + 1`, and service times `D` within every vertex's window with
`D_a + t_ab ≤ D_b` for each pair `a, b` of consecutive vertices on the path. -/
def TspTimeWindowsFeasible (i : TspTimeWindowsFeasibilityInstance) : Prop :=
  ∃ path : List ℕ, path.Perm (List.range (numVertices i)) ∧ path.head? = some 0 ∧
    path.getLast? = some (numVertices i - 1) ∧
    ∃ D : ℕ → ℕ, (∀ a < numVertices i, earliest i a ≤ D a ∧ D a ≤ latest i a) ∧
      ∀ p ∈ path.zip path.tail, D p.1 + travelTime i p.1 p.2 ≤ D p.2

open Classical in
/-- TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY as a decision problem over bitstrings. -/
noncomputable def tspTimeWindowsFeasibilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TspTimeWindowsFeasibilityInstance) x with
  | some i => decide (WellFormed i ∧ TspTimeWindowsFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Bits := List Bool
private abbrev Certificate := List ℕ × List ℕ

/-! ### Checking the tour on decoded data -/

-- Once the path passes the permutation test it enumerates both vertices and positions.
-- At the last position the vertex must be the position itself, i.e. the destination.
private def checkTour (i : TspTimeWindowsFeasibilityInstance) (p d : List ℕ) : Prop :=
  2 ≤ numVertices i ∧ i.1.length = numVertices i ∧
  (∀ row ∈ i.1, row.length = numVertices i) ∧ p.length = numVertices i ∧
  d.length = numVertices i ∧ p.getD 0 0 = 0 ∧
  (∀ a ∈ p, a + 1 < p.length → a + 1 ∈ p) ∧
  (∀ a ∈ p, ∀ b ∈ p, travelTime i a b = travelTime i b a ∧
    ∀ c ∈ p, travelTime i a c ≤ travelTime i a b + travelTime i b c) ∧
  (∀ a ∈ p, earliest i a ≤ d.getD a 0 ∧ d.getD a 0 ≤ latest i a) ∧
  ∀ j ∈ p, if j + 1 < p.length then
    d.getD (p.getD j 0) 0 + travelTime i (p.getD j 0) (p.getD (j + 1) 0) ≤
      d.getD (p.getD (j + 1) 0) 0
    else p.getD j 0 = j

-- Executable form of the same check for the bit-string examples.
private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := TspTimeWindowsFeasibilityInstance) q.1,
      bitDecode (α := Certificate) q.2 with
  | some i, some (p, d) => @decide (checkTour i p d) (by unfold checkTour; infer_instance)
  | _, _ => false

private theorem tour_perm {p : List ℕ} (h0 : p.head? = some 0)
    (hs : ∀ a ∈ p, a + 1 < p.length → a + 1 ∈ p) : p.Perm (List.range p.length) := by
  have h : ∀ a < p.length, a ∈ p := by
    intro a ha
    induction a with
    | zero => exact List.mem_of_mem_head? h0
    | succ a ih => exact hs a (ih (by omega)) ha
  have sub := List.subperm_of_subset List.nodup_range fun _ ha => h _ (List.mem_range.mp ha)
  exact (sub.perm_of_length_le (by simp)).symm

-- Reading a list by consecutive indices gives the same constraints as zipping it with its tail.
private theorem consecutive_iff {p : List ℕ} (hn : 2 ≤ p.length) (R : ℕ → ℕ → Prop) :
    (∀ j < p.length, if j + 1 < p.length then R (p.getD j 0) (p.getD (j + 1) 0)
      else p.getD j 0 = j) ↔
    p.getLast? = some (p.length - 1) ∧ ∀ q ∈ p.zip p.tail, R q.1 q.2 := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq]
  constructor
  · intro h
    constructor
    · simpa only [ite_eq_right (show ¬p.length - 1 + 1 < p.length by omega),
        List.getD_eq_getElem p _ (show p.length - 1 < p.length by omega)] using
        h (p.length - 1) (by omega)
    · intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hk : j + 1 < p.length := by simp only [List.length_zip, List.length_tail] at hj; omega
      rw [List.getElem_zip, List.getElem_tail]
      simpa only [ite_eq_left hk, List.getD_eq_getElem p _ hk,
        List.getD_eq_getElem p _ (show j < p.length by omega)] using h j (by omega)
  · rintro ⟨hl, h⟩ j hj
    rw [List.getD_eq_getElem _ _ hj]
    split
    · next hk =>
      have hz : j < (p.zip p.tail).length := by
        simp only [List.length_zip, List.length_tail]; omega
      rw [List.getD_eq_getElem _ _ hk]
      simpa only [List.getElem_zip, List.getElem_tail] using h _ (List.getElem_mem hz)
    · have he : j = p.length - 1 := by omega
      subst j
      exact hl

private def Valid (i : TspTimeWindowsFeasibilityInstance) (p d : List ℕ) : Prop :=
  WellFormed i ∧ p.Perm (List.range (numVertices i)) ∧ p.head? = some 0 ∧
    p.getLast? = some (numVertices i - 1) ∧ d.length = numVertices i ∧
    (∀ a < numVertices i, earliest i a ≤ d.getD a 0 ∧ d.getD a 0 ≤ latest i a) ∧
    ∀ q ∈ p.zip p.tail, d.getD q.1 0 + travelTime i q.1 q.2 ≤ d.getD q.2 0

private theorem checkTour_iff {i : TspTimeWindowsFeasibilityInstance} {p d : List ℕ} :
    checkTour i p d ↔ Valid i p d := by
  constructor
  · rintro ⟨hn, hl, hs, hp, hdlen, hz, hc, hm, hwins, hstep⟩
    have hh : p.head? = some 0 := by
      have hpos : 0 < p.length := by omega
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq,
        ← List.getD_eq_getElem _ 0 hpos]
      exact hz
    have perm := tour_perm hh hc
    simp only [perm.mem_iff, List.mem_range] at hstep
    rw [consecutive_iff (by omega) (fun a b => d.getD a 0 + travelTime i a b ≤ d.getD b 0),
      hp] at hstep
    rw [hp] at perm
    simp only [perm.mem_iff, List.mem_range] at hm hwins
    exact ⟨⟨hn, hl, hs, fun a ha b hb => (hm a ha b hb).1,
      fun a ha b hb => (hm a ha b hb).2⟩, perm, hh, hstep.1, hdlen, hwins, hstep.2⟩
  · rintro ⟨⟨hn, hl, hs, symm, tri⟩, perm, hh, last, hdlen, hwins, steps⟩
    have hp : p.length = numVertices i := by simpa using perm.length_eq
    unfold checkTour
    simp only [perm.mem_iff, List.mem_range]
    refine ⟨hn, hl, hs, hp, hdlen, ?_, fun a _ ha => hp ▸ ha,
      fun a ha b hb => ⟨symm a ha b hb, tri a ha b hb⟩, hwins, ?_⟩
    · rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hh]; rfl
    · rw [← hp, consecutive_iff (by omega) (fun a b => d.getD a 0 + travelTime i a b ≤ d.getD b 0),
        hp]
      exact ⟨last, steps⟩

open Decoded in
private theorem checkPoly : Test (fun z : TspTimeWindowsFeasibilityInstance × Certificate =>
    Valid z.1 z.2.1 z.2.2) := by
  have h := Readable.input (Γ := TspTimeWindowsFeasibilityInstance × Certificate)
  have rows := h.fst.fst
  have wins := h.fst.snd
  have p := h.snd.fst
  have d := h.snd.snd
  have j : Readable (fun z : (TspTimeWindowsFeasibilityInstance × Certificate) × ℕ => z.2) :=
    Readable.input.snd
  have k := j.add (.const 1)
  simp only [← checkTour_iff, checkTour, numVertices, travelTime, earliest, latest,
    ite_prop_iff_and]
  apply Test.and (Test.le (.const 2) wins.len)
  apply Test.and (Test.eq rows.len wins.len)
  apply Test.and (Test.all rows (Test.eq Readable.input.snd.len wins.len.lift))
  apply Test.and (Test.eq p.len wins.len)
  apply Test.and (Test.eq d.len wins.len)
  apply Test.and (Test.eq (p.get (.const 0) 0) (.const 0))
  apply Test.and (Test.all p ((Test.lt k p.len.lift).imp (Test.mem k p.lift)))
  apply Test.and
  · apply Test.all p
    apply Test.all p.lift
    have a := rows.lift.get j []
    have b := (rows.lift (β := ℕ)).lift.get (Readable.input.snd (β := ℕ)) []
    apply Test.and (Test.eq (a.lift.get Readable.input.snd 0) (b.get j.lift 0))
    apply Test.all p.lift.lift
    exact Test.le (a.lift.lift.get Readable.input.snd 0)
      ((a.lift.get Readable.input.snd 0).lift.add (b.lift.get Readable.input.snd 0))
  · have w := wins.lift.get j (0, 0)
    have t := d.lift.get j 0
    apply Test.and (Test.all p ((Test.le w.fst t).and (Test.le t w.snd)))
    apply Test.all p
    have a := p.lift.get j 0
    have b := p.lift.get k 0
    have next := Test.lt k p.len.lift
    exact (next.imp (Test.le ((d.lift.get a 0).add ((rows.lift.get a []).get b 0))
      (d.lift.get b 0))).and (next.not.imp (Test.eq a j))

/-! ### A short certificate -/

private theorem certificate_exists {i : TspTimeWindowsFeasibilityInstance} (hi : WellFormed i)
    (hf : TspTimeWindowsFeasible i) : ∃ p d, Valid i p d := by
  obtain ⟨p, hp, h0, hl, D, hw, hs⟩ := hf
  let d := List.ofFn fun a : Fin (numVertices i) => D a.val
  have hd : ∀ a < numVertices i, d.getD a 0 = D a := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (by simpa [d] using ha)]
    simp [d]
  refine ⟨p, d, hi, hp, h0, hl, by simp [d], fun a ha => ?_, fun q hq => ?_⟩
  · rw [hd a ha]
    exact hw a ha
  · obtain ⟨ha, hb⟩ := List.of_mem_zip hq
    rw [hd _ (List.mem_range.mp (hp.mem_iff.mp ha)),
      hd _ (List.mem_range.mp (hp.mem_iff.mp (List.mem_of_mem_tail hb)))]
    exact hs q hq

-- Even a noncanonical deadline payload needs at least its binary size minus one bits.
-- The delimiter of the earliest time supplies the extra bit for each window.
private theorem deadline_bound {x : Bits} {i : TspTimeWindowsFeasibilityInstance}
    (hx : bitDecode x = some i) {a : ℕ} (ha : a < numVertices i) :
    (latest i a).size ≤ x.length := by
  obtain ⟨rows, wins, rfl, _, hw⟩ := decoded_pair_parts hx
  have hsum := sum_le_of_decode (fun w : ℕ × ℕ => w.2.size) (fun b w hb => by
    obtain ⟨e, l, rfl, _, deadline⟩ := decoded_pair_parts hb
    have he : decodeNat l = w.2 := Option.some.inj deadline
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le l
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
      BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega) hw
  rw [latest, List.getD_eq_getElem _ _ ha, List.length_append]
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun w : ℕ × ℕ => w.2.size)
    (List.getElem_mem ha))).trans (hsum.trans (Nat.le_add_left _ _))

private theorem certificate_bound {x : Bits} {i : TspTimeWindowsFeasibilityInstance}
    {p d : List ℕ} (hx : bitDecode x = some i) (hv : Valid i p d) :
    (bitEncode (p, d)).length ≤ 6 * (x.length + 1) ^ 2 := by
  obtain ⟨_, hp, _, _, hd, hw, _⟩ := hv
  have hn : numVertices i ≤ x.length := decoded_snd_list_length_le hx
  have hlen : p.length = numVertices i := by simpa using hp.length_eq
  have bp := bounded_nat_list_encode_length_le p x.length (hlen.le.trans hn)
    fun a ha => (List.mem_range.mp (hp.mem_iff.mp ha)).trans_le hn
  have bd := list_nat_encode_length_le d x.length fun t ht => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem ht
    have ha' : a < numVertices i := hd ▸ ha
    rw [← List.getD_eq_getElem _ 0 ha]
    exact (Nat.size_le_size (hw a ha').2).trans (deadline_bound hx ha')
  have hm := Nat.mul_le_mul_right (2 * x.length + 1) (hd.le.trans hn)
  rw [length_bitEncode_prod]
  nlinarith

/-- **TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem tspTimeWindowsFeasibility_mem_NP :
    tspTimeWindowsFeasibilityDec ∈ Cslib.Complexity.NP := by
  classical
  have listNat := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable TspTimeWindowsFeasibilityInstance :=
    polyDecodable_prod (polyDecodable_list listNat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ TspTimeWindowsFeasible i)
    (check := fun i c => Valid i c.1 c.2) inst (polyDecodable_prod listNat listNat)
    (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly
    (fun i c hv => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := TspTimeWindowsFeasibilityInstance) x <;>
      simp [tspTimeWindowsFeasibilityDec, hx]
  · obtain ⟨hi, hp, h0, hl, _, hwin, hstep⟩ := hv
    exact ⟨hi, c.1, hp, h0, hl, fun a => c.2.getD a 0, hwin, hstep⟩
  · obtain ⟨p, d, hv⟩ := certificate_exists hg.1 hg.2
    exact ⟨(p, d), hv, by simpa using certificate_bound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility
