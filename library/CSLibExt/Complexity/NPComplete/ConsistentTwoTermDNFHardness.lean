/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONSISTENT 2-TERM DNF is NP-complete

Source:
L. Pitt and L. G. Valiant, "Computational limitations on learning from examples", Journal of
the ACM 35(4) (1988), 965-984, doi:10.1145/48014.63140 (disjunctions of two monomials, i.e.
2-term DNF, cannot be learned by 2-term DNF hypotheses unless RP = NP; the reduction shows that
deciding whether some 2-term DNF is consistent with given examples is NP-complete);
S. Ghoshal and R. Saket, "Hardness of learning DNFs using halfspaces", arXiv:1911.06358
(Section 1: "it is NP-hard to properly learn a t-term DNF [PV88], for any t ≥ 2").
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFDefs
import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Hardness
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.GetD

/-!
# SAT reduces to CONSISTENT 2-TERM DNF

The reduction preserves the decision on all bit strings, with examples of uniform length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF

open Cslib.Complexity DenseSAT
open KeyTheorems.KarpLuby (dnfSat)
open MinimumDisjunctiveNormalForm (Word)
open MinimumDisjunctiveNormalForm.Cover (row get_row PolySupport)
open MinimumDisjunctiveNormalForm.Grid (count occurs polyCount polyOccurs)
open BitstringEncoding ComplexityTheory PolynomialEncoding StreamScan FrameLoop
open KeyTheorems.PHCollapse (polyDecode polyEncode)

/-! ### Singleton positives and nonempty negative supports -/

private def samples (n : ℕ) (edges : List (Finset ℕ)) : ConsistentTwoTermDNFInstance :=
  (n, (List.range n).map (fun i => row n {i}), edges.map (row n))

private def Split (edges : List (Finset ℕ)) : Prop :=
  ∃ f : ℕ → Bool, ∀ s ∈ edges, ∀ b : Bool, ∃ i ∈ s, f i = b

private theorem same_term {α : Type} [DecidableEq α] {ts : List α} (hlen : ts.length ≤ 2)
    {a u v : α} (ha : a ∈ ts) (hu : u ∈ ts) (hv : v ∈ ts)
    (h : decide (u = a) = decide (v = a)) : u = v := by
  rcases ts with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · contradiction
  · simp_all
  · have : ys = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
    subst ys
    simp only [List.mem_cons, decide_eq_decide] at *
    grind

private theorem assignment_row {n i : ℕ} (s : Finset ℕ) (hi : i < n) :
    assignment (row n s) i = decide (i ∈ s) := get_row s hi

private theorem split_of_feasible {n : ℕ} {edges : List (Finset ℕ)} (hn : 0 < n)
    (he : ∀ s ∈ edges, s.Nonempty ∧ s ⊆ Finset.range n)
    (h : ConsistentTwoTermDNFFeasible (samples n edges)) : Split edges := by
  obtain ⟨φ, hlen, hbound, hpos, hneg⟩ := h
  have h (i : ℕ) (hi : i < n) : dnfSat (assignment (row n {i})) φ :=
    hpos _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  unfold dnfSat at h
  choose! t ht using h
  let f := fun i => decide (t i = t 0)
  refine ⟨f, fun s hs b => ?_⟩
  obtain ⟨⟨i, hi⟩, hsub⟩ := he s hs
  have hi' := Finset.mem_range.mp (hsub hi)
  by_contra! hm
  apply hneg (row n s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
  refine ⟨t i, (ht i hi').1, fun p hp => ?_⟩
  have hp' : p.1 < n := hbound _ (ht i hi').1 p hp
  have agree (j : ℕ) (hj : j ∈ s) : assignment (row n {j}) p.1 = p.2 := by
    have hj' := Finset.mem_range.mp (hsub hj)
    have eq : f i = f j := by
      have := hm i hi
      have := hm j hj
      grind
    have heq := same_term hlen (ht 0 hn).1 (ht i hi').1 (ht j hj').1 eq
    exact (ht j hj').2 p (heq ▸ hp)
  by_cases hm' : p.1 ∈ s
  · simpa [assignment_row _ hp', hm'] using agree p.1 hm'
  · have hne : p.1 ≠ i := by rintro heq; exact hm' (heq.symm ▸ hi)
    simpa [assignment_row _ hp', hm', hne] using agree i hi

private def exclude (n : ℕ) (f : ℕ → Bool) (b : Bool) :=
  ((List.range n).filter fun i => f i == b).map fun i => (i, false)

private theorem feasible_iff_split {n : ℕ} {edges : List (Finset ℕ)} (hn : 0 < n)
    (he : ∀ s ∈ edges, s.Nonempty ∧ s ⊆ Finset.range n) :
    ConsistentTwoTermDNFFeasible (samples n edges) ↔ Split edges := by
  refine ⟨split_of_feasible hn he, ?_⟩
  rintro ⟨f, hf⟩
  let φ := [exclude n f false, exclude n f true]
  have mem (t) : t ∈ φ ↔ ∃ b, t = exclude n f b := by simp [φ, Bool.exists_bool]
  refine ⟨φ, le_rfl, fun t ht p hp => ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · obtain ⟨b, rfl⟩ := (mem t).mp ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨_, (mem _).mpr ⟨!f i, rfl⟩, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hj, hj'⟩ := List.mem_filter.mp hj
    have hne : j ≠ i := by rintro rfl; simp at hj'
    simp [assignment_row _ (List.mem_range.mp hj), hne]
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, ht, ht'⟩ := h
    obtain ⟨b, rfl⟩ := (mem t).mp ht
    obtain ⟨i, hi, hb⟩ := hf s hs b
    have hi' := Finset.mem_range.mp ((he s hs).2 hi)
    have hz := ht' (i, false) (by simp [exclude, hi', hb])
    simp [assignment_row _ hi', hi] at hz

/-! ### Dense CNF: positive literals, negative literals and a reference coordinate -/

private def clauseEdge (w : Word) (j : ℕ) :=
  insert (w.length + w.length) ((Finset.range (w.length + w.length)).filter fun i =>
    if w.length ≤ i then occurs w (i - w.length) j false else occurs w i j true)

private def edgesOf (w : Word) : List (Finset ℕ) :=
  (List.range w.length).map (fun i => {i, w.length + i}) ++
    (List.range (count w)).map (clauseEdge w)

private def dimension (w : Word) := w.length + w.length + 1

private def instanceOf (w : Word) := samples (dimension w) (edgesOf w)

private theorem edgesOf_spec (w : Word) :
    ∀ s ∈ edgesOf w, s.Nonempty ∧ s ⊆ Finset.range (dimension w) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    refine ⟨⟨i, by simp⟩, ?_⟩
    simp [Finset.subset_iff, dimension]
    omega
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    refine ⟨⟨_, Finset.mem_insert_self ..⟩, fun i hi => ?_⟩
    simp only [clauseEdge, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range, dimension]
    omega

private theorem sat_iff_occurs (w : Word) :
    SAT w ↔ ∃ a : ℕ → Bool, ∀ j < count w, ∃ i < w.length, occurs w i j (a i) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a.getD i false, fun j hj => ?_⟩
    change j < (decodeCNF w).length at hj
    have hc := List.getElem_mem hj
    obtain ⟨i, b, hi, hb⟩ := ha _ hc
    have hl := length_le_of_mem_decodeAux w [] _ hc
    simp only [List.length_nil, zero_add] at hl
    refine ⟨i, lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 hl, ?_⟩
    simp [occurs, List.getElem?_eq_getElem hj, hi, hb]
  · rintro ⟨a, ha⟩
    refine ⟨(List.range w.length).map a, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨i, hi, hb⟩ := ha j hj
    exact ⟨i, a i, by simpa [occurs, List.getElem?_eq_getElem hj] using hb,
      by simp [List.getElem?_range hi]⟩

private theorem sat_iff_split (w : Word) : SAT w ↔ Split (edgesOf w) := by
  rw [sat_iff_occurs]
  constructor
  · rintro ⟨a, ha⟩
    let f (i : ℕ) := if i < w.length then a i
      else if i < w.length + w.length then !a (i - w.length) else false
    refine ⟨f, fun s hs b => ?_⟩
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      by_cases h : a i = b
      · exact ⟨i, by simp, by simp [f, hi', h]⟩
      · exact ⟨w.length + i, by simp, by cases b <;> simp_all [f]⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      cases b with
      | false => exact ⟨_, Finset.mem_insert_self .., by simp [f]⟩
      | true =>
        obtain ⟨i, hi, ho⟩ := ha j (List.mem_range.mp hj)
        cases h : a i with
        | false => exact ⟨w.length + i, by simp [clauseEdge, hi, ← h, ho], by simp [f, hi, h]⟩
        | true =>
          have hi' : i < w.length + w.length := by omega
          exact ⟨i, by simp [clauseEdge, not_le.mpr hi, hi', ← h, ho], by simp [f, hi, h]⟩
  · rintro ⟨f, hf⟩
    let z := f (w.length + w.length)
    refine ⟨fun i => decide (f i ≠ z), fun j hj => ?_⟩
    obtain ⟨k, hk, he⟩ := hf (clauseEdge w j)
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) (!z)
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact absurd he (by simp [z])
    obtain ⟨hk, ho⟩ := Finset.mem_filter.mp hk
    have hk' := Finset.mem_range.mp hk
    split at ho
    · rename_i h
      have hi : k - w.length < w.length := by omega
      have hpair := hf {k - w.length, w.length + (k - w.length)}
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩))) z
      have hz : f (k - w.length) = z := by simpa [Nat.add_sub_of_le h, he] using hpair
      exact ⟨_, hi, by simpa [hz] using ho⟩
    · exact ⟨k, by omega, by simpa [he] using ho⟩

private theorem correct (w : Word) :
    denseSatDec w = consistentTwoTermDNFDec (bitEncode (instanceOf w)) := by
  have hw : WellFormed (instanceOf w) := by
    intro x hx
    rcases List.mem_append.mp hx with hp | hn
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      simp [instanceOf, samples, row]
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hn
      simp [instanceOf, samples, row]
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, consistentTwoTermDNFDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  exact (sat_iff_split w).trans (feasible_iff_split (Nat.succ_pos _) (edgesOf_spec w)).symm

/-! ### Polynomial-time encoding of the examples -/

private theorem polyDimension {g : Word → Word} (hg : IsPolyTime g) :
    PolyCount (dimension ∘ g) :=
  ((PolyCount.length hg).add (PolyCount.length hg)).add (PolyCount.const 1)

private theorem polyClauseEdge :
    PolySupport (fun x => clauseEdge (afterFrame x) (firstFrame x).length) := by
  have hm := PolyCount.length polyAfterFrame
  apply PolySupport.insert (hm.add hm)
  have hw := polyAfterFrame.comp polyAfterFrame
  have hn := PolyCount.length hw
  have hi := PolyCount.length polyFirstFrame
  have hj := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hd : PolyCount (fun x => (firstFrame x).length - (afterFrame (afterFrame x)).length) := by
    simpa only [Function.comp_apply, List.tail_iterate, List.length_drop] using
      PolyCount.length (polyCountIterate polyTail (by simp) hn polyFirstFrame)
  have ht := polyIteB (hn.le hi) (polyOccurs hw hd hj false) (polyOccurs hw hi hj true)
  unfold PolySupport
  convert IsPolyTime.combine Bool.and ((hi.add (PolyCount.const 1)).le (hn.add hn)) ht using 2
    with x
  rw [Bool.eq_iff_iff]
  simp

private theorem polyRows {k : Word → ℕ} {s : Word → ℕ → Finset ℕ} (hk : PolyCount k)
    (hs : PolySupport (fun x => s (afterFrame x) (firstFrame x).length)) :
    IsPolyTime fun w => bitEncode ((List.range (k w)).map fun i => row (dimension w) (s w i)) := by
  conv =>
    arg 1
    ext w
    rw [Converter.bitEncode_eq_flatMap, List.flatMap_map]
  exact polyFlatMapRange (f := fun w i => delimit (bitEncode (row (dimension w) (s w i)))) hk
    (((PolySupport.write (polyDimension polyAfterFrame) hs).comp polyEncode).comp polyDelimit)

private theorem polyInstance : IsPolyTime (fun w => bitEncode (instanceOf w)) := by
  have hid : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  have hi := PolyCount.length polyFirstFrame
  have hpos := polyRows (s := fun _ i => {i}) (polyDimension hid)
    (PolySupport.insert hi PolySupport.empty)
  have hp := polyRows (s := fun w i => {i, w.length + i}) (PolyCount.length hid)
    (PolySupport.insert hi (PolySupport.insert ((PolyCount.length polyAfterFrame).add hi)
      PolySupport.empty))
  have hc := polyRows (s := clauseEdge) (polyCount hid) polyClauseEdge
  convert polyPack (polyDimension hid).binary (polyPack hpos (polyAppend hp hc)) using 2 with w
  change delimit (bitEncode (dimension w)) ++ (delimit (bitEncode (instanceOf w).2.1) ++
    bitEncode ((edgesOf w).map (row (dimension w)))) = _
  simp only [edgesOf, List.map_append, List.map_map, Function.comp_def, instanceOf, samples,
    Converter.bitEncode_eq_flatMap, List.flatMap_append]

/-- **SAT reduces to CONSISTENT 2-TERM DNF.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Pitt and Valiant (1988). -/
public theorem satDec_polyManyOneRed_consistentTwoTermDNF :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consistentTwoTermDNFDec := by
  exact (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, polyInstance, correct⟩

end MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF
