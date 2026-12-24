/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Chain
import Mathlib.Order.Fin.Basic
import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# CUT INTO ACYCLIC SUBGRAPHS belongs to NP

A certificate lists one colour class and a family of vertex sets. It suffices to list arc
endpoints. On each monochromatic arc the family members containing its tail must form a
proper subset of those containing its head.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs

@[expose] public section

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and the arc list (an entry `(u, v)`
is the arc `u → v`). -/
abbrev CutIntoAcyclicSubgraphsInstance := ℕ × List (ℕ × ℕ)

/-- The arc relation of the digraph on `Fin n`: `Arc i u v` when `(u, v)` is a listed arc. -/
def Arc (i : CutIntoAcyclicSubgraphsInstance) (u v : Fin i.1) : Prop :=
  ((u : ℕ), (v : ℕ)) ∈ i.2

/-- Well-formedness of an instance: the arc list describes a digraph on `0, …, n - 1` without
loops or repeated arcs (no arc listed twice, both endpoints below `n`, no arc from a vertex to
itself). -/
def WellFormed (i : CutIntoAcyclicSubgraphsInstance) : Prop :=
  i.2.Nodup ∧ ∀ a ∈ i.2, a.1 < i.1 ∧ a.2 < i.1 ∧ a.1 ≠ a.2

/-- Some partition of the vertices into two classes (a colouring `c : Fin n → Fin 2`) leaves no
directed cycle (closed directed walk of positive length, `SimpleGraph.IsDirectedCycle`) inside
one class, so both classes induce acyclic subgraphs. -/
def CutIntoAcyclicSubgraphsFeasible (i : CutIntoAcyclicSubgraphsInstance) : Prop :=
  ∃ c : Fin i.1 → Fin 2, ∀ (m : ℕ) (f : Fin (m + 2) → Fin i.1),
    SimpleGraph.IsDirectedCycle (Arc i) m f → ¬ ∃ col, ∀ j, c (f j) = col

open Classical in
/-- CUT INTO ACYCLIC SUBGRAPHS as a decision problem over bitstrings. -/
noncomputable def cutIntoAcyclicSubgraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CutIntoAcyclicSubgraphsInstance) x with
  | some i => decide (WellFormed i ∧ CutIntoAcyclicSubgraphsFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open BanksWinner (nodupRaw nodupRaw_pair polyNodupRaw)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open MinimumEquivalentDigraph (arcOk arcOkRaw arcOkRaw_eq polyArcOkRaw length_encode_list_le
  size_decodeNat_le)

private abbrev Certificate := List ℕ × List (List ℕ)
private abbrev Bits := List Bool

private def Certified (i : CutIntoAcyclicSubgraphsInstance) (w : Certificate) : Prop :=
  ∀ e ∈ i.2, w.1.contains e.1 = w.1.contains e.2 →
    (∀ t ∈ w.2, e.1 ∈ t → e.2 ∈ t) ∧ ∃ t ∈ w.2, e.1 ∉ t ∧ e.2 ∈ t

private theorem sound {i : CutIntoAcyclicSubgraphsInstance} {w : Certificate}
    (h : Certified i w) : CutIntoAcyclicSubgraphsFeasible i := by
  let rank (v : Fin i.1) : Set (List ℕ) := {t | t ∈ w.2 ∧ v.val ∈ t}
  refine ⟨fun v => finTwoEquiv.symm (w.1.contains v.val), ?_⟩
  rintro m f ⟨hclosed, harcs⟩ ⟨col, hc⟩
  have hmono : StrictMono (rank ∘ f) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    obtain ⟨hsub, t, ht, hu, hv⟩ := h _ (harcs j)
      (finTwoEquiv.symm.injective ((hc _).trans (hc _).symm))
    exact ⟨fun s hs => ⟨hs.1, hsub s hs.1 hs.2⟩, fun hle => hu (hle ⟨ht, hv⟩).2⟩
  exact (show (0 : Fin (m + 2)) ≠ Fin.last (m + 1) by simp)
    (hmono.injective (congrArg rank hclosed))

-- A positive return path of monochromatic arcs gives the closed walk in the problem statement.
private theorem ranks {i : CutIntoAcyclicSubgraphsInstance} (hw : WellFormed i)
    (hf : CutIntoAcyclicSubgraphsFeasible i) :
    ∃ (colour : ℕ → Bool) (rank : ℕ → ℕ),
      ∀ e ∈ i.2, colour e.1 = colour e.2 → rank e.1 < rank e.2 := by
  obtain ⟨c, hc⟩ := hf
  let G : Digraph (Fin i.1) := ⟨fun u v => Arc i u v ∧ c u = c v⟩
  have ac : G.IsAcyclic := by
    intro u hu
    obtain ⟨v, huv, hvu⟩ := Relation.TransGen.head'_iff.mp hu
    obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hvu
    have chain := List.IsChain.cons_cons huv hl
    let f : Fin (l.length + 2) → Fin i.1 := (u :: v :: l).get
    refine hc l.length f ⟨?_, fun j => (chain.getElem j.val j.succ.isLt).1⟩ ⟨c u, fun j => ?_⟩
    · change u = (u :: v :: l)[l.length + 1]
      rw [List.getLast_eq_getElem] at hlast
      exact hlast.symm
    · exact chain.induction (fun z => c z = c u) _ (fun _ _ h he => h.2.symm.trans he)
        (fun _ => rfl) _ (List.get_mem (u :: v :: l) j)
  obtain ⟨σ, hσ⟩ := ac.exists_isTopologicalOrder
  refine ⟨fun u => if h : u < i.1 then finTwoEquiv (c ⟨u, h⟩) else false,
    fun u => if h : u < i.1 then (σ ⟨u, h⟩).val else 0, fun e he => ?_⟩
  obtain ⟨hu, hv, -⟩ := hw.2 e he
  simp only [dite_eq_left hu, dite_eq_left hv, finTwoEquiv.injective.eq_iff]
  exact fun h => hσ (u := ⟨e.1, hu⟩) (v := ⟨e.2, hv⟩) ⟨he, h⟩

-- One final segment per arc head suffices, regardless of the binary vertex count.
private theorem complete {x : Bits} {i : CutIntoAcyclicSubgraphsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : CutIntoAcyclicSubgraphsFeasible i) :
    ∃ w, Certified i w ∧ (bitEncode w).length ≤ 16 * (x.length + 1) ^ 3 := by
  obtain ⟨colour, rank, hr⟩ := ranks hw hf
  let ends := i.2.map Prod.fst ++ i.2.map Prod.snd
  let cut (e : ℕ × ℕ) := ends.filter fun u => decide (rank e.2 ≤ rank u)
  refine ⟨(ends.filter colour, i.2.map cut), ?_, ?_⟩
  · intro e he h
    have hu : e.1 ∈ ends := List.mem_append_left _ (List.mem_map_of_mem he)
    have hv : e.2 ∈ ends := List.mem_append_right _ (List.mem_map_of_mem he)
    have hcol (u : ℕ) (hu : u ∈ ends) : (ends.filter colour).contains u = colour u := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, and_iff_right hu]
    have hlt := hr e he ((hcol _ hu).symm.trans (h.trans (hcol _ hv)))
    constructor
    · intro t ht ht'
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
      simp only [cut, List.mem_filter, decide_eq_true_eq] at ht' ⊢
      exact ⟨hv, ht'.2.trans hlt.le⟩
    · exact ⟨cut e, List.mem_map_of_mem he, by simp [cut, hlt.not_ge], by simp [cut, hv]⟩
  · have hE := decoded_snd_list_length_le (a := i.1) (bs := i.2) hx
    have hn : i.1.size ≤ x.length := by
      obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
      rw [← (Option.some.inj hp : decodeNat p = i.1), List.length_append, length_delimit]
      have := size_decodeNat_le p
      omega
    let B := 2 * x.length * (2 * x.length + 1)
    have bound (p : ℕ → Bool) : (bitEncode (ends.filter p)).length ≤ B := by
      refine (list_nat_encode_length_le _ x.length ?_).trans
        (Nat.mul_le_mul_right _ (List.filter_sublist.length_le.trans ?_))
      · intro u hu
        apply Nat.le_trans _ hn
        apply Nat.size_le_size
        rcases List.mem_append.mp (List.mem_filter.mp hu).1 with h | h <;>
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        · exact (hw.2 e he).1.le
        · exact (hw.2 e he).2.1.le
      · simp only [ends, List.length_append, List.length_map]; omega
    have hc := length_encode_list_le (i.2.map cut) B (by
      intro t ht
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp ht
      exact bound _)
    rw [List.length_map] at hc
    have hC := hc.trans (Nat.mul_le_mul_right _ hE)
    change (delimit (bitEncode (ends.filter colour)) ++ bitEncode (i.2.map cut)).length ≤ _
    rw [List.length_append, length_delimit]
    have hs := bound colour
    dsimp only [B] at hC hs
    nlinarith

/-! ### Verification on raw bitstrings -/

private def passes (w : Certificate) (e : ℕ × ℕ) : Bool :=
  (w.1.contains e.1 != w.1.contains e.2) ||
    (w.2.all (fun t => !t.contains e.1 || t.contains e.2) &&
      w.2.any fun t => !t.contains e.1 && t.contains e.2)

private def check (i : CutIntoAcyclicSubgraphsInstance) (w : Certificate) : Bool :=
  decide i.2.Nodup && i.2.all (arcOk i.1) && i.2.all (passes w)

private theorem check_iff {i : CutIntoAcyclicSubgraphsInstance} {w : Certificate} :
    check i w = true ↔ WellFormed i ∧ Certified i w := by
  simp only [check, WellFormed, Certified, arcOk, passes, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq,
    ← Bool.not_eq_true, List.contains_iff_mem, Ne, ← imp_iff_not_or, and_assoc]

private def passesRaw (w e : Bits) : Bool :=
  (natMemRaw (firstFrame w) (firstFrame e) != natMemRaw (firstFrame w) (afterFrame e)) ||
    (allF (fun a t => !natMemRaw t (firstFrame a) || natMemRaw t (afterFrame a)) e
      (afterFrame w) &&
    anyF (fun a t => !natMemRaw t (firstFrame a) && natMemRaw t (afterFrame a)) e (afterFrame w))

private theorem passesRaw_eq {w e : Bits} {W : Certificate} {a : ℕ × ℕ}
    (hw : bitDecode w = some W) (he : bitDecode e = some a) : passesRaw w e = passes W a := by
  obtain ⟨hs, hc⟩ := decode_pair_fields hw
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  simp only [passesRaw, passes, natMemRaw_eq hs, Option.some.inj hu, Option.some.inj hv]
  congr 2
  all_goals
    first | apply allF_decode hc | apply anyF_decode hc
    intro t s ht
    rw [natMemRaw_eq ht, natMemRaw_eq ht, Option.some.inj hu, Option.some.inj hv]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := CutIntoAcyclicSubgraphsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    (nodupRaw false (afterFrame q.1) && allF arcOkRaw (firstFrame q.1) (afterFrame q.1) &&
      allF passesRaw q.2 (afterFrame q.1))

private theorem verify_of_decode {x w : Bits} {i : CutIntoAcyclicSubgraphsInstance}
    {W : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some W) :
    verify (x, w) = check i W := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, nodupRaw_pair he,
    allF_decode he (fun a _ ha => arcOkRaw_eq (firstFrame x) ha), Option.some.inj hn,
    allF_decode he (fun e _ he => passesRaw_eq hw he), check]

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have tailTest := polyNatMemRaw a (f.comp f)
  have headTest := polyNatMemRaw a (f.comp a)
  have hp : IsPolyTime fun s => passesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine (· != ·) (polyNatMemRaw (f.comp f) (a.comp f))
      (polyNatMemRaw (f.comp f) (a.comp a)))
      (combine Bool.and (polyAllF (combine Bool.or (polyNotB tailTest) headTest) a (f.comp a))
        (polyAnyF (combine Bool.and (polyNotB tailTest) headTest) a (f.comp a)))
  have hN := polyDecodable_nat
  have hL := polyDecodable_list hN
  have hi := polyDecodable_prod hN (polyDecodable_list (polyDecodable_prod hN hN))
  have hc := polyDecodable_prod hL (polyDecodable_list hL)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := f.comp hu
  have hw := a.comp hu
  have he := hx.comp a
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (combine Bool.and (combine Bool.and (polyNodupRaw false he)
      (polyAllF polyArcOkRaw (hx.comp f) he)) (polyAllF hp hw he))) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **CUT INTO ACYCLIC SUBGRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cutIntoAcyclicSubgraphs_mem_NP :
    cutIntoAcyclicSubgraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CutIntoAcyclicSubgraphsInstance) x with
  | none => simp [cutIntoAcyclicSubgraphsDec, hx, verify]
  | some i =>
    simp only [cutIntoAcyclicSubgraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, h, hlen⟩ := complete hx hw hf
      refine ⟨bitEncode w, by simpa using hlen, ?_⟩
      rw [verify_of_decode hx (bitDecode_bitEncode _), check_iff]
      exact ⟨hw, h⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some W =>
        rw [verify_of_decode hx hw, check_iff] at hv
        exact ⟨hv.1, sound hv.2⟩

end MetaMathlibExt.Complexity.NPComplete.CutIntoAcyclicSubgraphs
