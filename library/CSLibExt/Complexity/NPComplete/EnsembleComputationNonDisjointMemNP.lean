/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EnsembleComputationNonDisjointDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Sublists

/-!
# ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3, belongs to NP

Members of the collection have at most three elements, and a result of a union operation that is
contained in no member never helps to build a member, since every result built from it contains
it. A sequence of union operations therefore only needs, besides the members themselves,
two-element sets inside the three-element members, and the certificate lists just those: a list
`D` of two-element lists. The check `check (m, C, J) D` asks that

* `0 < J`, no member is listed twice, and every member is a nonempty strictly increasing list of
  at most three entries below `m`, which, when it has three entries, contains a two-entry list of
  `C ++ D`;
* every list of `D` is a strictly increasing list of two entries below `m`;
* `C` and `D` have at most `J` lists in all.

The main steps:

* `check_sound`: a passing certificate gives a well-formed instance with the sequence that builds
  the lists of `D`, then the members of at most two elements, from singletons (`{a} ∪ {a}` for a
  singleton member, which needs the operands to overlap), and then each three-element member
  from a two-element list inside it and its third element (`realize`).
* `check_complete`: a well-formed feasible instance passes the certificate of the two-element
  results of a feasible sequence that lie inside members without being members. The first
  operation producing a three-element member has a two-element result as an operand
  (`exists_pair_result`), and distinct lists of `C ++ D` are distinct results, so `C ++ D` has at
  most as many lists as the sequence has operations. The certificate has at most
  `40 (|x| + 1)²` bits on an encoding `x` (`length_certificate_le`).
* `checkRaw`, the verifier: the check on bit strings, read on the raw input with the
  polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The
  members are compared after normalizing their entries
  (`Cslib.Complexity.FramedCNF.normalizeNat`, mapped over the frames with
  `Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`) by the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`. `checkRaw_eq` relates it to
  `check`, and `polyCheckRaw` proves it polynomial-time.
* `ensembleComputationNonDisjoint_mem_NP`: the problem belongs to NP.

The layout of the verifier and of these proofs follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. The first section collects the
helpers adapted from other modules' private code, each with a note naming its source. Notes at
`incB`, `incRaw`, `incRaw_eq` and `scan_norm` name the private code of other modules that those
declarations match or follow.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputationNonDisjoint

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
  (EnsembleComputationInstance toSubset operandValue)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyAppend polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Helpers adapted from other modules

Each declaration in this section adapts a private helper of another module, which its note names.
-/

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for any check that
-- is polynomial-time on polynomial-time arguments.
/-- A check on two raw bit strings that is polynomial-time on polynomial-time arguments is
polynomial-time as a test on pairs of bit strings. -/
private theorem polyPairOf {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) :
    IsPolyTime fun q : List Bool × List Bool => R q.1 q.2 := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (hR (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
  -- The encoding of the pair `(x, w)` is `delimit (bitEncode x) ++ bitEncode w`.
  change R (StreamScan.unframeBits (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)))
    (StreamScan.unframeBits (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = _
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

-- Adapted from the private `natStep` of `KAnonymityMemNP.lean`, with a Boolean state.
/-- One step of the scan that normalizes a binary number: copy the bit, and record whether it is
`false`. -/
private def normStep (_ : Bool) (b : Bool) : Bool × List Bool := (!b, [b])

-- Adapted from the private `natFinish` of `KAnonymityMemNP.lean`, with a Boolean state.
/-- The end of the scan that normalizes a binary number: append `true` after a last bit `false`. -/
private def normFinish (q : Bool) : List Bool := if q then [true] else []

/-! ### The check on decoded instances -/

-- The same check as the private `ascending` of `MaximumLeafSpanningTreeMemNP.lean`, with
-- `key = id`.
/-- The list `c` is nonempty and strictly increasing with entries below `m`: each entry of `c` is
below the next entry of `c ++ [m]`. -/
private def incB (m : ℕ) (c : List ℕ) : Bool :=
  decide (c.length = (c.tail ++ [m]).length) &&
    (c.zip (c.tail ++ [m])).all fun p => decide (p.1 < p.2)

private theorem incB_cons_cons (m a b : ℕ) (t : List ℕ) :
    incB m (a :: b :: t) = (decide (a < b) && incB m (b :: t)) := by
  simp [incB]

private theorem incB_cons_iff (m a : ℕ) (t : List ℕ) :
    incB m (a :: t) = true ↔ (a :: t).Pairwise (· < ·) ∧ ∀ x ∈ a :: t, x < m := by
  induction t generalizing a with
  | nil => simp [incB]
  | cons b t ih =>
    rw [incB_cons_cons, Bool.and_eq_true, decide_eq_true_eq, ih b]
    constructor
    · rintro ⟨hab, hpw, hm⟩
      refine ⟨List.Pairwise.cons (fun x hx => ?_) hpw, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · exact hab.trans (List.rel_of_pairwise_cons hpw hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hab.trans (hm _ List.mem_cons_self)
        · exact hm x hx
    · rintro ⟨hpw, hm⟩
      exact ⟨List.rel_of_pairwise_cons hpw List.mem_cons_self, hpw.of_cons,
        fun x hx => hm x (List.mem_cons_of_mem a hx)⟩

private theorem incB_iff (m : ℕ) :
    ∀ c : List ℕ, incB m c = true ↔ c ≠ [] ∧ c.Pairwise (· < ·) ∧ ∀ a ∈ c, a < m
  | [] => by simp [incB]
  | a :: t => by simpa using incB_cons_iff m a t

/-- A member `c`, checked against the members followed by the lists of the certificate, `CD`: a
nonempty strictly increasing list of at most three entries below `m` that, when it has three
entries, contains a two-entry list of `CD`. -/
private def memberB (m : ℕ) (CD : List (List ℕ)) (c : List ℕ) : Bool :=
  incB m c && !decide (3 < c.length) &&
    (!decide (2 < c.length) || CD.any fun e => decide (e.length = 2) && decide (e ⊆ c))

/-- A list of the certificate: a strictly increasing list of two entries below `m`. -/
private def pairB (m : ℕ) (e : List ℕ) : Bool := incB m e && decide (e.length = 2)

/-- The check on an instance `(m, C, J)` and a certificate `D`. -/
private def check (i : EnsembleComputationInstance) (D : List (List ℕ)) : Bool :=
  decide (0 < i.2.2) && i.2.1.all (memberB i.1 (i.2.1 ++ D)) && D.all (pairB i.1) &&
    decide i.2.1.Nodup && !decide (i.2.2 < (i.2.1 ++ D).length)

/-! ### Soundness -/

/-- **Lists of at most three elements, built in order.** Let `R` be a list of nonempty strictly
increasing lists of at most three entries below `m` in which every three-entry list contains an
earlier two-entry list. Then the sets `toSubset m R[t]` are the results of a sequence of union
operations: `{a} ∪ {a}` for `[a]`, `{a} ∪ {b}` for `[a, b]`, and an earlier two-element result
with the remaining element for a three-entry list. -/
private theorem realize {m : ℕ} (R : List (List ℕ))
    (hR : ∀ r ∈ R, r ≠ [] ∧ r.Pairwise (· < ·) ∧ (∀ a ∈ r, a < m) ∧ r.length ≤ 3)
    (h3 : ∀ t : Fin R.length, R[t].length = 3 →
      ∃ k : Fin R.length, k < t ∧ R[k].length = 2 ∧ R[k] ⊆ R[t]) :
    ∃ x y : Fin R.length → Fin m ⊕ Fin R.length,
      (∀ t k, x t = .inr k → k < t) ∧ (∀ t k, y t = .inr k → k < t) ∧
      ∀ t, toSubset m R[t] = operandValue (fun s : Fin R.length => toSubset m R[s]) (x t) ∪
        operandValue (fun s : Fin R.length => toSubset m R[s]) (y t) := by
  have key : ∀ t : Fin R.length, ∃ o : (Fin m ⊕ Fin R.length) × (Fin m ⊕ Fin R.length),
      (∀ k, o.1 = .inr k → k < t) ∧ (∀ k, o.2 = .inr k → k < t) ∧
      toSubset m R[t] = operandValue (fun s : Fin R.length => toSubset m R[s]) o.1 ∪
        operandValue (fun s : Fin R.length => toSubset m R[s]) o.2 := by
    intro t
    obtain ⟨hne, hpw, hlt, hl3⟩ := hR _ (List.getElem_mem t.2)
    have h3t := h3 t
    generalize hr : R[t] = r at hne hpw hlt hl3 h3t ⊢
    rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, r⟩⟩⟩⟩
    · exact absurd rfl hne
    · refine ⟨(.inl ⟨a, hlt a (by simp)⟩, .inl ⟨a, hlt a (by simp)⟩), by simp, by simp, ?_⟩
      ext u
      simp [toSubset, operandValue, Fin.ext_iff]
    · refine ⟨(.inl ⟨a, hlt a (by simp)⟩, .inl ⟨b, hlt b (by simp)⟩), by simp, by simp, ?_⟩
      ext u
      simp [toSubset, operandValue, Fin.ext_iff]
    · obtain ⟨k, hk, hk2, hsub⟩ := h3t rfl
      have hk2' : R[(k : ℕ)].length = 2 := hk2
      obtain ⟨-, hkpw, -, -⟩ := hR _ (List.getElem_mem k.2)
      have hnd : [a, b, d].Nodup := hpw.imp ne_of_lt
      have hknd : R[k].Nodup := hkpw.imp ne_of_lt
      -- Some entry of `[a, b, d]` is missing from the two-entry list `R[k]`.
      obtain ⟨v, hv, hvk⟩ : ∃ v ∈ [a, b, d], v ∉ R[k] := by
        by_contra hall
        push Not at hall
        have := (hnd.subperm hall).length_le
        simp only [List.length_cons, List.length_nil] at this
        omega
      refine ⟨(.inr k, .inl ⟨v, hlt v hv⟩), fun k' hk' => by cases hk'; exact hk, by simp, ?_⟩
      ext u
      simp only [toSubset, operandValue, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · intro hu
        by_contra hno
        push Not at hno
        have hnd' : ((u : ℕ) :: v :: R[k]).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hno.2, hno.1⟩, hvk, hknd⟩
        have hsub' : ((u : ℕ) :: v :: R[k]) ⊆ [a, b, d] := by
          intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | rfl | hw
          · exact hu
          · exact hv
          · exact hsub hw
        have := (hnd'.subperm hsub').length_le
        simp only [List.length_cons, List.length_nil] at this
        omega
      · rintro (hu | hu)
        · exact hsub hu
        · rw [hu]; exact hv
    · simp only [List.length_cons] at hl3
      omega
  choose o ho₁ ho₂ ho using key
  exact ⟨fun t => (o t).1, fun t => (o t).2, ho₁, ho₂, ho⟩

private theorem check_sound {i : EnsembleComputationInstance} {D : List (List ℕ)}
    (h : check i D = true) : WellFormed i ∧ EnsembleComputationNonDisjointFeasible i := by
  obtain ⟨m, C, J⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨hJ, hC⟩, hD⟩, hnd⟩, hlen⟩ := h
  have hmem : ∀ c ∈ C, (c ≠ [] ∧ c.Pairwise (· < ·) ∧ ∀ a ∈ c, a < m) ∧ c.length ≤ 3 ∧
      (2 < c.length → ∃ e ∈ C ++ D, e.length = 2 ∧ e ⊆ c) := by
    intro c hc
    have := hC c hc
    simp only [memberB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, incB_iff] at this
    obtain ⟨⟨hinc, h3⟩, hcov⟩ := this
    refine ⟨hinc, h3, fun h2 => ?_⟩
    rcases hcov with h | ⟨e, he, he2, hsub⟩
    · omega
    · exact ⟨e, he, he2, hsub⟩
  have hpair : ∀ e ∈ D, (e ≠ [] ∧ e.Pairwise (· < ·) ∧ ∀ a ∈ e, a < m) ∧ e.length = 2 := by
    intro e he
    simpa [pairB, incB_iff] using hD e he
  refine ⟨⟨⟨fun c hc => ⟨(hmem c hc).1.2.1, (hmem c hc).1.2.2⟩, hnd, hJ⟩,
    fun c hc => (hmem c hc).2.1⟩, ?_⟩
  -- The lists of `D`, then the members of at most two entries, then the other members.
  set L := D ++ C.filter (fun c => decide (c.length ≤ 2)) with hL
  set R := L ++ C.filter (fun c => !decide (c.length ≤ 2)) with hR
  have hRlen : R.length = (C ++ D).length := by
    simp only [hR, hL, List.length_append]
    have := List.length_eq_length_filter_add (l := C) (fun c => decide (c.length ≤ 2))
    omega
  have hRmem : ∀ r ∈ R, r ∈ C ∨ r ∈ D := by
    intro r hr
    simp only [hR, hL, List.mem_append, List.mem_filter] at hr
    tauto
  have hRrow : ∀ r ∈ R, r ≠ [] ∧ r.Pairwise (· < ·) ∧ (∀ a ∈ r, a < m) ∧ r.length ≤ 3 := by
    intro r hr
    rcases hRmem r hr with hr | hr
    · exact ⟨(hmem r hr).1.1, (hmem r hr).1.2.1, (hmem r hr).1.2.2, (hmem r hr).2.1⟩
    · exact ⟨(hpair r hr).1.1, (hpair r hr).1.2.1, (hpair r hr).1.2.2, by
        rw [(hpair r hr).2]; omega⟩
  have hR3 : ∀ t : Fin R.length, R[t].length = 3 →
      ∃ k : Fin R.length, k < t ∧ R[k].length = 2 ∧ R[k] ⊆ R[t] := by
    intro t ht3
    -- The lists of `L` have at most two entries, so `R[t]` is a member after them.
    have htL : L.length ≤ t := by
      by_contra hlt
      push Not at hlt
      have hmemL : R[t] ∈ L := by
        rw [show R[t] = L[(t : ℕ)] from List.getElem_append_left hlt]
        exact List.getElem_mem hlt
      simp only [hL, List.mem_append, List.mem_filter, decide_eq_true_eq] at hmemL
      rcases hmemL with h | ⟨-, h⟩
      · rw [(hpair _ h).2] at ht3; omega
      · omega
    have hmemC : R[t] ∈ C := by
      have : R[t] ∈ C.filter (fun c => !decide (c.length ≤ 2)) := by
        rw [show R[t] = (C.filter (fun c => !decide (c.length ≤ 2)))[(t : ℕ) - L.length]'(by
          have := t.2; simp only [hR, List.length_append] at this; omega) from
          List.getElem_append_right htL]
        exact List.getElem_mem _
      exact (List.mem_filter.mp this).1
    obtain ⟨e, he, he2, hsub⟩ := (hmem _ hmemC).2.2 (by omega)
    have heL : e ∈ L := by
      simp only [List.mem_append] at he
      rcases he with he | he
      · simp [hL, he, he2]
      · simp [hL, he]
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem heL
    refine ⟨⟨k, by simp only [hR, List.length_append]; omega⟩, Fin.lt_def.mpr (by
      change k < (t : ℕ); omega), ?_, ?_⟩
    · change R[k].length = 2
      rw [show R[k] = L[k] from List.getElem_append_left hk, hke, he2]
    · change R[k] ⊆ R[t]
      rw [show R[k] = L[k] from List.getElem_append_left hk, hke]
      exact hsub
  obtain ⟨x, y, hx, hy, hz⟩ := realize (m := m) R hRrow hR3
  refine ⟨R.length, by rw [hRlen]; exact hlen, fun s => toSubset m R[s], x, y, hx, hy, hz, ?_⟩
  intro c hc
  have hcR : c ∈ R := by
    by_cases h2 : c.length ≤ 2
    · simp [hR, hL, hc, h2]
    · simp [hR, hL, hc, h2]
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hcR
  exact ⟨⟨t, ht⟩, rfl⟩

/-! ### Completeness -/

/-- Every result of a sequence of union operations is nonempty. -/
private theorem result_nonempty {m j : ℕ} {z : Fin j → Finset (Fin m)}
    {x y : Fin j → Fin m ⊕ Fin j} (hx : ∀ t k, x t = .inr k → k < t)
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) (t : Fin j) :
    (z t).Nonempty := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    rw [hz t]
    refine Finset.Nonempty.mono Finset.subset_union_left ?_
    cases hxt : x t with
    | inl a => exact ⟨a, by simp [operandValue]⟩
    | inr k => exact ih k (hx t k hxt)

/-- **A two-element result inside a three-element result.** In a sequence of union operations, if
some result is a three-element set `S`, then some result is a two-element subset of `S`: the
first operation producing `S` has operands that are proper subsets of `S`, so one of them has two
elements, and a singleton operand has one. -/
private theorem exists_pair_result {m j : ℕ} {z : Fin j → Finset (Fin m)}
    {x y : Fin j → Fin m ⊕ Fin j} (hx : ∀ t k, x t = .inr k → k < t)
    (hy : ∀ t k, y t = .inr k → k < t)
    (hz : ∀ t, z t = operandValue z (x t) ∪ operandValue z (y t)) {S : Finset (Fin m)}
    (hS : S.card = 3) (t : Fin j) (ht : z t = S) : ∃ k, (z k).card = 2 ∧ z k ⊆ S := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    have hA : operandValue z (x t) ⊆ S := ht ▸ hz t ▸ Finset.subset_union_left
    have hB : operandValue z (y t) ⊆ S := ht ▸ hz t ▸ Finset.subset_union_right
    -- An operand with two elements is a two-element result.
    have two : ∀ o : Fin m ⊕ Fin j, operandValue z o ⊆ S → (operandValue z o).card = 2 →
        ∃ k, (z k).card = 2 ∧ z k ⊆ S := by
      intro o hsub h2
      cases o with
      | inl a => simp [operandValue] at h2
      | inr k => exact ⟨k, h2, hsub⟩
    -- An operand that is not an earlier result equal to `S` has at most two elements.
    have small : ∀ o : Fin m ⊕ Fin j, (∀ k, o = .inr k → k < t) → operandValue z o ⊆ S →
        (∃ k, (z k).card = 2 ∧ z k ⊆ S) ∨ (operandValue z o).card ≤ 2 := by
      intro o ho hsub
      cases o with
      | inl a => exact Or.inr (by simp [operandValue])
      | inr k =>
        by_cases hk : z k = S
        · exact Or.inl (ih k (ho k rfl) hk)
        · refine Or.inr ?_
          have hsub' : z k ⊆ S := hsub
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hk⟩)
          change (z k).card ≤ 2
          omega
    have hcard : S.card ≤ (operandValue z (x t)).card + (operandValue z (y t)).card := by
      rw [← ht, hz t]
      exact Finset.card_union_le _ _
    rcases small _ (hx t) hA with h | hxa
    · exact h
    rcases small _ (hy t) hB with h | hyb
    · exact h
    by_cases h2 : (operandValue z (x t)).card = 2
    · exact two _ hA h2
    · exact two _ hB (by omega)

/-- A strictly increasing list with entries below `m` has as many entries as its subset of
`Fin m`. -/
private theorem card_toSubset {m : ℕ} {c : List ℕ} (hc : c.Pairwise (· < ·))
    (hm : ∀ a ∈ c, a < m) : (toSubset m c).card = c.length := by
  -- `Fin.val` maps the subset onto the entries of `c`.
  have himage : (toSubset m c).image Fin.val = c.toFinset := by
    ext a
    simp only [toSubset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    exact ⟨fun ⟨u, hu, hua⟩ => hua ▸ hu, fun ha => ⟨⟨a, hm a ha⟩, ha, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himage,
    List.toFinset_card_of_nodup (hc.imp ne_of_lt)]

/-- Strictly increasing lists with entries below `m` and the same subset of `Fin m` are equal. -/
private theorem eq_of_toSubset_eq {m : ℕ} {c d : List ℕ} (hc : c.Pairwise (· < ·))
    (hd : d.Pairwise (· < ·)) (hcm : ∀ a ∈ c, a < m) (hdm : ∀ a ∈ d, a < m)
    (h : toSubset m c = toSubset m d) : c = d := by
  refine hc.eq_of_mem_iff hd fun a => ⟨fun ha => ?_, fun ha => ?_⟩
  · have hu : (⟨a, hcm a ha⟩ : Fin m) ∈ toSubset m d := h ▸ by simp [toSubset, ha]
    simpa [toSubset] using hu
  · have hu : (⟨a, hdm a ha⟩ : Fin m) ∈ toSubset m c := h ▸ by simp [toSubset, ha]
    simpa [toSubset] using hu

private theorem check_complete {i : EnsembleComputationInstance} (hw : WellFormed i)
    (hf : EnsembleComputationNonDisjointFeasible i) :
    ∃ D, check i D = true ∧ D.length ≤ 3 * i.2.1.length ∧
      ∀ e ∈ D, e.length = 2 ∧ ∀ a ∈ e, a < i.1 := by
  obtain ⟨m, C, J⟩ := i
  obtain ⟨⟨hrow, hnd, hJ⟩, h3⟩ := hw
  obtain ⟨j, hj, z, x, y, hx, hy, hz, hrep⟩ := hf
  dsimp only at hrow hnd hJ h3 hj z x y hx hy hz hrep ⊢
  -- The two-element lists inside members that are results but not members.
  set D : List (List ℕ) := ((C.flatMap (List.sublistsLen 2)).filter
    fun e => decide ((∃ t, z t = toSubset m e) ∧ e ∉ C)).dedup with hDdef
  have hDmem : ∀ e ∈ D,
      ∃ c ∈ C, e.Sublist c ∧ e.length = 2 ∧ (∃ t, z t = toSubset m e) ∧ e ∉ C := by
    intro e he
    simp only [hDdef, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_sublistsLen,
      decide_eq_true_eq] at he
    obtain ⟨⟨c, hc, hsub, h2⟩, hres, hnot⟩ := he
    exact ⟨c, hc, hsub, h2, hres, hnot⟩
  have hDrow : ∀ e ∈ D, e.Pairwise (· < ·) ∧ (∀ a ∈ e, a < m) ∧ e.length = 2 := by
    intro e he
    obtain ⟨c, hc, hsub, h2, -, -⟩ := hDmem e he
    exact ⟨(hrow c hc).1.sublist hsub, fun a ha => (hrow c hc).2 a (hsub.subset ha), h2⟩
  have hres : ∀ w ∈ C ++ D, ∃ t, z t = toSubset m w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hrep w hw
    · obtain ⟨-, -, -, -, hres, -⟩ := hDmem w hw
      exact hres
  have hshape : ∀ w ∈ C ++ D, w.Pairwise (· < ·) ∧ ∀ a ∈ w, a < m := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hrow w hw
    · exact ⟨(hDrow w hw).1, (hDrow w hw).2.1⟩
  -- Every member is nonempty, since every result is.
  have hne : ∀ c ∈ C, c ≠ [] := by
    rintro c hc rfl
    obtain ⟨t, ht⟩ := hrep [] hc
    have := result_nonempty hx hz t
    rw [ht] at this
    simp [toSubset] at this
  -- A three-element member contains a two-element list of `C ++ D`.
  have hcover : ∀ c ∈ C, 2 < c.length → ∃ e ∈ C ++ D, e.length = 2 ∧ e ⊆ c := by
    intro c hc hc2
    have hc3 : c.length = 3 := le_antisymm (h3 c hc) hc2
    obtain ⟨t, ht⟩ := hrep c hc
    obtain ⟨k, hk2, hksub⟩ := exists_pair_result hx hy hz
      (by rw [card_toSubset (hrow c hc).1 (hrow c hc).2, hc3]) t ht
    set e := c.filter fun a => decide (∃ u ∈ z k, (u : ℕ) = a) with he
    have hsub : e.Sublist c := List.filter_sublist
    have hez : toSubset m e = z k := by
      ext u
      simp only [he, toSubset, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨-, v, hv, hvu⟩
        rwa [← Fin.ext hvu]
      · intro hu
        have := hksub hu
        simp only [toSubset, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact ⟨this, u, hu, rfl⟩
    have he2 : e.length = 2 := by
      rw [← card_toSubset ((hrow c hc).1.sublist hsub)
        (fun a ha => (hrow c hc).2 a (hsub.subset ha)), hez, hk2]
    refine ⟨e, ?_, he2, hsub.subset⟩
    by_cases heC : e ∈ C
    · exact List.mem_append_left _ heC
    · refine List.mem_append_right _ ?_
      simp only [hDdef, List.mem_dedup, List.mem_filter, List.mem_flatMap, List.mem_sublistsLen,
        decide_eq_true_eq]
      exact ⟨⟨c, hc, hsub, he2⟩, ⟨k, hez.symm⟩, heC⟩
  -- Distinct lists of `C ++ D` are distinct results, so there are at most `j` of them.
  have hcount : (C ++ D).length ≤ j := by
    have hnodup : (C ++ D).Nodup := by
      refine List.nodup_append.mpr ⟨hnd, List.nodup_dedup _, ?_⟩
      rintro a ha b hb rfl
      obtain ⟨-, -, -, -, -, hnot⟩ := hDmem a hb
      exact hnot ha
    have hinj : Set.InjOn (toSubset m) ((C ++ D).toFinset : Set (List ℕ)) := by
      intro a ha b hb hab
      have ha' := hshape a (List.mem_toFinset.mp ha)
      have hb' := hshape b (List.mem_toFinset.mp hb)
      exact eq_of_toSubset_eq ha'.1 hb'.1 ha'.2 hb'.2 hab
    have hsub : (C ++ D).toFinset.image (toSubset m) ⊆ Finset.univ.image z := by
      intro s hs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t, ht⟩ := hres w (List.mem_toFinset.mp hw)
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩
    calc (C ++ D).length = (C ++ D).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ = ((C ++ D).toFinset.image (toSubset m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin j)).card := Finset.card_image_le
      _ = j := by simp
  refine ⟨D, ?_, ?_, fun e he => ⟨(hDrow e he).2.2, (hDrow e he).2.1⟩⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    refine ⟨⟨⟨⟨hJ, fun c hc => ?_⟩, fun e he => ?_⟩, hnd⟩, hcount.trans hj⟩
    · simp only [memberB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, incB_iff]
      refine ⟨⟨⟨hne c hc, hrow c hc⟩, h3 c hc⟩, ?_⟩
      by_cases h2 : c.length ≤ 2
      · exact Or.inl h2
      · obtain ⟨e, he, he2, hsub⟩ := hcover c hc (by omega)
        exact Or.inr ⟨e, he, he2, hsub⟩
    · simp only [pairB, Bool.and_eq_true, decide_eq_true_eq, incB_iff]
      obtain ⟨hpw, hlt, h2⟩ := hDrow e he
      refine ⟨⟨?_, hpw, hlt⟩, h2⟩
      rintro rfl
      simp at h2
  · -- At most three two-element sublists per member.
    calc D.length ≤ ((C.flatMap (List.sublistsLen 2)).filter
          fun e => decide ((∃ t, z t = toSubset m e) ∧ e ∉ C)).length :=
          (List.dedup_sublist _).length_le
      _ ≤ (C.flatMap (List.sublistsLen 2)).length := List.length_filter_le _ _
      _ = (C.map fun c => c.length.choose 2).sum := by
          simp [List.length_flatMap, List.length_sublistsLen]
      _ ≤ C.length * 3 := by
          refine (List.sum_le_length_nsmul _ 3 fun n hn => ?_).trans (by simp)
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
          exact (Nat.choose_le_choose 2 (h3 c hc)).trans (by decide)
      _ = 3 * C.length := Nat.mul_comm _ _

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance `(m, C, J)`, a list of at most
`3 |C|` two-entry lists of entries below `m` has an encoding of at most `40 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : EnsembleComputationInstance}
    (hx : bitDecode x = some i) {D : List (List ℕ)} (hlen : D.length ≤ 3 * i.2.1.length)
    (hD : ∀ e ∈ D, e.length = 2 ∧ ∀ a ∈ e, a < i.1) :
    (bitEncode D).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨m, C, J⟩ := i
  have hC : C.length ≤ x.length := decoded_middle_list_length_le hx
  obtain ⟨Mp, r, rfl, hMp, -⟩ := decoded_pair_parts hx
  dsimp only at hlen hD hC
  -- The bound `m` has at most `|Mp| + 1` binary digits.
  have hm : m.size ≤ Mp.length + 1 := by
    rw [← Option.some.inj hMp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Mp
  have he : ∀ e ∈ D, (delimit (bitEncode e)).length ≤ 8 * m.size + 5 := by
    intro e heD
    obtain ⟨h2, hlt⟩ := hD e heD
    have := list_nat_encode_length_le e m.size fun a ha => Nat.size_le_size (hlt a ha).le
    rw [length_delimit]
    rw [h2] at this
    omega
  have htot : (bitEncode D).length ≤ D.length * (8 * m.size + 5) := by
    change (((D.map bitEncode).map delimit).flatten).length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (8 * m.size + 5) fun n hn => ?_).trans (by simp)
    obtain ⟨e, heD, rfl⟩ := List.mem_map.mp hn
    exact he e heD
  simp only [List.length_append, length_delimit] at hC ⊢
  have h₁ : D.length * (8 * m.size + 5) ≤
      (3 * (2 * Mp.length + 1 + r.length)) * (8 * (2 * Mp.length + 1 + r.length) + 13) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

-- The same check as the raw ascending check `all2 natLtRaw [] L (afterFrame L ++ delimit N)` of
-- `MaximumLeafSpanningTreeMemNP.lean`, with its private `natLtRaw` inlined.
/-- The list `c` is nonempty and strictly increasing with entries below `decodeNat M`: each entry
is below the next entry of `c ++ [M]`. -/
private def incRaw (M c : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] c (afterFrame c ++ delimit M)

/-- The entry `a` occurs in the list `c`, read on `delimit c ++ a`. -/
private def inRaw (c a : List Bool) : Bool :=
  anyF (fun a b => decide (decodeNat b = decodeNat a)) a c

/-- A list `e` of two entries that occur in the list `c`, read on `delimit c ++ e`. -/
private def pairInRaw (c e : List Bool) : Bool :=
  frameCountEq (encodeNat 2) e && allF inRaw c e

/-- A member `c`, read on `delimit (delimit M ++ CD) ++ c`, where `CD` lists the members and then
the lists of the certificate. -/
private def memberRaw (ctx c : List Bool) : Bool :=
  incRaw (firstFrame ctx) c && !frameLt (encodeNat 3) c &&
    (!frameLt (encodeNat 2) c || anyF pairInRaw c (afterFrame ctx))

/-- A list `e` of the certificate, read on `delimit M ++ e`. -/
private def pairRaw (M e : List Bool) : Bool := incRaw M e && frameCountEq (encodeNat 2) e

/-- The members with each entry normalized: KAnonymityMemNP normalizes its table the same way
before the same frame-multiplicity check. -/
private def normRows : List Bool → List Bool :=
  FrameMap.frameMap (FrameMap.frameStep normStep normFinish false) (fun _ => []) (false, false)

/-- **The verifier.** The instance `x = delimit M ++ delimit Cr ++ Jr` and the certificate `w`
decode, `Jr` is not empty, the members of `Cr` and the lists of `w` pass their checks, the members
with normalized entries are distinct, and `Cr ++ w` has at most `decodeNat Jr` frames. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := EnsembleComputationInstance) x).isSome &&
    (bitDecode (α := List (List ℕ)) w).isSome &&
    !(afterFrame (afterFrame x)).isEmpty &&
    allF memberRaw (delimit (firstFrame x) ++ (firstFrame (afterFrame x) ++ w))
      (firstFrame (afterFrame x)) &&
    allF pairRaw (firstFrame x) w &&
    FrameCount.countCheck false (normRows (firstFrame (afterFrame x))) [true, true] &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame x) ++ w)

/-! ### The raw check reads the decoded instance -/

private theorem decode_afterFrame {α : Type} [BitstringEncoding α] {x : List Bool}
    {l : List α} (h : bitDecode x = some l) : bitDecode (afterFrame x) = some l.tail := by
  change (undelimitBlocks x).bind (·.mapM bitDecode) = some l at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hbs]
  rcases List.mapM_eq_some_iff_forall₂.mp hm with _ | ⟨-, hrest⟩
  · rfl
  · simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    change (undelimitBlocks _).bind (·.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr hrest

private theorem decode_append {α : Type} [BitstringEncoding α] {x y : List Bool}
    {l₁ l₂ : List α} (hx : bitDecode x = some l₁) (hy : bitDecode y = some l₂) :
    bitDecode (x ++ y) = some (l₁ ++ l₂) := by
  change (undelimitBlocks x).bind (·.mapM bitDecode) = some l₁ at hx
  change (undelimitBlocks y).bind (·.mapM bitDecode) = some l₂ at hy
  obtain ⟨bs, hbs, hm₁⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨cs, hcs, hm₂⟩ := Option.bind_eq_some_iff.mp hy
  change (undelimitBlocks (x ++ y)).bind (·.mapM bitDecode) = _
  rw [blocks_decode_sound hbs, blocks_decode_sound hcs, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hm₁, hm₂]

-- The same reading as that of the raw ascending check of `MaximumLeafSpanningTreeMemNP.lean`
-- (`natLtRaw_eq` and `decode_shift`), with `decode_shift` split into `decode_afterFrame` and
-- `decode_append`.
private theorem incRaw_eq (M : List Bool) {c : List Bool} {l : List ℕ}
    (hc : bitDecode c = some l) : incRaw M c = incB (decodeNat M) l := by
  have hM : bitDecode (α := List ℕ) (delimit M) = some [decodeNat M] := by
    rw [← List.append_nil (delimit M), decode_list_delimit]
    rfl
  exact all2_decode (Q := fun a b => decide (a < b)) hc (decode_append (decode_afterFrame hc) hM)
    fun a b u v ha hb => by rw [← Option.some.inj ha, ← Option.some.inj hb]

private theorem subRaw_eq {c e : List Bool} {cl el : List ℕ} (hc : bitDecode c = some cl)
    (he : bitDecode e = some el) : allF inRaw c e = decide (el ⊆ cl) := by
  rw [allF_decode (Q := fun a => cl.contains a) he fun a v ha => ?_]
  · rw [Bool.eq_iff_iff]
    simp [List.subset_def]
  · rw [inRaw, anyF_decode (Q := fun b => decide (b = v)) hc fun b u hb => ?_]
    · rw [Bool.eq_iff_iff]
      simp
    · rw [← Option.some.inj ha, ← Option.some.inj hb]

private theorem memberRaw_eq (M CDr c : List Bool) {CD : List (List ℕ)} {cl : List ℕ}
    (hCD : bitDecode CDr = some CD) (hc : bitDecode c = some cl) :
    memberRaw (delimit M ++ CDr) c = memberB (decodeNat M) CD cl := by
  simp only [memberRaw, memberB, firstFrame_delimit, afterFrame_delimit, incRaw_eq M hc,
    frameLt_decode hc, decode_encodeNat]
  rw [anyF_decode (Q := fun e => decide (e.length = 2) && decide (e ⊆ cl)) hCD
    fun e el he => ?_]
  rw [pairInRaw, frameCountEq_decode he, subRaw_eq hc he, decode_encodeNat]

private theorem pairRaw_eq (M : List Bool) {e : List Bool} {el : List ℕ}
    (he : bitDecode e = some el) : pairRaw M e = pairB (decodeNat M) el := by
  rw [pairRaw, pairB, incRaw_eq M he, frameCountEq_decode he, decode_encodeNat]

-- Adapted from the private `scan_nat_aux` and `scan_nat` of `KAnonymityMemNP.lean`, for the
-- Boolean state of `normStep`.
private theorem scan_norm (p : List Bool) : scan normStep normFinish false p =
    Cslib.Complexity.FramedCNF.normalizeNat p := by
  -- After reading `p` from the state `q`, the state is the negation of the last bit of `p`.
  have key : ∀ q,
      scan normStep normFinish q p = p ++ normFinish ((p.getLast?.map (!·)).getD q) := by
    induction p with
    | nil => intro q; rfl
    | cons b p ih =>
      intro q
      simp only [scan, normStep, ih, List.cons_append, List.getLast?_cons,
        Option.map_some, Option.getD_some]
      cases p.getLast? <;> rfl
  rw [key]
  unfold Cslib.Complexity.FramedCNF.normalizeNat normFinish
  rcases p.getLast? with _ | _ | _ <;> simp

private theorem normRows_eq {Cr : List Bool} {C : List (List ℕ)} (h : bitDecode Cr = some C) :
    normRows Cr = bitEncode C := by
  change (undelimitBlocks Cr).bind (·.mapM bitDecode) = some C at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hbs, normRows, FrameMap.frameMap_frames]
  change _ = ((C.map bitEncode).map delimit).flatten
  congr 1
  rw [List.map_map]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hbs hm
  induction hf with
  | nil => rfl
  | @cons b l bs C hb _ ih =>
    simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
    refine ⟨?_, ih⟩
    congr 1
    -- One member: normalize each entry.
    rw [decode_list_nat] at hb
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hb
    change FrameMap.frameMap normStep normFinish false b = _
    rw [blocks_decode_sound hps, FrameMap.frameMap_frames, encode_decoded_nat_blocks]
    simp only [scan_norm]

private theorem countCheck_encode (C : List (List ℕ)) :
    FrameCount.countCheck false (bitEncode C) [true, true] = decide C.Nodup := by
  change FrameCount.countCheck false (((C.map bitEncode).map delimit).flatten) _ = _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit, Bool.eq_iff_iff]
  have hinj : Function.Injective (bitEncode (α := List ℕ)) :=
    (BitstringEncoding.toEncoding (α := List ℕ)).encode_injective
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, not_le, List.length_cons,
    List.length_nil, decide_eq_true_eq]
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  constructor
  · intro h s
    by_cases hs : s ∈ C.map bitEncode
    · have := h s hs
      omega
    · rw [List.count_eq_zero_of_not_mem hs]
      omega
  · intro h s _
    have := h s
    omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : EnsembleComputationInstance}
    {D : List (List ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some D) :
    checkRaw x w = check i D := by
  obtain ⟨m, C, J⟩ := i
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hJ⟩ := decode_pair_fields hx₁
  have em : decodeNat (firstFrame x) = m := Option.some.inj hM
  have eJ : decodeNat (afterFrame (afterFrame x)) = J := Option.some.inj hJ
  have hCD := decode_append hC hw
  have hJpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < J) := by
    rw [← eJ, Bool.eq_iff_iff]
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  simp only [checkRaw, check, hx, hw, Option.isSome_some, Bool.true_and, hJpos]
  rw [allF_decode (Q := memberB m (C ++ D)) hC fun c cl hc => by
      rw [memberRaw_eq _ _ c hCD hc, em],
    allF_decode (Q := pairB m) hw fun e el he => by rw [pairRaw_eq _ he, em],
    normRows_eq hC, countCheck_encode, frameLt_decode hCD, eJ]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The increasing check, on polynomial-time arguments.
  have polyInc : ∀ {M c : List Bool → List Bool}, IsPolyTime M → IsPolyTime c →
      IsPolyTime fun s => incRaw (M s) (c s) := fun hM hc =>
    polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
      (polyNatLt (hA.comp hF) (hA.comp hA)) (polyConst []) hc
      (polyAppend (hc.comp hA) (hM.comp polyDelimit))
  have hIn : IsPolyTime fun s => inRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (P := fun a b => decide (decodeNat b = decodeNat a)) (polyNatEq hA hF) hA hF
  have hPairIn : IsPolyTime fun s => pairInRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq (polyConst _) hA) (polyAllF hIn hF hA)
  have hMember : IsPolyTime fun s => memberRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyInc (hF.comp hF) hA)
      (polyNotB (polyFrameLt (polyConst _) hA)))
      (combine Bool.or (polyNotB (polyFrameLt (polyConst _) hA))
        (polyAnyF hPairIn hA (hF.comp hA)))
  have hPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyInc hF hA) (polyFrameCountEq (polyConst _) hA)
  have hM := hX.comp hF
  have hCr := (hX.comp hA).comp hF
  have hJ := (hX.comp hA).comp hA
  have hinst : PolyDecodable EnsembleComputationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have hcert : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hCount : IsPolyTime fun s =>
      FrameCount.countCheck false (normRows (firstFrame (afterFrame (X s)))) [true, true] :=
    (StreamScan.polyPair (hCr.comp (FrameMap.polyFrameMap _ _ _)) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyNotB (hJ.comp polyIsEmpty)))
    (polyAllF hMember (polyPack hM (polyAppend hCr hW)) hCr)) (polyAllF hPair hM hW)) hCount)
    (polyNotB (polyFrameLt hJ (polyAppend hCr hW)))

/-! ### Membership in NP -/

/-- **ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem ensembleComputationNonDisjoint_mem_NP :
    ensembleComputationNonDisjointDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2,
    polyPairOf polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := EnsembleComputationInstance) x with
  | none => simp [ensembleComputationNonDisjointDec, checkRaw, hx]
  | some i =>
    simp only [ensembleComputationNonDisjointDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨D, hD, hlen, hshape⟩ := check_complete hw hf
      refine ⟨bitEncode D, ?_, ?_⟩
      · simpa using length_certificate_le hx hlen hshape
      · rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact hD
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (List ℕ)) w with
      | none => simp [checkRaw, hw] at hv
      | some D =>
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputationNonDisjoint
