/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EnsembleComputationNonDisjointDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Sublists

/-!
# ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3, belongs to NP

Members of the collection have at most three elements, and a result of a union operation that is
contained in no member never helps to build a member, since every result built from it contains
it. Besides the members themselves, it suffices to record two-element sets inside the
three-element members. A certificate `D` is a list of two-element lists.
The check `check (m, C, J) D` asks that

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
* `check_complete`: for a well-formed feasible instance, list without repetition the two-element
  results of a feasible sequence that lie inside members without being members. The first
  operation producing a three-element member has a two-element result as an operand
  (`exists_pair_result`), and distinct lists of `C ++ D` are distinct results, so `C ++ D` has at
  most as many lists as the sequence has operations. The certificate that `check_complete`
  constructs takes at most `3 n (8 n + 5)` bits, where `n` is the length of the canonical
  encoding of the instance (`length_certificate_le`).
* `polyCheck`: the check on decoded instances and certificates is raw polynomial-time.
* `ensembleComputationNonDisjoint_mem_NP`: `mem_NP_of_polyRaw` handles decoding and
  canonicalization and gives membership in NP.

The layout of the decoded check and its soundness and completeness proofs follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputationNonDisjoint

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
  (EnsembleComputationInstance toSubset operandValue)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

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

/-! ### The verifier is polynomial-time -/

attribute [local fun_prop] PolyRaw.tail PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : EnsembleComputationInstance × List (List ℕ) => check z.1 z.2) := by
  unfold check memberB pairB incB
  simp only [List.subset_def, List.decide_forall_mem, ← List.dedup_eq_self]
  fun_prop

open PolyRaw in
/-- For an instance `(m, C, J)` of canonical encoding length `n`, a list of at most `3 |C|`
two-entry lists with entries below `m` takes at most `3 n (8 n + 5)` bits to encode. -/
private theorem length_certificate_le {i : EnsembleComputationInstance} {D : List (List ℕ)}
    (hlen : D.length ≤ 3 * i.2.1.length) (hD : ∀ e ∈ D, e.length = 2 ∧ ∀ a ∈ e, a < i.1) :
    (bitEncode D).length ≤ 3 * (bitEncode i).length * (8 * (bitEncode i).length + 5) := by
  have hC := (length_le_encode_list i.2.1).trans
    ((length_encode_fst_le i.2).trans (length_encode_snd_le i))
  have he : ∀ e ∈ D, (bitEncode e).length ≤ 2 * (2 * (bitEncode i).length + 1) := by
    intro e heD
    obtain ⟨h2, hlt⟩ := hD e heD
    simpa only [h2] using length_encode_list_le e (bitEncode i).length fun a ha =>
      (length_encode_nat_mono (hlt a ha).le).trans (length_encode_fst_le i)
  exact (length_encode_list_le D _ he).trans
    (Nat.mul_le_mul (hlen.trans (Nat.mul_le_mul_left _ hC)) (by omega))

/-! ### Membership in NP -/

/-- **ENSEMBLE COMPUTATION without disjointness, with sets of size at most 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem ensembleComputationNonDisjoint_mem_NP :
    ensembleComputationNonDisjointDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ EnsembleComputationNonDisjointFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    hc hd (fun x => ?_) polyCheck (fun _ _ h => check_sound h)
    (Polynomial.C 3 * Polynomial.X * (Polynomial.C 8 * Polynomial.X + Polynomial.C 5)) ?_
  · cases hx : bitDecode (α := EnsembleComputationInstance) x <;>
      simp [ensembleComputationNonDisjointDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨D, hD, hlen, hshape⟩ := check_complete hw hf
    exact ⟨D, hD, by simpa using length_certificate_le hlen hshape⟩

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputationNonDisjoint
