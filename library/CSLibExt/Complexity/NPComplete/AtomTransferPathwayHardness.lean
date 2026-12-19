/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseSAT
import Mathlib.Data.Fintype.Fin
public import CSLibExt.Complexity.NPComplete.AtomTransferPathway
import Mathlib.Data.List.Nodup
import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Groups
import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Output
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Machine

/-!
# NP-hardness of complete grouped reachability

The reduction uses one requirement for every variable and clause. An incidence at requirement
`i` is the directed edge from `2 * i` to `2 * i + 1`. All even vertices are seeds, and all odd
vertices are targets, so covering the requirements is exactly reaching the targets. Each literal
group contains its own variable marker and the clauses satisfied by that literal. The strict
budget allows at most one group per variable once every variable marker is reached.

The proofs use the abstract grouped-edge model motivated by Pitkänen, Jouhten, and Rousu,
*Inferring branching pathways in genome-scale metabolic networks*, BMC Systems Biology 3 (2009),
103, Methods, Lemma 1. The reduction uses disjoint seed and target sets, so whether the model admits
paths of length zero does not affect it. The separate threshold decision theorem is not proved here.
-/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway

open Internal

private def incidence (v : ℕ) : ℕ × ℕ := (2 * v, 2 * v + 1)

private def coverGraph (q : ℕ) (family : List (List ℕ)) : GraphInput :=
  (2 * q, family.map (List.map incidence),
    (List.range q).map (fun v => 2 * v), (List.range q).map (fun v => 2 * v + 1))

private theorem familyLength (q : ℕ) (family : List (List ℕ)) :
    (coverGraph q family).2.1.length = family.length := by
  simp [coverGraph]

private def familyIndex {q : ℕ} {family : List (List ℕ)}
    (i : Fin (coverGraph q family).2.1.length) : Fin family.length :=
  i.cast (familyLength q family)

private theorem groupAt {q : ℕ} {family : List (List ℕ)}
    (i : Fin (coverGraph q family).2.1.length) :
    (coverGraph q family).2.1.get i = (family.get (familyIndex i)).map incidence := by
  change (family.map (List.map incidence))[i.val] = (family[↑(familyIndex i)]).map incidence
  rw [List.getElem_map]
  rfl

private theorem coverGraph_wellFormed {q : ℕ} (hq : 0 < q) {family : List (List ℕ)}
    (h : ∀ s ∈ family, ∀ v ∈ s, v < q) : WellFormed (coverGraph q family) := by
  apply (wellFormed_iff _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz
    have hh := congrArg List.length hz
    simp [coverGraph] at hh
    omega
  · intro v hv
    change v ∈ (List.range q).map (fun v => 2 * v) at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hj := List.mem_range.mp hu
    change 2 * u < 2 * q
    omega
  · intro v hv
    change v ∈ (List.range q).map (fun v => 2 * v + 1) at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hj := List.mem_range.mp hu
    change 2 * u + 1 < 2 * q
    omega
  · intro s hs e he
    change s ∈ family.map (List.map incidence) at hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    have hv' := h t ht v hv
    change 2 * v < 2 * q ∧ 2 * v + 1 < 2 * q
    omega

private theorem endpoints_nodup {ys : List ℕ} (h : ys.Nodup) :
    ((ys.map incidence).flatMap fun (u, v) => [u, v]).Nodup := by
  rw [List.flatMap_map]
  apply List.nodup_flatMap.mpr
  refine ⟨?_, h.imp ?_⟩
  · intro i _
    simp [incidence]
  · intro u v huv
    apply List.disjoint_left.mpr
    intro z hz hz'
    change z ∈ [2 * u, 2 * u + 1] at hz
    change z ∈ [2 * v, 2 * v + 1] at hz'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    rcases hz with h1 | h1 <;> rcases hz' with h2 | h2 <;> omega

private theorem coverGraph_groupsAreMatchings {q : ℕ} {family : List (List ℕ)}
    (h : ∀ s ∈ family, s.Nodup) : GroupsAreMatchings (coverGraph q family) := by
  apply (groupsAreMatchings_iff _).mpr
  intro s hs
  change s ∈ family.map (List.map incidence) at hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact endpoints_nodup (h t ht)

private theorem odd_target_mem {q v : ℕ} {family : List (List ℕ)} (hv : v < q) :
    2 * v + 1 ∈ (coverGraph q family).2.2.2.toFinset := by
  change 2 * v + 1 ∈ ((List.range q).map (fun v => 2 * v + 1)).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)

private theorem coverGraph_reaches_iff {q : ℕ} {family : List (List ℕ)}
    (chosen : Finset (Fin (coverGraph q family).2.1.length)) {v : ℕ} (hv : v < q) :
    Reaches (coverGraph q family).2.1.get chosen (coverGraph q family).2.2.1.toFinset (2 * v + 1) ↔
      ∃ i ∈ chosen, v ∈ family.get (familyIndex i) := by
  constructor
  · intro reach
    let closed : Set ℕ := {t | (∃ j, t = 2 * j) ∨
      ∃ i ∈ chosen, ∃ j ∈ family.get (familyIndex i), t = 2 * j + 1}
    have hodd : 2 * v + 1 ∈ closed := by
      apply reach.mem_of_closed (C := closed)
      · intro u hu
        change u ∈ ((List.range q).map (fun v => 2 * v)).toFinset at hu
        obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        exact Or.inl ⟨j, hj.symm⟩
      · intro _ _ _ he
        obtain ⟨i, hi, hx⟩ := step_iff.mp he
        rw [groupAt] at hx
        obtain ⟨j, hj, hh⟩ := List.mem_map.mp hx
        exact Or.inr ⟨i, hi, j, hj, (congrArg Prod.snd hh).symm⟩
    obtain ⟨j, hj⟩ | ⟨i, hi, j, hj, he⟩ := hodd
    · omega
    · exact ⟨i, hi, (show j = v by omega) ▸ hj⟩
  · rintro ⟨i, hi, hh⟩
    have hs : 2 * v ∈ (coverGraph q family).2.2.1.toFinset := by
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
    have he : (2 * v, 2 * v + 1) ∈ (coverGraph q family).2.1.get i := by
      rw [groupAt]
      exact List.mem_map.mpr ⟨v, hh, rfl⟩
    exact reaches_step (reaches_seed _ _ hs) (step_of_mem hi he)

private theorem coverGraph_complete_iff {q : ℕ} (hq : 0 < q) {family : List (List ℕ)}
    (hbounded : ∀ s ∈ family, ∀ v ∈ s, v < q) (hnodup : ∀ s ∈ family, s.Nodup)
    (k : ℕ) :
    completeMatchingDec (bitEncode (coverGraph q family, k + 1)) = true ↔
      ∃ chosen : Finset (Fin (coverGraph q family).2.1.length), chosen.card ≤ k ∧
        ∀ v < q, ∃ i ∈ chosen, v ∈ family.get (familyIndex i) := by
  rw [completeMatchingDec_bitEncode_iff, and_iff_right (coverGraph_wellFormed hq hbounded),
    and_iff_right (coverGraph_groupsAreMatchings hnodup), feasible_iff]
  constructor
  · rintro ⟨chosen, hcard, h⟩
    refine ⟨chosen, by omega, fun v hv => ?_⟩
    exact (coverGraph_reaches_iff chosen hv).mp
      ((coversAtLeast_one_iff ..).mp h _ (odd_target_mem hv))
  · rintro ⟨chosen, hc, h⟩
    refine ⟨chosen, by omega, (coversAtLeast_one_iff ..).mpr ?_⟩
    intro u hu
    change u ∈ ((List.range q).map (fun v => 2 * v + 1)).toFinset at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have hv' := List.mem_range.mp hv
    exact (coverGraph_reaches_iff chosen hv').mpr (h v hv')

open Cslib.Complexity

private theorem binaryChoiceCover_iff {n m : ℕ} (satisfies : Fin m → Fin n → Bool → Prop) :
    (∃ chosen : Finset (Fin n × Bool), chosen.card ≤ n ∧
      (∀ v : Fin n, ∃ b : Bool, (v, b) ∈ chosen) ∧
      (∀ c : Fin m, ∃ v : Fin n, ∃ b : Bool, (v, b) ∈ chosen ∧ satisfies c v b)) ↔
    ∃ assignment : Fin n → Bool, ∀ c : Fin m, ∃ v : Fin n, satisfies c v (assignment v) := by
  classical
  constructor
  · rintro ⟨chosen, hbudget, hver, hclauses⟩
    choose assignment hchosen using hver
    have himage : chosen.image Prod.fst = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_image.mpr ⟨(v, assignment v), hchosen v, rfl⟩
    have himage_card : (chosen.image Prod.fst).card = n := by simp [himage]
    have hinj : Set.InjOn Prod.fst (chosen : Set (Fin n × Bool)) := by
      apply Finset.injOn_of_card_image_eq
      apply le_antisymm Finset.card_image_le
      omega
    refine ⟨assignment, fun c => ?_⟩
    obtain ⟨v, b, hvb, hs⟩ := hclauses c
    have he : (v, b) = (v, assignment v) := hinj hvb (hchosen v) rfl
    have he' : b = assignment v := congrArg Prod.snd he
    exact ⟨v, he' ▸ hs⟩
  · rintro ⟨assignment, hsat⟩
    let embed : Fin n ↪ Fin n × Bool :=
      ⟨fun v => (v, assignment v), fun _ _ h => congrArg Prod.fst h⟩
    have hin (v : Fin n) : (v, assignment v) ∈ Finset.univ.map embed :=
      Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
    refine ⟨Finset.univ.map embed, by simp, fun v => ⟨assignment v, hin v⟩, fun c => ?_⟩
    obtain ⟨v, hv⟩ := hsat c
    exact ⟨v, assignment v, hin v, hv⟩

private def groupKey (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  invFun x := ⟨2 * x.1.val + if x.2 then 1 else 0, by
    have hx := x.1.isLt
    cases x.2 with
    | false => simp
    | true => simp; omega⟩
  left_inv i := by
    apply Fin.ext
    change 2 * (i.val / 2) + (if decide (i.val % 2 = 1) then 1 else 0) = i.val
    split <;> (simp_all; omega)
  right_inv := by
    rintro ⟨v, b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b with
      | false => simp
      | true => simp; omega
    · cases b <;> simp

private def clauseHolds (cs : DenseSAT.CNF) (c v : ℕ) (b : Bool) : Bool :=
  (((cs[c]?).getD [])[v]?) == some (some b)

private def literalGroup (n : ℕ) (cs : DenseSAT.CNF) (k : Fin n × Bool) : List ℕ :=
  k.1.val :: ((List.range cs.length).filter (fun c => clauseHolds cs c k.1 k.2)).map (n + ·)

private def literalFamily (n : ℕ) (cs : DenseSAT.CNF) : List (List ℕ) :=
  List.ofFn (fun i : Fin (2 * n) => literalGroup n cs (groupKey n i))

private theorem literalFamily_length (n : ℕ) (cs : DenseSAT.CNF) :
    (literalFamily n cs).length = 2 * n := by simp [literalFamily]

private theorem literalGroup_mem {n : ℕ} {cs : DenseSAT.CNF} {k : Fin n × Bool} {x : ℕ} :
    x ∈ literalGroup n cs k ↔
      x = k.1.val ∨ ∃ c < cs.length, clauseHolds cs c k.1 k.2 = true ∧ n + c = x := by
  simp [literalGroup, List.mem_filter, List.mem_map, and_assoc]

private theorem literalGroup_nodup (n : ℕ) (cs : DenseSAT.CNF) (k : Fin n × Bool) :
    (literalGroup n cs k).Nodup := by
  unfold literalGroup
  apply List.nodup_cons.mpr
  constructor
  · intro hk
    obtain ⟨c, hc, hv⟩ := List.mem_map.mp hk
    have hlt := k.1.isLt
    omega
  · exact (List.nodup_range.filter _).map (fun i j h => Nat.add_left_cancel h)

private def satGraph (n : ℕ) (cs : DenseSAT.CNF) : GraphInput :=
  coverGraph (n + cs.length) (literalFamily n cs)

private def satIndex (n : ℕ) (cs : DenseSAT.CNF) :
    Fin (satGraph n cs).2.1.length ≃ Fin n × Bool :=
  let h := (familyLength (n + cs.length) (literalFamily n cs)).trans
    (literalFamily_length n cs)
  let e : Fin (satGraph n cs).2.1.length ≃ Fin (2 * n) :=
    ⟨Fin.cast h, Fin.cast h.symm, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
  e.trans (groupKey n)

private theorem literal_at (n : ℕ) (cs : DenseSAT.CNF) (i : Fin (satGraph n cs).2.1.length) :
    (literalFamily n cs).get (familyIndex i) = literalGroup n cs (satIndex n cs i) := by
  let f : Fin (2 * n) → List ℕ := fun j => literalGroup n cs (groupKey n j)
  change (List.ofFn f)[(familyIndex i).val] = _
  rw [List.getElem_ofFn]
  rfl

private theorem groupCover_sat {n : ℕ} (hn : 0 < n) (cs : DenseSAT.CNF) :
    completeMatchingDec (bitEncode (satGraph n cs, n + 1)) = true ↔
      ∃ assignment : Fin n → Bool, ∀ c : Fin cs.length, ∃ v : Fin n,
        clauseHolds cs c v (assignment v) = true := by
  classical
  have hb : ∀ s ∈ literalFamily n cs, ∀ v ∈ s, v < n + cs.length := by
    intro s hs v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    rcases literalGroup_mem.mp hv with e | ⟨c, hc, _, he⟩
    · rw [e]
      exact (groupKey n i).1.isLt.trans_le (Nat.le_add_right _ _)
    · omega
  have hd : ∀ s ∈ literalFamily n cs, s.Nodup := by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact literalGroup_nodup n cs (groupKey n i)
  let e := satIndex n cs
  let p : Fin cs.length → Fin n → Bool → Prop := fun c v b => clauseHolds cs c v b = true
  rw [satGraph, coverGraph_complete_iff (by omega) hb hd, ← binaryChoiceCover_iff p]
  constructor
  · rintro ⟨chosen, hcard, hcov⟩
    refine ⟨chosen.map e.toEmbedding, (Finset.card_map e.toEmbedding).le.trans hcard, ?_, ?_⟩
    · intro v
      obtain ⟨i, hi, hmem⟩ := hcov v (by omega : v.val < n + cs.length)
      rw [literal_at n cs i] at hmem
      obtain h | ⟨_, _, _, he⟩ := literalGroup_mem.mp hmem
      · have he : (v, (e i).2) = e i := Prod.ext (Fin.ext h) rfl
        exact ⟨(e i).2, Finset.mem_map.mpr ⟨i, hi, he.symm⟩⟩
      · omega
    · intro c
      obtain ⟨i, hi, hmem⟩ := hcov (n + c.val) (by omega)
      rw [literal_at n cs i] at hmem
      obtain h | ⟨j, hj, hcl, he⟩ := literalGroup_mem.mp hmem
      · have hh : n + c.val = (e i).1.val := h
        have := (e i).1.isLt
        omega
      · have h' : j = c.val := by omega
        subst j
        exact ⟨(e i).1, (e i).2, Finset.mem_map.mpr ⟨i, hi, rfl⟩, hcl⟩
  · rintro ⟨chosen, hcard, hv, hc⟩
    refine ⟨chosen.map e.symm.toEmbedding, (Finset.card_map e.symm.toEmbedding).le.trans hcard, ?_⟩
    intro x hx
    by_cases h : x < n
    · let v : Fin n := ⟨x, h⟩
      obtain ⟨b, hb⟩ := hv v
      refine ⟨e.symm (v, b), Finset.mem_map.mpr ⟨(v, b), hb, rfl⟩, ?_⟩
      rw [literal_at, show satIndex n cs (e.symm (v, b)) = (v, b) from e.apply_symm_apply _]
      exact literalGroup_mem.mpr (Or.inl rfl)
    · let c : Fin cs.length := ⟨x - n, by omega⟩
      obtain ⟨v, b, hchosen, hsat⟩ := hc c
      refine ⟨e.symm (v, b), Finset.mem_map.mpr ⟨(v, b), hchosen, rfl⟩, ?_⟩
      rw [literal_at, show satIndex n cs (e.symm (v, b)) = (v, b) from e.apply_symm_apply _]
      exact literalGroup_mem.mpr (Or.inr ⟨c.val, c.isLt, hsat, by dsimp [c]; omega⟩)

private def denseSatToMatching (w : List Bool) : List Bool :=
  bitEncode (satGraph (w.length + 1) (DenseSAT.decodeCNF w), w.length + 2)

private theorem denseSatToMatching_correct (w : List Bool) :
    completeMatchingDec (denseSatToMatching w) = true ↔ DenseSAT.SAT w := by
  let n := w.length + 1
  let cs := DenseSAT.decodeCNF w
  change completeMatchingDec (bitEncode (satGraph n cs, n + 1)) = true ↔ DenseSAT.SAT w
  rw [groupCover_sat (by dsimp [n]; omega)]
  constructor
  · rintro ⟨asgn, ha⟩
    refine ⟨List.ofFn asgn, ?_⟩
    intro c hc
    obtain ⟨i, hget⟩ := List.mem_iff_get.mp hc
    obtain ⟨v, hv⟩ := ha i
    have hidx : cs[i.val]? = some c := List.getElem?_eq_some_iff.mpr ⟨i.isLt, hget⟩
    have hs : c[v.val]? = some (some (asgn v)) := by
      simpa only [clauseHolds, hidx, Option.getD_some, beq_iff_eq] using hv
    refine ⟨v.val, asgn v, hs, ?_⟩
    rw [List.getElem?_ofFn, dite_eq_left v.isLt]
  · rintro ⟨a, ha⟩
    refine ⟨fun v => a[v.val]?.getD false, fun i => ?_⟩
    have hi : cs.get i ∈ cs := List.get_mem _ _
    obtain ⟨j, b, hc, hb⟩ := ha (cs.get i) hi
    have hl := DenseSAT.length_le_of_mem_decodeAux w [] (cs.get i) hi
    have hlen : (cs.get i).length ≤ w.length := by simpa using hl
    have hj : j < (cs.get i).length := (List.getElem?_eq_some_iff.mp hc).1
    have hj' : j < n := by dsimp [n]; omega
    refine ⟨⟨j, hj'⟩, ?_⟩
    have hidx : cs[i.val]? = some (cs.get i) :=
      List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩
    simp only [clauseHolds, hidx, Option.getD_some, hb, beq_iff_eq, hc]

private theorem encodeList_cons {α : Type} [BitstringEncoding α] (a : α) (xs : List α) :
    bitEncode (a :: xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

private theorem encodeList_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, encodeList_cons, ih, List.append_assoc]

private def clauseSlots (base i : ℕ) (b : Bool) (cs : DenseSAT.CNF) : List ℕ :=
  ((List.range cs.length).filter (fun c => clauseHolds cs c i b)).map (base + ·)

private theorem payload_eq (cs : DenseSAT.CNF) (base i : ℕ) (b : Bool) :
    GroupedMaskedEdges.payload (cs.map (DenseLiteralColumn.slotMatches i b)) base =
      bitEncode ((clauseSlots base i b cs).map incidence) := by
  induction cs generalizing base with
  | nil => rfl
  | cons a cs ih =>
    have h : ((clauseSlots base i b (a :: cs)).map incidence) =
        (if DenseLiteralColumn.slotMatches i b a then [incidence base] else []) ++
          (clauseSlots (base+1) i b cs).map incidence := by
      have hs (c : ℕ) : clauseHolds (a :: cs) (Nat.succ c) i b = clauseHolds cs c i b := by
        simp only [clauseHolds, List.getElem?_cons_succ]
      have h₀ : clauseHolds (a :: cs) 0 i b = DenseLiteralColumn.slotMatches i b a := rfl
      have hadd : (fun c : ℕ => incidence (base + c.succ)) = fun c => incidence (base+1+c) := by
        funext c
        congr 1
        omega
      rw [clauseSlots, List.length_cons, List.range_succ_eq_map, List.filter_cons, h₀]
      cases DenseLiteralColumn.slotMatches i b a <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.nil_append,
          List.cons_append, List.filter_map, List.map_map, Function.comp_def, hs, clauseSlots,
          hadd, Nat.add_zero]
    rw [h, encodeList_append, List.map_cons, GroupedMaskedEdges.payload, ih]
    cases DenseLiteralColumn.slotMatches i b a with
    | false => rfl
    | true =>
      simp only [ite_true, encodeList_cons, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl,
        List.append_nil, GroupedMaskedEdges.entry, incidence]

private def varGroup (base : ℕ) (cs : DenseSAT.CNF) (i : ℕ) (b : Bool) : List ℕ :=
  i :: clauseSlots base i b cs

private theorem groupFrame_eq (base i : ℕ) (b : Bool) (w : List Bool) :
    GroupedEmitGroup.groupFrame base i b w =
      delimit (bitEncode ((varGroup base (DenseSAT.decodeCNF w) i b).map incidence)) := by
  rw [GroupedEmitGroup.groupFrame, payload_eq]
  rfl

private def groupsUpTo (base : ℕ) (cs : DenseSAT.CNF) (k : ℕ) : List (List ℕ) :=
  List.ofFn fun j : Fin (2*k) => varGroup base cs (j.val / 2) (decide (j.val % 2 = 1))

private theorem groupsUpTo_succ (base : ℕ) (cs : DenseSAT.CNF) (k : ℕ) :
    groupsUpTo base cs (k+1) = groupsUpTo base cs k ++
      [varGroup base cs k false, varGroup base cs k true] := by
  unfold groupsUpTo
  change List.ofFn (n := 2*k+2) _ = _
  rw [List.ofFn_add]
  congr 1
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  have h₀ : (2*k+0)/2 = k ∧ (2*k+0)%2 ≠ 1 := by omega
  have h₁ : (2*k+1)/2 = k ∧ (2*k+1)%2 = 1 := by omega
  change [varGroup base cs ((2*k+0)/2) (decide ((2*k+0)%2 = 1)),
    varGroup base cs ((2*k+1)/2) (decide ((2*k+1)%2 = 1))] = _
  rw [h₀.1,h₁.1,decide_eq_false h₀.2,decide_eq_true h₁.2]

private theorem groupsPrefix_eq (base : ℕ) (w : List Bool) (k : ℕ) :
    GroupedFamily.groupsPrefix base w k =
      bitEncode ((groupsUpTo base (DenseSAT.decodeCNF w) k).map (List.map incidence)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [GroupedFamily.groupsPrefix, ih, groupFrame_eq, groupFrame_eq, groupsUpTo_succ,
      List.map_append, encodeList_append]
    simp only [List.map_cons, List.map_nil, encodeList_cons,
      show bitEncode ([] : List (List (ℕ × ℕ))) = [] from rfl, List.append_nil]

private theorem vertexPayload_eq (b : Bool) (q : ℕ) : GroupedVertexList.vertexPayload b q =
    bitEncode ((List.range q).map (GroupedVertexList.value b)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [GroupedVertexList.vertexPayload, ih, List.range_succ, List.map_append, encodeList_append]
    change _ ++ _ = _ ++ (delimit (bitEncode (GroupedVertexList.value b q)) ++ [])
    rw [List.append_nil]

/-- The machine writes exactly the canonical encoding of the reduction's graph and budget. -/
private theorem denseSatToMatching_eq_assembly (w : List Bool) :
    denseSatToMatching w = GroupedMachine.assembled w := by
  simp only [GroupedMachine.assembled, groupsPrefix_eq, vertexPayload_eq]
  rfl

/-- Complete coverage is NP-hard even when every edge group is a matching. -/
public theorem completeMatching_npHard : Cslib.Complexity.NPHard completeMatchingDec := by
  refine Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard ?_
  refine ⟨denseSatToMatching, ?_, fun w => ?_⟩
  · have h : denseSatToMatching = GroupedMachine.assembled := funext denseSatToMatching_eq_assembly
    rw [h]
    exact GroupedMachine.assembled_poly
  · exact Bool.eq_iff_iff.mpr <| by
      simpa [DenseSAT.denseSatDec] using (denseSatToMatching_correct w).symm

end CSLibExt.Complexity.NPComplete.AtomTransferPathway
