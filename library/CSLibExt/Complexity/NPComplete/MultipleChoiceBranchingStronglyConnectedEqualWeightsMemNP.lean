/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.Digraph.FiniteDAG
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights belongs to NP

The certificate gives two rankings for paths to and from zero, a parent table selecting the
branching, a topological order for it, and prefix weights. An extra list covers the vertex and
arc indices: checking predecessor closure avoids iterating up to an untrusted binary bound.
All these tests use frame loops and binary comparisons or addition on the original encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MultipleChoiceBranching (MultipleChoiceBranchingInstance MultipleChoiceBranchingFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Composing tests on the decoded input

`Reads` produces some encoding of a field. `Tests` needs to be correct only on successful
decodes, since we check decodability separately. Both require polynomial time on *all* strings.
-/

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

private def Tests (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → (g s = true ↔ P x)

private theorem Reads.self : Reads (fun x : α => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem Reads.const (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s x hx => (decode_pair_fields (he s x hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s x hx => (decode_pair_fields (he s x hx)).2⟩

private theorem Reads.atD {l : α → List β} {i : α → ℕ} (d : β) (hl : Reads l) (hi : Reads i) :
    Reads (fun x => (l x).getD (i x) d) := by
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hg hf) (polyFrameAt hg hf) (polyConst (bitEncode d)), ?_⟩
  intro s x hx
  have e : decodeNat (g s) = i x := Option.some.inj (eg s x hx)
  dsimp only
  rw [frameLt_decode (ef s x hx), ← e]
  by_cases h : decodeNat (g s) < (l x).length
  · rw [ite_eq_left (decide_eq_true h), List.getD_eq_getElem _ _ h]
    exact frameAt_decode (ef s x hx) h
  · simp [h]

variable {P Q : α → Prop} {a b c : α → ℕ} {l : α → List β}

private theorem Tests.conj (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∧ Q x) := by
  obtain ⟨_, hp, ep⟩ := hp
  obtain ⟨_, hq, eq⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun s x hx => by rw [Bool.and_eq_true, ep s x hx, eq s x hx]⟩

private theorem Tests.neg (hp : Tests P) : Tests (fun x => ¬P x) := by
  obtain ⟨_, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun s x hx => by simp [← ep s x hx]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x → Q x) := by
  simpa only [not_and, not_not] using (hp.conj hq.neg).neg

private theorem Tests.equal (ha : Reads a) (hb : Reads b) : Tests (fun x => a x = b x) := by
  obtain ⟨_, hf, ef⟩ := ha
  obtain ⟨_, hg, eg⟩ := hb
  exact ⟨_, polyNatEq hf hg, fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (ef s x hx), Option.some.inj (eg s x hx)]⟩

private theorem Tests.lt (ha : Reads a) (hb : Reads b) : Tests (fun x => a x < b x) := by
  obtain ⟨_, hf, ef⟩ := ha
  obtain ⟨_, hg, eg⟩ := hb
  exact ⟨_, polyNatLt hf hg, fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (ef s x hx), Option.some.inj (eg s x hx)]⟩

private theorem Tests.plus (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun x => a x + b x = c x) := by
  obtain ⟨_, hf, ef⟩ := ha
  obtain ⟨_, hg, eg⟩ := hb
  obtain ⟨_, hh, eh⟩ := hc
  exact ⟨_, MaximumWeightConnectedSubgraph.polyNatAdd hf hg hh, fun s x hx => by
    rw [decide_eq_true_eq, Option.some.inj (ef s x hx), Option.some.inj (eg s x hx),
      Option.some.inj (eh s x hx)]⟩

private theorem Tests.inBounds (ha : Reads a) (hl : Reads l) :
    Tests (fun x => a x < (l x).length) := by
  obtain ⟨_, hf, ef⟩ := ha
  obtain ⟨_, hg, eg⟩ := hl
  exact ⟨_, polyFrameLt hf hg, fun s x hx => by
    rw [frameLt_decode (eg s x hx), decide_eq_true_eq, Option.some.inj (ef s x hx)]⟩

private theorem Tests.count (hl : Reads l) (ha : Reads a) :
    Tests (fun x => (l x).length = a x) := by
  obtain ⟨_, hf, ef⟩ := ha
  obtain ⟨_, hg, eg⟩ := hl
  exact ⟨_, polyFrameCountEq hf hg, fun s x hx => by
    rw [frameCountEq_decode (eg s x hx), decide_eq_true_eq, Option.some.inj (ef s x hx)]⟩

private theorem decode_pack {s t : Bits} {x : α} {y : β} (hx : bitDecode s = some x)
    (hy : bitDecode t = some y) : bitDecode (delimit s ++ t) = some (x, y) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hx, hy]

private theorem Tests.all {R : α → β → Prop} (hl : Reads l)
    (hr : Tests (fun p : α × β => R p.1 p.2)) : Tests (fun x => ∀ y ∈ l x, R x y) := by
  classical
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨g, hg, eg⟩ := hr
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAllF (P := fun s t => g (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) hi hf, ?_⟩
  intro s x hx
  rw [allF_decode (ef s x hx) (Q := fun y => decide (R x y)) fun t y hy => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact eg _ (x, y) (decode_pack hx hy)]
  simp

private theorem Tests.some {R : α → β → Prop} (hl : Reads l)
    (hr : Tests (fun p : α × β => R p.1 p.2)) : Tests (fun x => ∃ y ∈ l x, R x y) := by
  simpa only [not_forall, exists_prop, not_not] using
    (Tests.all (R := fun x y => ¬ R x y) hl hr.neg).neg

end Tests

private abbrev Arc := ℕ × ℕ × ℕ × ℕ
private abbrev Table := List ℕ
private abbrev Cert := Table × Table × Table × Table × Table × Table
private abbrev Input := MultipleChoiceBranchingInstance × Cert

private def covered (n : ℕ) (E : List Arc) (I : Table) : Prop :=
  (∃ j ∈ I, n = j) ∧ (∃ j ∈ I, E.length = j) ∧
  ∀ j ∈ I, ¬ j = 0 → ∃ i ∈ I, i + 1 = j

private def arcAt (E : List Arc) (i : ℕ) := E.getD i (0, 0, 0, 0)

private def distinctEnds (E : List Arc) (I : Table) : Prop :=
  ∀ i ∈ I, i < E.length → ∀ j ∈ I, j < E.length →
    (arcAt E i).1 = (arcAt E j).1 → (arcAt E i).2.1 = (arcAt E j).2.1 → i = j

-- Each vertex other than zero has a predecessor closer to zero and a successor closer to zero,
-- measured by two separate rankings.
private def routes (n : ℕ) (E : List Arc) (I D R : Table) : Prop :=
  ∀ v ∈ I, v < n → ¬ v = 0 →
    (∃ a ∈ E, a.2.1 = v ∧ D.getD a.1 0 < D.getD v 0) ∧
    (∃ a ∈ E, a.1 = v ∧ R.getD a.2.1 0 < R.getD v 0)

-- Entry v of M selects a tail for head v. No arc is selected there if the entry is n.
private def chosen (M : Table) (a : Arc) : Prop := M.getD a.2.1 0 = a.1

private def branching (E : List Arc) (M H : Table) : Prop :=
  ∀ a ∈ E, chosen M a → H.getD a.1 0 < H.getD a.2.1 0 ∧
    ∀ b ∈ E, chosen M b → a.2.2.2 = b.2.2.2 → a.2.1 = b.2.1

private def totals (E : List Arc) (K : ℕ) (I M B : Table) : Prop :=
  B.getD 0 0 = 0 ∧ (∀ j ∈ I, E.length = j → ¬ B.getD j 0 < K) ∧
    ∀ i ∈ I, i < E.length → ∀ j ∈ I, i + 1 = j →
      (chosen M (arcAt E i) → B.getD i 0 + (arcAt E i).2.2.1 = B.getD j 0) ∧
      (¬ chosen M (arcAt E i) → B.getD i 0 = B.getD j 0)

private def check (p : Input) : Prop :=
  let n := p.1.1
  let E := p.1.2.1
  let K := p.1.2.2
  let I := p.2.1
  let M := p.2.2.1
  covered n E I ∧ distinctEnds E I ∧
    (∀ a ∈ E, a.1 < n ∧ a.2.1 < n ∧ ¬ a.1 = a.2.1 ∧ 0 < a.2.2.1) ∧ 0 < K ∧
    (∀ a ∈ E, ∀ b ∈ E, a.2.2.1 = b.2.2.1) ∧
    routes n E I p.2.2.2.1 p.2.2.2.2.1 ∧ branching E M p.2.2.2.2.2.1 ∧
    totals E K I M p.2.2.2.2.2.2

private theorem testCheck : Tests check := by
  unfold check covered distinctEnds routes branching totals chosen arcAt
  repeat' first
    | apply Tests.conj | apply Tests.all | apply Tests.some | apply Tests.neg | apply Tests.imp
    | apply Tests.count | apply Tests.plus | apply Tests.equal
    | apply Tests.inBounds | apply Tests.lt
    | apply Reads.self | apply Reads.fst | apply Reads.snd | apply Reads.atD | apply Reads.const

private theorem verifier : ∃ g : Bits × Bits → Bool, IsPolyTime g ∧ ∀ x w,
    g (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check (i, c) := by
  obtain ⟨f, hf, ef⟩ := testCheck
  have hd : PolyDecodable Input := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  let g := fun q : Bits × Bits => delimit q.1 ++ q.2
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hr := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨fun q => (bitDecode (α := Input) (g q)).isSome && f (g q),
    polyFromRaw (combine Bool.and (hd _ hr) (hr.comp hf)) ?_, ?_⟩
  · rintro ⟨x, w⟩
    have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp [h, StreamScan.unframeBits_encode, g]
  · intro x w
    rw [Bool.and_eq_true, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨i, c⟩, h⟩, ht⟩
      have he := decode_pair_fields h
      simp only [g, firstFrame_delimit, afterFrame_delimit] at he
      exact ⟨i, c, he.1, he.2, (ef _ _ h).mp ht⟩
    · rintro ⟨i, c, hx, hw, hc⟩
      have he := decode_pack hx hw
      exact ⟨⟨_, he⟩, (ef _ _ he).mpr hc⟩

/-! ### Correctness of the certificate -/

private theorem covered.down {n : ℕ} {E : List Arc} {I : Table} (h : covered n E I)
    {j : ℕ} (hj : j ∈ I) {i : ℕ} (hi : i ≤ j) : i ∈ I := by
  induction j with
  | zero => simpa [Nat.eq_zero_of_le_zero hi] using hj
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact hj
    obtain ⟨k, hk, e⟩ := h.2.2 _ hj (by omega)
    exact ih (Nat.succ.inj e ▸ hk) (by omega)

private theorem distinct_iff {n : ℕ} {E : List Arc} {I : Table} (h : covered n E I) :
    distinctEnds E I ↔ (E.map fun a => (a.1, a.2.1)).Nodup := by
  obtain ⟨j, hj, rfl⟩ := h.2.1
  constructor
  · intro hd
    rw [List.nodup_iff_injective_getElem]
    intro i k he
    have hi : i.val < E.length := by simpa using i.isLt
    have hk : k.val < E.length := by simpa using k.isLt
    simp only [List.getElem_map, Prod.mk.injEq] at he
    apply Fin.ext
    apply hd _ (h.down hj hi.le) hi _ (h.down hj hk.le) hk
    · simpa only [arcAt, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] using he.1
    · simpa only [arcAt, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] using he.2
  · intro hd i _ hi k _ hk h₁ h₂
    have hi' : i < (E.map fun a => (a.1, a.2.1)).length := by simpa
    have hk' : k < (E.map fun a => (a.1, a.2.1)).length := by simpa
    apply (hd.getElem_inj_iff (hi := hi') (hj := hk')).mp
    simp only [arcAt, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at h₁ h₂
    simp only [List.getElem_map, h₁, h₂]

private def adj (E : List Arc) (u v : ℕ) : Prop := ∃ a ∈ E, a.1 = u ∧ a.2.1 = v

private def selected (M : Table) (E : List Arc) := E.filter fun a => decide (M.getD a.2.1 0 = a.1)

private theorem mem_selected {M : Table} {E : List Arc} {a : Arc} :
    a ∈ selected M E ↔ a ∈ E ∧ chosen M a := by simp [selected, chosen]

private def total (M : Table) (E : List Arc) (i : ℕ) :=
  ((selected M (E.take i)).map fun a => a.2.2.1).sum

private theorem total_step (M : Table) {E : List Arc} {i : ℕ} (hi : i < E.length) :
    total M E (i + 1) = total M E i +
      if M.getD E[i].2.1 0 = E[i].1 then E[i].2.2.1 else 0 := by
  unfold total selected
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.map_append, List.sum_append]
  by_cases h : M[E[i].2.1]?.getD 0 = E[i].1 <;> simp [h]

private theorem total_eq {n K : ℕ} {E : List Arc} {I M B : Table} (h : covered n E I)
    (ht : totals E K I M B) {i : ℕ} (hi : i ≤ E.length) : B.getD i 0 = total M E i := by
  obtain ⟨j, hj, rfl⟩ := h.2.1
  induction i with
  | zero => simpa [total, selected] using ht.1
  | succ i ih =>
    have hl : i < E.length := hi
    have hs := ht.2.2 i (h.down hj hl.le) hl _ (h.down hj hi) rfl
    rw [total_step M hl, ← ih hl.le]
    simp only [chosen, arcAt, List.getD_eq_getElem _ _ hl] at hs
    split
    · exact (hs.1 ‹_›).symm
    · rw [Nat.add_zero]; exact (hs.2 ‹_›).symm

private theorem routes_sound {n K : ℕ} {E : List Arc} {I D R : Table} (h : covered n E I)
    (he : ∀ a ∈ E, a.1 < n ∧ a.2.1 < n ∧ a.1 ≠ a.2.1 ∧ 0 < a.2.2.1)
    (hr : routes n E I D R) : StronglyConnected (n, E, K) := by
  obtain ⟨j, hj, rfl⟩ := h.1
  have forward : ∀ v < n, Relation.ReflTransGen (adj E) 0 v := by
    intro v hv
    induction e : D.getD v 0 using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      by_cases hz : v = 0
      · subst v; exact .refl
      obtain ⟨a, ha, hav, hd⟩ := (hr v (h.down hj hv.le) hv hz).1
      exact .tail (ih _ (hd.trans_le e.le) _ (he a ha).1 rfl) ⟨a, ha, rfl, hav⟩
  have back : ∀ v < n, Relation.ReflTransGen (adj E) v 0 := by
    intro v hv
    induction e : R.getD v 0 using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      by_cases hz : v = 0
      · subst v; exact .refl
      obtain ⟨a, ha, hav, hd⟩ := (hr v (h.down hj hv.le) hv hz).2
      exact .head ⟨a, ha, hav, rfl⟩ (ih _ (hd.trans_le e.le) _ (he a ha).2.1 rfl)
  exact fun u hu v hv => (back u hu).trans (forward v hv)

private theorem sound {i : MultipleChoiceBranchingInstance} {c : Cert} (hc : check (i, c)) :
    WellFormed i ∧ MultipleChoiceBranchingFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨I, M, D, R, H, B⟩ := c
  dsimp only [check] at hc
  obtain ⟨h, hd, he, hk, hw, hr, hb, ht⟩ := hc
  have hn := (distinct_iff h).mp hd
  have unique : ∀ a ∈ selected M E, ∀ b ∈ selected M E, a.2.1 = b.2.1 → a = b := by
    intro a ha b hb e
    obtain ⟨ha, hma⟩ := mem_selected.mp ha
    obtain ⟨hb, hmb⟩ := mem_selected.mp hb
    apply List.inj_on_of_nodup_map hn ha hb
    exact Prod.ext (hma.symm.trans ((congrArg (fun v => M.getD v 0) e).trans hmb)) e
  refine ⟨⟨⟨hn, he, hk⟩, routes_sound h he hr, hw⟩, selected M E, List.filter_sublist, ?_,
    unique, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := h.2.1
    have ht' := not_lt.mp (ht.2.1 _ hj rfl)
    rwa [total_eq h ht le_rfl, total, List.take_length] at ht'
  · have inc : ∀ u v, adj (selected M E) u v → H.getD u 0 < H.getD v 0 := by
      rintro _ _ ⟨a, ha, rfl, rfl⟩
      obtain ⟨he, hm⟩ := mem_selected.mp ha
      exact (hb a he hm).1
    have path : ∀ u v, Relation.TransGen (adj (selected M E)) u v → H.getD u 0 < H.getD v 0 := by
      intro u v huv
      induction huv with
      | single e => exact inc _ _ e
      | tail _ e ih => exact ih.trans (inc _ _ e)
    exact fun v hv => lt_irrefl _ (path v v hv)
  · intro a ha b hb' ec
    obtain ⟨ea, ma⟩ := mem_selected.mp ha
    obtain ⟨eb, mb⟩ := mem_selected.mp hb'
    exact unique a ha b hb' ((hb a ea ma).2 b eb mb ec)

/-! ### Constructing the certificate -/

private def small (n : ℕ) (l : Table) : Prop := l.length ≤ n + 1 ∧ ∀ a ∈ l, a ≤ n

private def tab (n : ℕ) (f : ℕ → ℕ) : Table := (List.range n).map f

private theorem tab_get {n v : ℕ} (f : ℕ → ℕ) (hv : v < n) : (tab n f).getD v 0 = f v := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab])]
  simp [tab]

private theorem small_tab {n : ℕ} {f : ℕ → ℕ} (hf : ∀ v < n, f v ≤ n) : small n (tab n f) := by
  refine ⟨by simp [tab], ?_⟩
  intro a ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  exact hf v (List.mem_range.mp hv)

-- The same finite DAG theorem bounds the ranks for the branching and compresses path lengths.
private theorem ranking (n : ℕ) (r : ℕ → ℕ → Prop) (h : ∀ v, ¬ Relation.TransGen r v v) :
    ∃ H, small n H ∧ ∀ u < n, ∀ v < n, r u v → H.getD u 0 < H.getD v 0 := by
  let G : Digraph (Fin n) := ⟨fun u v => r u.val v.val⟩
  have ha : G.IsAcyclic := fun v hv =>
    h v.val (Relation.TransGen.lift (p := r) Fin.val (fun _ _ e => e) _ _ hv)
  obtain ⟨σ, hσ⟩ := ha.exists_isTopologicalOrder
  let f := fun v => if hv : v < n then (σ ⟨v, hv⟩).val else 0
  refine ⟨tab n f, small_tab ?_, ?_⟩
  · intro v hv
    simpa [f, hv] using (σ ⟨v, hv⟩).isLt.le
  · intro u hu v hv huv
    rw [tab_get f hu, tab_get f hv]
    simpa only [f, dite_eq_left hu, dite_eq_left hv] using
      (show (σ ⟨u, hu⟩).val < (σ ⟨v, hv⟩).val from hσ huv)

-- On a shortest chain to zero, the next vertex admits a shorter chain. Only the relative order
-- of the lengths matters, so the rank table never has to encode a large distance.
private theorem descent {n : ℕ} (r : ℕ → ℕ → Prop) (hr : ∀ u v, r u v → v < n)
    (h : ∀ v < n, Relation.ReflTransGen r v 0) :
    ∃ D, small n D ∧ ∀ v < n, v ≠ 0 → ∃ u, r v u ∧ D.getD u 0 < D.getD v 0 := by
  classical
  let path := fun v k => ∃ l : List ℕ, l.length = k ∧ (v :: l).IsChain r ∧
    (v :: l).getLast (by simp) = 0
  have ex : ∀ v < n, ∃ k, path v k := by
    intro v hv
    obtain ⟨l, hl, he⟩ := List.exists_isChain_cons_of_relationReflTransGen (h v hv)
    exact ⟨_, l, rfl, hl, he⟩
  let d := fun v => if hv : v < n then Nat.find (ex v hv) else 0
  let ltD := fun u v => d u < d v
  have ac : ∀ v, ¬ Relation.TransGen ltD v v := by
    intro v hv
    have hl : ∀ a b, Relation.TransGen ltD a b → d a < d b := by
      intro a b hab
      induction hab with
      | single e => exact e
      | tail _ e ih => exact ih.trans e
    exact lt_irrefl _ (hl v v hv)
  obtain ⟨D, hD, hlt⟩ := ranking n ltD ac
  refine ⟨D, hD, ?_⟩
  intro v hv hv0
  obtain ⟨l, hl, hc, he⟩ := Nat.find_spec (ex v hv)
  cases l with
  | nil => exact (hv0 he).elim
  | cons u l =>
    obtain ⟨hu, hc⟩ := List.isChain_cons_cons.mp hc
    have hun := hr _ _ hu
    have hmin := Nat.find_min' (ex u hun) (m := l.length) ⟨l, rfl, hc, he⟩
    refine ⟨u, hu, hlt u hun v hv ?_⟩
    simp only [ltD, d, dite_eq_left hun, dite_eq_left hv, ← hl, List.length_cons]
    exact Nat.lt_succ_of_le hmin

private theorem make_routes {n K : ℕ} {E : List Arc} (hw : WellFormed (n, E, K)) (I : Table) :
    ∃ D R, small n D ∧ small n R ∧ routes n E I D R := by
  have he := hw.1.2.1
  have hr := hw.2.1
  obtain ⟨D, hd, hD⟩ := descent (n := n) (Function.swap (adj E))
    (by rintro _ _ ⟨a, ha, rfl, rfl⟩; exact (he a ha).1)
    (fun v hv => Relation.reflTransGen_swap.mpr (hr 0 (by exact Nat.zero_lt_of_lt hv) v hv))
  obtain ⟨R, hr', hR⟩ := descent (n := n) (adj E)
    (by rintro _ _ ⟨a, ha, rfl, rfl⟩; exact (he a ha).2.1)
    (fun v hv => hr v hv 0 (Nat.zero_lt_of_lt hv))
  refine ⟨D, R, hd, hr', ?_⟩
  intro v _ hv hv0
  obtain ⟨_, ⟨a, ha, rfl, ea⟩, hda⟩ := hD v hv hv0
  obtain ⟨_, ⟨b, hb, eb, rfl⟩, hrb⟩ := hR v hv hv0
  exact ⟨⟨a, ha, ea, hda⟩, ⟨b, hb, eb, hrb⟩⟩

private theorem make_parents {n K : ℕ} {E S : List Arc} (hw : WellFormed (n, E, K))
    (hs : S.Sublist E) (hu : ∀ a ∈ S, ∀ b ∈ S, a.2.1 = b.2.1 → a = b) :
    ∃ M, small n M ∧ (selected M E).Perm S := by
  classical
  let incoming := fun v => ∃ a ∈ S, a.2.1 = v
  let parent := fun v => if h : incoming v then h.choose.1 else n
  have he := hw.1.2.1
  have hin : ∀ v, ∀ h : incoming v, h.choose ∈ S ∧ h.choose.2.1 = v :=
    fun _ h => h.choose_spec
  have hnd := List.Nodup.of_map _ hw.1.1
  refine ⟨tab n parent, small_tab ?_, (List.perm_ext_iff_of_nodup
    (hnd.sublist List.filter_sublist) (hnd.sublist hs)).mpr ?_⟩
  · intro v _
    unfold parent
    split
    next h => exact (he _ (hs.subset (hin v h).1)).1.le
    next => exact le_rfl
  · intro a
    change a ∈ selected (tab n parent) E ↔ a ∈ S
    rw [mem_selected]
    constructor
    · rintro ⟨ha, hm⟩
      unfold chosen at hm
      rw [tab_get parent (he a ha).2.1] at hm
      unfold parent at hm
      split at hm
      next h =>
        have hp := hin _ h
        have eq := List.inj_on_of_nodup_map hw.1.1 (hs.subset hp.1) ha (Prod.ext hm hp.2)
        exact eq ▸ hp.1
      next => exact ((he a ha).1.ne hm.symm).elim
    · intro ha
      have hi : incoming a.2.1 := ⟨a, ha, rfl⟩
      refine ⟨hs.subset ha, ?_⟩
      unfold chosen
      rw [tab_get parent (he a (hs.subset ha)).2.1]
      simp only [parent, dite_eq_left hi]
      exact congrArg Prod.fst (hu _ (hin _ hi).1 a ha (hin _ hi).2)

private theorem make_totals {K : ℕ} {E : List Arc} {M : Table}
    (ht : K ≤ ((selected M E).map fun a => a.2.2.1).sum) (I : Table) :
    totals E K I M (tab (E.length + 1) (total M E)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tab_get _ (Nat.succ_pos _)]
    simp [total, selected]
  · rintro _ _ rfl
    rw [tab_get _ (Nat.lt_succ_self _), total, List.take_length]
    exact not_lt.mpr ht
  · rintro i _ hi _ _ rfl
    rw [tab_get _ (by omega), tab_get _ (by omega), total_step M hi]
    simp only [chosen, arcAt, List.getD_eq_getElem _ _ hi]
    split <;> simp_all

/-! ### Bounding the encoding -/

-- Except for zero, each vertex must occur as an arc head. This bounds the number of entries in
-- a vertex table even when the vertex count is given in binary.
private theorem vertex_bound {n K : ℕ} {E : List Arc} (h : StronglyConnected (n, E, K)) :
    n ≤ E.length + 1 := by
  have hs : List.range n ⊆ 0 :: E.map (fun a => a.2.1) := by
    intro v hv
    have hl := List.mem_range.mp hv
    rcases (h 0 (Nat.zero_lt_of_lt hl) v hl).cases_tail with e | ⟨_, _, a, ha, _, e⟩
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨a, ha, e⟩))
  simpa using (List.nodup_range.subperm hs).length_le

private theorem total_size {x : Bits} {n K : ℕ} {E : List Arc}
    (hx : bitDecode x = some (n, E, K)) (M : Table) (i : ℕ) :
    (total M E i).size ≤ 2 * x.length + 1 := by
  have hl : E.length ≤ x.length := decoded_middle_list_length_le hx
  have he := (decode_pair_fields (decode_pair_fields hx).2).1
  have hw : ∀ q (a : Arc), bitDecode q = some a → a.2.2.1.size ≤ q.length := by
    intro q a hq
    obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hq
    obtain ⟨t, s, rfl, -, hs⟩ := decoded_pair_parts hr
    obtain ⟨w, c, rfl, hw, -⟩ := decoded_pair_parts hs
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le w
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hw] at h
    simp only [List.length_append, length_delimit]
    exact h.trans (by omega)
  have ha := sum_le_of_decode (fun a : Arc => a.2.2.1.size) hw he
  have hpart : (firstFrame (afterFrame x)).length ≤ x.length := by
    have := length_frames (afterFrame x)
    have := length_frames x
    omega
  have hs : (selected M (E.take i)).Sublist E := List.filter_sublist.trans (List.take_sublist _ _)
  have hb := List.sum_le_length_nsmul ((selected M (E.take i)).map fun a => a.2.2.1)
    (2 ^ x.length) fun w h => by
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp h
      exact (Nat.size_le.mp ((List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun a : Arc => a.2.2.1.size) (hs.subset ha'))).trans (ha.trans hpart))).le
  simp only [List.length_map, smul_eq_mul] at hb
  apply Nat.size_le.mpr
  refine lt_of_le_of_lt (hb.trans (Nat.mul_le_mul_right _ (hs.length_le.trans hl))) ?_
  rw [show 2 * x.length + 1 = (x.length + 1) + x.length by omega, pow_add]
  exact Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self) (by positivity)

private theorem cert_length {x : Bits} {n K : ℕ} {E : List Arc} {M D R H : Table}
    (hx : bitDecode x = some (n, E, K)) (hn : n ≤ E.length + 1) (hm : small n M)
    (hd : small n D) (hr : small n R) (hh : small n H) :
    (bitEncode (List.range (E.length + 2), M, D, R, H,
      tab (E.length + 1) (total M E))).length ≤
      (Polynomial.C 100 * (Polynomial.X + 2) ^ 2).eval x.length := by
  have hl : E.length ≤ x.length := decoded_middle_list_length_le hx
  have bound : ∀ l, small n l → (bitEncode l).length ≤ (x.length + 2) * (2 * (x.length + 2) + 1) :=
    fun l h => bounded_nat_list_encode_length_le _ _ (by have := h.1; omega)
      (fun a ha => by have := h.2 a ha; omega)
  have hM := bound M hm
  have hD := bound D hd
  have hR := bound R hr
  have hH := bound H hh
  have hI := bounded_nat_list_encode_length_le (List.range (E.length + 2)) (x.length + 2)
    (by simpa) (fun a ha => (List.mem_range.mp ha).trans_le (by omega))
  have hB := list_nat_encode_length_le (tab (E.length + 1) (total M E)) (2 * x.length + 1)
    fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      exact total_size hx M j
  rw [show (tab (E.length + 1) (total M E)).length = E.length + 1 by simp [tab]] at hB
  have pair : ∀ {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β),
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    intro α β _ _ a b
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  simp only [pair, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  nlinarith [Nat.mul_le_mul_right (2 * (2 * x.length + 1) + 1) (Nat.succ_le_succ hl)]

private theorem complete {x : Bits} {i : MultipleChoiceBranchingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : MultipleChoiceBranchingFeasible i) :
    ∃ c, (bitEncode c).length ≤ (Polynomial.C 100 * (Polynomial.X + 2) ^ 2).eval x.length ∧
      check (i, c) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hs, ht, hu, ha, hc⟩ := hf
  obtain ⟨M, hm, hp⟩ := make_parents hw hs hu
  have hn := vertex_bound hw.2.1
  let I := List.range (E.length + 2)
  have hi : covered n E I := by
    refine ⟨⟨n, List.mem_range.mpr (by omega), rfl⟩,
      ⟨E.length, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    intro j hj hj0
    have := List.mem_range.mp hj
    exact ⟨j - 1, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨D, R, hd, hr, hroute⟩ := make_routes hw I
  obtain ⟨H, hh, hH⟩ := ranking n (adj S) ha
  refine ⟨(I, M, D, R, H, tab (E.length + 1) (total M E)), cert_length hx hn hm hd hr hh,
    hi, (distinct_iff hi).mpr hw.1.1, hw.1.2.1, hw.1.2.2, hw.2.2, hroute, ?_, ?_⟩
  · intro a he hma
    have hsa := hp.mem_iff.mp (mem_selected.mpr ⟨he, hma⟩)
    have hv := hw.1.2.1 a he
    refine ⟨hH _ hv.1 _ hv.2.1 ⟨a, hsa, rfl, rfl⟩, ?_⟩
    intro b hb hmb e
    have hsb := hp.mem_iff.mp (mem_selected.mpr ⟨hb, hmb⟩)
    rw [hc a hsa b hsb e]
  · apply make_totals
    rwa [(hp.map (fun a => a.2.2.1)).sum_eq]

/-- **MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem multipleChoiceBranchingStronglyConnectedEqualWeights_mem_NP :
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, eg⟩ := verifier
  refine ⟨Polynomial.C 100 * (Polynomial.X + 2) ^ 2, g, hg, ?_⟩
  intro x
  constructor
  · intro h
    cases hx : bitDecode (α := MultipleChoiceBranchingInstance) x with
    | none => simp [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, hx] at h
    | some i =>
      simp only [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, hx,
        decide_eq_true_eq] at h
      obtain ⟨c, hc, hcheck⟩ := complete hx h.1 h.2
      exact ⟨_, hc, (eg _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, hcheck⟩⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, c, hx, _, hc⟩ := (eg x w).mp hw
    simp only [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, hx, decide_eq_true_eq]
    exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
