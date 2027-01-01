/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership for FIREFIGHTER on trees of maximum degree three

Two tables certify the input. Vertex rows give ranks decreasing towards the root and lists
covering the neighbours. Fire rows give the accumulated defences and the burning set.
The verifier need not sort either table or check uniqueness. It checks consecutive indices
by counting frames, so even on malformed input no loop runs up to an unchecked binary number.

Connectivity forces at least `n - 1` distinct edges. Requiring exactly `n - 1` input edges
therefore checks both acyclicity and the absence of duplicates. It also bounds `n` by one
more than the input length. The fire reaches a stable state within `n` rounds, so the two
tables together admit a cubic bound in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open DecodedInputTests

/-! ### The certificate relation -/

/-- A vertex row `(v, depth, unary v, neighbours)` or a fire row
`(time, last defence, defences so far, burning vertices)`. -/
private abbrev Row := ℕ × ℕ × List ℕ × List ℕ
private abbrev Table := List Row
private abbrev Cert := Table × Table

private def Linked (i : FirefighterInstance) (u v : ℕ) : Prop :=
  u ≠ v ∧ ∃ e ∈ i.2.1, e.1 = u ∧ e.2 = v ∨ e.1 = v ∧ e.2 = u

private def Edges (i : FirefighterInstance) : Prop :=
  ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧
    ¬ ∃ f ∈ i.2.1, f.1 = e.2 ∧ f.2 = e.1

private def Covers (n : ℕ) (V : Table) : Prop :=
  (∃ v ∈ V, v.2.2.1.length + 1 = n) ∧
    ∀ v ∈ V, v.1 < n ∧ v.2.2.1.length = v.1 ∧
      (v.1 = 0 ∨ ∃ u ∈ V, u.2.2.1.length + 1 = v.1)

private def TreeRows (i : FirefighterInstance) (V : Table) : Prop :=
  ∀ v ∈ V, (v.1 = i.2.2.1 ∨ ∃ u ∈ V, u.2.1 < v.2.1 ∧ Linked i u.1 v.1) ∧
    v.2.2.2.length ≤ 3 ∧ ∀ u ∈ V, Linked i v.1 u.1 → u.1 ∈ v.2.2.2

private def Initial (i : FirefighterInstance) (V : Table) (q : Row) : Prop :=
  q.1 = 0 ∧ ∀ v ∈ V, v.1 ∈ q.2.2.2 ↔ v.1 = i.2.2.1

private def Step (i : FirefighterInstance) (V : Table) (p q : Row) : Prop :=
  p.2.2.1.length + 1 = q.1 ∧ q.2.1 < i.1 ∧ q.2.1 ∉ p.2.2.2 ∧
    ∀ v ∈ V, (v.1 ∈ q.2.2.1 ↔ v.1 ∈ p.2.2.1 ∨ v.1 = q.2.1) ∧
      (v.1 ∈ q.2.2.2 ↔ v.1 ∈ p.2.2.2 ∨
        (v.1 ∉ q.2.2.1 ∧ ∃ u ∈ V, u.1 ∈ p.2.2.2 ∧ Linked i u.1 v.1))

private def Finished (i : FirefighterInstance) (V : Table) (q : Row) : Prop :=
  q.2.2.2.length ≤ i.2.2.2 ∧ ∀ u ∈ V, ∀ v ∈ V, u.1 ∈ q.2.2.2 → Linked i u.1 v.1 →
    v.1 ∈ q.2.2.2 ∨ v.1 ∈ q.2.2.1

private def Accepts (i : FirefighterInstance) (V R : Table) : Prop :=
  i.2.2.1 < i.1 ∧ 0 < i.2.2.2 ∧ Edges i ∧ i.2.1.length + 1 = i.1 ∧
    Covers i.1 V ∧ TreeRows i V ∧
    (∀ q ∈ R, q.2.2.1.length = q.1 ∧ (Initial i V q ∨ ∃ p ∈ R, Step i V p q)) ∧
    ∃ q ∈ R, Finished i V q

private theorem test_accepts : Checks (fun z : FirefighterInstance × Cert =>
    Accepts z.1 z.2.1 z.2.2) := by
  unfold Accepts Edges Covers TreeRows Initial Step Finished Linked Ne
  simp only [iff_iff_implies_and_implies]
  repeat' first
    | apply Checks.and | apply Checks.or | apply Checks.not | apply Checks.imp
    | apply Checks.all | apply Checks.any | apply Checks.lengthEq | apply Checks.lengthLe
    | apply Checks.mem | apply Checks.eq | apply Checks.lt
    | exact Reads.self | apply Reads.fst | apply Reads.snd | apply Reads.const
    | apply Decoded.Readable.add | apply Decoded.Readable.len

/-! ### Checking the tree -/

variable {i : FirefighterInstance} {V R : Table} {n : ℕ}

private theorem linked_iff (u v : Fin i.1) : Linked i u v ↔ (Graph i).Adj u v := by
  simp only [Linked, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    ne_eq, Fin.val_inj]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e, he, h | h⟩
    · exact .inl ((show e = (u.val, v.val) from Prod.ext h.1 h.2) ▸ he)
    · exact .inr ((show e = (v.val, u.val) from Prod.ext h.1 h.2) ▸ he)
  · rintro (h | h)
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

private theorem edges_iff : Edges i ↔ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧
    e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1 := by
  unfold Edges
  refine forall_congr' fun e => forall_congr' fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  exact ⟨fun ⟨f, hf, h, k⟩ => (show f = (e.2, e.1) from Prod.ext h k) ▸ hf,
    fun h => ⟨_, h, rfl, rfl⟩⟩

/-- The input rows, ignoring multiplicity, are in bijection with the unordered edges. -/
private theorem edge_count (h : Edges i) : i.2.1.toFinset.card = Nat.card (Graph i).edgeSet := by
  classical
  have valid := edges_iff.mp h
  have row (e : ℕ × ℕ) (he : e ∈ i.2.1.toFinset) := valid e (List.mem_toFinset.mp he)
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  refine Finset.card_bij (fun e he => s((⟨e.1, (row e he).1⟩ : Fin i.1),
    (⟨e.2, (row e he).2.1⟩ : Fin i.1))) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ← linked_iff]
    exact ⟨(row e he).2.2.1, e, List.mem_toFinset.mp he, .inl ⟨rfl, rfl⟩⟩
  · intro e he f hf hef
    simp only [Sym2.eq_iff, Fin.mk.injEq] at hef
    rcases hef with h | ⟨ha, hb⟩
    · exact Prod.ext h.1 h.2
    · exact ((row e he).2.2.2 ((show f = (e.2, e.1) from Prod.ext hb.symm ha.symm) ▸
        List.mem_toFinset.mp hf)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ← linked_iff] at he
      obtain ⟨-, f, hf, h | h⟩ := he
      · exact ⟨f, List.mem_toFinset.mpr hf, Sym2.eq_iff.mpr (.inl ⟨Fin.ext h.1, Fin.ext h.2⟩)⟩
      · exact ⟨f, List.mem_toFinset.mpr hf, Sym2.eq_iff.mpr (.inr ⟨Fin.ext h.1, Fin.ext h.2⟩)⟩

private theorem Covers.get (h : Covers n V) (a : Fin n) : ∃ v ∈ V, v.1 = a.val := by
  obtain ⟨⟨b, hb, ht⟩, hv⟩ := h
  rw [(hv b hb).2.1] at ht
  refine Nat.decreasingInduction' (motive := fun k => ∃ v ∈ V, v.1 = k)
    ?_ (show a.val ≤ b.1 by omega) ⟨b, hb, rfl⟩
  rintro k _ _ ⟨v, hmem, heq⟩
  rcases (hv v hmem).2.2 with h0 | ⟨u, hu, hlen⟩
  · omega
  · rw [(hv u hu).2.1] at hlen
    exact ⟨u, hu, by omega⟩

private noncomputable def labels (s : Finset (Fin n)) := s.toList.map Fin.val

private theorem mem_labels {s : Finset (Fin n)} {v : Fin n} : v.val ∈ labels s ↔ v ∈ s := by
  simp [labels, Fin.val_inj]

private theorem length_labels (s : Finset (Fin n)) : (labels s).length = s.card := by
  simp [labels]

private theorem card_bound {s : Finset (Fin n)} {l : List ℕ} (h : ∀ v ∈ s, v.val ∈ l) :
    s.card ≤ l.length :=
  (Finset.card_le_card_of_injOn Fin.val (t := l.toFinset)
    (fun v hv => List.mem_toFinset.mpr (h v hv)) Fin.val_injective.injOn).trans
      l.toFinset_card_le

private theorem tree_sound (hr : i.2.2.1 < i.1) (hk : 0 < i.2.2.2) (he : Edges i)
    (hl : i.2.1.length + 1 = i.1) (hv : Covers i.1 V) (ht : TreeRows i V) : WellFormed i := by
  classical
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  let vertex := fun v (h : v ∈ V) => (⟨v.1, (hv.2 v h).1⟩ : Fin i.1)
  have reach : ∀ d, ∀ v (h : v ∈ V), v.2.1 = d → (Graph i).Reachable r (vertex v h) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rintro v h rfl
      rcases (ht v h).1 with eq | ⟨u, hu, hd, ha⟩
      · rw [show vertex v h = r from Fin.ext eq]
      · exact (ih _ hd u hu rfl).trans ((linked_iff (vertex u hu) (vertex v h)).mp ha).reachable
  have reaches (a : Fin i.1) : (Graph i).Reachable r a := by
    obtain ⟨v, h, hv⟩ := hv.get a
    rw [← show vertex v h = a from Fin.ext hv]
    exact reach _ v h rfl
  have : Nonempty (Fin i.1) := ⟨r⟩
  have conn : (Graph i).Connected := ⟨fun u v => (reaches u).symm.trans (reaches v)⟩
  have lo := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, ← edge_count he] at lo
  have hi := i.2.1.toFinset_card_le
  refine ⟨⟨?_, edges_iff.mp he⟩, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩,
    ?_, hr, hk⟩
  · exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (i.2.1 : Multiset (ℕ × ℕ)))).mp
      (show i.2.1.toFinset.card = i.2.1.length by omega)
  · rw [Nat.card_fin, ← edge_count he]
    omega
  · intro a
    obtain ⟨v, h, eq⟩ := hv.get a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine le_trans (card_bound (l := v.2.2.2) ?_) (ht v h).2.1
    intro b hb
    obtain ⟨u, hu, eu⟩ := hv.get b
    rw [← eu]
    apply (ht v h).2.2 u hu
    rw [eq, eu, linked_iff, ← SimpleGraph.mem_neighborFinset]
    exact hb

/-! ### Short strategies and their traces -/

section Fire
variable {G : SimpleGraph (Fin n)} {r : Fin n} {d e : List (Fin n)}

private def Legal (G : SimpleGraph (Fin n)) (r : Fin n) (d : List (Fin n)) : Prop :=
  ∀ t (h : t < d.length), ¬ Burning G r d t d[t]

private def Stable (G : SimpleGraph (Fin n)) (r : Fin n) (d : List (Fin n)) (t : ℕ) : Prop :=
  ∀ u v, Burning G r d t u → G.Adj u v → Burning G r d t v ∨ v ∈ d.take t

open Classical in
private noncomputable def fires (G : SimpleGraph (Fin n)) (r : Fin n) (d : List (Fin n))
    (t : ℕ) : Finset (Fin n) := Finset.univ.filter (Burning G r d t)

private theorem mem_fires {t : ℕ} {v : Fin n} : v ∈ fires G r d t ↔ Burning G r d t v := by
  simp [fires]

private theorem burn_congr {t : ℕ} (h : d.take t = e.take t) (v : Fin n) :
    Burning G r d t v ↔ Burning G r e t v := by
  induction t generalizing v with
  | zero => simp [Burning]
  | succ t ih =>
    have ht : d.take t = e.take t := by
      simpa [List.take_take] using congrArg (List.take t) h
    simp only [Burning, h, ih ht]

private theorem Legal.snoc (hd : Legal G r d) {a : Fin n} (h : ¬ Burning G r d d.length a) :
    Legal G r (d ++ [a]) := by
  intro t ht
  rw [List.length_append, List.length_singleton] at ht
  rw [burn_congr (List.take_append_of_le_length (l₁ := d) (l₂ := [a]) (i := t) (by omega))]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hl | rfl
  · rw [List.getElem_append_left hl]
    exact hd _ hl
  · simpa using h

/-- When two consecutive burning sets agree, the *later* prefix is stable, since
its defences already blocked the spread. Otherwise the cardinality strictly increases. -/
private theorem short_prefix (hs : Stable G r d d.length) :
    ∃ t, t ≤ d.length ∧ t ≤ n ∧ Stable G r d t := by
  by_cases h : d.length ≤ n
  · exact ⟨_, le_rfl, h, hs⟩
  by_contra! hnone
  have grow (t : ℕ) (ht : t < n) : fires G r d t ⊂ fires G r d (t + 1) := by
    refine ⟨fun v hv => mem_fires.mpr (by rw [Burning]; exact .inl (mem_fires.mp hv)), ?_⟩
    intro sub
    apply hnone (t + 1) (by omega) ht
    intro u v hu ha
    by_cases hd : v ∈ d.take (t + 1)
    · exact .inr hd
    · left
      rw [Burning]
      exact .inr ⟨hd, u, mem_fires.mp (sub (mem_fires.mpr hu)), ha⟩
  have bound (t : ℕ) (ht : t ≤ n) : t < (fires G r d t).card := by
    induction t with
    | zero => exact Finset.card_pos.mpr ⟨r, mem_fires.mpr (by simp [Burning])⟩
    | succ t ih => exact lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card (grow t ht))
  exact (bound n le_rfl).not_ge (by simpa using (fires G r d n).card_le_univ)

end Fire

private def Tracks (i : FirefighterInstance) (r : Fin i.1) (d : List (Fin i.1)) (q : Row) : Prop :=
  ∀ v : Fin i.1, (v.val ∈ q.2.2.1 ↔ v ∈ d) ∧
    (v.val ∈ q.2.2.2 ↔ Burning (Graph i) r d d.length v)

/-- Follow the predecessor chain backwards from any row, then append its defences on
return. Other rows at the same times need not describe the same strategy. -/
private theorem rows_sound (hr : i.2.2.1 < i.1) (hv : Covers i.1 V)
    (rows : ∀ q ∈ R, q.2.2.1.length = q.1 ∧ (Initial i V q ∨ ∃ p ∈ R, Step i V p q))
    (q : Row) (hq : q ∈ R) :
    ∃ d, Legal (Graph i) ⟨i.2.2.1, hr⟩ d ∧ Tracks i ⟨i.2.2.1, hr⟩ d q := by
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  induction q using WellFounded.induction (measure (fun q : Row => q.1)).wf with
  | h q ih =>
    obtain ⟨hl, init | ⟨p, hp, hlen, ha, hsafe, hstep⟩⟩ := rows q hq
    · refine ⟨[], by simp [Legal], fun v => ?_⟩
      obtain ⟨u, hu, heq⟩ := hv.get v
      have h := init.2 u hu
      rw [heq] at h
      have hempty := List.length_eq_zero_iff.mp (hl.trans init.1)
      simp only [hempty, List.not_mem_nil, List.length_nil, Burning, h, Fin.ext_iff, and_self]
    · let a : Fin i.1 := ⟨q.2.1, ha⟩
      obtain ⟨d, hd, ht⟩ := ih p (show p.1 < q.1 by rw [← (rows p hp).1, ← hlen]; omega) hp
      refine ⟨d ++ [a], hd.snoc (mt (ht a).2.mpr hsafe), fun v => ?_⟩
      obtain ⟨w, hw, heq⟩ := hv.get v
      have step := hstep w hw
      rw [heq] at step
      have saved : v.val ∈ q.2.2.1 ↔ v ∈ d ++ [a] := by
        rw [step.1, (ht v).1, List.mem_append, List.mem_singleton, Fin.ext_iff (a := v) (b := a)]
      refine ⟨saved, ?_⟩
      have prev (u : Fin i.1) : Burning (Graph i) r (d ++ [a]) d.length u ↔
          Burning (Graph i) r d d.length u := burn_congr (List.take_append_of_le_length le_rfl) u
      have both : (d ++ [a]).take (d.length + 1) = d ++ [a] := List.take_of_length_le (by simp)
      change _ ↔ Burning (Graph i) r (d ++ [a]) _ v
      simp only [List.length_append, List.length_singleton, Burning, prev, both, step.2, saved,
        (ht v).2]
      apply or_congr_right
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨u, hu, hb, adj⟩
        let b : Fin i.1 := ⟨u.1, (hv.2 u hu).1⟩
        exact ⟨b, (ht b).2.mp hb, (linked_iff b v).mp adj⟩
      · rintro ⟨b, hb, adj⟩
        obtain ⟨u, hu, eu⟩ := hv.get b
        exact ⟨u, hu, eu.symm ▸ (ht b).2.mpr hb, eu.symm ▸ (linked_iff b v).mpr adj⟩

private theorem sound (h : Accepts i V R) : WellFormed i ∧ FirefighterFeasible i := by
  classical
  obtain ⟨hr, hk, he, hl, hv, ht, rows, q, hq, hb, stop⟩ := h
  obtain ⟨d, hd, tr⟩ := rows_sound hr hv rows q hq
  refine ⟨tree_sound hr hk he hl hv ht, hr, d, hd, ?_, ?_⟩
  · intro u v hu adj
    obtain ⟨x, hx, ex⟩ := hv.get u
    obtain ⟨y, hy, ey⟩ := hv.get v
    have hs := stop x hx y hy
    rw [ex, ey, (tr u).2, linked_iff, (tr v).2, (tr v).1] at hs
    exact hs hu adj
  · exact (card_bound fun v h => (tr v).2.mpr (Finset.mem_filter.mp h).2).trans hb

/-! ### Constructing both tables -/

private def Small (n : ℕ) (T : Table) : Prop :=
  T.length ≤ n + 1 ∧ ∀ q ∈ T, q.1 ≤ n ∧ q.2.1 ≤ n ∧
    (q.2.2.1.length ≤ n ∧ ∀ a ∈ q.2.2.1, a < n) ∧
    (q.2.2.2.length ≤ n ∧ ∀ a ∈ q.2.2.2, a < n)

private theorem labels_small (s : Finset (Fin n)) :
    (labels s).length ≤ n ∧ ∀ a ∈ labels s, a < n := by
  refine ⟨by simpa [length_labels] using s.card_le_univ, ?_⟩
  intro a ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact v.isLt

private theorem vertex_table (hr : i.2.2.1 < i.1) (hw : WellFormed i) :
    ∃ V, Covers i.1 V ∧ TreeRows i V ∧ Small i.1 V := by
  classical
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  let row : Fin i.1 → Row := fun v =>
    (v, (Graph i).dist r v, List.range v.val, labels ((Graph i).neighborFinset v))
  have hm (v : Fin i.1) : row v ∈ List.ofFn row := List.mem_ofFn.mpr ⟨v, rfl⟩
  refine ⟨List.ofFn row, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨_, hm ⟨i.1 - 1, by omega⟩, ?_⟩
    simp only [row, List.length_range]
    omega
  · intro q hq
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨v.isLt, List.length_range, ?_⟩
    by_cases h : v.val = 0
    · exact .inl h
    · refine .inr ⟨_, hm ⟨v.val - 1, by omega⟩, ?_⟩
      simp only [row, List.length_range]
      omega
  · intro q hq
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨?_, ?_, ?_⟩
    · by_cases h : v = r
      · exact .inl (congrArg Fin.val h)
      obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hw.2.1.connected h
      exact .inr ⟨_, hm p, Nat.lt_of_succ_le hd.le, (linked_iff p v).mpr hp.symm⟩
    · simpa only [row, length_labels, SimpleGraph.card_neighborFinset_eq_degree] using hw.2.2.1 v
    · intro b hb
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hb
      exact fun ha => mem_labels.mpr (((Graph i).mem_neighborFinset v u).mpr
        ((linked_iff v u).mp ha))
  · refine ⟨by simp, ?_⟩
    intro q hq
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨p, hp⟩ := hw.2.1.connected.exists_walk_length_eq_dist r v
    have hd := (p.isPath_of_length_eq_dist hp).length_lt
    rw [hp, Fintype.card_fin] at hd
    exact ⟨v.isLt.le, hd.le, ⟨by simp [row],
      fun _ h => (List.mem_range.mp h).trans v.isLt⟩, labels_small _⟩

private noncomputable def snapshot (G : SimpleGraph (Fin n)) (r : Fin n) (d : List (Fin n))
    (t : ℕ) : Row :=
  (t, (d[t - 1]?.getD r).val, (d.take t).map Fin.val, labels (fires G r d t))

private theorem fire_table (hr : i.2.2.1 < i.1) (hv : Covers i.1 V) (hf : FirefighterFeasible i) :
    ∃ R, (∀ q ∈ R, q.2.2.1.length = q.1 ∧ (Initial i V q ∨ ∃ p ∈ R, Step i V p q)) ∧
      (∃ q ∈ R, Finished i V q) ∧ Small i.1 R := by
  classical
  let r : Fin i.1 := ⟨i.2.2.1, hr⟩
  obtain ⟨_, d, legal, stop, budget⟩ := hf
  have hs : Stable (Graph i) r d d.length := by simpa [Stable, r] using stop
  obtain ⟨m, hm, hn, stable⟩ := short_prefix hs
  let row := snapshot (Graph i) r d
  let T := (List.range (m + 1)).map row
  have member (t : ℕ) (ht : t ≤ m) : row t ∈ T :=
    List.mem_map.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩
  have burned (t : ℕ) (v : Fin i.1) : v.val ∈ (row t).2.2.2 ↔ Burning (Graph i) r d t v :=
    mem_labels.trans mem_fires
  have defended (t : ℕ) (v : Fin i.1) : v.val ∈ (row t).2.2.1 ↔ v ∈ d.take t := by
    simp only [row, snapshot, List.mem_map, Fin.val_inj, exists_eq_right]
  have len (t : ℕ) (ht : t ≤ m) : (row t).2.2.1.length = t := by
    simp [row, snapshot, min_eq_left (ht.trans hm)]
  let vertex := fun v (h : v ∈ V) => (⟨v.1, (hv.2 v h).1⟩ : Fin i.1)
  refine ⟨T, ?_, ⟨_, member m le_rfl, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have htm : t ≤ m := Nat.le_of_lt_succ (List.mem_range.mp ht)
    refine ⟨len t htm, ?_⟩
    cases t with
    | zero =>
      refine .inl ⟨rfl, fun v h => ?_⟩
      exact (burned 0 (vertex v h)).trans (by rw [Burning]; exact Fin.ext_iff)
    | succ t =>
      have htd : t < d.length := htm.trans hm
      have last : (row (t + 1)).2.1 = d[t].val := by simp [row, snapshot, htd]
      have ht' : t ≤ m := by omega
      refine .inr ⟨_, member t ht', congrArg Nat.succ (len t ht'), ?_, ?_, ?_⟩
      · rw [last]
        exact d[t].isLt
      · rw [last, burned]
        exact legal t htd
      intro v h
      let a := vertex v h
      change (a.val ∈ _ ↔ a.val ∈ _ ∨ a.val = _) ∧ (a.val ∈ _ ↔ a.val ∈ _ ∨
        (a.val ∉ _ ∧ ∃ u ∈ V, u.1 ∈ _ ∧ Linked i u.1 a.val))
      constructor
      · rw [defended, defended, last, List.take_succ_eq_append_getElem htd, List.mem_append,
          List.mem_singleton, Fin.val_inj]
      · rw [burned, burned, defended, Burning]
        apply or_congr_right
        apply and_congr_right
        intro _
        constructor
        · rintro ⟨b, hb, ha⟩
          obtain ⟨u, hu, eu⟩ := hv.get b
          refine ⟨u, hu, ?_⟩
          rw [eu, burned, linked_iff]
          exact ⟨hb, ha⟩
        · rintro ⟨u, hu, hb, ha⟩
          exact ⟨vertex u hu, (burned t _).mp hb, (linked_iff (vertex u hu) a).mp ha⟩
  · have mono (t : ℕ) (ht : m ≤ t) : fires (Graph i) r d m ⊆ fires (Graph i) r d t := by
      induction t, ht using Nat.le_induction with
      | base => exact fun _ h => h
      | succ t _ ih =>
        exact fun _ h => mem_fires.mpr (by rw [Burning]; exact .inl (mem_fires.mp (ih h)))
    exact (length_labels _).le.trans ((Finset.card_le_card (mono _ hm)).trans budget)
  · intro u hu v hv'
    exact fun hb ha => (stable (vertex u hu) (vertex v hv') ((burned m _).mp hb)
      ((linked_iff (vertex u hu) (vertex v hv')).mp ha)).imp
        (burned m (vertex v hv')).mpr (defended m (vertex v hv')).mpr
  · refine ⟨by simpa [T] using hn, ?_⟩
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have ht' : t ≤ m := Nat.le_of_lt_succ (List.mem_range.mp ht)
    refine ⟨ht'.trans hn, (d[t - 1]?.getD r).isLt.le, ⟨(len t ht').le.trans (ht'.trans hn),
      ?_⟩, labels_small _⟩
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.isLt

/-! ### Size on the actual encoding -/

private theorem table_length (h : Small n V) : (bitEncode V).length ≤ 41 * (n + 1) ^ 3 := by
  refine (Decoded.list_bound (a := 20 * (n + 1) ^ 2) h.1 ?_).trans ?_
  · rintro ⟨a, b, l, k⟩ hq
    obtain ⟨ha, hb, ⟨hl, hl'⟩, ⟨hk, hk'⟩⟩ := h.2 _ hq
    have sa := (size_le_self a).trans ha
    have sb := (size_le_self b).trans hb
    have sl := bounded_nat_list_encode_length_le l n hl hl'
    have sk := bounded_nat_list_encode_length_le k n hk hk'
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith
  · unfold Decoded.listSize
    nlinarith

private theorem complete {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : FirefighterFeasible i) : ∃ c : Cert, (bitEncode c).length ≤ 124 * (x.length + 2) ^ 3 ∧
      Accepts i c.1 c.2 := by
  have he := edges_iff.mpr hw.1.2
  have hl := (SimpleGraph.isTree_iff_connected_and_card.mp hw.2.1).2
  rw [Nat.card_fin, ← edge_count he, List.toFinset_card_of_nodup hw.1.1] at hl
  have hr := hw.2.2.2.1
  obtain ⟨V, hv, ht, sv⟩ := vertex_table hr hw
  obtain ⟨R, rows, done, sr⟩ := fire_table hr hv hf
  refine ⟨(V, R), ?_, hr, hw.2.2.2.2, he, hl, hv, ht, rows, done⟩
  have bound : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  refine (Decoded.pair_bound (table_length sv) (table_length sr)).trans ?_
  unfold Decoded.pairSize
  have hpow := Nat.pow_le_pow_left (show i.1 + 1 ≤ x.length + 2 by omega) 3
  have hpos : 0 < (x.length + 2) ^ 3 := by positivity
  omega

/-- **FIREFIGHTER on trees of maximum degree three belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem firefighterMaxDegreeThreeTree_mem_NP :
    firefighterMaxDegreeThreeTreeDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ FirefighterFeasible i)
    (check := fun i (c : Cert) => Accepts i c.1 c.2) ?input ?cert
    (Polynomial.C 124 * (Polynomial.X + 2) ^ 3) (fun x => ?_) test_accepts
    (fun _ _ h => sound h) (fun x i hx hg => ?_)
  case input | cert =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases hx : bitDecode (α := FirefighterInstance) x <;>
      simp [firefighterMaxDegreeThreeTreeDec, hx]
  · obtain ⟨c, hc, ha⟩ := complete hx hg.1 hg.2
    exact ⟨c, ha, by simpa using hc⟩

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree
