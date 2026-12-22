/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LinearArboricityTwoRecognitionDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Linear arboricity at most two is in NP

The certificate consists of two tables. Each input edge must be covered in both directions
by one table. A row for `u → v` gives a second possible neighbour `z` of `u` and a cut `S`
containing `u` but not `v`. Comparing the row with every other row checks that all arcs out of
`u` end at `v` or `z`, and that only `u → v` leaves `S`. Thus every covered edge is a bridge.
The tables need not be disjoint: assign edges covered by both to the first forest.

For completeness take the cuts from reachability after deleting one edge, listing only incident
vertices. This keeps the certificate polynomial even when the binary vertex count is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := (ℕ × ℕ) × ℕ × List ℕ
private abbrev Table := List Row

private def compatible (r s : Row) : Bool :=
  (!(decide (r.1.1 = s.1.1)) || (decide (r.1.2 = s.1.2) || decide (r.2.1 = s.1.2))) &&
  (decide (r.1 = s.1) || (!(decide (s.1.1 ∈ r.2.2)) || decide (s.1.2 ∈ r.2.2)))

private def valid (t : Table) : Bool :=
  t.all fun r => decide (r.1.1 ∈ r.2.2) && !(decide (r.1.2 ∈ r.2.2)) && t.all (compatible r)

private def covers (t : Table) (e : ℕ × ℕ) : Bool :=
  t.any (fun r => decide (e = r.1)) && t.any (fun r => decide (e.swap = r.1))

private theorem covers_swap (t : Table) (e : ℕ × ℕ) : covers t e.swap = covers t e := by
  simp only [covers, Prod.swap_swap, Bool.and_comm]

private theorem valid_iff {t : Table} : valid t = true ↔
    ∀ r ∈ t, (r.1.1 ∈ r.2.2 ∧ r.1.2 ∉ r.2.2) ∧ ∀ s ∈ t,
      (r.1.1 ≠ s.1.1 ∨ r.1.2 = s.1.2 ∨ r.2.1 = s.1.2) ∧
      (r.1 = s.1 ∨ s.1.1 ∉ r.2.2 ∨ s.1.2 ∈ r.2.2) := by
  simp only [valid, compatible, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ne_eq]

/-- Any graph covered by a valid table is a linear forest. -/
private theorem forest_of_cover {n : ℕ} {H : SimpleGraph (Fin n)} {t : Table}
    (ht : valid t = true) (hc : ∀ u v, H.Adj u v → covers t (u.val, v.val) = true) :
    IsLinearForest H := by
  classical
  have row : ∀ u v, H.Adj u v → ∃ z S, ((u.val, v.val), z, S) ∈ t := by
    intro u v huv
    obtain ⟨⟨e, z, S⟩, hr, he⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ |>.mp (hc u v huv)).1
    exact ⟨z, S, (of_decide_eq_true he : (u.val, v.val) = e).symm ▸ hr⟩
  have ok := valid_iff.mp ht
  constructor
  · refine isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv => isBridge_iff.mpr ?_
    obtain ⟨z, S, hr⟩ := row u v huv
    obtain ⟨⟨hu, hv⟩, hs⟩ := ok _ hr
    rintro ⟨p⟩
    obtain ⟨d, -, ha, hb⟩ := p.exists_boundary_dart {w | w.val ∈ S} hu hv
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp d.adj
    obtain ⟨w, U, hf⟩ := row _ _ hadj
    rcases (hs _ hf).2 with he | h | h
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      exact hne (Set.mem_singleton_iff.mpr (congrArg₂ Sym2.mk (Fin.ext h₁.symm) (Fin.ext h₂.symm)))
    · exact h ha
    · exact hb h
  · intro u
    rw [← card_neighborFinset_eq_degree]
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    obtain ⟨z, S, hr⟩ := row u a ((H.mem_neighborFinset u a).mp ha)
    have other : ∀ v ∈ H.neighborFinset u, a ≠ v → z = v.val := by
      intro v hv hne
      obtain ⟨w, U, hf⟩ := row u v ((H.mem_neighborFinset u v).mp hv)
      exact (((ok _ hr).2 _ hf).1.resolve_left (not_not.mpr rfl)).resolve_left
        (fun h => hne (Fin.ext h))
    exact hbc (Fin.ext ((other b hb hab).symm.trans (other c hc' hac)))

private theorem feasible_of_tables {i : LinearArboricityTwoRecognitionInstance} {t u : Table}
    (ht : valid t = true) (hu : valid u = true)
    (hc : ∀ e ∈ i.2, covers t e = true ∨ covers u e = true) :
    LinearArboricityTwoRecognitionFeasible i := by
  let H : SimpleGraph (Fin i.1) := {
    Adj := fun a b => (Graph i).Adj a b ∧ covers t (a.val, b.val) = true
    symm := ⟨fun a b h => ⟨h.1.symm, (covers_swap t (a.val, b.val)).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hle : H ≤ Graph i := fun _ _ h => h.1
  refine ⟨H, Graph i \ H, disjoint_sdiff_self_right, sup_sdiff_cancel_right hle,
    forest_of_cover ht (fun _ _ h => h.2), forest_of_cover hu ?_⟩
  intro a b hab
  obtain ⟨hg, hnot⟩ := (sdiff_adj _ _ _ _).mp hab
  have h : covers t (a.val, b.val) = true ∨ covers u (a.val, b.val) = true := by
    change a ≠ b ∧ ((a.val, b.val) ∈ i.2 ∨ (b.val, a.val) ∈ i.2) at hg
    rcases hg.2 with h | h
    · exact hc _ h
    · rw [← covers_swap, ← covers_swap u]
      exact hc _ h
  exact h.resolve_left fun h' => hnot ⟨hg, h'⟩

/-- From each directed edge, at most one neighbour other than its target is possible. -/
private theorem second_neighbor {n : ℕ} {H : SimpleGraph (Fin n)} (h : IsLinearForest H)
    (a b : Fin n) : ∃ z : Fin n, H.Adj a b → ∀ w, H.Adj a w → b = w ∨ z = w := by
  classical
  by_cases he : ∃ z, H.Adj a z ∧ b ≠ z
  · obtain ⟨z, hz, hn⟩ := he
    refine ⟨z, fun hab w hw => ?_⟩
    by_contra! hne
    have hd := h.2 a
    rw [← card_neighborFinset_eq_degree] at hd
    exact hd.not_gt (Finset.two_lt_card_iff.mpr ⟨b, z, w, (H.mem_neighborFinset a _).mpr hab,
      (H.mem_neighborFinset a _).mpr hz, (H.mem_neighborFinset a _).mpr hw, hn, hne.1, hne.2⟩)
  · exact ⟨b, fun _ w hw => Or.inl (by_contra fun hne => he ⟨w, hw, hne⟩)⟩

/-- A sparse list of all directed edges of a subgraph, including both orientations. -/
private theorem darts_of_subgraph {n : ℕ} {es : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    (hle : H ≤ Graph (n, es)) : ∃ D : List (Fin n × Fin n),
      D.length ≤ 2 * es.length ∧ ∀ a b, (a, b) ∈ D ↔ H.Adj a b := by
  classical
  let readEdge (e : ℕ × ℕ) : Option (Fin n × Fin n) :=
    if h : e.1 < n ∧ e.2 < n then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
  let L := (es ++ es.map Prod.swap).filterMap readEdge
  refine ⟨L.filter (fun p => decide (H.Adj p.1 p.2)), ?_, fun a b => ?_⟩
  · exact (List.length_filter_le _ _).trans ((List.length_filterMap_le _ _).trans
      (by simp [two_mul]))
  · rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hg := hle h
    change a ≠ b ∧ ((a.val, b.val) ∈ es ∨ (b.val, a.val) ∈ es) at hg
    refine List.mem_filterMap.mpr ⟨(a.val, b.val), List.mem_append.mpr ?_, ?_⟩
    · exact hg.2.imp_right fun he => List.mem_map.mpr ⟨_, he, rfl⟩
    · simp [readEdge, a.isLt, b.isLt]

/-- Deleting a bridge separates its endpoints. In the cut we only list tails of darts,
which include every endpoint that any row can mention. -/
private theorem table_of_forest {n : ℕ} {H : SimpleGraph (Fin n)} (h : IsLinearForest H)
    (D : List (Fin n × Fin n)) (hd : ∀ a b, (a, b) ∈ D ↔ H.Adj a b) :
    ∃ t : Table, valid t = true ∧ (∀ a b, H.Adj a b → covers t (a.val, b.val) = true) ∧
      (bitEncode t).length ≤
        D.length * (2 * (8 * n.size + 4 + D.length * (2 * n.size + 1)) + 1) := by
  classical
  choose z hz using second_neighbor h
  let R (p : Fin n × Fin n) := (H.deleteEdges {s(p.1, p.2)}).Reachable p.1
  let cut (p : Fin n × Fin n) := ((D.map Prod.fst).filter (fun w => decide (R p w))).map Fin.val
  have mem (p : Fin n × Fin n) {a b : Fin n} (hab : H.Adj a b) :
      a.val ∈ cut p ↔ R p a := by
    constructor
    · intro ha
      obtain ⟨w, hw, he⟩ := List.mem_map.mp ha
      exact (Fin.ext he : w = a) ▸ of_decide_eq_true (List.mem_filter.mp hw).2
    · intro ha
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨_, (hd _ _).mpr hab, rfl⟩, decide_eq_true ha⟩, rfl⟩
  let row (p : Fin n × Fin n) : Row := ((p.1.val, p.2.val), (z p.1 p.2).val, cut p)
  refine ⟨D.map row, valid_iff.mpr ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.mp hr
    have hab := (hd a b).mp hp
    have hn : ¬R (a, b) b := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.1 hab)
    refine ⟨⟨(mem _ hab).mpr Reachable.rfl, fun hb => hn ((mem _ hab.symm).mp hb)⟩, ?_⟩
    intro s' hs
    obtain ⟨⟨c, d⟩, hq, rfl⟩ := List.mem_map.mp hs
    have hcd := (hd c d).mp hq
    dsimp only [row]
    constructor
    · by_cases he : a = c
      · subst c
        exact Or.inr ((hz a b hab d hcd).imp (congrArg Fin.val) (congrArg Fin.val))
      · exact Or.inl (fun hv => he (Fin.ext hv))
    · rw [mem _ hcd, mem _ hcd.symm]
      by_cases he : s(c, d) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hn)
      · have ha : (H.deleteEdges {s(a, b)}).Adj c d := deleteEdges_adj.mpr ⟨hcd, he⟩
        exact Or.inr (or_iff_not_imp_left.mpr fun hc => (not_not.mp hc).trans ha.reachable)
  · intro a b hab
    refine (Bool.and_eq_true _ _).mpr ⟨List.any_eq_true.mpr ?_, List.any_eq_true.mpr ?_⟩
    · exact ⟨_, List.mem_map.mpr ⟨_, (hd _ _).mpr hab, rfl⟩, decide_eq_true rfl⟩
    · exact ⟨_, List.mem_map.mpr ⟨_, (hd _ _).mpr hab.symm, rfl⟩, decide_eq_true rfl⟩
  · rw [← List.length_map (f := row) (as := D)]
    apply MinimumEquivalentDigraph.length_encode_list_le
    intro r hr
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr
    have hs (a : Fin n) := Nat.size_le_size a.isLt.le
    have hl : (cut p).length ≤ (D.map row).length := by
      simp only [cut, List.length_map]
      simpa using List.length_filter_le (fun w => decide (R p w)) (D.map Prod.fst)
    have hcut := (list_nat_encode_length_le (cut p) n.size (by
      intro v hv
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
      exact hs w)).trans (Nat.mul_le_mul_right _ hl)
    change (delimit (bitEncode (p.1.val, p.2.val)) ++
      (delimit (bitEncode (z p.1 p.2).val) ++ bitEncode (cut p))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    have := hs p.1
    have := hs p.2
    have := hs (z p.1 p.2)
    omega

private theorem small_table {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) {H : SimpleGraph (Fin n)} (hle : H ≤ Graph (n, es))
    (h : IsLinearForest H) : ∃ t : Table, valid t = true ∧
      (∀ a b, H.Adj a b → covers t (a.val, b.val) = true) ∧
      (bitEncode t).length ≤ 20 * (x.length + 1) ^ 3 := by
  obtain ⟨D, hl, hd⟩ := darts_of_subgraph hle
  obtain ⟨t, ht, hc, hb⟩ := table_of_forest h D hd
  have hD := hl.trans (Nat.mul_le_mul_left 2 (decoded_snd_list_length_le hx))
  have hn : n.size ≤ x.length := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have he : decodeNat p = n := Option.some.inj hp
    rw [← he, List.length_append, length_delimit]
    have := MinimumEquivalentDigraph.size_decodeNat_le p
    omega
  refine ⟨t, ht, hc, hb.trans ?_⟩
  calc
    _ ≤ (2 * x.length) * (2 * (8 * x.length + 4 + 2 * x.length * (2 * x.length + 1)) + 1) := by
      gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (x.length ^ 3)]

private theorem tables_of_feasible {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : LinearArboricityTwoRecognitionFeasible (n, es)) :
    ∃ t u : Table, valid t = true ∧ valid u = true ∧
      (∀ e ∈ es, covers t e = true ∨ covers u e = true) ∧
      (bitEncode (t, u)).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨H, K, -, hG, hH, hK⟩ := hf
  obtain ⟨t, ht, ct, lt⟩ := small_table hx (le_sup_left.trans_eq hG) hH
  obtain ⟨u, hu, cu, lu⟩ := small_table hx (le_sup_right.trans_eq hG) hK
  refine ⟨t, u, ht, hu, ?_, ?_⟩
  · intro e he
    obtain ⟨ha, hb, hne, -⟩ := hw.2 e he
    have hg : (Graph (n, es)).Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rw [← hG, sup_adj] at hg
    exact hg.imp (ct _ _) (cu _ _)
  · change (delimit (bitEncode t) ++ bitEncode u).length ≤ _
    rw [List.length_append, length_delimit]
    have : 0 < (x.length + 1) ^ 3 := by positivity
    omega

/-! ### Checking the raw bitstrings -/

open GraphColoring.Verification in
/-- Reusing the vertex labels as colours gives a check for well-formedness alone. -/
private theorem self_coloring (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ WellFormed (n, es) := by
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  have hr : recs es es = es.map (fun e => (e.1, e.2, e.1, e.2)) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne _ _⟩, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨ha, hb, hn, -⟩ := hw.2 _ he
    exact (single_iff _ _ _).mpr ⟨ha, hb, ha, hb, hn, hn⟩
  · refine hw.1.imp_of_mem fun {a b} ha hb hn => (pairOk_iff _ _).mpr ?_
    refine ⟨fun h => hn (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro hab
    exact (hw.2 a ha).2.2.2 ((show b = (a.2, a.1) from Prod.ext hab.2.symm hab.1.symm) ▸ hb)

private abbrev Bits := List Bool

private def src (r : Bits) := firstFrame (firstFrame r)
private def dst (r : Bits) := afterFrame (firstFrame r)
private def side (r : Bits) := afterFrame (afterFrame r)

private def inside (v S : Bits) := anyF (fun a b => decide (decodeNat a = decodeNat b)) v S

private def rowMatches (e r : Bits) :=
  decide (decodeNat (firstFrame e) = decodeNat (src r)) &&
    decide (decodeNat (afterFrame e) = decodeNat (dst r))

private def compareRows (r s : Bits) :=
  (!decide (decodeNat (src r) = decodeNat (src s)) ||
    (decide (decodeNat (dst r) = decodeNat (dst s)) ||
      decide (decodeNat (firstFrame (afterFrame r)) = decodeNat (dst s)))) &&
  (rowMatches (firstFrame r) s || (!inside (src s) (side r) || inside (dst s) (side r)))

private def checkRow (t r : Bits) :=
  inside (src r) (side r) && !inside (dst r) (side r) && allF compareRows r t

private def hasEdge (t e : Bits) :=
  anyF rowMatches e t && anyF rowMatches (delimit (afterFrame e) ++ firstFrame e) t

private def covered (w e : Bits) := hasEdge (firstFrame w) e || hasEdge (afterFrame w) e

private def verify (q : Bits × Bits) : Bool :=
  let N := firstFrame q.1
  let E := afterFrame q.1
  let T := firstFrame q.2
  let U := afterFrame q.2
  (bitDecode (α := LinearArboricityTwoRecognitionInstance) q.1).isSome &&
    (bitDecode (α := Table × Table) q.2).isSome &&
    GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    allF checkRow T T && allF checkRow U U && allF covered q.2 E

private theorem inside_eq {v S : Bits} {a : ℕ} {l : List ℕ}
    (hv : bitDecode v = some a) (hs : bitDecode S = some l) : inside v S = decide (a ∈ l) := by
  have he : inside v S = l.any (fun b => decide (a = b)) := by
    apply anyF_decode hs
    intro p b hp
    simp only [Option.some.inj hv, Option.some.inj hp]
  rw [he, Bool.eq_iff_iff]
  simp

private theorem matches_eq {e r : Bits} {p : ℕ × ℕ} {q : Row}
    (he : bitDecode e = some p) (hr : bitDecode r = some q) :
    rowMatches e r = decide (p = q.1) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  obtain ⟨h₃, h₄⟩ := decode_pair_fields (decode_pair_fields hr).1
  rw [Bool.eq_iff_iff]
  simp only [rowMatches, src, dst, Bool.and_eq_true, decide_eq_true_eq, Option.some.inj h₁,
    Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄, Prod.ext_iff]

private theorem compareRows_eq {r s : Bits} {p q : Row} (hr : bitDecode r = some p)
    (hs : bitDecode s = some q) : compareRows r s = compatible p q := by
  obtain ⟨he, ht⟩ := decode_pair_fields hr
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  obtain ⟨hz, hS⟩ := decode_pair_fields ht
  obtain ⟨hc, hd⟩ := decode_pair_fields (decode_pair_fields hs).1
  simp only [compareRows, compatible, src, dst, side, matches_eq he hs, inside_eq hc hS,
    inside_eq hd hS, Option.some.inj ha, Option.some.inj hb, Option.some.inj hz,
    Option.some.inj hc, Option.some.inj hd]

private theorem checkRows_eq {T : Bits} {t : Table} (ht : bitDecode T = some t) :
    allF checkRow T T = valid t := by
  apply allF_decode ht
  intro r p hr
  obtain ⟨he, ht'⟩ := decode_pair_fields hr
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  have hS := (decode_pair_fields ht').2
  have hcmp : allF compareRows r T = t.all (compatible p) :=
    allF_decode ht (fun _ _ hs => compareRows_eq hr hs)
  simp only [checkRow, src, dst, side, inside_eq ha hS, inside_eq hb hS, hcmp]

private theorem hasEdge_eq {T e : Bits} {t : Table} {p : ℕ × ℕ}
    (ht : bitDecode T = some t) (he : bitDecode e = some p) : hasEdge T e = covers t p := by
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  have hrev : bitDecode (delimit (afterFrame e) ++ firstFrame e) = some p.swap := by
    simp only [Prod.swap, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, ha, hb, Option.map_some]
  exact congrArg₂ Bool.and (anyF_decode ht (fun _ _ hr => matches_eq he hr))
    (anyF_decode ht (fun _ _ hr => matches_eq hrev hr))

private theorem verify_iff {x w : Bits} {n : ℕ} {es : List (ℕ × ℕ)} {t u : Table}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some (t, u)) :
    verify (x, w) = true ↔ WellFormed (n, es) ∧ valid t = true ∧ valid u = true ∧
      ∀ e ∈ es, covers t e = true ∨ covers u e = true := by
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  obtain ⟨hT, hU⟩ := decode_pair_fields hw
  have hg : bitDecode (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hE, Option.map_some]
  have hc : allF covered w (afterFrame x) = es.all (fun e => covers t e || covers u e) := by
    apply allF_decode hE
    intro e p he
    exact congrArg₂ Bool.or (hasEdge_eq hT he) (hasEdge_eq hU he)
  simp only [verify, hx, hw, GraphColoring.Verification.gcCheck, hg, hE, checkRows_eq hT,
    checkRows_eq hU, hc, Bool.and_eq_true, self_coloring, List.all_eq_true, Bool.or_eq_true,
    Option.isSome_some, true_and, and_assoc]

private theorem polyInside {v S : Bits → Bits} (hv : IsPolyTime v) (hS : IsPolyTime S) :
    IsPolyTime fun s => inside (v s) (S s) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hv hS

private theorem polyMatches {e r : Bits → Bits} (he : IsPolyTime e) (hr : IsPolyTime r) :
    IsPolyTime fun s => rowMatches (e s) (r s) :=
  combine Bool.and
    (polyNatEq (he.comp polyFirstFrame) ((hr.comp polyFirstFrame).comp polyFirstFrame))
    (polyNatEq (he.comp polyAfterFrame) ((hr.comp polyFirstFrame).comp polyAfterFrame))

private theorem polyRow : IsPolyTime fun s => checkRow (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp f
  have y := a.comp f
  have hcmp : IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq (x.comp f) (y.comp f)))
        (combine Bool.or (polyNatEq (x.comp a) (y.comp a))
          (polyNatEq ((f.comp a).comp f) (y.comp a))))
      (combine Bool.or (polyMatches x a)
        (combine Bool.or (polyNotB (polyInside (y.comp f) ((f.comp a).comp a)))
          (polyInside (y.comp a) ((f.comp a).comp a))))
  have hside := (a.comp a).comp a
  exact combine Bool.and (combine Bool.and (polyInside (y.comp f) hside)
    (polyNotB (polyInside (y.comp a) hside))) (polyAllF hcmp a f)

private theorem polyCovered : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) := by
  have hmatch := polyMatches polyFirstFrame polyAfterFrame
  have he := polyAfterFrame
  have hrev := polyPack (he.comp polyAfterFrame) (he.comp polyFirstFrame)
  have both {t : Bits → Bits} (ht : IsPolyTime t) :
      IsPolyTime fun s => hasEdge (t s) (afterFrame s) :=
    combine Bool.and (polyAnyF hmatch he ht) (polyAnyF hmatch hrev ht)
  exact combine Bool.or (both (polyFirstFrame.comp polyFirstFrame))
    (both (polyFirstFrame.comp polyAfterFrame))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have n := x.comp polyFirstFrame
  have e := x.comp polyAfterFrame
  have t := w.comp polyFirstFrame
  have u := w.comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have input := polyDecodable_prod polyDecodable_nat (polyDecodable_list pair)
  have table : PolyDecodable Table := polyDecodable_list (polyDecodable_prod pair
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)))
  have decode := combine Bool.and (input _ x) (polyDecodable_prod table table _ w)
  have gc := (polyPair (polyPack n (polyPack e n)) e).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have checked := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and decode gc)
    (polyAllF polyRow t t)) (polyAllF polyRow u u)) (polyAllF polyCovered w e)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw checked ?_
  rintro ⟨X, W⟩
  simp only [show bitEncode (X, W) = delimit (bitEncode X) ++ bitEncode W from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **LINEAR ARBORICITY TWO RECOGNITION, the recognition of graphs of linear arboricity at most
`2`, belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem linearArboricityTwoRecognition_mem_NP :
    linearArboricityTwoRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LinearArboricityTwoRecognitionInstance) x with
  | none => simp [linearArboricityTwoRecognitionDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [linearArboricityTwoRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, u, ht, hu, hc, hb⟩ := tables_of_feasible hx hw hf
      exact ⟨bitEncode (t, u), by simpa using hb,
        (verify_iff hx (bitDecode_bitEncode (t, u))).mpr ⟨hw, ht, hu, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Table × Table) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨h, ht, hu, hc⟩ := (verify_iff hx hw).mp hv
        exact ⟨h, feasible_of_tables ht hu hc⟩

end MetaMathlibExt.Complexity.NPComplete.LinearArboricityTwoRecognition
