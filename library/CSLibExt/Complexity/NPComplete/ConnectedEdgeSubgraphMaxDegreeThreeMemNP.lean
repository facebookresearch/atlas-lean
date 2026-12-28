/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# CONNECTED EDGE-SUBGRAPH on graphs of maximum degree three belongs to NP

The selected edges are checked as a set; filtering the input recovers the required sublist.
Each vertex supplies a depth for connectivity, an edge of a proposed root graph and a list
covering its neighbours in the **input** graph. A unary copy of its index lets us check that
all indices occur by checking predecessors. No loop runs up to a binary input value. On a
yes-instance every vertex except the root occurs in the edge list, and only endpoints of the
root graph's edges need labels, so these data have polynomial size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification

private abbrev Instance := EdgeSubgraph.EdgeSubgraphInstance
-- (vertex, depth, root edge, neighbour cover, unary index)
private abbrev Row := ℕ × ℕ × (ℕ × ℕ) × List ℕ × List ℕ
-- (selected edges, number of labels in the root graph, vertex records)
private abbrev Cert := List (ℕ × ℕ) × ℕ × List Row

private def same (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1)

private def meet (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∨ a.1 = b.2) ∨ (a.2 = b.1 ∨ a.2 = b.2)

private def related (E : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)

private theorem adj {E : List (ℕ × ℕ)} {n : ℕ} {v w : Fin n} :
    (edgeGraph n E).Adj v w ↔ related E v.val w.val := by
  change (v ≠ w ∧ _) ↔ _
  rw [Ne, Fin.ext_iff]; rfl

/-! ### Root graph certificates -/

private def models {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (e : Fin n → ℕ × ℕ) : Prop :=
  (∀ v, (e v).1 < k ∧ (e v).2 < k ∧ (e v).1 ≠ (e v).2) ∧
  ∀ v w, v ≠ w → ¬ same (e v) (e w) ∧ (G.Adj v w ↔ meet (e v) (e w))

private theorem shared {α : Type} {a b c d : α} :
    (∃ x, x ∈ s(a, b) ∧ x ∈ s(c, d)) ↔ (a = c ∨ a = d) ∨ (b = c ∨ b = d) := by
  simp only [Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]

private theorem realize {n k : ℕ} {G : SimpleGraph (Fin n)} {e : Fin n → ℕ × ℕ}
    (h : models G k e) : MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  let a (v : Fin n) : Fin k := ⟨(e v).1, (h.1 v).1⟩
  let b (v : Fin n) : Fin k := ⟨(e v).2, (h.1 v).2.1⟩
  let f (v : Fin n) := s(a v, b v)
  let H := SimpleGraph.fromEdgeSet (Set.range f)
  have hf (v) : f v ∈ H.edgeSet := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨v, rfl⟩, fun hd => (h.1 v).2.2 (congrArg Fin.val (Sym2.mk_isDiag_iff.mp hd))⟩
  let g : Fin n → H.edgeSet := fun v => ⟨f v, hf v⟩
  have hi : Function.Injective g := by
    intro v w he
    by_contra hne
    apply (h.2 v w hne).1
    have he' : f v = f w := congrArg Subtype.val he
    simpa only [f, Sym2.eq_iff, Fin.ext_iff, a, b, same] using he'
  have hs : Function.Surjective g := by
    rintro ⟨z, hz⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hz
    obtain ⟨v, rfl⟩ := hz.1
    exact ⟨v, rfl⟩
  refine ⟨k, H, ⟨{ toEquiv := Equiv.ofBijective g ⟨hi, hs⟩, map_rel_iff' := ?_ }⟩⟩
  intro v w
  change H.lineGraph.Adj (g v) (g w) ↔ G.Adj v w
  rw [SimpleGraph.lineGraph_adj_iff_exists, hi.ne_iff]
  by_cases hvw : v = w
  · subst w; simp
  simpa only [hvw, ne_eq, not_false_eq_true, true_and, g, f, shared, Fin.ext_iff, a, b, meet]
    using ((h.2 v w hvw).2.symm : meet (e v) (e w) ↔ G.Adj v w)

private theorem compress {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : MetaMathlibExt.SimpleGraph.IsLineGraph G) :
    ∃ k ≤ 2 * n, ∃ e, models G k e := by
  classical
  obtain ⟨m, H, ⟨i⟩⟩ := h
  let p (v : Fin n) := (i v).val.out
  have hp (v) : s((p v).1, (p v).2) = (i v).val := Sym2.mk_fst_out_snd_out _
  let u (z : Fin n × Bool) := if z.2 then (p z.1).1 else (p z.1).2
  let a (v : Fin n) : Set.range u := ⟨(p v).1, ⟨(v, true), rfl⟩⟩
  let b (v : Fin n) : Set.range u := ⟨(p v).2, ⟨(v, false), rfl⟩⟩
  let j := Fintype.equivFin (Set.range u)
  refine ⟨Fintype.card (Set.range u), ?_, fun v => ((j (a v)).val, (j (b v)).val), ?_, ?_⟩
  · simpa [Nat.mul_comm] using Fintype.card_range_le u
  · intro v
    refine ⟨(j (a v)).isLt, (j (b v)).isLt, ?_⟩
    intro he
    have hd := H.not_isDiag_of_mem_edgeSet (i v).property
    rw [← hp] at hd
    exact hd (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val (j.injective (Fin.ext he))))
  · intro v w hvw
    constructor
    · intro he
      apply hvw
      apply i.injective
      apply Subtype.ext
      rw [← hp, ← hp, Sym2.eq_iff]
      simpa only [same, ← Fin.ext_iff, j.injective.eq_iff, Subtype.ext_iff, a, b] using he
    · rw [← i.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, ← hp, ← hp, shared]
      rw [and_iff_right (i.injective.ne hvw)]
      simp only [meet, ← Fin.ext_iff, j.injective.eq_iff, Subtype.ext_iff, a, b]

/-! ### The check on decoded data -/

-- Repeated indices are harmless: every pair of distinct indices is checked on *all*
-- representatives, and a descending chain may choose a fresh representative at every step.
private def rowOK (n k : ℕ) (E T : List (ℕ × ℕ)) (R : List Row) (r : Row) : Prop :=
  r.1 < n ∧ r.2.2.2.2.length = r.1 ∧
  (r.1 = 0 ∨ ∃ s ∈ R, s.2.2.2.2.length + 1 = r.1) ∧
  (r.1 = 0 ∨ ∃ s ∈ R, s.2.1 < r.2.1 ∧ related T r.1 s.1) ∧
  r.2.2.1.1 < k ∧ r.2.2.1.2 < k ∧ r.2.2.1.1 ≠ r.2.2.1.2 ∧
  ¬ 3 < r.2.2.2.1.length ∧
  ∀ s ∈ R, (related E r.1 s.1 → s.1 ∈ r.2.2.2.1) ∧
    (r.1 ≠ s.1 → ¬ same r.2.2.1 s.2.2.1 ∧ (related T r.1 s.1 ↔ meet r.2.2.1 s.2.2.1))

private def accepts (i : Instance) (c : Cert) : Prop :=
  ok i.1 i.1 i.2.1 i.2.1 = true ∧ ok i.1 i.1 c.1 c.1 = true ∧
  (∀ e ∈ c.1, e ∈ i.2.1) ∧ 0 < i.2.2 ∧ (i.2.2 < c.1.length ∨ c.1.length = i.2.2) ∧
  (∃ r ∈ c.2.2, r.2.2.2.2.length + 1 = i.1) ∧
  ∀ r ∈ c.2.2, rowOK i.1 c.2.1 i.2.1 c.1 c.2.2 r

private theorem all_vertices {n k : ℕ} {E T : List (ℕ × ℕ)} {R : List Row}
    (last : ∃ r ∈ R, r.2.2.2.2.length + 1 = n) (rows : ∀ r ∈ R, rowOK n k E T R r) :
    ∀ v : Fin n, ∃ r ∈ R, r.1 = v.val := by
  have down : ∀ m, (∃ r ∈ R, r.2.2.2.2.length + 1 = m) →
      ∀ v : ℕ, v < m → ∃ r ∈ R, r.1 = v := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      rintro ⟨r, hr, he⟩ v hv
      obtain ⟨-, hlen, pred, -⟩ := rows r hr
      by_cases h : v = m
      · exact ⟨r, hr, by omega⟩
      · apply ih _ v (by omega)
        rw [show m = r.1 by omega]
        exact pred.resolve_left (by omega)
  exact fun v => down n last v.val v.isLt

private theorem accepted_sound {n K k : ℕ} {E T : List (ℕ × ℕ)} {R : List Row}
    (h : accepts (n, E, K) (T, k, R)) :
    WellFormed (n, E, K) ∧ ConnectedEdgeSubgraphFeasible (n, E, K) := by
  classical
  obtain ⟨hE, hT, sub, pos, hK, last, rows⟩ := h
  have hw := (sound hE).1
  have nd : T.Nodup := (sound hT).1.1
  have inc : T ⊆ E := fun _ he => sub _ he
  have kt : K ≤ T.length := hK.elim Nat.le_of_lt (fun he => he.symm.le)
  choose f mem key using all_vertices last rows
  have hn : 0 < n := by
    obtain ⟨r, _, hr⟩ := last
    exact lt_of_lt_of_eq (Nat.succ_pos _) hr
  let z : Fin n := ⟨0, hn⟩
  refine ⟨⟨⟨hw, pos, kt.trans (nd.length_le_of_subset inc)⟩, ?_⟩, ?_⟩
  · intro v
    let S := (edgeGraph n E).neighborFinset v
    have hsub : S.image Fin.val ⊆ (f v).2.2.2.1.toFinset := by
      intro y hy
      obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨-, -, -, -, -, -, -, -, pairs⟩ := rows _ (mem v)
      have cov := (pairs _ (mem w)).1
      rw [key, key] at cov
      exact List.mem_toFinset.mpr (cov (adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw')))
    obtain ⟨-, -, -, -, -, -, -, deg, -⟩ := rows _ (mem v)
    change (edgeGraph n E).degree v ≤ 3
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective S Fin.val_injective]
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (le_of_not_gt deg))
  · let U := E.filter (fun e => decide (e ∈ T))
    have hmem (e) : e ∈ U ↔ e ∈ T := by
      simp only [U, List.mem_filter, decide_eq_true_eq, and_iff_right_of_imp (fun h => inc h)]
    have eq : edgeGraph n U = edgeGraph n T := by
      ext v w
      simp only [adj, related, hmem]
    refine ⟨U, List.filter_sublist, kt.trans (nd.length_le_of_subset fun e => (hmem e).mpr), ?_⟩
    change (edgeGraph n U).Connected ∧ MetaMathlibExt.SimpleGraph.IsLineGraph (edgeGraph n U)
    rw [eq]
    constructor
    · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      refine ⟨z, ?_⟩
      have reach : ∀ d, ∀ r ∈ R, r.2.1 = d → ∀ v : Fin n, r.1 = v.val →
          (edgeGraph n T).Reachable z v := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro r hr hd v hv
          obtain ⟨-, -, -, par, -⟩ := rows r hr
          rcases par with hz | ⟨s, hs, lt, he⟩
          · have : v = z := Fin.ext (hv.symm.trans hz)
            rw [this]
          · let w : Fin n := ⟨s.1, (rows _ hs).1⟩
            rw [hv] at he
            have edge : (edgeGraph n T).Adj v w := adj.mpr he
            exact (ih _ (hd ▸ lt) s hs rfl w rfl).trans edge.symm.reachable
      exact fun v => reach _ (f v) (mem v) rfl v (key v)
    · apply realize (k := k) (e := fun v => (f v).2.2.1)
      constructor
      · intro v
        obtain ⟨-, -, -, -, ha, hb, hne, -⟩ := rows _ (mem v)
        exact ⟨ha, hb, hne⟩
      · intro v w hvw
        obtain ⟨-, -, -, -, -, -, -, -, pairs⟩ := rows _ (mem v)
        have spec := (pairs _ (mem w)).2
        rw [key, key] at spec
        rw [adj]
        exact spec (Fin.val_injective.ne hvw)

/-! ### Building a short certificate -/

-- Using the endpoints themselves as colours gives a check of the simple edge list alone.
private theorem identity_colours {n : ℕ} {E : List (ℕ × ℕ)}
    (h : GraphColoring.WellFormed (n, E, n)) : ok n n E E = true := by
  have pairs : recs E E = E.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map E id
  simp only [ok, pairs, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, b, c, -⟩ := h.2 e he
    exact (single_iff ..).mpr ⟨a, b, a, b, c, c⟩
  · apply List.Pairwise.imp_of_mem _ h.1
    intro e f he hf hne
    rw [pairOk_iff]
    refine ⟨fun heq => hne (Prod.ext heq.1 heq.2), ?_, id, id, id, id⟩
    rintro ⟨h₁, h₂⟩
    apply (h.2 e he).2.2.2
    rwa [show (e.2, e.1) = f from Prod.ext h₂ h₁]

private theorem vertex_bound {n : ℕ} {T : List (ℕ × ℕ)} (h : (edgeGraph n T).Connected) :
    n ≤ 2 * T.length + 1 := by
  obtain ⟨z⟩ := h.nonempty
  let S := (T.map Prod.fst ++ T.map Prod.snd).toFinset
  have hs : Finset.range n ⊆ insert z.val S := by
    intro v hv
    let w : Fin n := ⟨v, Finset.mem_range.mp hv⟩
    by_cases he : w = z
    · exact Finset.mem_insert.mpr (.inl (congrArg Fin.val he))
    obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent h he
    apply Finset.mem_insert_of_mem
    rw [List.mem_toFinset, List.mem_append]
    rcases (adj.mp hp).2 with e | e
    · exact .inl (List.mem_map.mpr ⟨_, e, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_, e, rfl⟩)
  have h₁ := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
  have h₂ : S.card ≤ (T.map Prod.fst ++ T.map Prod.snd).length := List.toFinset_card_le _
  simp only [List.length_append, List.length_map, Finset.card_range] at h₁ h₂
  omega

private theorem cert_length {x : List Bool} {n K k : ℕ} {T E : List (ℕ × ℕ)} {R : List Row}
    (hx : bitDecode x = some (n, E, K)) (sub : T.Sublist E)
    (hw : GraphColoring.WellFormed (n, E, n)) (hn : n ≤ 2 * T.length + 1)
    (hk : k ≤ 2 * n) (len : R.length = n)
    (bounds : ∀ r ∈ R, (bitEncode r).length ≤ 30 * (n + 1)) :
    (bitEncode (T, k, R)).length ≤ 1000 * (x.length + 1) ^ 2 := by
  have small : T.length ≤ x.length := sub.length_le.trans (decoded_middle_list_length_le hx)
  have hT := witness_length_le T n fun e he =>
    ⟨(hw.2 e (sub.subset he)).1, (hw.2 e (sub.subset he)).2.1⟩
  have hr := MinimumEquivalentDigraph.length_encode_list_le R _ bounds
  rw [len, ← mul_assoc, show 2 * 30 = (60 : ℕ) by decide] at hr
  change (delimit (bitEncode T) ++ (delimit (bitEncode k) ++ bitEncode R)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have ks : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have tn : n ≤ 2 * x.length + 1 := by omega
  have t := Nat.mul_le_mul small (show 6 * n + 3 ≤ 6 * (2 * x.length + 1) + 3 by omega)
  have r := Nat.mul_le_mul tn (show 60 * (n + 1) + 1 ≤ 60 * (2 * x.length + 2) + 1 by omega)
  nlinarith

private theorem accepted_complete {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : ConnectedEdgeSubgraphFeasible (n, E, K)) :
    ∃ c : Cert, accepts (n, E, K) c ∧ (bitEncode c).length ≤ 1000 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨T, sub, kt, conn, line⟩ := hf
  change T.Sublist E at sub
  change (edgeGraph n T).Connected at conn
  change MetaMathlibExt.SimpleGraph.IsLineGraph (edgeGraph n T) at line
  obtain ⟨k, hk, e, he, pairs⟩ := compress line
  have wf : GraphColoring.WellFormed (n, E, n) := hw.1.1
  have wt : GraphColoring.WellFormed (n, T, n) := by
    refine ⟨wf.1.sublist sub, ?_⟩
    intro t ht
    obtain ⟨a, b, c, d⟩ := wf.2 t (sub.subset ht)
    exact ⟨a, b, c, fun h => d (sub.subset h)⟩
  obtain ⟨w⟩ := conn.nonempty
  have hn := Nat.zero_lt_of_lt w.isLt
  let z : Fin n := ⟨0, hn⟩
  let ns (v : Fin n) := ((edgeGraph n E).neighborFinset v).toList.map Fin.val
  have deg (v) : (ns v).length ≤ 3 := by
    unfold ns
    rw [List.length_map, Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]
    exact hw.2 v
  let row (v : Fin n) : Row :=
    (v.val, (edgeGraph n T).dist z v, e v, ns v, List.replicate v.val 0)
  have mem (v) : row v ∈ List.ofFn row := List.mem_ofFn.mpr ⟨v, rfl⟩
  have pred (m : ℕ) (hm : 0 < m) (le : m ≤ n) :
      ∃ r ∈ List.ofFn row, r.2.2.2.2.length + 1 = m := by
    let v : Fin n := ⟨m - 1, by omega⟩
    exact ⟨_, mem v, by simp only [row, v, List.length_replicate]; omega⟩
  refine ⟨(T, k, List.ofFn row), ?_, ?_⟩
  · refine ⟨identity_colours wf, identity_colours wt, fun _ h => sub.subset h,
      hw.1.2.1, (lt_or_eq_of_le kt).imp_right Eq.symm, pred n hn le_rfl, ?_⟩
    intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨ha, hb, hne⟩ := he v
    refine ⟨v.isLt, List.length_replicate, ?_, ?_, ha, hb, hne, not_lt.mpr (deg v), ?_⟩
    · exact (eq_zero_or_pos v.val).imp_right fun h => pred _ h v.isLt.le
    · by_cases h : v = z
      · exact .inl (congrArg Fin.val h)
      obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent conn h
      exact .inr ⟨_, mem p, lt_of_lt_of_eq (Nat.lt_succ_self _) hd, adj.mp hp⟩
    · intro s hs
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hs
      constructor
      · intro h
        exact List.mem_map.mpr ⟨u, Finset.mem_toList.mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr (adj.mpr h)), rfl⟩
      · intro h
        have p := pairs v u (fun heq => h (congrArg Fin.val heq))
        exact ⟨p.1, adj.symm.trans p.2⟩
  · apply cert_length hx sub wf (vertex_bound conn) hk List.length_ofFn
    intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist z v
    have hd := (p.isPath_of_length_eq_dist hp).length_lt
    rw [hp, Fintype.card_fin] at hd
    have sz (m : ℕ) : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    have nb := list_nat_encode_length_le (ns v) n (by
      intro m hm
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hm
      exact (sz u.val).trans u.isLt.le)
    have tick := list_nat_encode_length_le (List.replicate v.val 0) 0 (by
      intro m hm
      have : m = 0 := (List.mem_replicate.mp hm).2
      simp [this])
    rw [List.length_replicate] at tick
    have nb' := nb.trans (Nat.mul_le_mul_right _ (deg v))
    have h₁ := he v
    change (delimit (bitEncode v.val) ++ (delimit (bitEncode ((edgeGraph n T).dist z v)) ++
      (delimit (bitEncode (e v)) ++ (delimit (bitEncode (ns v)) ++
        bitEncode (List.replicate v.val 0))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    have := sz v.val
    have := sz (edgeGraph n T |>.dist z v)
    have := sz (e v).1
    have := sz (e v).2
    omega

/-! ### Compiling the check into polynomial-time operations on frames

A projection may copy a noncanonical field unchanged. The two contracts below only require
agreement *after decoding*, on every input for which decoding succeeds. Quantifiers scan the
frames of a supplied list with a copy of the enclosing context.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

section Checks

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- Keep the actual evaluator as data so that the final verifier runs it directly, without
-- deciding a proposition on decoded records or choosing an implementation existentially.
private structure Program (spec : A → B → Prop) where
  run : Bits → B
  poly : IsPolyTime run
  correct : ∀ x a, bitDecode x = some a → spec a (run x)

private abbrev Projection (f : A → B) :=
  Program (fun a (s : Bits) => bitDecode s = some (f a))

private abbrev Circuit (P : A → Prop) := Program (fun a (b : Bool) => b = true ↔ P a)

private def Projection.left {f : A → B × C} (h : Projection f) : Projection fun a => (f a).1 :=
  ⟨_, h.poly.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h.correct x a hx)).1⟩

private def Projection.right {f : A → B × C} (h : Projection f) : Projection fun a => (f a).2 :=
  ⟨_, h.poly.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h.correct x a hx)).2⟩

private def Projection.item : Projection (fun z : A × B => z.2) :=
  ⟨afterFrame, polyAfterFrame, fun _ _ hx => (decode_pair_fields hx).2⟩

private def Projection.pair {f : A → B} {g : A → C} (h : Projection f) (i : Projection g) :
    Projection fun a => (f a, g a) := by
  refine ⟨_, polyPack h.poly i.poly, fun x a hx => ?_⟩
  simp [bitDecode_prod_eq, undelimit_delimit, h.correct x a hx, i.correct x a hx]

private def Projection.outer {f : A → B} (h : Projection f) : Projection fun a : A × C => f a.1 :=
  ⟨_, polyFirstFrame.comp h.poly, fun _ _ hx => h.correct _ _ (decode_pair_fields hx).1⟩

variable {P Q : A → Prop}

private def Circuit.neg (h : Circuit P) : Circuit fun a => ¬ P a :=
  ⟨_, polyNotB h.poly, fun x a hx => by simp [← h.correct x a hx]⟩

private def Circuit.both (h : Circuit P) (i : Circuit Q) : Circuit fun a => P a ∧ Q a :=
  ⟨_, combine Bool.and h.poly i.poly, fun x a hx =>
    Bool.and_eq_true_iff.trans (and_congr (h.correct x a hx) (i.correct x a hx))⟩

private def Circuit.either (h : Circuit P) (i : Circuit Q) : Circuit fun a => P a ∨ Q a :=
  ⟨_, combine Bool.or h.poly i.poly, fun x a hx =>
    Bool.or_eq_true_iff.trans (or_congr (h.correct x a hx) (i.correct x a hx))⟩

private def Circuit.imp (h : Circuit P) (i : Circuit Q) : Circuit fun a => P a → Q a := by
  simpa only [not_and, not_not] using (h.both i.neg).neg

private def Circuit.equiv (h : Circuit P) (i : Circuit Q) : Circuit fun a => P a ↔ Q a := by
  simpa only [iff_iff_implies_and_implies] using (h.imp i).both (i.imp h)

private def Circuit.someIn {l : A → List B} {p : A → B → Prop} (hl : Projection l)
    (hp : Circuit (fun z : A × B => p z.1 z.2)) : Circuit fun a => ∃ b ∈ l a, p a b := by
  classical
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨g, hg, eg⟩ := hp
  let f (x y : Bits) := g (delimit x ++ y)
  have hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hg
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF hf hid hL, fun x a hx => ?_⟩
  rw [anyF_decode (Q := fun b => decide (p a b)) (eL x a hx)]
  · simp [List.any_eq_true]
  · intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    refine eg (delimit x ++ y) (a, b) ?_
    rw [bitDecode_prod_eq]
    simp [undelimit_delimit, hx, hy]

private def Circuit.every {l : A → List B} {p : A → B → Prop} (hl : Projection l)
    (hp : Circuit (fun z : A × B => p z.1 z.2)) : Circuit fun a => ∀ b ∈ l a, p a b := by
  simpa only [not_exists, not_and, not_not] using
    (Circuit.someIn (p := fun a b => ¬ p a b) hl hp.neg).neg

private def Circuit.eqNat {f g : A → ℕ} (h : Projection f) (i : Projection g) :
    Circuit fun a => f a = g a := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, ip, ie⟩ := i
  refine ⟨_, polyNatEq hp ip, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (he x a hx), Option.some.inj (ie x a hx)]

private def Circuit.lt {f g : A → ℕ} (h : Projection f) (i : Projection g) :
    Circuit fun a => f a < g a := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, ip, ie⟩ := i
  refine ⟨_, polyNatLt hp ip, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (he x a hx), Option.some.inj (ie x a hx)]

private def Circuit.count {l : A → List B} {f : A → ℕ} (hl : Projection l) (h : Projection f) :
    Circuit fun a => (l a).length = f a := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, ip, ie⟩ := hl
  refine ⟨_, polyFrameCountEq hp ip, fun x a hx => ?_⟩
  rw [frameCountEq_decode (ie x a hx), decide_eq_true_eq, Option.some.inj (he x a hx)]

private def Circuit.next {l : A → List ℕ} {f : A → ℕ} (hl : Projection l) (h : Projection f) :
    Circuit fun a => (l a).length + 1 = f a := by
  have hc : Projection (fun a => 0 :: l a) := by
    obtain ⟨_, hp, he⟩ := hl
    refine ⟨_, polyPack (polyConst (bitEncode (0 : ℕ))) hp, fun x a hx => ?_⟩
    rw [decode_list_delimit, bitDecode_bitEncode, he x a hx]; rfl
  exact Circuit.count hc h

private def Circuit.shorter {l : A → List B} {f : A → ℕ} (h : Projection f) (hl : Projection l) :
    Circuit fun a => f a < (l a).length := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, ip, ie⟩ := hl
  refine ⟨_, polyFrameLt hp ip, fun x a hx => ?_⟩
  rw [frameLt_decode (ie x a hx), decide_eq_true_eq, Option.some.inj (he x a hx)]

private def Circuit.member {l : A → List ℕ} {u : A → ℕ} (h : Projection u) (hl : Projection l) :
    Circuit fun a => u a ∈ l a := by
  simpa using Circuit.someIn (p := fun a b => b = u a) hl (Circuit.eqNat Projection.item h.outer)

private def Circuit.edge {l : A → List (ℕ × ℕ)} {u : A → ℕ × ℕ}
    (h : Projection u) (hl : Projection l) :
    Circuit fun a => u a ∈ l a := by
  have test : Circuit (fun z : A × (ℕ × ℕ) => z.2 = u z.1) := by
    simp only [Prod.ext_iff]
    exact (Circuit.eqNat Projection.item.left h.outer.left).both
      (Circuit.eqNat Projection.item.right h.outer.right)
  simpa using Circuit.someIn (p := fun a b => b = u a) hl test

private def Circuit.links {l : A → List (ℕ × ℕ)} {u v : A → ℕ} (hl : Projection l)
    (hu : Projection u) (hv : Projection v) : Circuit fun a => related (l a) (u a) (v a) :=
  (Circuit.eqNat hu hv).neg.both
    ((Circuit.edge (hu.pair hv) hl).either (Circuit.edge (hv.pair hu) hl))

private def Circuit.graph {n : A → ℕ} {E : A → List (ℕ × ℕ)}
    (hn : Projection n) (hE : Projection E) :
    Circuit fun a => ok (n a) (n a) (E a) (E a) = true := by
  obtain ⟨_, hp, he⟩ := hn.pair (hE.pair hn)
  obtain ⟨_, ip, ie⟩ := hE
  refine ⟨_, (StreamScan.polyPair hp ip).comp isPolyTime_gcCheck, fun x a hx => ?_⟩
  simp only [Function.comp_apply, gcCheck, he x a hx, ie x a hx]

private def Circuit.cross {f g : A → ℕ × ℕ} (hf : Projection f) (hg : Projection g) :
    Circuit fun a => meet (f a) (g a) :=
  ((Circuit.eqNat hf.left hg.left).either (Circuit.eqNat hf.left hg.right)).either
    ((Circuit.eqNat hf.right hg.left).either (Circuit.eqNat hf.right hg.right))

private def Circuit.duplicate {f g : A → ℕ × ℕ} (hf : Projection f) (hg : Projection g) :
    Circuit fun a => same (f a) (g a) :=
  ((Circuit.eqNat hf.left hg.left).both (Circuit.eqNat hf.right hg.right)).either
    ((Circuit.eqNat hf.left hg.right).both (Circuit.eqNat hf.right hg.left))

private def Circuit.row {n k : A → ℕ} {E T : A → List (ℕ × ℕ)} {R : A → List Row} {r : A → Row}
    (hn : Projection n) (hk : Projection k) (hE : Projection E) (hT : Projection T)
    (hR : Projection R) (hr : Projection r) :
    Circuit fun a => rowOK (n a) (k a) (E a) (T a) (R a) (r a) := by
  have hs : Projection (fun z : A × Row => z.2) := Projection.item
  have hu := hr.left
  let zero : Projection (fun _ : A => (0 : ℕ)) := ⟨_, polyConst [], fun _ _ _ => rfl⟩
  let three : Projection (fun _ : A => (3 : ℕ)) :=
    ⟨_, polyConst (bitEncode (3 : ℕ)), fun _ _ _ => bitDecode_bitEncode _⟩
  have hroot := Circuit.eqNat hu zero
  have he := hr.right.right.left
  unfold rowOK
  refine (Circuit.lt hu hn).both ((Circuit.count hr.right.right.right.right hu).both
    ((hroot.either ?_).both ((hroot.either ?_).both ((Circuit.lt he.left hk).both
    ((Circuit.lt he.right hk).both ((Circuit.eqNat he.left he.right).neg.both
    ((Circuit.shorter three hr.right.right.right.left).neg.both ?_)))))))
  · apply Circuit.someIn hR
    exact Circuit.next hs.right.right.right.right hu.outer
  · apply Circuit.someIn hR
    exact (Circuit.lt hs.right.left hr.right.left.outer).both
      (Circuit.links hT.outer hu.outer hs.left)
  · apply Circuit.every hR
    refine ((Circuit.links hE.outer hu.outer hs.left).imp
      (Circuit.member hs.left hr.right.right.right.left.outer)).both ?_
    exact (Circuit.eqNat hu.outer hs.left).neg.imp
      ((Circuit.duplicate he.outer hs.right.right.left).neg.both
        ((Circuit.links hT.outer hu.outer hs.left).equiv
          (Circuit.cross he.outer hs.right.right.left)))

end Checks

private def certificateCircuit : Circuit fun z : Instance × Cert => accepts z.1 z.2 := by
  let i : Projection (fun z : Instance × Cert => z.1) :=
    ⟨firstFrame, polyFirstFrame, fun _ _ hx => (decode_pair_fields hx).1⟩
  have c : Projection (fun z : Instance × Cert => z.2) := Projection.item
  have n := i.left
  have E := i.right.left
  have K := i.right.right
  have T := c.left
  have R := c.right.right
  let zero : Projection (fun _ : Instance × Cert => (0 : ℕ)) :=
    ⟨_, polyConst [], fun _ _ _ => rfl⟩
  unfold accepts
  refine (Circuit.graph n E).both ((Circuit.graph n T).both (Circuit.both ?_
    ((Circuit.lt zero K).both (((Circuit.shorter K T).either (Circuit.count T K)).both
      (Circuit.both ?_ ?_)))))
  · apply Circuit.every T
    exact Circuit.edge Projection.item E.outer
  · apply Circuit.someIn R
    exact Circuit.next Projection.item.right.right.right.right n.outer
  · apply Circuit.every R
    exact Circuit.row n.outer c.right.left.outer E.outer T.outer R.outer Projection.item

/-! ### Verifier on bit strings -/

private def runCertificate (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    certificateCircuit.run (delimit q.1 ++ q.2)

private theorem runCertificate_iff (x y : Bits) :
    runCertificate (x, y) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode y = some c ∧ accepts i c := by
  cases hx : bitDecode (α := Instance) x with
  | none => simp [runCertificate, hx]
  | some i =>
    cases hy : bitDecode (α := Cert) y with
    | none => simp [runCertificate, hy]
    | some c =>
      have h := certificateCircuit.correct (delimit x ++ y) (i, c)
        (by rw [bitDecode_prod_eq]; simp [undelimit_delimit, hx, hy])
      simpa [runCertificate, hx, hy] using h

private theorem polynomial_verify : IsPolyTime runCertificate := by
  have nat := polyDecodable_nat
  have ns := polyDecodable_list nat
  have pair := polyDecodable_prod nat nat
  have edges := polyDecodable_list pair
  have inst : PolyDecodable Instance := polyDecodable_prod nat (polyDecodable_prod edges nat)
  have row : PolyDecodable Row := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod pair (polyDecodable_prod ns ns)))
  have cert : PolyDecodable Cert := polyDecodable_prod edges (polyDecodable_prod nat
    (polyDecodable_list row))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have left := polyFirstFrame.comp unframe
  have right := polyAfterFrame.comp unframe
  have raw := combine Bool.and (combine Bool.and (inst _ left) (cert _ right))
    ((polyPack left right).comp certificateCircuit.poly)
  refine polyFromRaw raw ?_
  rintro ⟨x, y⟩
  have enc : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, runCertificate]

/-- **CONNECTED EDGE-SUBGRAPH belongs to NP on graphs of maximum degree 3.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem connectedEdgeSubgraphMaxDegreeThree_mem_NP :
    connectedEdgeSubgraphMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 2, runCertificate, polynomial_verify,
    fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [connectedEdgeSubgraphMaxDegreeThreeDec, hx, runCertificate_iff]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [connectedEdgeSubgraphMaxDegreeThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := accepted_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen,
        (runCertificate_iff ..).mpr ⟨_, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨i, ⟨T, k, R⟩, hi, -, ha⟩ := (runCertificate_iff ..).mp hv
      rw [hx] at hi
      cases hi
      exact accepted_sound ha

end MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree
