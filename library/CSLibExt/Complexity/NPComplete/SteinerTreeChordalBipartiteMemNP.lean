/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ChocoBananaMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.ProdSigma

/-!
# Steiner tree in chordal bipartite graphs belongs to NP

For every three-edge walk `a b c d` whose ends are not adjacent, keep only edges between
vertices that can lie on a chordless return path: among the neighbours of `b` only `a` is
allowed, and among the neighbours of `c` only `d`. In a bipartite graph a shortest remaining
return path would close a chordless cycle of length at least six. Conversely any such cycle
supplies a return path. We certify disconnection by cuts, using only edge endpoints, not a
list of all vertices up to the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

open SimpleGraph SimpleGraph.Walk
open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

section Cycles

variable {V : Type*} {G : SimpleGraph V} {a b c d : V}

private def triple (R : V → V → Prop) (a b c d : V) : Prop :=
  R a b ∧ R b c ∧ R c d ∧ ¬R d a

private def allowed (R : V → V → Prop) (a b c d x : V) : Prop :=
  (R b x → x = a) ∧ (R c x → x = d)

private def remaining (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ allowed G.Adj a b c d x ∧ allowed G.Adj a b c d y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

-- A subwalk between adjacent vertices of a shortest walk has length one.
private theorem shortest_chordless {p : G.Walk a b} (hp : p.length = G.dist a b) :
    p.IsChordless := by
  have segment {x y : V} (h : G.Adj x y) {q : G.Walk x y} (hq : q.IsSubwalk p) :
      s(x, y) ∈ p.edges := by
    have hl := (length_eq_dist_of_subwalk hp hq).trans (dist_eq_one_iff_adj.mpr h)
    apply hq.edges_subset
    rw [eq_of_length_le_one hl.le (show h.toWalk.length ≤ 1 by simp)]
    simp
  apply isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy h
  obtain ⟨l, r, he⟩ := mem_support_iff_exists_append.mp hx
  rw [he, mem_support_append_iff] at hy
  rcases hy with hy | hy
  · obtain ⟨_, q, hq⟩ := mem_support_iff_exists_append.mp hy
    rw [Sym2.eq_swap]
    exact segment h.symm ((isSubwalk_of_append_right hq).trans (isSubwalk_of_append_left he))
  · obtain ⟨q, _, hq⟩ := mem_support_iff_exists_append.mp hy
    exact segment h ((isSubwalk_of_append_left hq).trans (isSubwalk_of_append_right he))

private theorem no_return (hg : IsChordalBipartite G) (ht : triple G.Adj a b c d) :
    ¬(remaining G a b c d).Reachable d a := by
  intro hr
  obtain ⟨hab, hbc, hcd, hda⟩ := ht
  obtain ⟨q, hq, hm⟩ := hr.exists_path_of_dist
  have le : remaining G a b c d ≤ G := fun _ _ h => h.1
  let p := q.mapLe le
  let w := cons hab (cons hbc (cons hcd p))
  have hl : 6 ≤ w.length := by
    obtain ⟨m, he⟩ := isBipartite_iff_forall_walk_even_length.mp hg.1 a w
    have hn : p.length ≠ 1 := fun h => hda (adj_of_length_eq_one h)
    simp only [w, length_cons] at he ⊢
    omega
  have clean : ∀ x ∈ p.support, allowed G.Adj a b c d x := by
    intro x hx
    rw [show p = q.mapLe le from rfl, support_mapLe_eq_support] at hx
    have hn : ¬q.Nil := by
      rw [← length_eq_zero_iff]
      simp only [w, p, length_cons, length_mapLe] at hl
      omega
    obtain ⟨e, he, hx⟩ := (mem_support_iff_exists_mem_edges_of_not_nil hn).mp hx
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv := q.adj_of_mem_edges he
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact huv.2.1
      · exact huv.2.2
  have hb : b ∉ p.support := fun h => hda (by rw [(clean b h).2 hbc.symm] at hab; exact hab.symm)
  have hc : c ∉ p.support := fun h => hda (by rw [(clean c h).1 hbc] at hcd; exact hcd.symm)
  have hw : w.IsCycle := by
    simp only [w, cons_isCycle_iff, cons_isPath_iff, support_cons, List.mem_cons, edges_cons]
    refine ⟨⟨⟨(isPath_mapLe le).mpr hq, hc⟩, not_or.mpr ⟨hbc.ne, hb⟩⟩, ?_⟩
    have ha := p.end_mem_support
    have hd := p.start_mem_support
    have hn : s(a, b) ∉ p.edges := fun hm => hb (p.snd_mem_support_of_mem_edges hm)
    grind [Sym2.eq_iff]
  obtain ⟨e, he⟩ := hg.2 a w hw hl
  have hp : p.IsChordless := by
    apply isChordless_iff_forall_mem_edges.mpr
    intro x y hx hy hxy
    have h : (remaining G a b c d).Adj x y := ⟨hxy, clean x hx, clean y hy⟩
    simp only [p, support_mapLe_eq_support, edges_mapLe_eq_edges] at hx hy ⊢
    exact (shortest_chordless hm).mem_edges hx hy h
  suffices w.IsChordless from this he
  apply isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy hxy
  have ha := p.end_mem_support
  have hd := p.start_mem_support
  simp only [w, support_cons, List.mem_cons, edges_cons] at hx hy ⊢
  have hsym := hxy.symm
  have hne := hxy.ne
  have caseB (z) (hz : z ∈ p.support) := (clean z hz).1
  have caseC (z) (hz : z ∈ p.support) := (clean z hz).2
  have both (hx : x ∈ p.support) (hy : y ∈ p.support) := hp.mem_edges hx hy hxy
  grind [Sym2.eq_iff]

private theorem of_no_return (hg : G.IsBipartite)
    (h : ∀ a b c d, triple G.Adj a b c d → ¬(remaining G a b c d).Reachable d a) :
    IsChordalBipartite G := by
  refine ⟨hg, ?_⟩
  intro a w hw hl
  by_contra! he
  have chordless : w.IsChordless := fun {e} => he e
  cases w with
  | nil => simp at hl
  | @cons _ b _ hab w =>
    cases w with
    | nil => simp at hl
    | @cons _ c _ hbc w =>
      cases w with
      | nil => simp at hl
      | @cons _ d _ hcd p =>
        simp only [cons_isCycle_iff, cons_isPath_iff, support_cons, List.mem_cons,
          not_or] at hw
        obtain ⟨⟨⟨hp, hc⟩, hbc', hb⟩, -⟩ := hw
        have hd := p.start_mem_support
        have ha := p.end_mem_support
        have edges := isChordless_iff_forall_mem_edges.mp chordless
        simp only [edges_cons, support_cons, List.mem_cons] at edges
        have hda : ¬ G.Adj d a := by
          intro hda
          have hm := edges (.inr (.inr (.inr hd))) (.inl rfl) hda
          have hm' : s(d, a) ∈ p.edges := by grind [Sym2.eq_iff]
          have := hp.length_eq_one_of_mem_edges hm'
          simp only [length_cons] at hl
          omega
        apply h a b c d ⟨hab, hbc, hcd, hda⟩
        have clean : ∀ x ∈ p.support, allowed G.Adj a b c d x := by
          intro x hx
          constructor
          · intro hbx
            have hm := edges (.inr (.inl rfl)) (.inr (.inr (.inr hx))) hbx
            have hn : s(b, x) ∉ p.edges := fun m => hb (p.fst_mem_support_of_mem_edges m)
            grind [Sym2.eq_iff]
          · intro hcx
            have hm := edges (.inr (.inr (.inl rfl))) (.inr (.inr (.inr hx))) hcx
            have hn : s(c, x) ∉ p.edges := fun m => hc (p.fst_mem_support_of_mem_edges m)
            grind [Sym2.eq_iff]
        exact ⟨p.transfer _ (by
          intro e he
          induction e using Sym2.inductionOn with
          | _ x y => exact ⟨p.adj_of_mem_edges he, clean x (p.fst_mem_support_of_mem_edges he),
              clean y (p.snd_mem_support_of_mem_edges he)⟩)⟩

end Cycles

/-! ### A list of cuts on the active vertices -/

private abbrev Edges := List SteinerTree.Edge
private abbrev Cert := ℕ × List ℕ × List ℕ × List (List ℕ)

private def linked (E : Edges) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ e ∈ E, SteinerTree.joins x y e

private theorem linked_iff {i : SteinerTreeInstance} {x y : Fin i.1} :
    linked i.2.1 x y ↔ (SteinerTree.Graph i i.2.1).Adj x y := by
  rw [SteinerTree.adj_iff, linked, ne_eq, ne_eq, Fin.ext_iff]

private def separates (E : Edges) (L : List ℕ) (a b c d : ℕ) (S : List ℕ) : Prop :=
  d ∈ S ∧ a ∉ S ∧ ∀ x ∈ L, ∀ y ∈ L, linked E x y →
    allowed (linked E) a b c d x → allowed (linked E) a b c d y → (x ∈ S ↔ y ∈ S)

-- The first field supplies the predecessor of the vertex budget. No quantifier ranges
-- over all vertices: the list L only has to cover the two ends of each edge.
private def valid (i : SteinerTreeInstance) (q : Cert) : Prop :=
  0 < i.1 ∧ q.1 + 1 = i.2.2.2 ∧
  (∀ e ∈ i.2.1, e.2.2 = 1 ∧ e.1 ∈ q.2.1 ∧ e.2.1 ∈ q.2.1) ∧
  (∀ x ∈ q.2.1, ∀ y ∈ q.2.1, linked i.2.1 x y → ¬(x ∈ q.2.2.1 ↔ y ∈ q.2.2.1)) ∧
  ∀ a ∈ q.2.1, ∀ b ∈ q.2.1, ∀ c ∈ q.2.1, ∀ d ∈ q.2.1,
    triple (linked i.2.1) a b c d → ∃ S ∈ q.2.2.2, separates i.2.1 q.2.1 a b c d S

private theorem valid_sound {i : SteinerTreeInstance} {q : Cert} (hv : valid i q)
    (hi : SteinerTree.WellFormed i) : WellFormed i := by
  obtain ⟨k, L, C, cuts⟩ := q
  obtain ⟨hn, hk, he, hc, hs⟩ := hv
  let G := SteinerTree.Graph i i.2.1
  have cover {x y : Fin i.1} (h : G.Adj x y) : x.val ∈ L := by
    obtain ⟨-, e, hem, hxy⟩ := linked_iff.mpr h
    rcases hxy with ⟨hx, -⟩ | ⟨-, hx⟩
    · exact hx ▸ (he e hem).2.1
    · exact hx ▸ (he e hem).2.2
  have hb : G.IsBipartite := by
    refine ⟨Coloring.mk (fun x => if x.val ∈ C then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    have h := hc _ (cover hxy) _ (cover hxy.symm) (linked_iff.mpr hxy)
    split_ifs <;> first | decide | exact (h (by tauto)).elim
  refine ⟨hi, fun e h => (he e h).1, of_no_return hb ?_, hn, by omega⟩
  intro a b c d ht hr
  obtain ⟨hab, hbc, hcd, hda⟩ := ht
  obtain ⟨S, -, hd, ha, hS⟩ := hs _ (cover hab) _ (cover hbc) _ (cover hcd) _ (cover hcd.symm)
    ⟨linked_iff.mpr hab, linked_iff.mpr hbc, linked_iff.mpr hcd, mt linked_iff.mp hda⟩
  have step {x y} (h : (remaining G a b c d).Adj x y) : x.val ∈ S ↔ y.val ∈ S := by
    apply hS _ (cover h.1) _ (cover h.1.symm) (linked_iff.mpr h.1)
    · simpa only [allowed, linked_iff, ← Fin.ext_iff] using h.2.1
    · simpa only [allowed, linked_iff, ← Fin.ext_iff] using h.2.2
  have keep {x y} (p : (remaining G a b c d).Walk x y) : x.val ∈ S ↔ y.val ∈ S := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  exact ha ((keep hr.some).mp hd)

private noncomputable def side {n : ℕ} (U : List (Fin n))
    (P : Fin n → Prop) : List ℕ := by
  classical
  exact (U.filter (fun x => decide (P x))).map Fin.val

private theorem side_mem {n : ℕ} {U : List (Fin n)} {x : Fin n}
    (hx : x ∈ U) (P : Fin n → Prop) : x.val ∈ side U P ↔ P x := by
  simp [side, ← Fin.ext_iff, hx]

private noncomputable def cert (i : SteinerTreeInstance) (U : List (Fin i.1))
    (f : Fin i.1 → Fin 2) : Cert :=
  let pairs := U ×ˢ U
  (i.2.2.2 - 1, U.map Fin.val, side U (fun x => f x = 0),
    (pairs ×ˢ pairs).map fun t =>
      side U ((remaining (SteinerTree.Graph i i.2.1) t.1.1 t.1.2 t.2.1 t.2.2).Reachable t.2.2))

private theorem valid_cert {i : SteinerTreeInstance} (hw : WellFormed i) (U : List (Fin i.1))
    (hu : ∀ e ∈ i.2.1, e.1 ∈ U.map Fin.val ∧ e.2.1 ∈ U.map Fin.val)
    (f : (SteinerTree.Graph i i.2.1).Coloring (Fin 2)) : valid i (cert i U f) := by
  obtain ⟨-, he, hg, hn, hk⟩ := hw
  simp only [valid, cert, List.forall_mem_map]
  refine ⟨hn, by omega, fun e h => ⟨he e h, hu e h⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [side_mem hx, side_mem hy]
    have h := f.valid (linked_iff.mp hxy)
    omega
  intro a ha b hb c hc d hd ht
  let H := remaining (SteinerTree.Graph i i.2.1) a b c d
  have h : ¬H.Reachable d a := no_return hg (by simpa only [triple, linked_iff] using ht)
  refine ⟨side U (H.Reachable d), List.mem_map.mpr ⟨((a, b), (c, d)),
    by simp [ha, hb, hc, hd], rfl⟩, (side_mem hd _).mpr .rfl, mt (side_mem ha _).mp h, ?_⟩
  simp only [List.forall_mem_map, allowed, linked_iff, ← Fin.ext_iff]
  intro x hx y hy hxy px py
  have e : H.Adj x y := ⟨hxy, px, py⟩
  rw [side_mem hx, side_mem hy]
  exact ⟨fun h => h.trans e.reachable, fun h => h.trans e.symm.reachable⟩

/-! ### Polynomial-time checks on decoded frames -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ChocoBanana (Bits Reads Checks boundVar literal)

section Checks

variable {Γ : Type} {D : Γ → Bits → Prop} {E : Γ → Edges} {L S : Γ → List ℕ}
  {a b c d x y : Γ → ℕ}

private theorem checkLinked (h : Reads D E) (u : Reads D x) (v : Reads D y) :
    Checks D (fun g => linked (E g) (x g) (y g)) := by
  unfold linked
  refine (u.eq v).not.and ?_
  apply Checks.ex h
  exact ((boundVar.fst.eq u.up).and (boundVar.snd.fst.eq v.up)).or
    ((boundVar.fst.eq v.up).and (boundVar.snd.fst.eq u.up))

private theorem checkAllowed (h : Reads D E) (ha : Reads D a) (hb : Reads D b)
    (hc : Reads D c) (hd : Reads D d) (hx : Reads D x) :
    Checks D (fun g => allowed (linked (E g)) (a g) (b g) (c g) (d g) (x g)) :=
  ((checkLinked h hb hx).imp (hx.eq ha)).and ((checkLinked h hc hx).imp (hx.eq hd))

private theorem checkCut (h : Reads D E) (hl : Reads D L) (ha : Reads D a)
    (hb : Reads D b) (hc : Reads D c) (hd : Reads D d) (hs : Reads D S) :
    Checks D (fun g => separates (E g) (L g) (a g) (b g) (c g) (d g) (S g)) := by
  unfold separates
  refine (hd.mem hs).and ((ha.mem hs).not.and ?_)
  apply Checks.all hl
  apply Checks.all hl.up
  refine (checkLinked h.up.up boundVar.up boundVar).imp ?_
  refine (checkAllowed h.up.up ha.up.up hb.up.up hc.up.up hd.up.up boundVar.up).imp ?_
  refine (checkAllowed h.up.up ha.up.up hb.up.up hc.up.up hd.up.up boundVar).imp ?_
  exact (boundVar.up.mem hs.up.up).iff (boundVar.mem hs.up.up)

private theorem checkTriples (h : Reads D E) (hl : Reads D L) {T : Γ → List (List ℕ)}
    (ht : Reads D T) (ha : Reads D a) (hb : Reads D b) (hc : Reads D c) (hd : Reads D d) :
    Checks D (fun g => triple (linked (E g)) (a g) (b g) (c g) (d g) →
      ∃ S ∈ T g, separates (E g) (L g) (a g) (b g) (c g) (d g) S) := by
  refine Checks.imp ?_ ?_
  · exact (checkLinked h ha hb).and ((checkLinked h hb hc).and
      ((checkLinked h hc hd).and (checkLinked h hd ha).not))
  apply Checks.ex ht
  exact checkCut h.up hl.up ha.up hb.up hc.up hd.up boundVar

private theorem checkValid {i : Γ → SteinerTreeInstance} {q : Γ → Cert}
    (hi : Reads D i) (hq : Reads D q) : Checks D (fun g => valid (i g) (q g)) := by
  have hl := hq.snd.fst
  have he := hi.snd.fst
  have hc := hq.snd.snd.fst
  unfold valid
  refine ((literal 0).lt hi.fst).and ((hq.fst.next hi.snd.snd.snd).and
    (Checks.and ?_ (Checks.and ?_ ?_)))
  · apply Checks.all he
    exact (boundVar.snd.snd.eq (literal 1)).and
      ((boundVar.fst.mem hl.up).and (boundVar.snd.fst.mem hl.up))
  · apply Checks.all hl
    apply Checks.all hl.up
    exact (checkLinked he.up.up boundVar.up boundVar).imp
      ((boundVar.up.mem hc.up.up).iff (boundVar.mem hc.up.up)).not
  apply Checks.all hl
  apply Checks.all hl.up
  apply Checks.all hl.up.up
  apply Checks.all hl.up.up.up
  exact checkTriples he.up.up.up.up hl.up.up.up.up hq.snd.snd.snd.up.up.up.up
    boundVar.up.up.up boundVar.up.up boundVar.up boundVar

end Checks

/-! ### Size of the additional certificate -/

open MaximumLeafSpanningTree (length_encode_list_le)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)

private theorem cert_size {i : SteinerTreeInstance} {N : ℕ} (hn : i.1.size ≤ N + 1)
    (hk : i.2.2.2.size ≤ N + 1) {U : List (Fin i.1)} (hu : U.length ≤ 2 * N)
    (f : Fin i.1 → Fin 2) : (bitEncode (cert i U f)).length ≤ 300 * (N + 1) ^ 6 := by
  let B := 2 * N * (2 * (N + 1) + 1)
  have bound (L : List (Fin i.1)) (hl : L.length ≤ 2 * N) :
      (bitEncode (L.map Fin.val)).length ≤ B := by
    refine (length_encode_list_le _ (B := N + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hl))
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size y.isLt.le).trans hn
  have hs (P : Fin i.1 → Prop) : (bitEncode (side U P)).length ≤ B :=
    bound _ ((List.length_filter_le ..).trans hu)
  let t := cert i U f
  have ht : (bitEncode t.2.2.2).length ≤ (2 * N) ^ 4 * (2 * B + 1) := by
    refine (length_encode_list_le _ (B := B) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro S hS
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hS
      exact hs _
    · simp only [t, cert, List.length_map, List.length_product]
      rw [show (2 * N) ^ 4 = 2 * N * (2 * N) * (2 * N * (2 * N)) by ring]
      gcongr
  have hk' : (bitEncode t.1).length ≤ N + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hk
  have hl : (bitEncode t.2.1).length ≤ B := bound U hu
  have hc : (bitEncode t.2.2.1).length ≤ B := hs _
  change (delimit (bitEncode t.1) ++ (delimit (bitEncode t.2.1) ++
    (delimit (bitEncode t.2.2.1) ++ bitEncode t.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit]
  unfold B at ht hl hc
  ring_nf at ht hl hc ⊢
  omega

private theorem short {x : Bits} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) :
    ∃ q : Cert, valid i q ∧ (bitEncode q).length ≤ 300 * (x.length + 1) ^ 6 := by
  have hsize : i.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 ∧
      i.2.1.length ≤ x.length := by
    obtain ⟨n, es, rs, k⟩ := i
    obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
    obtain ⟨c, d, rfl, hc, hd⟩ := decoded_pair_parts hb
    obtain ⟨e, f, rfl, _, hf⟩ := decoded_pair_parts hd
    have hn := size_decodeNat_le a
    have hk := size_decodeNat_le f
    rw [Option.some.inj ha] at hn
    rw [Option.some.inj hf] at hk
    have := decoded_list_length_le hc
    simp only [List.length_append, length_delimit]
    omega
  let U : List (Fin i.1) :=
    i.2.1.attach.map (fun e => ⟨e.val.1, (hw.1.2.1 e.val e.property).1⟩) ++
    i.2.1.attach.map (fun e => ⟨e.val.2.1, (hw.1.2.1 e.val e.property).2.1⟩)
  have hu : U.length ≤ 2 * x.length := by
    simp only [U, List.length_append, List.length_map, List.length_attach]
    omega
  obtain ⟨f⟩ := hw.2.2.1.1
  refine ⟨cert i U f, valid_cert hw U ?_ f, cert_size hsize.1 hsize.2.1 hu f⟩
  intro e he
  simp only [U, List.map_append, List.map_map, List.mem_append]
  exact ⟨.inl (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach .., rfl⟩),
    .inr (List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach .., rfl⟩)⟩

/-! ### Combining the two verifiers on raw strings -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyLengthLe polySize)
open StreamScan (polyPair polyBlocks unframeBits unframeBits_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- Preserve the three input frames, even when they are noncanonical, and replace the budget.
private def parent (x c : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
    (delimit (firstFrame (afterFrame (afterFrame x))) ++ firstFrame c))

private theorem parent_spec {x c : Bits} {i : SteinerTreeInstance} {q : Cert}
    (hx : bitDecode x = some i) (hc : bitDecode c = some q) (hv : valid i q) :
    SteinerTree.steinerTreeDec (parent x c) = true ↔
      SteinerTree.WellFormed i ∧ SteinerTreeFeasible (toEdgeBudget i) := by
  classical
  have hd : bitDecode (parent x c) = some (toEdgeBudget i) := by
    obtain ⟨n, es, ts, k⟩ := i
    obtain ⟨l, L, C, cuts⟩ := q
    have hk : l + 1 = k := hv.2.1
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    obtain ⟨he, hr⟩ := decode_pair_fields hr
    obtain ⟨ht, -⟩ := decode_pair_fields hr
    have hl := (decode_pair_fields hc).1
    simp only [toEdgeBudget, parent, ← hk, Nat.add_sub_cancel]
    simp only [SteinerTreeInstance, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, ht, hl, Option.map_some]
  simp only [SteinerTree.steinerTreeDec, hd, decide_eq_true_eq]
  rfl

-- Explicitly enforce the parent verifier's own length bound. The outer certificate has
-- a larger allowance, and the NP theorem makes no promise outside the original bound.
private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (r : Bits → Bool)
    (z : Bits × Bits) : Bool :=
  let c := firstFrame z.2
  let w := afterFrame z.2
  let y := parent z.1 c
  (bitDecode (α := SteinerTreeInstance) z.1).isSome &&
    ((bitDecode (α := Cert) c).isSome && (r (delimit z.1 ++ c) &&
      (decide (w.length ≤ p.eval y.length) && V (y, w))))

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} {r : Bits → Bool}
    (hV : IsPolyTime V) (hr : IsPolyTime r) : IsPolyTime (verify p V r) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have z := polyAfterFrame.comp hu
  have c := z.comp polyFirstFrame
  have w := z.comp polyAfterFrame
  have f := polyFirstFrame
  have a := polyAfterFrame
  have y := polyPack (x.comp f) (polyPack ((x.comp a).comp f)
    (polyPack (((x.comp a).comp a).comp f) (c.comp f)))
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have E := polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))
  have hi : PolyDecodable SteinerTreeInstance :=
    polyDecodable_prod n (polyDecodable_prod E (polyDecodable_prod l n))
  have hc : PolyDecodable Cert := polyDecodable_prod n
    (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_list l)))
  have bound := (polyPair (y.comp (polySize p)) w).comp polyLengthLe
  have h := combine Bool.and (hi _ x) (combine Bool.and (hc _ c)
    (combine Bool.and ((polyPack x c).comp hr) (combine Bool.and bound ((polyPair y w).comp hV))))
  refine polyFromRaw h ?_
  rintro ⟨s, t⟩
  have he : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify, parent]
  rfl

private noncomputable def extra : Polynomial ℕ := Polynomial.C 300 * (Polynomial.X + 1) ^ 6

private noncomputable def total (p : Polynomial ℕ) :=
  Polynomial.C 2 * extra + 1 + p.comp (Polynomial.X + extra + Polynomial.C 3)

private theorem total_bound {x c w : Bits} {p : Polynomial ℕ}
    (hc : c.length ≤ 300 * (x.length + 1) ^ 6) (hw : w.length ≤ p.eval (parent x c).length) :
    (delimit c ++ w).length ≤ (total p).eval x.length := by
  have hl : (parent x c).length ≤ x.length + extra.eval x.length + 3 := by
    have := length_frames x
    have := length_frames (afterFrame x)
    have := length_frames (afterFrame (afterFrame x))
    have := length_frames c
    simp only [parent, List.length_append, length_delimit, extra, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    omega
  have hm := hw.trans (TM2Composition.eval_mono p hl)
  have hce : c.length ≤ extra.eval x.length := by simpa [extra] using hc
  simp only [total, List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
  omega

/-- **STEINER TREE IN CHORDAL BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem steinerTreeChordalBipartite_mem_NP :
    steinerTreeChordalBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  let D (g : SteinerTreeInstance × Cert) (s : Bits) :=
    bitDecode (firstFrame s) = some g.1 ∧ bitDecode (afterFrame s) = some g.2
  have hi : Reads D Prod.fst := ⟨_, polyFirstFrame, fun _ _ h => h.1⟩
  have hc : Reads D Prod.snd := ⟨_, polyAfterFrame, fun _ _ h => h.2⟩
  obtain ⟨r, hr, hcheck⟩ := checkValid hi hc
  obtain ⟨p, V, hV, hp⟩ := SteinerTree.steinerTree_mem_NP
  refine ⟨total p, verify p V r, polyVerify p hV hr, fun x => ?_⟩
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [steinerTreeChordalBipartiteDec, hx, verify]
  | some i =>
    simp only [steinerTreeChordalBipartiteDec, hx, decide_eq_true_eq]
    have spec {c : Bits} {q : Cert} (hd : bitDecode c = some q) :
        r (delimit x ++ c) = true ↔ valid i q :=
      hcheck (i, q) _ (by simp [D, hx, hd])
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, hv, hq⟩ := short hx hw
      have hd := bitDecode_bitEncode q
      obtain ⟨w, hl, ha⟩ := (hp _).mp ((parent_spec hx hd hv).mpr ⟨hw.1, hf⟩)
      refine ⟨delimit (bitEncode q) ++ w, total_bound hq hl, ?_⟩
      simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hd, Option.isSome_some,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(spec hd).mpr hv, hl, ha⟩
    · rintro ⟨z, -, hz⟩
      cases hd : bitDecode (α := Cert) (firstFrame z) with
      | none => simp [verify, hd] at hz
      | some q =>
        simp only [verify, hx, hd, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq] at hz
        have hv := (spec hd).mp hz.1
        obtain ⟨hi, hf⟩ := (parent_spec hx hd hv).mp ((hp _).mpr ⟨_, hz.2⟩)
        exact ⟨valid_sound hv hi, hf⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite
