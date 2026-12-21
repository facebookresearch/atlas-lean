/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedDiameterSpanningTreeDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BOUNDED DIAMETER SPANNING TREE belongs to NP

The certificate gives the unweighted input edges with an `n`-colouring certificate for the
GRAPH COLORING check, `n - 1` weighted tree edges with their suffix sums, and breadth-first
search records for every ordered pair of vertices. Each nontrivial record points along a tree
edge to a record of smaller distance. Thus every pair is connected by a walk of at most `D`
edges. Connectivity and the edge count force a tree; its unique paths are shortest paths.

The verifier only loops over supplied lists, never up to a binary-encoded bound. It checks
coverage of the distance table by closure under successors in each coordinate. On yes-instances
`n` is at most one more than the input edge count, so even this whole table is short.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (VRec gcInst length_encode_vrec_le length_encode_list_le)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)

private abbrev Edge := ℕ × ℕ × ℕ
-- The first field is the total weight of the suffix starting at this edge.
private abbrev Row := ℕ × Edge
private abbrev Inst := BoundedDiameterSpanningTreeInstance
private abbrev Pairs := List (ℕ × ℕ)
-- Input endpoints, colouring, tree edges with suffix sums, and distance records.
private abbrev Cert := Pairs × Pairs × List Row × List VRec

/-! ### From weighted lists to simple graphs -/

private def ends (e : Edge) := (e.1, e.2.1)
private def key (e : Edge) : Sym2 ℕ := s(e.1, e.2.1)
private def cost (i : Inst) (k : Sym2 ℕ) :=
  ((i.2.1.find? fun e => k = key e).map fun e => e.2.2).getD 0

private theorem ends_ok {i : Inst} (h : WellFormed i) {e : Edge} (he : e ∈ i.2.1) :
    e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ endpoints i :=
  h.1.2 (ends e) (List.mem_map_of_mem (f := ends) he)

private theorem keys_nodup {i : Inst} (h : WellFormed i) : (i.2.1.map key).Nodup := by
  have hd : (i.2.1.map ends).Nodup := h.1.1
  refine (List.Nodup.of_map ends hd).map_on fun e he f hf hef => ?_
  rcases Sym2.eq_iff.mp hef with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact List.inj_on_of_nodup_map hd he hf (Prod.ext ha hb)
  · exact ((ends_ok h he).2.2.2 (List.mem_map.mpr ⟨f, hf, Prod.ext hb.symm ha.symm⟩)).elim

private theorem cost_key {i : Inst} (h : WellFormed i) {e : Edge} (he : e ∈ i.2.1) :
    cost i (key e) = e.2.2 := by
  have hs : (i.2.1.find? fun f => key e = key f).isSome := by
    rw [List.find?_isSome]
    exact ⟨e, he, by simp⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  have hfe := List.inj_on_of_nodup_map (keys_nodup h) he (List.mem_of_find?_eq_some hf)
    (by simpa using List.find?_some hf)
  unfold cost
  rw [hf, hfe]
  rfl

private theorem adj_keys {i : Inst} (h : WellFormed i) {L : List Edge} (hs : L ⊆ i.2.1)
    (a b : Fin i.1) : (edgeGraph i.1 (L.map ends)).Adj a b ↔ s(a.val, b.val) ∈ L.map key := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_map, ends, Prod.mk.injEq, key,
    Sym2.eq_iff]
  constructor
  · rintro ⟨-, (⟨e, he, ha, hb⟩ | ⟨e, he, hb, ha⟩)⟩
    · exact ⟨e, he, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨e, he, Or.inr ⟨hb, ha⟩⟩
  · rintro ⟨e, he, heq⟩
    have hn := (ends_ok h (hs he)).2.2.1
    rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨fun hab => hn (ha.trans ((congrArg Fin.val hab).trans hb.symm)),
        Or.inl ⟨e, he, ha, hb⟩⟩
    · exact ⟨fun hab => hn (hb.trans ((congrArg Fin.val hab.symm).trans ha.symm)),
        Or.inr ⟨e, he, hb, ha⟩⟩

open Classical in
private noncomputable def keys {n : ℕ} (G : SimpleGraph (Fin n)) :=
  G.edgeFinset.image (Sym2.map Fin.val)

private theorem mem_keys {n : ℕ} {G : SimpleGraph (Fin n)} (a b : Fin n) :
    s(a.val, b.val) ∈ keys G ↔ G.Adj a b := by
  classical
  change Sym2.map Fin.val s(a, b) ∈ G.edgeFinset.image (Sym2.map Fin.val) ↔ _
  simp only [Finset.mem_image, (Sym2.map.injective Fin.val_injective).eq_iff]
  simp

open Classical in
private theorem card_keys {n : ℕ} (G : SimpleGraph (Fin n)) : (keys G).card = G.edgeFinset.card :=
  Finset.card_image_of_injective _ (Sym2.map.injective Fin.val_injective)

open Classical in
private theorem total_eq {i : Inst} (h : WellFormed i) {L : List Edge} (hs : L ⊆ i.2.1)
    (hd : (L.map key).Nodup) {G : SimpleGraph (Fin i.1)} (hk : keys G = (L.map key).toFinset) :
    ∑ e ∈ G.edgeFinset, weight i e = (L.map fun e => e.2.2).sum := by
  calc
    _ = ∑ k ∈ keys G, cost i k := by
      rw [keys, Finset.sum_image (Sym2.map.injective Fin.val_injective).injOn]
      rfl
    _ = _ := by
      rw [hk, List.sum_toFinset _ hd, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun _ he => cost_key h (hs he))

private theorem keys_graph {i : Inst} (h : WellFormed i) {L : List Edge} (hs : L ⊆ i.2.1) :
    keys (edgeGraph i.1 (L.map ends)) = (L.map key).toFinset := by
  classical
  ext k
  rw [List.mem_toFinset]
  constructor
  · intro hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    induction e using Sym2.ind with
    | _ a b => exact (adj_keys h hs a b).mp (by simpa using he)
  · intro hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain ⟨ha, hb, -⟩ := ends_ok h (hs he)
    let a : Fin i.1 := ⟨e.1, ha⟩
    let b : Fin i.1 := ⟨e.2.1, hb⟩
    exact (mem_keys a b).mpr ((adj_keys h hs a b).mpr (List.mem_map_of_mem he))

private theorem select_tree {i : Inst} (h : WellFormed i) {G : SimpleGraph (Fin i.1)}
    (hle : G ≤ Graph i) : ∃ L : List Edge, L.Sublist i.2.1 ∧ keys G = (L.map key).toFinset ∧
      edgeGraph i.1 (L.map ends) = G := by
  classical
  let L := i.2.1.filter fun e => key e ∈ keys G
  have hs : L.Sublist i.2.1 := List.filter_sublist
  have heq : edgeGraph i.1 (L.map ends) = G := by
    ext a b
    rw [adj_keys h hs.subset]
    constructor
    · intro hk
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hk
      exact (mem_keys a b).mp (heq ▸ of_decide_eq_true (List.mem_filter.mp he).2)
    · intro hab
      obtain ⟨e, he, heq⟩ := List.mem_map.mp ((adj_keys h (List.Subset.refl _) a b).mp (hle hab))
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true
        (heq.symm ▸ (mem_keys a b).mpr hab)⟩, heq⟩
  exact ⟨L, hs, heq ▸ keys_graph h hs.subset, heq⟩

/-! ### A distance table with locally checkable parent steps -/

-- A record `(a,b,d,p)` claims a walk from `a` to `b` of length at most `d`, via `p`.
private def step (r : VRec) (t : Row) : Bool :=
  (decide (t.2.1 = r.2.1) && decide (t.2.2.1 = r.2.2.2)) ||
    (decide (t.2.1 = r.2.2.2) && decide (t.2.2.1 = r.2.1))

private def rowOk (n D : ℕ) (T : List Row) (R : List VRec) (r : VRec) : Bool :=
  decide (r.2.2.1 ≤ D) && decide (r.2.2.2 < n) &&
    (decide (r.1 + 1 = n) || R.any fun s => decide (r.1 + 1 = s.1) && decide (r.2.1 = s.2.1)) &&
    (decide (r.2.1 + 1 = n) || R.any fun s => decide (r.1 = s.1) && decide (r.2.1 + 1 = s.2.1)) &&
    (decide (r.1 = r.2.1) || (T.any (step r) && R.any fun s =>
      decide (r.1 = s.1) && decide (r.2.2.2 = s.2.1) && decide (s.2.2.1 < r.2.2.1)))

private def tableOk (n D : ℕ) (T : List Row) (R : List VRec) : Bool :=
  (R.any fun r => decide (r.1 = 0) && decide (r.2.1 = 0)) && R.all (rowOk n D T R)

private def tree (n : ℕ) (T : List Row) := edgeGraph n ((T.map Prod.snd).map ends)

private theorem step_iff {n : ℕ} {T : List Row} {a d : ℕ} {b p : Fin n} :
    T.any (step (a, b.val, d, p.val)) = true ↔
      (b.val, p.val) ∈ (T.map Prod.snd).map ends ∨
      (p.val, b.val) ∈ (T.map Prod.snd).map ends := by
  simp only [List.any_eq_true, step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.map_map, List.mem_map, Function.comp_apply, ends, Prod.mk.injEq]
  grind

private theorem table_sound {n D : ℕ} {T : List Row} {R : List VRec}
    (h : tableOk n D T R = true) :
    ∀ a b : Fin n, ∃ w : (tree n T).Walk a b, w.length ≤ D := by
  simp only [tableOk, rowOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, b, d, p⟩, hr, ha, hb⟩, hall⟩ := h
  dsimp only at ha hb
  subst a b
  have first : ∀ a : ℕ, a < n → ∃ d p, (a, 0, d, p) ∈ R := by
    intro a ha
    induction a with
    | zero => exact ⟨_, _, hr⟩
    | succ a ih =>
      obtain ⟨d, p, hp⟩ := ih (by omega)
      rcases (hall _ hp).1.1.2 with h | ⟨⟨x, y, d', p'⟩, hs, hx, hy⟩
      · exact (ha.ne h).elim
      · dsimp only at hx hy
        subst x y
        exact ⟨_, _, hs⟩
  have cover (a : Fin n) : ∀ b : ℕ, b < n → ∃ d p, (a.val, b, d, p) ∈ R := by
    intro b hb
    induction b with
    | zero => exact first a a.isLt
    | succ b ih =>
      obtain ⟨d, p, hp⟩ := ih (by omega)
      rcases (hall _ hp).1.2 with h | ⟨⟨x, y, d', p'⟩, hs, hx, hy⟩
      · exact (hb.ne h).elim
      · dsimp only at hx hy
        subst x y
        exact ⟨_, _, hs⟩
  intro a b
  have walk : ∀ d, ∀ (b : Fin n) p, (a.val, b.val, d, p) ∈ R →
      ∃ w : (tree n T).Walk a b, w.length ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro b p hr
      by_cases hab : a = b
      · subst b
        exact ⟨.nil, Nat.zero_le _⟩
      have hp : p < n := (hall _ hr).1.1.1.2
      obtain ⟨hedge, ⟨x, y, d', p'⟩, hs, ⟨hx, hy⟩, hd⟩ :=
        (hall _ hr).2.resolve_left (fun h => hab (Fin.ext h))
      dsimp only at hx hy hd
      subst x y
      let v : Fin n := ⟨p, hp⟩
      obtain ⟨w, hw⟩ := ih d' hd v p' hs
      by_cases hv : b = v
      · rw [hv]
        exact ⟨w, hw.trans hd.le⟩
      have hadj : (tree n T).Adj b v := by
        rw [tree, edgeGraph, SimpleGraph.fromRel_adj]
        exact ⟨hv, (step_iff (a := a.val) (d := d) (b := b) (p := v)).mp
          (List.any_eq_true.mpr hedge)⟩
      exact ⟨w.concat hadj.symm, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  obtain ⟨d, p, hr⟩ := cover a b b.isLt
  obtain ⟨w, hw⟩ := walk d b p hr
  exact ⟨w, hw.trans (hall _ hr).1.1.1.1⟩

private theorem table_complete {n D : ℕ} {T : List Row} (hn : 0 < n) (hD : D ≤ n)
    (hc : (tree n T).Connected) (hd : ∀ a b, (tree n T).dist a b ≤ D) :
    ∃ R : List VRec, tableOk n D T R = true ∧ R.length = n * n ∧
      ∀ r ∈ R, (bitEncode r).length ≤ 7 * (n + 1) + 3 := by
  classical
  let G := tree n T
  have par : ∀ a b : Fin n, ∃ p : Fin n, a = b ∨ G.Adj b p ∧ G.dist a p < G.dist a b := by
    intro a b
    by_cases h : b = a
    · exact ⟨b, Or.inl h.symm⟩
    obtain ⟨p, hp, he⟩ := SimpleGraph.exists_parent hc h
    exact ⟨p, Or.inr ⟨hp, he ▸ Nat.lt_succ_self _⟩⟩
  choose parent hparent using par
  let recOf : Fin n × Fin n → VRec := fun (a, b) => (a, b, G.dist a b, parent a b)
  let R := Finset.univ.toList.map recOf
  have mem (a b : Fin n) : recOf (a, b) ∈ R := List.mem_map.mpr ⟨(a, b), by simp, rfl⟩
  refine ⟨R, ?_, by simp [R], ?_⟩
  · rw [tableOk, Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
    refine ⟨⟨_, mem ⟨0, hn⟩ ⟨0, hn⟩, by simp [recOf]⟩, fun r hr => ?_⟩
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    simp only [rowOk, recOf, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨⟨⟨hd a b, (parent a b).isLt⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : a.val + 1 = n
      · exact Or.inl h
      exact Or.inr ⟨_, mem ⟨a.val + 1, by omega⟩ b, rfl, rfl⟩
    · by_cases h : b.val + 1 = n
      · exact Or.inl h
      exact Or.inr ⟨_, mem a ⟨b.val + 1, by omega⟩, rfl, rfl⟩
    · rcases hparent a b with he | ⟨hadj, hlt⟩
      · exact Or.inl (congrArg Fin.val he)
      refine Or.inr ⟨?_, _, mem a (parent a b), ⟨rfl, rfl⟩, hlt⟩
      simp only [G, tree, edgeGraph, SimpleGraph.fromRel_adj] at hadj
      exact List.any_eq_true.mp ((step_iff (a := a.val) (d := G.dist a b)
        (b := b) (p := parent a b)).mpr hadj.2)
  · intro r hr
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hr
    exact length_encode_vrec_le _ (Nat.lt_succ_of_lt a.isLt) (Nat.lt_succ_of_lt b.isLt)
      (Nat.lt_succ_of_le ((hd a b).trans hD)) (Nat.lt_succ_of_lt (parent a b).isLt)

/-! ### Suffix sums and the decoded check -/

private def zeroRow : Row := (0, 0, 0, 0)

private def link (t u : Row) : Bool := decide (t.2.2.2 + u.1 = t.1)

private def together {α β : Type} (f : α → β → Bool) (l : List α) (m : List β) : Bool :=
  decide (l.length = m.length) && (l.zip m).all fun p => f p.1 p.2

private theorem together_iff {α β : Type} {f : α → β → Bool} {l : List α} {m : List β} :
    together f l m = true ↔ List.Forall₂ (fun a b => f a b = true) l m := by
  simp [together, List.forall₂_iff_zip]

private def sumsOk (T : List Row) := together link T (T ++ [zeroRow]).tail

private def total (T : List Row) := (T.map fun t => t.2.2.2).sum

private theorem sums_cons {t : Row} {T : List Row} : sumsOk (t :: T) = true ↔
    t.2.2.2 + (T.headD zeroRow).1 = t.1 ∧ sumsOk T = true := by
  simp only [sumsOk, together_iff, List.cons_append, List.tail_cons]
  cases T <;> simp [link, List.headD]

private theorem sums_total {T : List Row} (h : sumsOk T = true) :
    total T = (T.headD zeroRow).1 := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    obtain ⟨he, hs⟩ := sums_cons.mp h
    change t.2.2.2 + total T = t.1
    rw [ih hs, he]

private theorem make_sums (L : List Edge) : ∃ T : List Row, T.map Prod.snd = L ∧
    sumsOk T = true ∧ ∀ t ∈ T, t.2.2.2 ≤ t.1 ∧ t.1 ≤ total T := by
  induction L with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons e L ih =>
    obtain ⟨T, hT, hs, hle⟩ := ih
    refine ⟨(e.2.2 + total T, e) :: T, by simp [hT], sums_cons.mpr ⟨?_, hs⟩, ?_⟩
    · rw [← sums_total hs]
    · intro t ht
      change _ ∧ _ ≤ e.2.2 + total T
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨Nat.le_add_right _ _, le_rfl⟩
      exact ⟨(hle _ ht).1, (hle _ ht).2.trans (Nat.le_add_left _ _)⟩

private def matchesEdge (e : Edge) (p : ℕ × ℕ) :=
  decide (e.1 = p.1) && decide (e.2.1 = p.2) && decide (0 < e.2.2)

private def inputOk (i : Inst) (E C : Pairs) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 E C && together matchesEdge i.2.1 E &&
    decide (0 < i.2.2.1) && decide (i.2.2.1 ≤ i.1) && decide (0 < i.2.2.2)

private theorem matches_iff {L : List Edge} {E : Pairs} :
    together matchesEdge L E = true ↔ E = L.map ends ∧ ∀ e ∈ L, 0 < e.2.2 := by
  rw [together_iff]
  induction L generalizing E with
  | nil => simp
  | cons e L ih =>
    cases E with
    | nil => simp
    | cons p E =>
      rw [List.forall₂_cons, ih]
      simp only [matchesEdge, Bool.and_eq_true, decide_eq_true_eq,
        List.map_cons, List.cons.injEq, List.forall_mem_cons, ends, Prod.ext_iff]
      grind

private theorem input_sound {i : Inst} {E C : Pairs} (h : inputOk i E C = true) : WellFormed i := by
  simp only [inputOk, Bool.and_eq_true, decide_eq_true_eq, matches_iff] at h
  obtain ⟨⟨⟨⟨hc, rfl, hw⟩, hd⟩, hdn⟩, hb⟩ := h
  exact ⟨(GraphColoring.Verification.sound hc).1, hw, hd, hdn, hb⟩

private def allowed (es : List Edge) (B : ℕ) (t : Row) :=
  decide (t.1 ≤ B) && es.any fun e => decide (t.2 = e)

private def check (i : Inst) (c : Cert) :=
  inputOk i c.1 c.2.1 && decide (c.2.2.1.length + 1 = i.1) &&
    c.2.2.1.all (allowed i.2.1 i.2.2.2) && sumsOk c.2.2.1 &&
    tableOk i.1 i.2.2.1 c.2.2.1 c.2.2.2

private theorem check_sound {i : Inst} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ BoundedDiameterSpanningTreeFeasible i := by
  classical
  obtain ⟨E, C, T, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allowed,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hi, hlen⟩, ha⟩, hsum⟩, htable⟩ := h
  have hw := input_sound hi
  have hn : 0 < i.1 := by omega
  let L := T.map Prod.snd
  have hs : L ⊆ i.2.1 := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨f, hf, heq⟩ := (ha _ ht).2
    rwa [heq]
  let G := tree i.1 T
  have hwalk := table_sound htable
  have hne : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  have hc : G.Connected := ⟨fun a b => ⟨(hwalk a b).choose⟩⟩
  have hk : keys G = (L.map key).toFinset := keys_graph hw hs
  -- Repetitions could only lower the edge count below the connected-graph minimum.
  have he : (L.map key).toFinset.card = Nat.card G.edgeSet := by
    rw [← hk, card_keys, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have hl := List.toFinset_card_le (L.map key)
  rw [he, List.length_map, show L.length = T.length from List.length_map _] at hl
  have hm := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin] at hm
  have ht : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, by
    rw [Nat.card_fin]; omega⟩
  have hd : (L.map key).Nodup := by
    rw [List.nodup_iff_length_dedup_eq, ← List.card_toFinset, he, List.length_map,
      show L.length = T.length from List.length_map _]
    omega
  refine ⟨hw, G, ?_, ht, ?_, ?_⟩
  · intro a b hab
    exact (adj_keys hw (List.Subset.refl _) a b).mpr
      ((List.map_subset key hs) ((adj_keys hw hs a b).mp hab))
  · rw [total_eq hw hs hd hk]
    change ((T.map Prod.snd).map _).sum ≤ _
    rw [List.map_map]
    change total T ≤ _
    rw [sums_total hsum]
    cases T with
    | nil => exact Nat.zero_le _
    | cons t T => exact (ha t (by simp)).1
  · intro a b p hp
    obtain ⟨q, hq, hlenq⟩ := hc.exists_path_of_dist a b
    obtain ⟨w, hw⟩ := hwalk a b
    rw [(ht.existsUnique_path a b).unique hp hq, hlenq]
    exact (SimpleGraph.dist_le w).trans hw

/-! ### Size of a complete certificate -/

private theorem row_bound {B n m : ℕ} (hb : B.size ≤ m) (hn : n ≤ m) (t : Row)
    (ha : t.2.1 < n) (hc : t.2.2.1 < n) (hw : t.2.2.2 ≤ t.1) (ht : t.1 ≤ B) :
    (bitEncode t).length ≤ 7 * m + 3 := by
  have h₁ := (Nat.size_le_size ht).trans hb
  have h₂ : t.2.1.size ≤ m := Nat.size_le.mpr ((ha.trans_le hn).trans Nat.lt_two_pow_self)
  have h₃ : t.2.2.1.size ≤ m := Nat.size_le.mpr ((hc.trans_le hn).trans Nat.lt_two_pow_self)
  have h₄ := (Nat.size_le_size hw).trans h₁
  change (delimit (bitEncode t.1) ++ (delimit (bitEncode t.2.1) ++
    (delimit (bitEncode t.2.2.1) ++ bitEncode t.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem cert_bound {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    {C : Pairs} {T : List Row} {R : List VRec} (hw : WellFormed i)
    (hc : C.length = (endpoints i).length)
    (hcb : ∀ c ∈ C, c.1 < 2 * (endpoints i).length ∧ c.2 < 2 * (endpoints i).length)
    (ht : T.length + 1 = i.1) (hs : (T.map Prod.snd).Sublist i.2.1)
    (htb : ∀ t ∈ T, t.2.2.2 ≤ t.1 ∧ t.1 ≤ i.2.2.2)
    (hr : R.length = i.1 * i.1) (hrb : ∀ r ∈ R, (bitEncode r).length ≤ 7 * (i.1 + 1) + 3) :
    (bitEncode (endpoints i, C, T, R)).length ≤ 200 * (x.length + 1) ^ 3 := by
  let m := x.length + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hE : (endpoints i).length = i.2.1.length := List.length_map _
  have hes : i.2.1.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hT := hs.length_le
  rw [List.length_map] at hT
  have hn : i.1 ≤ m := by unfold m; omega
  have hB : i.2.2.2.size ≤ m := by
    have h := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2
    rw [← Option.some.inj h]
    exact (size_decodeNat_le _).trans (Nat.succ_le_succ
      ((length_afterFrame_le _).trans ((length_afterFrame_le _).trans (length_afterFrame_le x))))
  have e := GraphColoring.Verification.witness_length_le (endpoints i) i.1 fun p hp =>
    ⟨(hw.1.2 _ hp).1, (hw.1.2 _ hp).2.1⟩
  have c := GraphColoring.Verification.witness_length_le C _ hcb
  have t := length_encode_list_le T (B := 7 * m + 3) fun a ha => by
    obtain ⟨hu, hv, -⟩ := ends_ok hw (hs.subset (List.mem_map_of_mem ha))
    exact row_bound hB hn a hu hv (htb a ha).1 (htb a ha).2
  have r := length_encode_list_le R hrb
  have he' : (endpoints i).length ≤ m := by unfold m; omega
  have e' := e.trans (Nat.mul_le_mul he' (show 6 * i.1 + 3 ≤ 9 * m by omega))
  have c' := c.trans (Nat.mul_le_mul (hc.le.trans he')
    (show 6 * (2 * (endpoints i).length) + 3 ≤ 15 * m by omega))
  have t' := t.trans (Nat.mul_le_mul (show T.length ≤ m by omega)
    (show 2 * (7 * m + 3) + 1 ≤ 21 * m by omega))
  rw [hr] at r
  have r' := r.trans (Nat.mul_le_mul (Nat.mul_le_mul hn hn)
    (show 2 * (7 * (i.1 + 1) + 3) + 1 ≤ 35 * m by omega))
  change (delimit (bitEncode (endpoints i)) ++ (delimit (bitEncode C) ++
    (delimit (bitEncode T) ++ bitEncode R))).length ≤ 200 * m ^ 3
  simp only [List.length_append, length_delimit]
  have h2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
  have h3 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
  linarith only [e', c', t', r', h2, h3]

private theorem check_complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : BoundedDiameterSpanningTreeFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤ 200 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨G, hle, ht, hwgt, hdiam⟩ := hf
  obtain ⟨L, hs, hk, heq⟩ := select_tree hw hle
  have hnd := (keys_nodup hw).sublist (hs.map key)
  rw [total_eq hw hs.subset hnd hk] at hwgt
  obtain ⟨T, hT, hsum, hleT⟩ := make_sums L
  have hlen : T.length + 1 = i.1 := by
    have hh := ht.card_edgeFinset
    rw [← card_keys, hk, List.toFinset_card_of_nodup hnd, List.length_map,
      ← hT, List.length_map, Fintype.card_fin] at hh
    exact hh
  have hb : total T ≤ i.2.2.2 := by
    rw [← hT, List.map_map] at hwgt
    exact hwgt
  have hsub : (T.map Prod.snd).Sublist i.2.1 := hT.symm ▸ hs
  have htG : tree i.1 T = G := by rw [tree, hT, heq]
  have hc : (tree i.1 T).Connected := htG.symm ▸ ht.connected
  have hd : ∀ a b, (tree i.1 T).dist a b ≤ i.2.2.1 := by
    rw [htG]
    intro a b
    obtain ⟨p, hp, hlenp⟩ := ht.connected.exists_path_of_dist a b
    exact hlenp ▸ hdiam _ _ p hp
  obtain ⟨R, hR, hr, hrb⟩ := table_complete (by omega) hw.2.2.2.1 hc hd
  have hcol : GraphColoring.GraphColoringFeasible (i.1, endpoints i, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph i.1 (endpoints i)).colorable_of_fintype
  obtain ⟨C, hC, hcl, hcb⟩ := GraphColoring.Verification.complete hw.1 hcol
  refine ⟨(endpoints i, C, T, R), ?_, cert_bound hx hw hcl hcb hlen hsub
    (fun t ht => ⟨(hleT t ht).1, (hleT t ht).2.trans hb⟩) hr hrb⟩
  simp only [check, inputOk, Bool.and_eq_true, decide_eq_true_eq, matches_iff, List.all_eq_true,
    allowed, List.any_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hC, rfl, hw.2.1⟩, hw.2.2.1⟩, hw.2.2.2.1⟩, hw.2.2.2.2⟩,
    hlen⟩, ?_⟩, hsum⟩, hR⟩
  exact fun t ht => ⟨(hleT t ht).2.trans hb, _, hsub.subset (List.mem_map_of_mem ht), rfl⟩

/-! ### Verification on the actual frames -/

open Cslib.Complexity.PolynomialEncoding (decode_list_delimit)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair unframeBits)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private def second (x : Bits) := firstFrame (afterFrame x)
private def third (x : Bits) := second (afterFrame x)
private def fourth (x : Bits) := afterFrame (afterFrame (afterFrame x))
private def readPair (x : Bits) := (decodeNat (firstFrame x), decodeNat (afterFrame x))
private def readEdge (x : Bits) : Edge := (decodeNat (firstFrame x), readPair (afterFrame x))
private def readRow (x : Bits) : Row := (decodeNat (firstFrame x), readEdge (afterFrame x))

private theorem readPair_eq {x : Bits} {p : ℕ × ℕ} (h : bitDecode x = some p) : readPair x = p :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem readEdge_eq {x : Bits} {e : Edge} (h : bitDecode x = some e) : readEdge x = e :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (readPair_eq (decode_pair_fields h).2)

private theorem readRow_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : readRow x = r :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (readEdge_eq (decode_pair_fields h).2)

-- The context of a table row consists of `n`, `D`, the tree edges and the full table.
private def context (N D T R : Bits) := delimit N ++ (delimit D ++ (delimit T ++ R))

private def nextA (x y : Bits) :=
  decide ((readRow x).1 + 1 = (readRow y).1) && decide ((readRow x).2.1 = (readRow y).2.1)

private def nextB (x y : Bits) :=
  decide ((readRow x).1 = (readRow y).1) && decide ((readRow x).2.1 + 1 = (readRow y).2.1)

private def closer (x y : Bits) :=
  decide ((readRow x).1 = (readRow y).1) && decide ((readRow x).2.2.2 = (readRow y).2.1) &&
    decide ((readRow y).2.2.1 < (readRow x).2.2.1)

private def rowRaw (c x : Bits) : Bool :=
  let r := readRow x
  let n := decodeNat (firstFrame c)
  decide (r.2.2.1 ≤ decodeNat (second c)) && decide (r.2.2.2 < n) &&
    (decide (r.1 + 1 = n) || anyF nextA x (fourth c)) &&
    (decide (r.2.1 + 1 = n) || anyF nextB x (fourth c)) &&
    (decide (r.1 = r.2.1) || (anyF (fun p q => step (readRow p) (readRow q)) x (third c) &&
      anyF closer x (fourth c)))

private def startRaw (_c x : Bits) := decide ((readRow x).1 = 0) && decide ((readRow x).2.1 = 0)

private def tableRaw (N D T R : Bits) :=
  anyF startRaw [] R && allF rowRaw (context N D T R) R

private theorem tableRaw_eq {N D T R : Bits} {n d : ℕ} {ts : List Row} {rs : List VRec}
    (hn : bitDecode N = some n) (hd : bitDecode D = some d) (ht : bitDecode T = some ts)
    (hr : bitDecode R = some rs) : tableRaw N D T R = tableOk n d ts rs := by
  unfold tableRaw tableOk
  congr 1
  · exact anyF_decode hr fun x r hx => by simp only [startRaw, readRow_eq hx]
  refine allF_decode hr fun x r hx => ?_
  simp only [rowRaw, rowOk, context, second, third, fourth, firstFrame_delimit, afterFrame_delimit,
    readRow_eq hx, Option.some.inj hn, Option.some.inj hd]
  rw [anyF_decode hr (Q := fun s => decide (r.1 + 1 = s.1) && decide (r.2.1 = s.2.1))
      (fun y s hy => by simp only [nextA, readRow_eq hx, readRow_eq hy]),
    anyF_decode hr (Q := fun s => decide (r.1 = s.1) && decide (r.2.1 + 1 = s.2.1))
      (fun y s hy => by simp only [nextB, readRow_eq hx, readRow_eq hy]),
    anyF_decode ht (Q := step r) (fun y t hy => by simp only [readRow_eq hx, readRow_eq hy]),
    anyF_decode hr (Q := fun s => decide (r.1 = s.1) && decide (r.2.2.2 = s.2.1) &&
      decide (s.2.2.1 < r.2.2.1))
      (fun y s hy => by simp only [closer, readRow_eq hx, readRow_eq hy])]

private def matchRaw (_c x y : Bits) := matchesEdge (readEdge x) (readPair y)

private def inputRaw (N L D B E C : Bits) :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && all2 matchRaw [] L E &&
    decide (0 < decodeNat D) && decide (decodeNat D ≤ decodeNat N) && decide (0 < decodeNat B)

private theorem inputRaw_eq {N L D B E C : Bits} {n d b : ℕ} {es : List Edge} {ps cs : Pairs}
    (hn : bitDecode N = some n) (hl : bitDecode L = some es) (hd : bitDecode D = some d)
    (hb : bitDecode B = some b) (he : bitDecode E = some ps) (hc : bitDecode C = some cs) :
    inputRaw N L D B E C = inputOk (n, es, d, b) ps cs := by
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst N E) = some (n, ps, n) :=
    by simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit, hn, he,
      Option.bind_some, Option.map_some]
  unfold inputRaw inputOk together
  rw [all2_decode hl he (Q := matchesEdge) fun x y e p hx hy => by
    simp only [matchRaw, readEdge_eq hx, readPair_eq hy]]
  simp only [GraphColoring.Verification.gcCheck, hg, hc, Option.some.inj hn, Option.some.inj hd,
    Option.some.inj hb]

private def allowedRaw (c x : Bits) :=
  decide ((readRow x).1 ≤ decodeNat (firstFrame c)) &&
    anyF (fun p q => decide ((readRow p).2 = readEdge q)) x (afterFrame c)

private def linkRaw (_c x y : Bits) := link (readRow x) (readRow y)

-- Pad the list with a zero suffix, then drop one frame. This works for the empty tree too.
private def shifted (T : Bits) := afterFrame (T ++ delimit (bitEncode zeroRow))

private theorem shifted_eq {T : Bits} {ts : List Row} (ht : bitDecode T = some ts) :
    bitDecode (α := List Row) (shifted T) = some (ts ++ [zeroRow]).tail := by
  obtain ⟨xs, hx, hm⟩ := Option.bind_eq_some_iff.mp ht
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx, shifted]
  have h := List.mapM_eq_some_iff_forall₂.mp hm
  cases h with
  | nil => simp [show afterFrame (delimit (bitEncode zeroRow)) = [] by
                  simpa using afterFrame_delimit (bitEncode zeroRow) []]; rfl
  | @cons x t xs ts hxt hrest =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit,
      List.cons_append, List.tail_cons]
    have happ := List.rel_append hrest (List.Forall₂.cons (bitDecode_bitEncode zeroRow)
      List.Forall₂.nil)
    have he : (xs.map delimit).flatten ++ delimit (bitEncode zeroRow) =
        ((xs ++ [bitEncode zeroRow]).map delimit).flatten := by simp
    rw [he]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr happ

private def fields (N L D B E C T R : Bits) :=
  inputRaw N L D B E C && frameCountEq N (delimit (bitEncode zeroRow) ++ T) &&
    allF allowedRaw (delimit B ++ L) T && all2 linkRaw [] T (shifted T) && tableRaw N D T R

private def raw (x w : Bits) :=
  fields (firstFrame x) (second x) (third x) (fourth x)
    (firstFrame w) (second w) (third w) (fourth w)

private theorem raw_eq {x w : Bits} {i : Inst} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨n, es, d, b⟩ := i
  obtain ⟨ps, cs, ts, rs⟩ := c
  obtain ⟨hn, hx⟩ := decode_pair_fields hx
  obtain ⟨hl, hx⟩ := decode_pair_fields hx
  obtain ⟨hd, hb⟩ := decode_pair_fields hx
  obtain ⟨he, hw⟩ := decode_pair_fields hw
  obtain ⟨hc, hw⟩ := decode_pair_fields hw
  obtain ⟨ht, hr⟩ := decode_pair_fields hw
  have ht' : bitDecode (α := List Row) (delimit (bitEncode zeroRow) ++ third w) =
      some (zeroRow :: ts) := by
    unfold third second
    rw [decode_list_delimit, bitDecode_bitEncode, ht]; rfl
  have ha : allF allowedRaw (delimit (fourth x) ++ second x) (third w) =
      ts.all (allowed es b) := by
    refine allF_decode ht fun y t hy => ?_
    simp only [allowedRaw, allowed, firstFrame_delimit, afterFrame_delimit, fourth, second,
      readRow_eq hy, Option.some.inj hb]
    congr 1
    exact anyF_decode hl fun z e hz => by simp only [readRow_eq hy, readEdge_eq hz]
  have hs : all2 linkRaw [] (third w) (shifted (third w)) = sumsOk ts :=
    all2_decode ht (shifted_eq ht) (Q := link) fun y z t u hy hz => by
      simp only [linkRaw, readRow_eq hy, readRow_eq hz]
  unfold raw fields check
  rw [ha, hs, frameCountEq_decode ht', List.length_cons, Option.some.inj hn]
  unfold third fourth second
  rw [inputRaw_eq hn hl hd hb he hc, tableRaw_eq hn hd ht hr]

/-! ### Polynomial time -/

private theorem polySecond : IsPolyTime second := polyAfterFrame.comp polyFirstFrame
private theorem polyThird : IsPolyTime third := polyAfterFrame.comp polySecond
private theorem polyFourth : IsPolyTime fourth :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  convert polyNotB (polyNatLt hb ha) using 1
  funext s
  rw [Bool.eq_iff_iff]
  simp

private theorem polySuccEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) :=
  polyNatAdd ha (polyConst (bitEncode (1 : ℕ))) hb

private theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have x := polyFirstFrame
  have y := polyAfterFrame
  have x₁ := x.comp polyFirstFrame
  have x₂ := x.comp polySecond
  have x₃ := x.comp polyThird
  have x₄ := x.comp polyFourth
  have y₁ := y.comp polyFirstFrame
  have y₂ := y.comp polySecond
  have y₃ := y.comp polyThird
  have y₄ := y.comp polyFourth
  have ha : IsPolyTime fun s => nextA (firstFrame s) (afterFrame s) :=
    combine Bool.and (polySuccEq x₁ y₁) (polyNatEq x₂ y₂)
  have hb : IsPolyTime fun s => nextB (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq x₁ y₁) (polySuccEq x₂ y₂)
  have hc : IsPolyTime fun s => closer (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq x₁ y₁) (polyNatEq x₄ y₂)) (polyNatLt y₃ x₃)
  have hs : IsPolyTime fun s => step (readRow (firstFrame s)) (readRow (afterFrame s)) :=
    combine Bool.or (combine Bool.and (polyNatEq y₂ x₂) (polyNatEq y₃ x₄))
      (combine Bool.and (polyNatEq y₂ x₄) (polyNatEq y₃ x₂))
  have hstep := polyAnyF (P := fun p q => step (readRow p) (readRow q)) hs y x₃
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyLe y₃ x₂) (polyNatLt y₄ x₁))
    (combine Bool.or (polySuccEq y₁ x₁) (polyAnyF ha y x₄)))
    (combine Bool.or (polySuccEq y₂ x₁) (polyAnyF hb y x₄)))
    (combine Bool.or (polyNatEq y₁ y₂) (combine Bool.and hstep (polyAnyF hc y x₄)))

private theorem polyTable {N D T R : Bits → Bits} (hn : IsPolyTime N) (hd : IsPolyTime D)
    (ht : IsPolyTime T) (hr : IsPolyTime R) :
    IsPolyTime fun s => tableRaw (N s) (D s) (T s) (R s) := by
  have hz := polyConst []
  have hs : IsPolyTime fun s => startRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq polySecond hz) (polyNatEq polyThird hz)
  exact combine Bool.and (polyAnyF hs hz hr)
    (polyAllF polyRow (polyPack hn (polyPack hd (polyPack ht hr))) hr)

private theorem polyInput {N L D B E C : Bits → Bits} (hn : IsPolyTime N) (hl : IsPolyTime L)
    (hd : IsPolyTime D) (hb : IsPolyTime B) (he : IsPolyTime E) (hc : IsPolyTime C) :
    IsPolyTime fun s => inputRaw (N s) (L s) (D s) (B s) (E s) (C s) := by
  have hdel := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hg := (polyPair (polyAppend (polyAppend (hn.comp hdel) (he.comp hdel)) hn) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have a := polySecond
  have b := polyAfterFrame.comp polyAfterFrame
  have hmatch : IsPolyTime fun s => matchRaw (firstFrame s) (second s)
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and
      (polyNatEq (a.comp polyFirstFrame) (b.comp polyFirstFrame))
      (polyNatEq (a.comp polySecond) (b.comp polyAfterFrame)))
      (polyNatLt (polyConst []) ((a.comp polyAfterFrame).comp polyAfterFrame))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hg (polyAll2 hmatch (polyConst []) hl he)) (polyNatLt (polyConst []) hd))
    (polyLe hd hn)) (polyNatLt (polyConst []) hb)

private theorem polyAllowed : IsPolyTime fun s => allowedRaw (firstFrame s) (afterFrame s) := by
  have x := polyFirstFrame
  have y := polyAfterFrame
  have heq : IsPolyTime fun s => decide ((readRow (firstFrame s)).2 = readEdge (afterFrame s)) := by
    simp only [Prod.ext_iff, Bool.decide_and]
    exact combine Bool.and (polyNatEq (x.comp polySecond) (y.comp x))
      (combine Bool.and (polyNatEq (x.comp polyThird) (y.comp polySecond))
        (polyNatEq (x.comp polyFourth) ((y.comp y).comp y)))
  exact combine Bool.and (polyLe (y.comp x) (x.comp x))
    (polyAnyF (P := fun p q => decide ((readRow p).2 = readEdge q)) heq y (x.comp y))

private theorem polyRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have hn := hx.comp polyFirstFrame
  have hl := hx.comp polySecond
  have hd := hx.comp polyThird
  have hb := hx.comp polyFourth
  have ht := hw.comp polyThird
  have hr := hw.comp polyFourth
  have hi := polyInput hn hl hd hb (hw.comp polyFirstFrame) (hw.comp polySecond)
  have hz := polyConst (delimit (bitEncode zeroRow))
  have hlen := polyFrameCountEq hn (polyAppend hz ht)
  have ha := polyAllF polyAllowed (polyPack hb hl) ht
  have hlink : IsPolyTime fun s => linkRaw (firstFrame s) (second s)
      (afterFrame (afterFrame s)) :=
    polyNatAdd (polySecond.comp polyFourth) polyThird (polySecond.comp polyFirstFrame)
  have hs := polyAll2 hlink (polyConst []) ht ((polyAppend ht hz).comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hi hlen) ha) hs)
    (polyTable hn hd ht hr)

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome && raw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have he := polyDecodable_prod polyDecodable_nat hp
  have ht := polyDecodable_list (polyDecodable_prod polyDecodable_nat he)
  have hI : PolyDecodable Inst :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list he) hp)
  have hC : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hp)
    (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_prod ht ht))
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  apply polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hC _ hw)) (polyRaw hx hw))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, verify,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-- **BOUNDED DIAMETER SPANNING TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boundedDiameterSpanningTree_mem_NP :
    boundedDiameterSpanningTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [boundedDiameterSpanningTreeDec, hx, verify]
  | some i =>
    simp only [boundedDiameterSpanningTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen,
        by simp [verify, hx, raw_eq hx (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hw⟩, hr⟩ := hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hw
      rw [raw_eq hx hc] at hr
      exact check_sound hr

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterSpanningTree
