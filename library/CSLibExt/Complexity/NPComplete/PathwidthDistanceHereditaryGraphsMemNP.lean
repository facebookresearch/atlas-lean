/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Enum
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Computability.TuringMachine.Composition

/-!
# PATHWIDTH on distance-hereditary graphs belongs to NP

For each directed edge `s → x`, delete all neighbors of `s` except `x`. Certify a set
containing `x` and closed under steps to non-neighbors of `s`. Every vertex of this set
at distance two from `s` must be adjacent to `x`. This makes the first step of a shortest
path in a connected induced subgraph a valid first step in the whole graph.

Both these sets and the path decomposition need only list edge endpoints. As in
`PathwidthBipartiteMemNP`, keep one bag per oriented edge and restore missing vertices separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphs

open SimpleGraph MetaMathlibExt BitstringEncoding ComplexityTheory
open PathwidthChordalGraphs (Graph PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### A local certificate for distance heredity -/

private def Cut {V : Type} (G : SimpleGraph V) (s x : V) (U : Set V) : Prop :=
  x ∈ U ∧ ∀ y z, G.Adj y z → y ∈ U →
    (¬G.Adj s z → z ∈ U) ∧ (s ≠ y → ¬G.Adj s y → G.Adj s z → G.Adj x y)

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem cut_exists (h : IsDistanceHereditary G) {s x : Fin n} (hx : G.Adj s x) :
    ∃ U, Cut G s x U := by
  let U := {y | ∃ S : Set (Fin n), (G.induce S).Connected ∧ s ∈ S ∧ y ∈ S ∧
    ∀ z ∈ S, G.Adj s z → z = x}
  refine ⟨U, ?_, ?_⟩
  · refine ⟨{s, x}, induce_pair_connected_of_adj hx, by simp, by simp, ?_⟩
    intro z hz hsz
    exact (Set.mem_insert_iff.mp hz).resolve_left hsz.ne.symm
  · rintro y z hyz ⟨S, hS, hs, hy, only⟩
    constructor
    · intro hz
      refine ⟨S ∪ {y, z}, induce_union_connected hS.preconnected
        (induce_pair_connected_of_adj hyz).preconnected ⟨y, hy, by simp⟩,
        Or.inl hs, Or.inr (by simp), ?_⟩
      rintro w (hw | hw) hsw
      · exact only w hw hsw
      · rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact only _ hy hsw
        · exact (hz (Set.mem_singleton_iff.mp hw ▸ hsw)).elim
    · intro hne hny hsz
      let a : S := ⟨s, hs⟩
      let b : S := ⟨y, hy⟩
      obtain ⟨p, hp, hd⟩ := exists_parent hS (show a ≠ b from fun e => hne (congrArg Subtype.val e))
      rw [dist_comm (u := b) (v := a), h S hS a b] at hd
      have hub := hsz.reachable.dist_triangle_left y
      rw [dist_eq_one_iff_adj.mpr hsz, dist_eq_one_iff_adj.mpr hyz.symm] at hub
      have hlo := (hsz.reachable.trans hyz.symm.reachable).one_lt_dist_of_ne_of_not_adj hne hny
      change (G.induce S).dist b p + 1 = G.dist s y at hd
      have hyp : (G.induce S).Adj b p := dist_eq_one_iff_adj.mp (by omega)
      rw [← only p p.property hp]
      exact hyp.symm

/-- A member at distance greater than one from `s` is strictly closer to `x` than to `s`. -/
private theorem Cut.closer {s x : Fin n} {U : Set (Fin n)} (hc : Cut G s x U)
    {t : Fin n} (ht : t ∈ U) (hd : 1 < G.dist s t) : G.dist x t < G.dist s t := by
  induction d : G.dist s t using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    have hne : s ≠ t := fun e => by subst t; simp at hd
    have hna : ¬G.Adj s t := fun e => by rw [dist_eq_one_iff_adj.mpr e] at hd; omega
    obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero (G := G) (u := t) (v := s)
      (by rw [dist_comm]; omega)
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ y _ hty q =>
      rw [Walk.length_cons, dist_comm] at hp
      have hl := dist_le q
      rw [dist_comm] at hl
      have hu := hty.symm.reachable.dist_triangle_right s
      rw [dist_eq_one_iff_adj.mpr hty.symm] at hu
      obtain ⟨step, last⟩ := hc.2 _ _ hty ht
      by_cases hy : G.Adj s y
      · rw [dist_eq_one_iff_adj.mpr (last hne hna hy)]
        omega
      · have := mt dist_eq_one_iff_adj.mp hy
        have := ih (G.dist s y) (by omega) (step hy) (by omega) rfl
        have := hty.symm.reachable.dist_triangle_right x
        rw [dist_eq_one_iff_adj.mpr hty.symm] at this
        omega

/-- Choose a first step on a shortest path inside `S`. All subsequent steps go to
non-neighbors of the start, hence remain in every cut certified for that first step. -/
private theorem first_step {S : Set (Fin n)} (hS : (G.induce S).Connected) {s t : S}
    (hne : s ≠ t) : ∃ x : S, (G.induce S).Adj s x ∧
      (G.induce S).dist x t + 1 = (G.induce S).dist s t ∧
      ∀ U, Cut G s x U → t.val ∈ U := by
  induction d : (G.induce S).dist s t using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    by_cases hst : (G.induce S).Adj s t
    · exact ⟨t, hst, by simp [← d, dist_eq_one_iff_adj.mpr hst], fun _ hc => hc.1⟩
    obtain ⟨p, htp, hp⟩ := exists_parent hS hne.symm
    have hsp : s ≠ p := fun e => hst (e.symm ▸ htp.symm)
    obtain ⟨x, hx, hxp, hcut⟩ := ih _ (show (G.induce S).dist s p < k by omega) hsp rfl
    refine ⟨x, hx, ?_, fun U hc => (hc.2 _ _ htp.symm (hcut U hc)).1 hst⟩
    have h₁ := hS.dist_triangle (u := x) (v := p) (w := t)
    have h₂ := hS.dist_triangle (u := s) (v := x) (w := t)
    rw [dist_eq_one_iff_adj.mpr htp.symm] at h₁
    rw [dist_eq_one_iff_adj.mpr hx] at h₂
    omega

private theorem hereditary_of_cuts (h : ∀ s x, G.Adj s x → ∃ U, Cut G s x U) :
    IsDistanceHereditary G := by
  intro S hS s t
  induction d : (G.induce S).dist s t using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases he : s = t
    · subst s; simp_all
    by_cases ha : G.Adj s t
    · rw [← d, dist_eq_one_iff_adj.mpr (induce_adj.mpr ha : (G.induce S).Adj s t),
        dist_eq_one_iff_adj.mpr ha]
    obtain ⟨x, hx, hxt, hu⟩ := first_step hS he
    obtain ⟨U, hc⟩ := h _ _ hx
    have hr : G.Reachable s.val t.val := (hS.preconnected s t).map (Embedding.induce S).toHom
    have hl : G.dist s.val t.val ≤ (G.induce S).dist s t :=
      (Embedding.induce S).toHom.dist_le (hS.preconnected s t)
    have hu' : G.dist x.val t.val < G.dist s.val t.val :=
      hc.closer (hu U hc) (hr.one_lt_dist_of_ne_of_not_adj (mt Subtype.ext he) ha)
    have := ih _ (show (G.induce S).dist x t < k by omega) (s := x) rfl
    omega

/-! ### Checks on the edge list -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (List ℕ)
private abbrev Instance := PathwidthChordalGraphsInstance

private def Simple (n : ℕ) (es : Edges) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

private def arcs (es : Edges) := es ++ es.map Prod.swap

private def Small (n m : ℕ) (R : Rows) : Prop :=
  R.length ≤ 2 * m ∧ ∀ b ∈ R, b.length ≤ 2 * m ∧ ∀ v ∈ b, v < n

variable {es : Edges} {K : ℕ}

private theorem mem_arcs {u v : ℕ} : (u, v) ∈ arcs es ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp [arcs]

private theorem ends_lt (hs : Simple n es) {u v : ℕ} (h : (u, v) ∈ arcs es) :
    u < n ∧ v < n ∧ u ≠ v := by
  rcases mem_arcs.mp h with he | he
  · obtain ⟨hu, hv, hne, -⟩ := hs.2 _ he
    exact ⟨hu, hv, hne⟩
  · obtain ⟨hv, hu, hne, -⟩ := hs.2 _ he
    exact ⟨hu, hv, hne.symm⟩

private theorem arc_iff (hs : Simple n es) {u v : Fin n} :
    (u.val, v.val) ∈ arcs es ↔ (Graph (n, es, K)).Adj u v :=
  ⟨fun h => ⟨fun e => (ends_lt hs h).2.2 (congrArg Fin.val e), mem_arcs.mp h⟩,
    fun h => mem_arcs.mpr h.2⟩

private theorem all_arcs (hs : Simple n es) (K : ℕ) (P : ℕ → ℕ → Prop) :
    (∀ e ∈ arcs es, P e.1 e.2) ↔ ∀ u v : Fin n, (Graph (n, es, K)).Adj u v → P u v := by
  refine ⟨fun h u v huv => h _ ((arc_iff hs).mpr huv), ?_⟩
  rintro h ⟨u, v⟩ he
  obtain ⟨hu, hv, -⟩ := ends_lt hs he
  exact h ⟨u, hu⟩ ⟨v, hv⟩ ((arc_iff hs).mp he)

private def Certifies (E : Edges) (s x : ℕ) (L : List ℕ) : Prop :=
  x ∈ L ∧ ∀ e ∈ E, e.1 ∈ L → ((s, e.2) ∉ E → e.2 ∈ L) ∧
    (s ≠ e.1 → (s, e.1) ∉ E → (s, e.2) ∈ E → (x, e.1) ∈ E)

private def Cuts (E : Edges) (R : Rows) : Prop :=
  ∀ e ∈ E, ∃ L ∈ R, Certifies E e.1 e.2 L

private theorem certifies_iff (hs : Simple n es) (K : ℕ) (s x : Fin n) (L : List ℕ) :
    Certifies (arcs es) s x L ↔ Cut (Graph (n, es, K)) s x {v | v.val ∈ L} := by
  unfold Certifies Cut
  rw [all_arcs hs K (fun y z => y ∈ L → ((s.val, z) ∉ arcs es → z ∈ L) ∧
    (s.val ≠ y → (s.val, y) ∉ arcs es → (s.val, z) ∈ arcs es → (x.val, y) ∈ arcs es))]
  simp only [arc_iff (K := K) hs, ne_eq, Fin.val_inj, Set.mem_ofPred_eq]

private theorem cuts_sound (hs : Simple n es) {R : Rows} (h : Cuts (arcs es) R) :
    IsDistanceHereditary (Graph (n, es, K)) := by
  apply hereditary_of_cuts
  intro s x hx
  obtain ⟨L, -, hL⟩ := h _ ((arc_iff hs).mpr hx)
  exact ⟨_, (certifies_iff hs K s x L).mp hL⟩

private theorem cuts_complete (hs : Simple n es) (h : IsDistanceHereditary (Graph (n, es, K))) :
    ∃ R, Cuts (arcs es) R ∧ Small n es.length R := by
  classical
  let A := (arcs es).map Prod.fst
  have len : (arcs es).length = 2 * es.length := by simp [arcs, two_mul]
  have rows : ∀ e ∈ arcs es, ∃ L, Certifies (arcs es) e.1 e.2 L ∧
      L.length ≤ 2 * es.length ∧ ∀ v ∈ L, v < n := by
    apply (all_arcs hs K (fun s x => ∃ L, Certifies (arcs es) s x L ∧
      L.length ≤ 2 * es.length ∧ ∀ v ∈ L, v < n)).mpr
    intro s x hx
    obtain ⟨U, hU⟩ := cut_exists h hx
    let L := A.filter fun v => decide (∃ w : Fin n, w.val = v ∧ w ∈ U)
    have mem (y z : Fin n) (hyz : (Graph (n, es, K)).Adj y z) : y.val ∈ L ↔ y ∈ U := by
      have hy : y.val ∈ A := List.mem_map_of_mem ((arc_iff hs).mpr hyz)
      simp [L, hy, Fin.val_inj]
    refine ⟨L, (certifies_iff hs K s x L).mpr ⟨(mem x s hx.symm).mpr hU.1, ?_⟩,
      (List.length_filter_le _ _).trans (by simp [A, len]), ?_⟩
    · intro y z hyz hy
      obtain ⟨step, last⟩ := hU.2 y z hyz ((mem y z hyz).mp hy)
      exact ⟨fun hz => (mem z y hyz.symm).mpr (step hz), last⟩
    · intro v hv
      obtain ⟨w, rfl, -⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
      exact w.isLt
  choose row hrow using rows
  refine ⟨(arcs es).attach.map (fun e => row e.val e.property), ?_, ?_, ?_⟩
  · exact fun e he => ⟨row e he, List.mem_map_of_mem (List.mem_attach _ ⟨e, he⟩), (hrow e he).1⟩
  · simp [len]
  · rw [List.forall_mem_map]
    exact fun e _ => (hrow e.val e.property).2

/-! ### Sparse path decompositions -/

private def Bags (E : Edges) (K : ℕ) (R : Rows) : Prop :=
  (∀ e ∈ E, ∃ b ∈ R, e.1 ∈ b ∧ e.2 ∈ b) ∧ (∀ b ∈ R, b.length ≤ K + 1) ∧
    ∀ a ∈ R.zipIdx, ∀ b ∈ R.zipIdx, ∀ c ∈ R.zipIdx, a.2 ≤ b.2 → b.2 ≤ c.2 →
      ∀ v ∈ a.1, v ∈ c.1 → v ∈ b.1

/-- Append a singleton for each missing vertex, leaving the other extra bags empty. -/
private theorem bags_sound (hs : Simple n es) {R : Rows} (h : Bags (arcs es) K R) :
    PathwidthChordalGraphsFeasible (n, es, K) := by
  classical
  obtain ⟨edge, bound, run⟩ := h
  simp only [List.forall_mem_zipIdx'] at run
  let X (i : Fin (R.length + n)) := Finset.univ.filter fun v : Fin n =>
    if hi : i.val < R.length then v.val ∈ R[i.val]
    else i.val = R.length + v.val ∧ ∀ b ∈ R, v.val ∉ b
  have left (i : Fin (R.length + n)) (hi : i.val < R.length) (v : Fin n) :
      v ∈ X i ↔ v.val ∈ R[i.val] := by simp [X, hi]
  have right (i : Fin (R.length + n)) (hi : ¬i.val < R.length) (v : Fin n) :
      v ∈ X i ↔ i.val = R.length + v.val ∧ ∀ b ∈ R, v.val ∉ b := by simp [X, hi]
  refine ⟨R.length + n, X, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    by_cases hv : ∃ b ∈ R, v.val ∈ b
    · obtain ⟨b, hb, hv⟩ := hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨⟨i, by omega⟩, (left _ hi _).mpr hv⟩
    · push Not at hv
      exact ⟨⟨R.length + v.val, by omega⟩, (right _ (by simp) _).mpr ⟨rfl, hv⟩⟩
  · intro u v huv
    obtain ⟨b, hb, hu, hv⟩ := edge _ ((arc_iff hs).mpr huv)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨i, by omega⟩, (left _ hi _).mpr hu, (left _ hi _).mpr hv⟩
  · intro v i j k hij hjk hi hk
    by_cases hk' : k.val < R.length
    · rw [left _ hk'] at hk
      rw [left _ (by omega)] at hi ⊢
      exact run i.val _ j.val _ k.val _ hij hjk _ hi hk
    obtain ⟨he, hmiss⟩ := (right _ hk' _).mp hk
    by_cases hi' : i.val < R.length
    · exact (hmiss _ (List.getElem_mem hi') ((left _ hi' _).mp hi)).elim
    have := ((right _ hi' _).mp hi).1
    rwa [show j = i by omega]
  · intro i
    by_cases hi : i.val < R.length
    · refine le_trans ?_ ((List.toFinset_card_le _).trans (bound _ (List.getElem_mem hi)))
      exact Finset.card_le_card_of_injOn Fin.val
        (fun v hv => List.mem_toFinset.mpr ((left _ hi _).mp hv)) (fun _ _ _ _ e => Fin.ext e)
    refine le_trans (Finset.card_le_one.mpr ?_) (Nat.le_add_left 1 K)
    intro u hu v hv
    have := ((right _ hi _).mp hu).1
    have := ((right _ hi _).mp hv).1
    omega

/-- Select one time per oriented edge and restrict the selected bags to edge endpoints. -/
private theorem bags_complete (hs : Simple n es) (h : PathwidthChordalGraphsFeasible (n, es, K)) :
    ∃ R, Bags (arcs es) K R ∧ Small n es.length R := by
  classical
  obtain ⟨r, X, ⟨-, edge, run⟩, bound⟩ := h
  let A := ((arcs es).map Prod.fst).toFinset
  let B (t : Fin r) := (X t).map Fin.valEmbedding ∩ A
  have mem (v : Fin n) (t : Fin r) : v.val ∈ B t ↔ v ∈ X t ∧ v.val ∈ A := by
    simp [B, Fin.val_inj]
  have hit : ∀ e ∈ arcs es, ∃ t, e.1 ∈ B t ∧ e.2 ∈ B t := by
    apply (all_arcs hs K (fun u v => ∃ t, u ∈ B t ∧ v ∈ B t)).mpr
    intro u v huv
    obtain ⟨t, hu, hv⟩ := edge _ _ huv
    have active {a b : Fin n} (hab : (Graph (n, es, K)).Adj a b) : a.val ∈ A :=
      List.mem_toFinset.mpr (List.mem_map_of_mem ((arc_iff hs).mpr hab))
    exact ⟨t, (mem _ _).mpr ⟨hu, active huv⟩, (mem _ _).mpr ⟨hv, active huv.symm⟩⟩
  choose time htime using hit
  let T := ((arcs es).attach.map fun e => time e.val e.property).toFinset
  let stamp := T.orderIsoOfFin rfl
  let row (i : Fin T.card) := (B (stamp i).val).toList
  have len : (arcs es).length = 2 * es.length := by simp [arcs, two_mul]
  refine ⟨List.ofFn row, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    have ht : time e he ∈ T := List.mem_toFinset.mpr
      (List.mem_map_of_mem (List.mem_attach _ ⟨e, he⟩))
    obtain ⟨i, hi⟩ := stamp.surjective ⟨time e he, ht⟩
    refine ⟨row i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    simpa [row, hi] using htime e he
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simp only [row, Finset.length_toList]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simpa using bound (stamp i).val)
  · simp only [List.forall_mem_zipIdx', List.getElem_ofFn, row, Finset.mem_toList]
    intro i hi j hj k hk hij hjk v hv hw
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hv).1
    rw [show Fin.valEmbedding u = u.val from rfl] at hv hw ⊢
    rw [mem] at hv hw ⊢
    exact ⟨run u _ _ _ (stamp.monotone hij) (stamp.monotone hjk) hv.1 hw.1, hv.2⟩
  · rw [List.length_ofFn]
    exact (List.toFinset_card_le _).trans (by simp [len])
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    simp only [row, Finset.length_toList, Finset.mem_toList]
    refine ⟨(Finset.card_le_card Finset.inter_subset_right).trans
      ((List.toFinset_card_le _).trans (by simp [len])), ?_⟩
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hv).1
    exact u.isLt

/-! ### The certificate and its length -/

private abbrev Data := Instance × Rows × Rows

private def Accepts (p : Data) : Prop :=
  Simple p.1.1 p.1.2.1 ∧ 0 < p.1.2.2 ∧ Cuts (arcs p.1.2.1) p.2.1 ∧
    Bags (arcs p.1.2.1) p.1.2.2 p.2.2

private theorem sound {i : Instance} {c : Rows × Rows} (h : Accepts (i, c)) :
    WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  obtain ⟨hs, hk, hc, hb⟩ := h
  exact ⟨⟨hs, cuts_sound hs hc, hk⟩, bags_sound hs hb⟩

private theorem complete {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ c : Rows × Rows, Accepts (i, c) ∧ (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨C, hc, sc⟩ := cuts_complete hw.1 hw.2.1
  obtain ⟨B, hb, sb⟩ := bags_complete hw.1 hf
  refine ⟨(C, B), ⟨hw.1, hw.2.2, hc, hb⟩, ?_⟩
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at this
    simp only [List.length_append, length_delimit]
    omega
  have size (R : Rows) (h : Small n es.length R) :
      (bitEncode R).length ≤
        2 * x.length * (2 * (2 * x.length * (2 * (x.length + 1) + 1)) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le R (2 * x.length *
      (2 * (x.length + 1) + 1)) ?_).trans (Nat.mul_le_mul_right _ (h.1.trans (by omega)))
    intro b hb
    obtain ⟨hl, hv⟩ := h.2 _ hb
    exact (list_nat_encode_length_le b (x.length + 1) fun v hv' =>
      (Nat.size_le_size (hv _ hv').le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  nlinarith [size C sc, size B sb, Nat.zero_le (x.length ^ 3)]

/-! ### Polynomial time on decoded data

Use `PolyRaw` to compose the tests. Bounded quantification maps the test over the list
and folds with a one-bit accumulator, as in `AlgebraicEquationsOverGF2MemNP`.
-/

section Tests

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {P Q : A → Prop} {f g : A → ℕ} {l : A → List B}

open Classical in
private def Test (P : A → Prop) : Prop := PolyRaw fun a => decide (P a)

private theorem Test.both (hp : Test P) (hq : Test Q) : Test fun a => P a ∧ Q a := by
  unfold Test at *
  exact (PolyRaw.boolOp Bool.and hp hq).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem Test.neg (hp : Test P) : Test fun a => ¬ P a := by
  unfold Test at *
  exact (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun a => by simp

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test fun a => P a → Q a := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem Test.every {R : A → B → Prop} (hl : PolyRaw l)
    (hr : Test fun z : A × B => R z.1 z.2) : Test fun a => ∀ b ∈ l a, R a b := by
  classical
  let p := fun a b => decide (R a b)
  have hm := PolyRaw.listMap (f := p) hl hr
  have hf := PolyRaw.foldl (PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  unfold Test
  refine ((PolyRaw.pair (PolyRaw.const true) hm).comp hf).congr fun a => ?_
  have fold (bs : List B) (c : Bool) :
      (bs.map (p a)).foldl Bool.and c = (c && bs.all (p a)) := by
    induction bs generalizing c with
    | nil => simp
    | cons b bs ih => simp [ih, Bool.and_assoc]
  rw [fold, Bool.eq_iff_iff]
  simp [p]

private theorem Test.some {R : A → B → Prop} (hl : PolyRaw l)
    (hr : Test fun z : A × B => R z.1 z.2) : Test fun a => ∃ b ∈ l a, R a b := by
  simpa only [not_forall, exists_prop, not_not] using
    (Test.every (R := fun a b => ¬ R a b) hl hr.neg).neg

private theorem Test.eq (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a = g a := by
  unfold Test
  exact ((hf.pair hg).comp PolyRaw.natEq).congr fun a => by simp

private theorem Test.lt (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a < g a := by
  unfold Test
  exact ((hf.pair hg).comp PolyRaw.natLt).congr fun a => by simp

private theorem Test.le (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a ≤ g a := by
  simpa only [not_lt] using (Test.lt hg hf).neg

private theorem Test.mem {L : A → List ℕ} (hf : PolyRaw f) (hL : PolyRaw L) :
    Test fun a => f a ∈ L a := by
  simpa using Test.some (R := fun a b => b = f a) hL (Test.eq PolyRaw.snd (PolyRaw.fst.comp hf))

private theorem Test.arc {E : A → Edges} (hf : PolyRaw f) (hg : PolyRaw g) (he : PolyRaw E) :
    Test fun a => (f a, g a) ∈ E a := by
  simpa [Prod.ext_iff] using Test.some (R := fun a b => b.1 = f a ∧ b.2 = g a) he
    ((Test.eq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp hf)).both
      (Test.eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp hg)))

private theorem Test.nodup {E : A → Edges} (he : PolyRaw E) : Test fun a => (E a).Nodup := by
  obtain ⟨t, ht, heq⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  have ht' : PolyRaw (fun es : Edges => t (bitEncode es)) :=
    ⟨_, ht.comp polyEncode, fun _ => rfl⟩
  unfold Test
  exact (he.comp ht').congr fun a => Bool.eq_iff_iff.mpr (by simp [heq _ _ (bitDecode_bitEncode _)])

private theorem testSimple {N : A → ℕ} {E : A → Edges} (hn : PolyRaw N) (he : PolyRaw E) :
    Test fun a => Simple (N a) (E a) := by
  unfold Simple
  refine (Test.nodup he).both (Test.every he ?_)
  have n' : PolyRaw fun z : A × (ℕ × ℕ) => N z.1 := PolyRaw.fst.comp hn
  have u : PolyRaw fun z : A × (ℕ × ℕ) => z.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have v : PolyRaw fun z : A × (ℕ × ℕ) => z.2.2 := PolyRaw.snd.comp PolyRaw.snd
  exact (Test.lt u n').both ((Test.lt v n').both
    ((Test.eq u v).neg.both (Test.arc v u (PolyRaw.fst.comp he)).neg))

private theorem testCut {E : A → Edges} {L : A → List ℕ} (he : PolyRaw E) (hs : PolyRaw f)
    (hx : PolyRaw g) (hl : PolyRaw L) : Test fun a => Certifies (E a) (f a) (g a) (L a) := by
  unfold Certifies
  refine (Test.mem hx hl).both (Test.every he ?_)
  have y : PolyRaw fun z : A × (ℕ × ℕ) => z.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have z : PolyRaw fun z : A × (ℕ × ℕ) => z.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have s : PolyRaw fun z : A × (ℕ × ℕ) => f z.1 := PolyRaw.fst.comp hs
  have e : PolyRaw fun z : A × (ℕ × ℕ) => E z.1 := PolyRaw.fst.comp he
  have u : PolyRaw fun z : A × (ℕ × ℕ) => L z.1 := PolyRaw.fst.comp hl
  exact (Test.mem y u).imp (((Test.arc s z e).neg.imp (Test.mem z u)).both
    ((Test.eq s y).neg.imp ((Test.arc s y e).neg.imp
      ((Test.arc s z e).imp (Test.arc (PolyRaw.fst.comp hx) y e)))))

private theorem testCuts {E : A → Edges} {R : A → Rows} (he : PolyRaw E) (hr : PolyRaw R) :
    Test fun a => Cuts (E a) (R a) := by
  unfold Cuts
  refine Test.every he (Test.some (PolyRaw.fst.comp hr) ?_)
  exact testCut (PolyRaw.fst.comp (PolyRaw.fst.comp he))
    (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
    (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) PolyRaw.snd

private theorem testBags {E : A → Edges} {R : A → Rows} (he : PolyRaw E) (hk : PolyRaw f)
    (hr : PolyRaw R) : Test fun a => Bags (E a) (f a) (R a) := by
  unfold Bags
  refine Test.both (Test.every he (Test.some (PolyRaw.fst.comp hr) ?_))
    (Test.both (Test.every hr ?_) ?_)
  · exact (Test.mem (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)) PolyRaw.snd).both
      (Test.mem (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) PolyRaw.snd)
  · exact Test.le (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.fst.comp (hk.comp PolyRaw.succ))
  · have hi := hr.comp PolyRaw.zipIdx
    refine Test.every hi (Test.every (PolyRaw.fst.comp hi)
      (Test.every (PolyRaw.fst.comp (PolyRaw.fst.comp hi)) ?_))
    let Row := List ℕ × ℕ
    have i : PolyRaw fun z : ((A × Row) × Row) × Row => z.1.1.2 :=
      PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
    have j : PolyRaw fun z : ((A × Row) × Row) × Row => z.1.2 := PolyRaw.fst.comp PolyRaw.snd
    have k : PolyRaw fun z : ((A × Row) × Row) × Row => z.2 := PolyRaw.snd
    refine (Test.le (i.comp PolyRaw.snd) (j.comp PolyRaw.snd)).imp
      ((Test.le (j.comp PolyRaw.snd) (k.comp PolyRaw.snd)).imp (Test.every (i.comp PolyRaw.fst) ?_))
    exact (Test.mem PolyRaw.snd (PolyRaw.fst.comp (k.comp PolyRaw.fst))).imp
      (Test.mem PolyRaw.snd (PolyRaw.fst.comp (j.comp PolyRaw.fst)))

private theorem testAccepts : Test Accepts := by
  have n : PolyRaw fun p : Data => p.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have e : PolyRaw fun p : Data => p.1.2.1 := PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have k : PolyRaw fun p : Data => p.1.2.2 := PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)
  have a : PolyRaw fun p : Data => arcs p.1.2.1 :=
    e.append (e.listMap (f := fun _ u => u.swap)
      ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.fst)))
  exact (testSimple n e).both ((Test.lt (PolyRaw.const 0) k).both
    ((testCuts a (PolyRaw.snd.comp PolyRaw.fst)).both
      (testBags a k (PolyRaw.snd.comp PolyRaw.snd))))

end Tests

/-! ### Decoding and verification on arbitrary bit strings -/

open Classical in
private noncomputable def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Data) (delimit q.1 ++ q.2)).elim false (fun p => decide (Accepts p))

private theorem polyVerify : IsPolyTime verify := by
  have cn := polyCanonical_nat
  have cr := polyCanonical_list (polyCanonical_list cn)
  have hc : PolyCanonical Data := polyCanonical_prod
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyCanonical_prod cr cr)
  have dn := polyDecodable_nat
  have dr := polyDecodable_list (polyDecodable_list dn)
  have hd : PolyDecodable Data := polyDecodable_prod
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyDecodable_prod dr dr)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
      (PolyRaw.decodeElim hc hd testAccepts false)) fun q => ?_
  simp only [verify, PolyRaw.encode_prod, Function.comp_apply, firstFrame_delimit,
    afterFrame_delimit, StreamScan.unframeBits_encode]

/-- **PATHWIDTH OF DISTANCE-HEREDITARY GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem pathwidthDistanceHereditaryGraphs_mem_NP :
    pathwidthDistanceHereditaryGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  have pair (w : List Bool) : bitDecode (α := Data) (delimit x ++ w) =
      (bitDecode x).bind fun i => (bitDecode w).map fun c => (i, c) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  cases hx : bitDecode (α := Instance) x with
  | none => simp [pathwidthDistanceHereditaryGraphsDec, hx, verify, pair]
  | some i =>
    simp only [pathwidthDistanceHereditaryGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, by simp [verify, pair, hx, hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Rows × Rows) w with
      | none => simp [verify, pair, hx, hw] at hv
      | some c => exact sound (c := c) (by simpa [verify, pair, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.PathwidthDistanceHereditaryGraphs
