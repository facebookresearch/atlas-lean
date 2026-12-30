/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumTSpannerDefs

/-!
# Testing stretch with integer potentials

Distances truncated at a finite threshold are integer potentials, even on disconnected
subgraphs. Thus one can certify stretch by reasoning only about differences of labels on
listed edges. This also lets us express intermediate problems with some edges already paid for.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction

open Cslib.Complexity.Karp (edgeGraph)

/-- A list of edges specified by their two natural-number labels. -/
abbrev Edges := List (ℕ × ℕ)

/-- The labels at the ends differ by at most `r`. -/
def Close (r a b : ℕ) : Prop := a ≤ b + r ∧ b ≤ a + r

/-- All the listed edges have label difference at most `r`. -/
def Lip (r : ℕ) (d : ℕ → ℕ) (E : Edges) : Prop := ∀ e ∈ E, Close r (d e.1) (d e.2)

/-- Select at most `k` edges of `E` so that every integer labelling with differences at
most one on the selected edges and the free edges `R` has differences at most `t` on `E`. -/
def Sol (t k : ℕ) (R E : Edges) : Prop :=
  ∃ B, B.Sublist E ∧ B.length ≤ k ∧ ∀ d, Lip 1 d R → Lip 1 d B → Lip t d E

/-- A simple ascending edge list on a nonempty interval, with a predecessor at every
positive label. -/
structure Valid (n : ℕ) (E : Edges) : Prop where
  pos : 0 < n
  nodup : E.Nodup
  ends : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n
  pred : ∀ j, 0 < j → j < n → ∃ i, (i, j) ∈ E

variable {n r t k : ℕ} {E B : Edges} {d : ℕ → ℕ}

theorem lip_append {A : Edges} : Lip r d (A ++ E) ↔ Lip r d A ∧ Lip r d E := by
  simp [Lip, or_imp, forall_and]

private def vertex (hn : 0 < n) (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt a hn⟩

private theorem val_vertex (hn : 0 < n) {i : ℕ} (hi : i < n) : (vertex hn i).val = i :=
  Nat.mod_eq_of_lt hi

private theorem listed (h : Valid n E) {e : ℕ × ℕ} (he : e ∈ E) :
    (edgeGraph n E).Adj (vertex h.pos e.1) (vertex h.pos e.2) := by
  obtain ⟨hlt, hb⟩ := h.ends e he
  rw [edgeGraph, SimpleGraph.fromRel_adj, ne_eq, ← Fin.val_inj,
    val_vertex _ (hlt.trans hb), val_vertex _ hb]
  exact ⟨hlt.ne, Or.inl he⟩

private theorem connected (h : Valid n E) : (edgeGraph n E).Connected := by
  have reach (j : ℕ) (hj : j < n) :
      (edgeGraph n E).Reachable (vertex h.pos 0) (vertex h.pos j) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hz : j = 0
      · subst j; exact .rfl
      obtain ⟨i, he⟩ := h.pred j (Nat.pos_of_ne_zero hz) hj
      have hi : i < j := (h.ends _ he).1
      exact (ih i hi (hi.trans hj)).trans (listed h he).reachable
  refine (edgeGraph n E).connected_iff_exists_forall_reachable.mpr ⟨vertex h.pos 0, fun j => ?_⟩
  simpa only [show vertex h.pos j.val = j from Fin.ext (val_vertex _ j.isLt)] using reach _ j.isLt

private def key (hn : 0 < n) (e : ℕ × ℕ) := s(vertex hn e.1, vertex hn e.2)

private theorem count (h : Valid n E) (hs : B.Sublist E) :
    (key h.pos '' (B.toFinset : Set (ℕ × ℕ))).ncard = B.length := by
  have hi : Set.InjOn (key h.pos) (B.toFinset : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ ha ⟨c, f⟩ hc he
    obtain ⟨hab, hb⟩ : a < b ∧ b < n := h.ends _ (hs.subset (List.mem_toFinset.mp ha))
    obtain ⟨hcf, hf⟩ : c < f ∧ f < n := h.ends _ (hs.subset (List.mem_toFinset.mp hc))
    simp only [key, Sym2.eq_iff, ← Fin.val_inj, val_vertex _ hb, val_vertex _ hf,
      val_vertex _ (hab.trans hb), val_vertex _ (hcf.trans hf)] at he
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [hi.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup (h.nodup.sublist hs)]

private theorem bound_walk {H : SimpleGraph (Fin n)}
    (h : ∀ u v : Fin n, H.Adj u v → d v.val ≤ d u.val + r) {u v} (p : H.Walk u v) :
    d v.val ≤ d u.val + r * p.length := by
  induction p with
  | nil => simp
  | cons ha p ih =>
    have := h _ _ ha
    rw [SimpleGraph.Walk.length_cons, Nat.mul_succ]
    omega

private theorem on_graph (hd : Lip r d B) (u v : Fin n) (h : (edgeGraph n B).Adj u v) :
    d v.val ≤ d u.val + r := by
  rw [edgeGraph, SimpleGraph.fromRel_adj] at h
  exact h.2.elim (fun he => (hd _ he).2) (fun he => (hd _ he).1)

private theorem of_feasible (h : Valid n E) (hf : MinimumTSpannerFeasible t (n, E, k)) :
    Sol t k [] E := by
  classical
  obtain ⟨H, hle, hc, hd⟩ := hf
  let B := E.filter fun e => decide (key h.pos e ∈ H.edgeSet)
  have hs : B.Sublist E := List.filter_sublist
  refine ⟨B, hs, ?_, fun d _ hb e he => ?_⟩
  · rw [← count h hs]
    apply le_trans (Set.ncard_mono ?_) hc
    rintro _ ⟨e, hm, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
  · have hl (u v : Fin n) (ha : H.Adj u v) : d v.val ≤ d u.val + 1 := by
      have hg : (edgeGraph n E).Adj u v := by
        exact (show H ≤ edgeGraph n E from ‹H ≤ Graph (n, E, k)›) ha
      have hk (x y : Fin n) (hm : (x.val, y.val) ∈ E) (hx : H.Adj x y) :
          (x.val, y.val) ∈ B := by
        have heq (a : Fin n) : vertex h.pos a.val = a := Fin.ext (val_vertex _ a.isLt)
        simp only [B, List.mem_filter, hm, true_and, decide_eq_true_eq, key, heq,
          SimpleGraph.mem_edgeSet, hx]
      rw [edgeGraph, SimpleGraph.fromRel_adj] at hg
      exact hg.2.elim (fun m => (hb _ (hk _ _ m ha)).2) (fun m => (hb _ (hk _ _ m ha.symm)).1)
    let u := vertex h.pos e.1
    let v := vertex h.pos e.2
    have hv : H.edist u v ≤ t := by
      have hh : H.edist u v ≤ (t : ℕ∞) * (edgeGraph n E).edist u v := hd u v
      rwa [SimpleGraph.edist_eq_one_iff_adj.mpr (listed h he), mul_one] at hh
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (hv.trans_lt (ENat.natCast_lt_top _)).ne
    have ht : p.length ≤ t := ENat.natCast_le_natCast.mp (hp.trans_le hv)
    have h₁ := bound_walk hl p
    have h₂ := bound_walk hl p.reverse
    obtain ⟨he₁, he₂⟩ := h.ends e he
    simp only [u, v, val_vertex _ (he₁.trans he₂), val_vertex _ he₂,
      SimpleGraph.Walk.length_reverse, one_mul] at h₁ h₂
    unfold Close; omega

private theorem feasible_of_sol (h : Valid n E) (hs : Sol t k [] E) :
    MinimumTSpannerFeasible t (n, E, k) := by
  obtain ⟨B, hb, hk, hf⟩ := hs
  let H := edgeGraph n B
  refine ⟨H, ?_, ?_, fun u v => ?_⟩
  · intro u v ha
    change (edgeGraph n B).Adj u v at ha
    change (edgeGraph n E).Adj u v
    simp only [edgeGraph, SimpleGraph.fromRel_adj] at ha ⊢
    exact ⟨ha.1, ha.2.imp (fun m => hb.subset m) (fun m => hb.subset m)⟩
  · rw [← count h hb] at hk
    apply le_trans (Set.ncard_mono ?_) hk
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      have heq (x : Fin n) : vertex h.pos x.val = x := Fin.ext (val_vertex _ x.isLt)
      simp only [H, SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
      rintro ⟨-, hm | hm⟩
      · exact ⟨_, List.mem_toFinset.mpr hm, by simp only [key, heq]⟩
      · exact ⟨_, List.mem_toFinset.mpr hm, by simp only [key, heq]; exact Sym2.eq_swap⟩
  · obtain ⟨p, hp⟩ := (connected h).exists_walk_length_eq_edist u v
    let M : ℕ∞ := ↑(t * p.length + 1)
    let d (i : ℕ) := (min (H.edist u (vertex h.pos i)) M).toNat
    have de (i : ℕ) : (d i : ℕ∞) = min (H.edist u (vertex h.pos i)) M :=
      ENat.natCast_toNat ((min_le_right _ _).trans_lt (ENat.natCast_lt_top _)).ne
    have step (a b : ℕ) (ha : H.Adj (vertex h.pos a) (vertex h.pos b)) : d b ≤ d a + 1 := by
      apply ENat.natCast_le_natCast.mp
      rw [Nat.cast_add, Nat.cast_one, de, de]
      rcases le_total (H.edist u (vertex h.pos a)) M with h₁ | h₁
      · rw [min_eq_left h₁, ← SimpleGraph.edist_eq_one_iff_adj.mpr ha]
        exact (min_le_left _ _).trans SimpleGraph.edist_triangle
      · rw [min_eq_right h₁]; exact (min_le_right _ _).trans le_self_add
    have hl : Lip 1 d B := by
      intro e he
      obtain ⟨he₁, he₂⟩ := h.ends _ (hb.subset he)
      have ha : H.Adj (vertex h.pos e.1) (vertex h.pos e.2) := by
        rw [show H = edgeGraph n B from rfl, edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
          ← Fin.val_inj, val_vertex _ (he₁.trans he₂), val_vertex _ he₂]
        exact ⟨he₁.ne, Or.inl he⟩
      exact ⟨step _ _ ha.symm, step _ _ ha⟩
    have bound := bound_walk (on_graph (hf d (by simp [Lip]) hl)) p
    have heq (x : Fin n) : vertex h.pos x.val = x := Fin.ext (val_vertex _ x.isLt)
    have hzero : d u.val = 0 := by simp [d, heq]
    rw [hzero, zero_add] at bound
    have hv := ENat.natCast_le_natCast.mpr bound
    rw [de, heq] at hv
    have hm : (↑(t * p.length) : ℕ∞) < M := by unfold M; exact_mod_cast Nat.lt_succ_self _
    change H.edist u v ≤ (t : ℕ∞) * (edgeGraph n E).edist u v
    rw [← hp, ← Nat.cast_mul]
    exact (min_le_iff.mp hv).resolve_right hm.not_ge

/-- On a valid list with positive budget, the potential test is equivalent to the decision
problem's well-formedness and all-pairs stretch condition. -/
theorem valid_iff (h : Valid n E) (hk : 0 < k) :
    WellFormed (n, E, k) ∧ MinimumTSpannerFeasible t (n, E, k) ↔ Sol t k [] E := by
  refine ⟨fun a => of_feasible h a.2, fun a => ⟨⟨⟨h.nodup, ?_⟩, connected h, hk⟩,
    feasible_of_sol h a⟩⟩
  intro e he
  obtain ⟨hlt, hb⟩ := h.ends e he
  exact ⟨hlt.trans hb, hb, hlt.ne, fun hr => hlt.not_gt (h.ends _ hr).1⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction
