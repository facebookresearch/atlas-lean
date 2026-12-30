/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFreeDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to BIPARTITE SUBGRAPH on triangle-free graphs of maximum degree 3

Reduce from SIMPLE MAX CUT of maximum degree three. Subdivide each edge twice, labeling the
new vertices by the two orientations of the edge. Old degrees stay unchanged, and the only
possible neighbors of a new vertex are its owner and its mate. A cut gains at most two edges
per path, with equality simultaneously on all paths by coloring each new vertex opposite its
owner. The reduction processes only the listed edges, not the full binary vertex range.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding
open MaxCut (MaxCutInstance MaxCutFeasible)

private abbrev Edge := ℕ × ℕ
private abbrev Simple (n : ℕ) (es : List Edge) := MaxCut.WellFormed (n, es, 0)

private def port (n u v : ℕ) := n + (n * u + v)

private def path (n : ℕ) (e : Edge) : List Edge :=
  let a := port n e.1 e.2
  let b := port n e.2 e.1
  [(e.1, a), (a, b), (e.2, b)]

variable {n u v s t : ℕ} {es : List Edge}

private lemma port_lt (hu : u < n) (hv : v < n) : port n u v < n + n * n := by
  have h := Nat.mul_le_mul_left n hu
  rw [Nat.mul_succ] at h
  unfold port
  omega

private lemma owner (u : ℕ) (hv : v < n) : (port n u v - n) / n = u := by
  simp [port, Nat.mul_add_div (Nat.zero_lt_of_lt hv), Nat.div_eq_of_lt hv]

private lemma port_eq (hv : v < n) (ht : t < n) :
    port n u v = port n s t ↔ u = s ∧ v = t := by
  constructor
  · intro h
    have hu : u = s := by rw [← owner u hv, h, owner s ht]
    exact ⟨hu, by simpa [port, hu] using h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### Simplicity in both directions -/

private lemma simple_paths (h : Simple n es) : Simple (n + n * n) (es.flatMap (path n)) := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · rintro ⟨u, v⟩ he
      obtain ⟨hu, hv, hne, -⟩ := h.2 _ he
      have hpu : u < port n u v := lt_of_lt_of_le hu (Nat.le_add_right _ _)
      have hpv : v < port n u v := lt_of_lt_of_le hv (Nat.le_add_right _ _)
      simp [path, hne, hpu.ne, hpv.ne']
    · apply h.1.pairwise_of_forall_ne
      rintro ⟨u, v⟩ he ⟨s, t⟩ hf hne
      obtain ⟨hu, hv, -, hrev⟩ := h.2 _ he
      obtain ⟨hs, ht, -, -⟩ := h.2 _ hf
      have hn : (v, u) ≠ (s, t) := fun eq => hrev (eq.symm ▸ hf)
      apply List.disjoint_left.mpr
      rintro ⟨x, y⟩ ha hb
      have hy : y = port n u v ∨ y = port n v u := by simp [path] at ha; tauto
      have hz : y = port n s t ∨ y = port n t s := by simp [path] at hb; tauto
      rcases hy with rfl | rfl <;>
        simp only [port_eq hv ht, port_eq hv hs, port_eq hu ht, port_eq hu hs] at hz <;>
        grind
  · rintro e he
    obtain ⟨⟨u, v⟩, huv, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hu, hv, hne, hrev⟩ := h.2 _ huv
    have hpu := port_lt hu hv
    have hpv := port_lt hv hu
    have ha : n ≤ port n u v := Nat.le_add_right _ _
    have hb : n ≤ port n v u := Nat.le_add_right _ _
    have hab : port n u v ≠ port n v u := fun eq => hne ((port_eq hv hu).mp eq).1
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he
    refine ⟨by rcases he with rfl | rfl | rfl <;> dsimp <;> omega,
      by rcases he with rfl | rfl | rfl <;> dsimp <;> omega,
      by rcases he with rfl | rfl | rfl <;> dsimp <;> omega, ?_⟩
    intro hr
    obtain ⟨⟨s, t⟩, hst, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨hs, ht, -, -⟩ := h.2 _ hst
    have hc : n ≤ port n s t := Nat.le_add_right _ _
    have hd : n ≤ port n t s := Nat.le_add_right _ _
    have hn : port n v u ≠ port n s t := by
      intro eq
      obtain ⟨rfl, rfl⟩ := (port_eq hu ht).mp eq
      exact hrev hst
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hr
    grind

-- Repeated or reversed input edges repeat an outer edge, and a loop repeats a port.
private lemma simple_of_paths (bound : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : Simple (n + n * n) (es.flatMap (path n))) : Simple n es := by
  have hd := (List.nodup_flatMap.mp h.1).2
  have noLoop : ∀ e ∈ es, e.1 ≠ e.2 := by
    rintro ⟨u, v⟩ he (eq : u = v)
    subst v
    exact (h.2 (port n u u, port n u u)
      (List.mem_flatMap.mpr ⟨(u, u), he, by simp [path]⟩)).2.2.1 rfl
  have noReverse : es.Pairwise (fun a b => (a.2, a.1) ≠ b) := by
    apply hd.imp
    rintro ⟨u, v⟩ b hab rfl
    exact hab (show (u, port n u v) ∈ path n (u, v) by simp [path]) (by simp [path])
  refine ⟨hd.imp ?_, fun e he => ⟨(bound _ he).1, (bound _ he).2, noLoop e he, ?_⟩⟩
  · rintro ⟨u, v⟩ b hab rfl
    exact hab (show (u, port n u v) ∈ path n (u, v) by simp [path]) (by simp [path])
  · intro hr
    have flip := noReverse.imp (S := flip (fun a b : Edge => (a.2, a.1) ≠ b)) (by
      rintro ⟨u, v⟩ ⟨s, t⟩ hne eq
      exact hne (congrArg Prod.swap eq.symm))
    exact noReverse.forall_of_forall_of_flip (fun a ha eq =>
      noLoop a ha (congrArg Prod.snd eq)) flip he hr rfl

/-! ### Neighborhoods in the subdivision -/

private def old (a : Fin n) : Fin (n + n * n) := ⟨a, by omega⟩
private def mid (a b : Fin n) : Fin (n + n * n) := ⟨port n a b, port_lt a.isLt b.isLt⟩

private lemma old_ne_mid (a b c : Fin n) : old a ≠ mid b c :=
  ne_of_apply_ne Fin.val (ne_of_lt (lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)))

private lemma mid_eq {a b c d : Fin n} : mid a b = mid c d ↔ a = c ∧ b = d := by
  rw [Fin.ext_iff, Fin.ext_iff (a := a), Fin.ext_iff (a := b)]
  exact port_eq b.isLt d.isLt

private abbrev subdiv (n : ℕ) (es : List Edge) := edgeGraph (n + n * n) (es.flatMap (path n))

variable {x y : Fin (n + n * n)}

private lemma adj_cases (h : Simple n es) (hxy : (subdiv n es).Adj x y) :
    ∃ a b : Fin n, (edgeGraph n es).Adj a b ∧
      ((x = old a ∧ y = mid a b) ∨ (x = mid a b ∧ y = old a) ∨ (x = mid a b ∧ y = mid b a)) := by
  rw [subdiv, edgeGraph, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨⟨u, v⟩, huv, huv'⟩ : ∃ e ∈ es, (x.val, y.val) ∈ path n e ∨ (y.val, x.val) ∈ path n e := by
    rcases hxy.2 with he | he <;> obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp he
    · exact ⟨e, he, .inl hp⟩
    · exact ⟨e, he, .inr hp⟩
  obtain ⟨hu, hv, hne, -⟩ := h.2 _ huv
  let a : Fin n := ⟨u, hu⟩
  let b : Fin n := ⟨v, hv⟩
  have hab : (edgeGraph n es).Adj a b := by
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨ne_of_apply_ne Fin.val hne, .inl huv⟩
  simp only [path, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at huv'
  rcases huv' with ((⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hy, hx⟩ | ⟨hy, hx⟩ | ⟨hy, hx⟩))
  · exact ⟨a, b, hab, .inl ⟨Fin.ext hx, Fin.ext hy⟩⟩
  · exact ⟨a, b, hab, .inr (.inr ⟨Fin.ext hx, Fin.ext hy⟩)⟩
  · exact ⟨b, a, hab.symm, .inl ⟨Fin.ext hx, Fin.ext hy⟩⟩
  · exact ⟨a, b, hab, .inr (.inl ⟨Fin.ext hx, Fin.ext hy⟩)⟩
  · exact ⟨b, a, hab.symm, .inr (.inr ⟨Fin.ext hx, Fin.ext hy⟩)⟩
  · exact ⟨b, a, hab.symm, .inr (.inl ⟨Fin.ext hx, Fin.ext hy⟩)⟩

private lemma adj_mid (h : Simple n es) {a b : Fin n} (hy : (subdiv n es).Adj (mid a b) y) :
    y = old a ∨ y = mid b a := by
  obtain ⟨c, d, -, he⟩ := adj_cases h hy
  simp only [(old_ne_mid c a b).symm, mid_eq (a := a) (b := b) (c := c) (d := d)] at he
  grind

open Classical in
private lemma degree_old (h : Simple n es) (a : Fin n) :
    (edgeGraph n es).degree a = (subdiv n es).degree (old a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun b _ => mid a b)
  · intro b hb
    rw [SimpleGraph.mem_neighborFinset, edgeGraph, SimpleGraph.fromRel_adj] at hb
    rw [SimpleGraph.mem_neighborFinset, subdiv, edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨old_ne_mid _ _ _, .inl (List.mem_flatMap.mpr ?_)⟩
    rcases hb.2 with he | he
    · exact ⟨_, he, by simp [path, old, mid]⟩
    · exact ⟨_, he, by simp [path, old, mid]⟩
  · exact fun _ _ _ _ eq => (mid_eq.mp eq).2
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨c, d, hcd, he⟩ := adj_cases h hy
    simp only [old_ne_mid, false_and, or_self, or_false] at he
    have hac : a = c := by simpa [old, Fin.ext_iff] using he.1
    subst c
    refine ⟨d, ?_, he.2.symm⟩
    rwa [SimpleGraph.mem_neighborFinset]

open Classical in
private lemma degree_bound (h : Simple n es) (hd : ∀ a, (edgeGraph n es).degree a ≤ 3)
    (x : Fin (n + n * n)) : (subdiv n es).degree x ≤ 3 := by
  by_cases hx : ∃ a : Fin n, x = old a
  · obtain ⟨a, rfl⟩ := hx
    exact (degree_old h a) ▸ hd a
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hn : ((subdiv n es).neighborFinset x).Nonempty
  · obtain ⟨y, hy⟩ := hn
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨a, b, -, he⟩ := adj_cases h hy
    have hx' : x = mid a b := he.elim (fun ho => (hx ⟨a, ho.1⟩).elim) (Or.rec And.left And.left)
    subst x
    have hs : (subdiv n es).neighborFinset (mid a b) ⊆ {old a, mid b a} := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      simpa using adj_mid h hz
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by simp))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private lemma triangle_free (h : Simple n es) : (subdiv n es).CliqueFree 3 := by
  have notAdj {a b : Fin n} (hne : a ≠ b) : ¬ (subdiv n es).Adj (old a) (mid b a) := by
    intro he
    rcases adj_mid h he.symm with eq | eq
    · exact hne (by simpa [old, Fin.ext_iff] using eq)
    · exact old_ne_mid _ _ _ eq
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨a, b, hab, he⟩ := adj_cases h hxy
  rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rcases adj_mid h hyz with rfl | rfl
    · exact hxz.ne rfl
    · exact notAdj hab.ne hxz
  · rcases adj_mid h hxz with rfl | rfl
    · exact hyz.ne rfl
    · exact notAdj hab.ne hyz
  · rcases adj_mid h hxz with rfl | rfl
    · exact notAdj hab.ne hyz.symm
    · exact hyz.ne rfl

/-! ### Cuts and bipartite sublists -/

private def crosses (c : ℕ → Fin 2) (e : Edge) : Bool := decide (c e.1 ≠ c e.2)

private def score (c : ℕ → Fin 2) (es : List Edge) := es.countP (crosses c)

private lemma length_le_score {cut : List Edge} (hc : cut.Sublist es) {c : ℕ → Fin 2}
    (h : ∀ e ∈ cut, c e.1 ≠ c e.2) : cut.length ≤ score c es := by
  have hf : cut.filter (crosses c) = cut := List.filter_eq_self.mpr fun e he =>
    decide_eq_true (h e he)
  rw [score, List.countP_eq_length_filter]
  simpa only [hf] using (hc.filter (crosses c)).length_le

variable {k : ℕ}

private lemma cut_iff (h : Simple n es) :
    MaxCutFeasible (n, es, k) ↔ ∃ c, k ≤ score c es := by
  constructor
  · rintro ⟨S, -, cut, hc, hk, hs⟩
    refine ⟨fun i => if i ∈ S then 0 else 1, hk.trans (length_le_score hc ?_)⟩
    intro e he
    rcases hs e he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]
  · rintro ⟨c, hk⟩
    rw [score, List.countP_eq_length_filter] at hk
    refine ⟨(Finset.range n).filter (fun i => c i = 0),
      fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
      _, List.filter_sublist, hk, ?_⟩
    intro e he
    obtain ⟨he, hc⟩ := List.mem_filter.mp he
    obtain ⟨hu, hv, -, -⟩ := h.2 _ he
    simp only [Finset.mem_filter, Finset.mem_range, hu, hv, true_and]
    have two : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by decide
    exact two _ _ (of_decide_eq_true hc)

private lemma bipartite_iff (h : Simple n es) :
    BipartiteSubgraphDegreeThreeTriangleFreeFeasible (n, es, k) ↔ ∃ c, k ≤ score c es := by
  constructor
  · rintro ⟨cut, hs, hk, ⟨col⟩⟩
    refine ⟨fun i => if hi : i < n then col ⟨i, hi⟩ else 0, hk.trans (length_le_score hs ?_)⟩
    intro e he
    obtain ⟨hu, hv, hne, -⟩ := h.2 _ (hs.subset he)
    rw [dite_eq_left hu, dite_eq_left hv]
    apply col.valid
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨ne_of_apply_ne Fin.val hne, .inl he⟩
  · rintro ⟨c, hk⟩
    rw [score, List.countP_eq_length_filter] at hk
    refine ⟨_, List.filter_sublist, hk, ⟨SimpleGraph.Coloring.mk (fun a => c a.val) ?_⟩⟩
    intro a b hab
    rw [edgeGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with he | he
    · exact of_decide_eq_true (List.mem_filter.mp he).2
    · exact Ne.symm (of_decide_eq_true (List.mem_filter.mp he).2)

-- Three changes of color force different endpoints.
private lemma score_le (n : ℕ) (c : ℕ → Fin 2) (es : List Edge) :
    score c (es.flatMap (path n)) ≤ score c es + 2 * es.length := by
  have three : ∀ a b p q : Fin 2,
      (if b ≠ q then 1 else 0) + (if p ≠ q then 1 else 0) + (if a ≠ p then 1 else 0) ≤
        (if a ≠ b then 1 else 0) + 2 := by decide
  induction es with
  | nil => simp [score]
  | cons e es ih =>
    have hp := three (c e.1) (c e.2) (c (port n e.1 e.2)) (c (port n e.2 e.1))
    simp only [score, List.flatMap_cons, path, List.cons_append, List.nil_append,
      List.countP_cons, crosses, decide_eq_true_eq, List.length_cons] at ih ⊢
    omega

private def extend (n : ℕ) (c : ℕ → Fin 2) (i : ℕ) : Fin 2 :=
  if i < n then c i else (c ((i - n) / n)).rev

private lemma score_extend (c : ℕ → Fin 2) (bound : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    score (extend n c) (es.flatMap (path n)) = score c es + 2 * es.length := by
  have hp (a b : ℕ) (hb : b < n) : extend n c (port n a b) = (c a).rev := by
    have h : n ≤ port n a b := Nat.le_add_right _ _
    rw [extend, ite_eq_right (not_lt_of_ge h), owner a hb]
  have hrev : ∀ a : Fin 2, ¬ a = a.rev := by decide
  induction es with
  | nil => simp [score]
  | cons e es ih =>
    obtain ⟨hu, hv⟩ := bound e (by simp)
    specialize ih (fun f hf => bound f (List.mem_cons_of_mem _ hf))
    simp only [score, List.flatMap_cons, path, List.cons_append, List.nil_append,
      List.countP_cons, crosses, decide_eq_true_eq, List.length_cons, hp _ _ hv, hp _ _ hu,
      show extend n c e.1 = c e.1 from ite_eq_left hu,
      show extend n c e.2 = c e.2 from ite_eq_left hv,
      ne_eq, hrev, not_false_eq_true, ↓reduceIte, Fin.rev_inj] at ih ⊢
    omega

/-! ### The total reduction -/

-- Count out-of-range edges before using the base-n representation of ports.
private def stray (n : ℕ) (e : Edge) : List Bool :=
  if decide (e.1 < n) && decide (e.2 < n) then [] else [true]

private def valid (i : MaxCutInstance) : Bool :=
  decide (0 < i.2.2) && decide ((i.2.1.flatMap (stray i.1)).length = 0)

private def reduce (i : MaxCutInstance) : BipartiteSubgraphDegreeThreeTriangleFreeInstance :=
  if valid i then
    (i.1 + i.1 * i.1, i.2.1.flatMap (path i.1), i.2.2 + 2 * i.2.1.length)
  else (0, [], 0)

private lemma reduce_correct (i : MaxCutInstance) :
    (SimpleMaxCutDegreeThree.WellFormed i ∧
      SimpleMaxCutDegreeThree.SimpleMaxCutDegreeThreeFeasible i) ↔
      WellFormed (reduce i) ∧ BipartiteSubgraphDegreeThreeTriangleFreeFeasible (reduce i) := by
  obtain ⟨n, es, k⟩ := i
  have test : valid (n, es, k) = true ↔ 0 < k ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
      List.flatMap_eq_nil_iff, stray]
    simp
  by_cases hg : valid (n, es, k) = true
  · simp only [reduce, hg, ↓reduceIte]
    obtain ⟨hk, bound⟩ := test.mp hg
    constructor
    · rintro ⟨⟨h, hd, -⟩, hf⟩
      obtain ⟨c, hc⟩ := (cut_iff (k := k) (n := n) (es := es) h).mp hf
      have hs := simple_paths (n := n) (es := es) h
      have ht := (bipartite_iff (k := k + 2 * es.length) hs).mpr
        ⟨extend n c, by rw [score_extend c bound]; omega⟩
      refine ⟨⟨hs, degree_bound h hd, triangle_free h, by dsimp; omega, ?_⟩, ht⟩
      obtain ⟨cut, hsub, hlen, -⟩ := ht
      exact hlen.trans hsub.length_le
    · rintro ⟨⟨hs, hd, -⟩, ht⟩
      have h := simple_of_paths bound hs
      refine ⟨⟨h, fun a => (degree_old h a).le.trans (hd (old a)), hk⟩, (cut_iff h).mpr ?_⟩
      obtain ⟨c, hc⟩ := (bipartite_iff (k := k + 2 * es.length) (simple_paths h)).mp ht
      exact ⟨c, Nat.le_of_add_le_add_right (hc.trans (score_le n c es))⟩
  · rw [reduce, ite_eq_right hg]
    constructor
    · rintro ⟨⟨h, -, hk⟩, -⟩
      exact (hg (test.mpr ⟨hk, fun e he => ⟨(h.2 _ he).1, (h.2 _ he).2.1⟩⟩)).elim
    · rintro ⟨⟨-, -, -, hk, -⟩, -⟩
      exact (Nat.lt_irrefl 0 hk).elim

open Cslib.Complexity.PolynomialEncoding

private lemma poly_reduce : PolyRaw reduce := by
  have hn : PolyRaw fun i : MaxCutInstance => i.1 := PolyRaw.fst
  have he : PolyRaw fun i : MaxCutInstance => i.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw fun i : MaxCutInstance => i.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have hn' : PolyRaw fun q : MaxCutInstance × Edge => q.1.1 := PolyRaw.fst.comp hn
  have hu : PolyRaw fun q : MaxCutInstance × Edge => q.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hv : PolyRaw fun q : MaxCutInstance × Edge => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have bad := PolyRaw.listFlatMap (f := fun i : MaxCutInstance => stray i.1) he
    (PolyRaw.ite (PolyRaw.boolOp (· && ·) ((hu.pair hn').comp PolyRaw.natLt)
      ((hv.pair hn').comp PolyRaw.natLt)) PolyRaw.nil (PolyRaw.const [true]))
  have hg : PolyRaw valid := PolyRaw.boolOp (· && ·)
    (((PolyRaw.const 0).pair hk).comp PolyRaw.natLt)
    (((bad.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq)
  have ha := hn'.natAdd ((hn'.natMul hu).natAdd hv)
  have hb := hn'.natAdd ((hn'.natMul hv).natAdd hu)
  have paths := PolyRaw.listFlatMap (f := fun i : MaxCutInstance => path i.1) he
    (PolyRaw.cons (hu.pair ha) (PolyRaw.cons (ha.pair hb) (PolyRaw.singleton (hv.pair hb))))
  exact PolyRaw.ite hg ((hn.natAdd (hn.natMul hn)).pair
    (paths.pair (hk.natAdd ((PolyRaw.const 2).natMul (he.comp PolyRaw.length)))))
    (PolyRaw.const (0, [], 0))

/-- **SAT reduces to BIPARTITE SUBGRAPH on triangle-free graphs of maximum degree 3.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: derived from Yannakakis (1978), Theorem 13, which states it
for cubic graphs (the edge-deletion "bipartite", i.e. simple max-cut, problem on cubic graphs is
NP-complete); triangles are removed by subdividing every edge twice. -/
public theorem satDec_polyManyOneRed_bipartiteSubgraphDegreeThreeTriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bipartiteSubgraphDegreeThreeTriangleFreeDec := by
  have hc : PolyCanonical MaxCutInstance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable MaxCutInstance := by
    open FrameLoop in
      exact polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
  refine Cslib.Complexity.PolyManyOneRed.trans
    SimpleMaxCutDegreeThree.satDec_polyManyOneRed_simpleMaxCutDegreeThree
    ⟨fun x => bitEncode ((bitDecode (α := MaxCutInstance) x).elim (0, [], 0) reduce),
      (PolyRaw.decodeElim hc hd poly_reduce (0, [], 0)).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none =>
    simp [SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec,
      bipartiteSubgraphDegreeThreeTriangleFreeDec, hx, bitDecode_bitEncode, WellFormed]
  | some i =>
    simp only [SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec,
      bipartiteSubgraphDegreeThreeTriangleFreeDec, hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_correct i)

end MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree
