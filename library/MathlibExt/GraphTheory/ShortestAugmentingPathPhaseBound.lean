/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Combinatorics.Matching.BergeLemma
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.Matching.ShortAugmentingPath
import MathlibExt.Combinatorics.HopcroftKarpAugmentingPathsLengthAddCardInterLe


/-!
# Shortest augmenting path phases

## Main results

`MathlibExt.Combinatorics.Matching.IsShortestAugmentingWalk` specifies minimum edge length.
`MathlibExt.Combinatorics.Matching.IsShortestAugmentingPhase` specifies inclusion-maximal
simultaneous augmentation. `MathlibExt.Combinatorics.Matching.shortest_augmenting_path_phase_bound`
states strict length growth, termination with stationary continuation, and square-root bounds.

J. E. Hopcroft and R. M. Karp, *An n^{5/2} algorithm for maximum matchings in bipartite graphs*,
SIAM Journal on Computing 2 (1973), §2; N. Blum, *Maximum Matching in General Graphs
Without Explicit Consideration of Blossoms Revisited*, https://arxiv.org/abs/1509.04927, §3;
U. Zwick, *Lecture notes on: Maximum matching in bipartite and non-bipartite graphs*, §5;
S. Micali and V. V. Vazirani, *An O(sqrt(|V|) |E|) algorithm for finding maximum matching in
 general graphs*, FOCS (1980).
-/

public section

namespace MathlibExt.Combinatorics.Matching

open MetaMathlibExt
open scoped symmDiff

/-- An augmenting walk of minimum edge length among all augmenting walks for `M`. -/
@[expose] public def IsShortestAugmentingWalk {V : Type*} {G : SimpleGraph V}
    (M : Finset (Sym2 V)) {u v : V} (p : G.Walk u v) : Prop :=
  IsAugmentingWalk M p ∧
    ∀ (a b : V) (q : G.Walk a b), IsAugmentingWalk M q → p.length ≤ q.length

/-- Simultaneous augmentation along an inclusion-maximal family of vertex-disjoint shortest
augmenting walks. The empty family is admissible exactly when there is no shortest augmenting walk;
in that case the matching is unchanged, extending a terminated run without adding augmentation
phases. -/
@[expose] public def IsShortestAugmentingPhase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (M M' : Finset (Sym2 V)) : Prop :=
  ∃ (k : ℕ) (paths : Fin k → (u : V) × (v : V) × G.Walk u v),
    (∀ i, IsShortestAugmentingWalk M (paths i).2.2) ∧
    (∀ i j, i ≠ j → List.Disjoint (paths i).2.2.support (paths j).2.2.support) ∧
    (∀ (u v : V) (p : G.Walk u v), IsShortestAugmentingWalk M p →
      ∃ i, ¬ List.Disjoint p.support (paths i).2.2.support) ∧
    M' = M ∆ (Finset.univ.biUnion fun i => (paths i).2.2.edges.toFinset)

private lemma augmenting_disjoint_symmDiff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (M : Finset (Sym2 V)) {a b u v : V}
    (p : G.Walk a b) (q : G.Walk u v) (hq : IsAugmentingWalk M q)
    (hd : List.Disjoint q.support p.support) :
    IsAugmentingWalk (M ∆ p.edges.toFinset) q := by
  classical
  have mem (e : Sym2 V) (x : V) (hx : x ∈ q.support) (hxe : x ∈ e) :
      e ∈ M ∆ p.edges.toFinset ↔ e ∈ M := by
    have hn : e ∉ p.edges.toFinset := fun he =>
      hd hx (p.mem_support_of_mem_edges (List.mem_toFinset.mp he) hxe)
    simp [Finset.mem_symmDiff, hn]
  have mem' (e : Sym2 V) (he : e ∈ q.edges) : e ∈ M ∆ p.edges.toFinset ↔ e ∈ M :=
    mem e _ (q.mem_support_of_mem_edges he e.out_fst_mem) e.out_fst_mem
  refine ⟨hq.1, hq.2.1,
    fun e he hu => hq.2.2.1 e ((mem e u q.start_mem_support hu).mp he) hu,
    fun e he hv => hq.2.2.2.1 e ((mem e v q.end_mem_support hv).mp he) hv, ?_, hq.2.2.2.2.2⟩
  exact hq.2.2.2.2.1.imp_of_mem_imp fun e f he hf h => by
    simpa only [mem' e he, mem' f hf] using h

private lemma augmenting_support_covered {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (M : Finset (Sym2 V)) {a b : V} (p : G.Walk a b)
    (hp : IsAugmentingWalk M p) :
    ∀ x ∈ p.support, ∃ e ∈ p.edges, e ∈ M ∆ p.edges.toFinset ∧ x ∈ e := by
  obtain ⟨-, -, hu, hv, hchain, hpos⟩ := hp
  intro x hx
  suffices h : ∃ e ∈ p.edges, e ∉ M ∧ x ∈ e by
    obtain ⟨e, he, hm, hxe⟩ := h
    exact ⟨e, he, Finset.mem_symmDiff.mpr (Or.inr ⟨List.mem_toFinset.mpr he, hm⟩), hxe⟩
  by_contra! h
  obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  have hlen := p.length_edges
  have hmem (j : ℕ) (hj : j < p.edges.length) (hx : p.getVert i ∈ p.edges[j]) :
      p.edges[j] ∈ M := by
    by_contra hm
    exact h _ (List.getElem_mem hj) hm hx
  cases i with
  | zero =>
    have h0 : p.getVert 0 ∈ p.edges[0] := by simp [p.getElem_edges]
    exact hu _ (hmem 0 (by omega) h0) (by simpa using h0)
  | succ i =>
    have hl : p.getVert (i + 1) ∈ p.edges[i] := by simp [p.getElem_edges]
    have hlM := hmem i (by omega) hl
    by_cases hnext : i + 1 < p.edges.length
    · exact hchain.getElem i hnext
        (propext (iff_of_true hlM (hmem (i + 1) hnext (by simp [p.getElem_edges]))))
    · exact hv _ hlM (by simpa [p.getVert_of_length_le (by omega : p.length ≤ i + 1)] using hl)

private lemma disjoint_support_of_disjoint_edges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (M : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    {a b u v : V} (p : G.Walk a b) (q : G.Walk u v)
    (hp : IsAugmentingWalk M p) (hq : IsAugmentingWalk (M ∆ p.edges.toFinset) q)
    (hd : Disjoint p.edges.toFinset q.edges.toFinset) :
    List.Disjoint q.support p.support := by
  have hpM := hp.symmDiff_isMatching hMG hM
  have hqM := hq.symmDiff_isMatching hpM.1 hpM.2.1
  intro x hxq hxp
  obtain ⟨e, hep, he, hxe⟩ := augmenting_support_covered M p hp x hxp
  have heq : e ∉ q.edges.toFinset := fun h =>
    Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hep) h
  obtain ⟨f, hfq, hf, hxf⟩ := augmenting_support_covered (M ∆ p.edges.toFinset) q hq x hxq
  have hef : e ≠ f := fun h => heq (h ▸ List.mem_toFinset.mpr hfq)
  exact hqM.2.1 e (Finset.mem_symmDiff.mpr (Or.inl ⟨he, heq⟩)) f hf hef x hxe hxf

private lemma shortest_after_single {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    {a b u v : V} (p : G.Walk a b) (q : G.Walk u v)
    (hp : IsShortestAugmentingWalk M p) (hq : IsAugmentingWalk (M ∆ p.edges.toFinset) q) :
    p.length ≤ q.length ∧ (q.length = p.length →
      IsAugmentingWalk M q ∧ List.Disjoint q.support p.support) := by
  classical
  let := Fintype.ofFinite V
  have hlen := hp.1.length_add_card_inter_le G M hMG hM p hp.2 q hq
  refine ⟨by omega, ?_⟩
  intro heq
  have hinter : p.edges.toFinset ∩ q.edges.toFinset = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  have hd : Disjoint p.edges.toFinset q.edges.toFinset :=
    Finset.disjoint_iff_inter_eq_empty.mpr hinter
  have hs := disjoint_support_of_disjoint_edges M hMG hM p q hp.1 hq hd
  have h := augmenting_disjoint_symmDiff (M ∆ p.edges.toFinset) p q hq hs
  simpa only [symmDiff_assoc, symmDiff_self, symmDiff_bot] using And.intro h hs

private lemma disjoint_edges_of_support {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b u v : V} (p : G.Walk a b) (q : G.Walk u v)
    (hd : List.Disjoint p.support q.support) :
    Disjoint p.edges.toFinset q.edges.toFinset := by
  apply Finset.disjoint_left.mpr
  intro e hp hq
  exact hd (p.mem_support_of_mem_edges (List.mem_toFinset.mp hp) e.out_fst_mem)
    (q.mem_support_of_mem_edges (List.mem_toFinset.mp hq) e.out_fst_mem)

private lemma augment_family {V I : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    (paths : I → (u : V) × (v : V) × G.Walk u v)
    (hp : ∀ i, IsShortestAugmentingWalk M (paths i).2.2)
    (hd : ∀ i j, i ≠ j → List.Disjoint (paths i).2.2.support (paths j).2.2.support)
    {a b : V} (p : G.Walk a b) (hp0 : IsShortestAugmentingWalk M p) (s : Finset I) :
    (∀ e ∈ M ∆ s.biUnion (fun i => (paths i).2.2.edges.toFinset), e ∈ G.edgeSet) ∧
    (∀ e ∈ M ∆ s.biUnion (fun i => (paths i).2.2.edges.toFinset),
      ∀ f ∈ M ∆ s.biUnion (fun i => (paths i).2.2.edges.toFinset),
        e ≠ f → ∀ x : V, x ∈ e → x ∉ f) ∧
    (M ∆ s.biUnion (fun i => (paths i).2.2.edges.toFinset)).card = M.card + s.card ∧
    (∀ i, i ∉ s → IsShortestAugmentingWalk
      (M ∆ s.biUnion (fun i => (paths i).2.2.edges.toFinset)) (paths i).2.2) ∧
    (∀ (u v : V) (q : G.Walk u v),
      IsAugmentingWalk (M ∆ s.biUnion (fun i => (paths i).2.2.edges.toFinset)) q →
      p.length ≤ q.length ∧ (q.length = p.length → IsAugmentingWalk M q ∧
        ∀ i ∈ s, List.Disjoint q.support (paths i).2.2.support)) := by
  classical
  have hlength (i : I) : (paths i).2.2.length = p.length :=
    Nat.le_antisymm ((hp i).2 _ _ p hp0.1) (hp0.2 _ _ _ (hp i).1)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty]
    rw [show M ∆ ∅ = M by simp]
    refine ⟨hMG, hM, by simp, fun i _ => hp i, ?_⟩
    intro u v q hq
    exact ⟨hp0.2 u v q hq, fun _ => ⟨hq, by simp⟩⟩
  | @insert j s hj ih =>
    let U := s.biUnion (fun i => (paths i).2.2.edges.toFinset)
    let T := M ∆ U
    obtain ⟨hTG, hT, hcard, hrest, hafter⟩ := ih
    have hjp := hrest j hj
    have hnew := hjp.1.symmDiff_isMatching hTG hT
    have hdis : Disjoint (paths j).2.2.edges.toFinset U :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun i hi =>
        disjoint_edges_of_support _ _ (hd j i fun h => hj (h ▸ hi))
    have hEq : M ∆ (insert j s).biUnion (fun i => (paths i).2.2.edges.toFinset) =
        T ∆ (paths j).2.2.edges.toFinset := by
      rw [Finset.biUnion_insert, ← Finset.symmDiff_eq_union hdis,
        symmDiff_comm (paths j).2.2.edges.toFinset U, ← symmDiff_assoc]
    rw [hEq]
    refine ⟨hnew.1, hnew.2.1, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj]
      have hc : T.card = M.card + s.card := hcard
      have hn : (T ∆ (paths j).2.2.edges.toFinset).card = T.card + 1 := hnew.2.2
      omega
    · intro i hi
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      refine ⟨augmenting_disjoint_symmDiff T (paths j).2.2 (paths i).2.2
        (hrest i his).1 (hd i j hij), ?_⟩
      intro u v q hq
      simpa only [hlength] using
        (shortest_after_single G T hTG hT (paths j).2.2 q hjp hq).1
    · intro u v q hq
      obtain ⟨hlen, hequal⟩ := shortest_after_single G T hTG hT (paths j).2.2 q hjp hq
      refine ⟨by simpa only [hlength j] using hlen, ?_⟩
      intro hqeq
      obtain ⟨hqT, hqj⟩ := hequal (hqeq.trans (hlength j).symm)
      obtain ⟨hqM, hqs⟩ := (hafter u v q hqT).2 hqeq
      exact ⟨hqM, (Finset.forall_mem_insert _ _ _).mpr ⟨hqj, hqs⟩⟩

private lemma exists_shortest {V : Type*} {G : SimpleGraph V} (M : Finset (Sym2 V))
    (h : ∃ u v : V, ∃ p : G.Walk u v, IsAugmentingWalk M p) :
    ∃ u v : V, ∃ p : G.Walk u v, IsShortestAugmentingWalk M p := by
  obtain ⟨u, v, p, hp⟩ := h
  obtain ⟨⟨u, v, p⟩, hp, hmin⟩ :=
    (measure fun x : (u : V) × (v : V) × G.Walk u v => x.2.2.length).wf.has_min
      {x | IsAugmentingWalk M x.2.2} ⟨⟨u, v, p⟩, hp⟩
  exact ⟨u, v, p, hp, fun a b q hq => not_lt.mp (hmin ⟨a, b, q⟩ hq)⟩

private lemma phase_strict {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (M M' : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    (hphase : IsShortestAugmentingPhase G M M') {a b u v : V}
    (p : G.Walk a b) (q : G.Walk u v)
    (hp : IsShortestAugmentingWalk M p) (hq : IsAugmentingWalk M' q) :
    p.length < q.length := by
  obtain ⟨k, paths, hs, hd, hmax, rfl⟩ := hphase
  have h := (augment_family G M hMG hM paths hs hd p hp Finset.univ).2.2.2.2 u v q hq
  by_contra hlt
  have heq : q.length = p.length := by omega
  obtain ⟨hqM, hdis⟩ := h.2 heq
  have hqs : IsShortestAugmentingWalk M q :=
    ⟨hqM, fun a b r hr => heq ▸ hp.2 a b r hr⟩
  obtain ⟨i, hi⟩ := hmax u v q hqs
  exact hi (hdis i (Finset.mem_univ _))

private lemma phase_progress {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (M M' : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    (hphase : IsShortestAugmentingPhase G M M')
    (hex : ∃ u v : V, ∃ p : G.Walk u v, IsAugmentingWalk M p) :
    M.card < M'.card := by
  obtain ⟨u, v, p, hp⟩ := exists_shortest M hex
  obtain ⟨k, paths, hs, hd, hmax, rfl⟩ := hphase
  obtain ⟨i, _⟩ := hmax u v p hp
  have hcard := (augment_family G M hMG hM paths hs hd p hp Finset.univ).2.2.1
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have := i.isLt
  omega

private lemma phase_stationary {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (M M' : Finset (Sym2 V))
    (hphase : IsShortestAugmentingPhase G M M')
    (h : ¬ ∃ u v : V, ∃ p : G.Walk u v, IsAugmentingWalk M p) : M' = M := by
  obtain ⟨k, paths, hs, _, _, rfl⟩ := hphase
  cases k with
  | zero => simp
  | succ k => exact False.elim (h ⟨_, _, _, (hs 0).1⟩)

private lemma augmenting_length_odd {V : Type*}
    {G : SimpleGraph V} (M : Finset (Sym2 V))
    (hMG : ∀ e ∈ M, e ∈ G.edgeSet)
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    {a b : V} (p : G.Walk a b) (hp : IsAugmentingWalk M p) :
    ∃ r : ℕ, p.length = 2 * r + 1 := by
  classical
  let E := p.edges.toFinset
  have hcard := (hp.symmDiff_isMatching hMG hM).2.2
  change ((M \ E) ∪ (E \ M)).card = M.card + 1 at hcard
  rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff] at hcard
  have hm := Finset.card_sdiff_add_card_inter M E
  have he := Finset.card_sdiff_add_card_inter E M
  rw [Finset.inter_comm E M] at he
  have hE : E.card = p.length := by
    exact (List.toFinset_card_of_nodup
      (SimpleGraph.Walk.edges_nodup_of_support_nodup hp.2.1)).trans
        (SimpleGraph.Walk.length_edges p)
  exact ⟨(M ∩ E).card, by omega⟩

private lemma finish_from {α : Type*} (M : ℕ → Finset α) (s : ℕ)
    (hbound : ∀ i, (M i).card ≤ s)
    (hstep : ∀ i, (M i).card < s → (M i).card < (M (i + 1)).card)
    (hstop : ∀ i, (M i).card = s → M (i + 1) = M i) (r : ℕ) :
    ∃ t, r ≤ t ∧ t ≤ r + (s - (M r).card) ∧ (M t).card = s ∧
      ∀ i, t ≤ i → M i = M t := by
  have hstay (t : ℕ) (ht : (M t).card = s) : ∀ i, t ≤ i → M i = M t := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i _ ih => exact (hstop i (by rw [ih, ht])).trans ih
  induction hd : s - (M r).card using Nat.strong_induction_on generalizing r with
  | _ d ih =>
    have hb := hbound r
    by_cases hr : (M r).card = s
    · exact ⟨r, le_rfl, by omega, hr, hstay r hr⟩
    · have hs := hstep r (by omega)
      obtain ⟨t, hrt, ht, h⟩ := ih _ (by omega) (r + 1) rfl
      exact ⟨t, by omega, by omega, h⟩

private lemma run_length {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (M : ℕ → Finset (Sym2 V))
    (hMG : ∀ i, ∀ e ∈ M i, e ∈ G.edgeSet)
    (hM : ∀ i, ∀ e ∈ M i, ∀ f ∈ M i, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    (hphase : ∀ i, IsShortestAugmentingPhase G (M i) (M (i + 1))) :
    ∀ i (u v : V) (q : G.Walk u v), IsAugmentingWalk (M i) q → 2 * i + 1 ≤ q.length := by
  intro i
  induction i with
  | zero => intro u v q hq; exact hq.2.2.2.2.2
  | succ i ih =>
    intro u v q hq
    have hex : ∃ a b : V, ∃ p : G.Walk a b, IsAugmentingWalk (M i) p := by
      by_contra h
      have heq := phase_stationary G (M i) (M (i + 1)) (hphase i) h
      exact h ⟨u, v, q, heq ▸ hq⟩
    obtain ⟨a, b, p, hp⟩ := exists_shortest (M i) hex
    have hlen := ih a b p hp.1
    have hlt := phase_strict G (M i) (M (i + 1)) (hMG i) (hM i) (hphase i) p q hp hq
    obtain ⟨r, hr⟩ := augmenting_length_odd (M i) (hMG i) (hM i) p hp.1
    obtain ⟨s, hs⟩ := augmenting_length_odd (M (i + 1)) (hMG (i + 1)) (hM (i + 1)) q hq
    omega

private lemma deficit_bound (s m : ℕ) (hm : m ≤ s)
    (hdiv : Nat.ceil (Real.sqrt (s : ℝ)) ≤ m / (s - m)) :
    s - m ≤ Nat.floor (Real.sqrt (s : ℝ)) := by
  have hmul : Nat.ceil (Real.sqrt (s : ℝ)) * (s - m) ≤ m :=
    (Nat.mul_le_mul_right _ hdiv).trans (Nat.div_mul_le_self m (s - m))
  have hceil : s ≤ Nat.ceil (Real.sqrt (s : ℝ)) ^ 2 := by
    exact_mod_cast (Real.sqrt_le_left (Nat.cast_nonneg _)).mp (Nat.le_ceil (Real.sqrt (s : ℝ)))
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, Nat.le_sqrt]
  rcases le_total (s - m) (Nat.ceil (Real.sqrt (s : ℝ))) with h | h
  · exact ((Nat.mul_le_mul_right _ h).trans hmul).trans hm
  · have hsm : s ≤ m := (hceil.trans (by rw [sq]; exact Nat.mul_le_mul_left _ h)).trans hmul
    simp [Nat.sub_eq_zero_of_le hsm]

private lemma vertex_phase_bound (s n t : ℕ) (hsize : 2 * s ≤ n) (hts : t ≤ s)
    (ht : (t : ℝ) ≤ 2 * Real.sqrt (s : ℝ) + 1) :
    (t : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hs := Real.sqrt_nonneg (s : ℝ)
  have hss := Real.sq_sqrt (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have hsize' : 2 * (s : ℝ) ≤ n := by exact_mod_cast hsize
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hn : 5 / 4 * Real.sqrt (s : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have ht' : (t : ℝ) ≤ 5 / 2 * Real.sqrt (s : ℝ) := by
    rcases le_total (Real.sqrt (s : ℝ)) 2 with h | h <;> nlinarith
  linarith

/-- **Hopcroft–Karp phase bound in finite general graphs.** A run starting with the empty
matching and taking inclusion-maximal families of vertex-disjoint shortest augmenting paths
strictly increases shortest augmenting length after each active phase. With `s = N.card` the
matching number and `n = Fintype.card V`, it reaches a maximum matching within
`⌈√s⌉ + ⌊√s⌋` augmentation phases, bounded by `2√s + 1 ≤ √(2n) + 1`. In bipartite graphs it
reaches a maximum matching within `2√n` phases. Length counts edges. Runs are extended by
stationary steps after termination; strict increase compares only existing augmenting paths.
In particular, graphs of matching number zero require zero augmentation phases.

Sources: J. E. Hopcroft and R. M. Karp, *An n^{5/2} algorithm for maximum matchings in bipartite
 graphs*, SIAM Journal on Computing 2 (1973), §2; N. Blum, *Maximum Matching in General Graphs
Without Explicit Consideration of Blossoms Revisited*, https://arxiv.org/abs/1509.04927, §3;
U. Zwick, *Lecture notes on: Maximum matching in bipartite and non-bipartite graphs*, §5;
S. Micali and V. V. Vazirani, *An O(sqrt(|V|) |E|) algorithm for finding maximum matching in
 general graphs*, FOCS (1980).
-/
public theorem shortest_augmenting_path_phase_bound {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (N : Finset (Sym2 V))
    (hNG : ∀ e ∈ N, e ∈ G.edgeSet)
    (hN : ∀ e₁ ∈ N, ∀ e₂ ∈ N, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    (hmax : ∀ N' : Finset (Sym2 V), (∀ e ∈ N', e ∈ G.edgeSet) →
      (∀ e₁ ∈ N', ∀ e₂ ∈ N', e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂) → N'.card ≤ N.card)
    (M : ℕ → Finset (Sym2 V))
    (hMG : ∀ i, ∀ e ∈ M i, e ∈ G.edgeSet)
    (hM : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    (hstart : M 0 = ∅)
    (hphase : ∀ i, IsShortestAugmentingPhase G (M i) (M (i + 1))) :
    (∀ (i : ℕ) (u v a b : V) (p : G.Walk u v) (q : G.Walk a b),
      IsShortestAugmentingWalk (M i) p → IsAugmentingWalk (M (i + 1)) q →
        p.length < q.length) ∧
    (∃ t : ℕ, t ≤ Nat.ceil (Real.sqrt (N.card : ℝ)) + Nat.floor (Real.sqrt (N.card : ℝ)) ∧
      (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t) ∧
    ((Nat.ceil (Real.sqrt (N.card : ℝ)) + Nat.floor (Real.sqrt (N.card : ℝ)) : ℕ) : ℝ) ≤
      2 * Real.sqrt (N.card : ℝ) + 1 ∧
    2 * Real.sqrt (N.card : ℝ) + 1 ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) + 1 ∧
    (G.IsBipartite → ∃ t : ℕ, (t : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ) ∧
      (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t)
    := by
  classical
  have hbound (i : ℕ) : (M i).card ≤ N.card := hmax (M i) (hMG i) (hM i)
  have hno (i : ℕ) (hc : (M i).card = N.card) :
      ¬ ∃ u v : V, ∃ p : G.Walk u v, IsAugmentingWalk (M i) p := by
    apply (berge_iff_not_exists_isAugmentingWalk G (M i) (hMG i) (hM i)).mp
    intro K hKG hK
    rw [hc]
    exact hmax K hKG hK
  have hstep (i : ℕ) (hc : (M i).card < N.card) : (M i).card < (M (i + 1)).card := by
    obtain ⟨u, v, p, hp, _⟩ :=
      exists_isAugmentingWalk_length_le G (M i) N (hMG i) (hM i) hNG hN hc
    exact phase_progress G (M i) (M (i + 1)) (hMG i) (hM i) (hphase i) ⟨u, v, p, hp⟩
  have hstop (i : ℕ) (hc : (M i).card = N.card) : M (i + 1) = M i :=
    phase_stationary G (M i) (M (i + 1)) (hphase i) (hno i hc)
  let r := Nat.ceil (Real.sqrt (N.card : ℝ))
  have hdef : N.card - (M r).card ≤ Nat.floor (Real.sqrt (N.card : ℝ)) := by
    by_cases hc : (M r).card < N.card
    · obtain ⟨u, v, p, hp, hlen⟩ :=
        exists_isAugmentingWalk_length_le G (M r) N (hMG r) (hM r) hNG hN hc
      have hlow := run_length G M hMG hM hphase r u v p hp
      apply deficit_bound N.card (M r).card (hbound r)
      change r ≤ (M r).card / (N.card - (M r).card)
      omega
    · have heq : (M r).card = N.card := by have := hbound r; omega
      simp [heq]
  obtain ⟨t₀, _, ht₀, h₀⟩ := finish_from M N.card hbound hstep hstop 0
  rw [hstart, Finset.card_empty] at ht₀
  obtain ⟨t₁, _, ht₁, h₁⟩ := finish_from M N.card hbound hstep hstop r
  obtain ⟨t, hts, htbound, htc, hstationary⟩ : ∃ t, t ≤ N.card ∧
      t ≤ r + Nat.floor (Real.sqrt (N.card : ℝ)) ∧ (M t).card = N.card ∧
        ∀ i, t ≤ i → M i = M t := by
    rcases le_total t₀ t₁ with h | h
    · exact ⟨t₀, by omega, by omega, h₀⟩
    · exact ⟨t₁, by omega, by omega, h₁⟩
  have hround : ((Nat.ceil (Real.sqrt (N.card : ℝ)) +
      Nat.floor (Real.sqrt (N.card : ℝ)) : ℕ) : ℝ) ≤ 2 * Real.sqrt (N.card : ℝ) + 1 := by
    have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (N.card : ℝ))
    have hf := Nat.floor_le (Real.sqrt_nonneg (N.card : ℝ))
    rw [Nat.cast_add]
    linarith
  have hsize : 2 * N.card ≤ Fintype.card V :=
    twice_card_matching_le G N Finset.univ hNG hN (fun _ _ => Finset.subset_univ _)
  have hsqrt : 2 * Real.sqrt (N.card : ℝ) ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : 2 ^ 2 * N.card ≤ 2 * Fintype.card V)
  have htreal : (t : ℝ) ≤ 2 * Real.sqrt (N.card : ℝ) + 1 :=
    (Nat.cast_le.mpr htbound).trans hround
  refine ⟨?_, ⟨t, htbound, htc, hstationary⟩, hround, by linarith, ?_⟩
  · intro i u v a b p q hp hq
    exact phase_strict G (M i) (M (i + 1)) (hMG i) (hM i) (hphase i) p q hp hq
  · intro _
    exact ⟨t, vertex_phase_bound N.card (Fintype.card V) t hsize hts htreal, htc, hstationary⟩

end MathlibExt.Combinatorics.Matching
