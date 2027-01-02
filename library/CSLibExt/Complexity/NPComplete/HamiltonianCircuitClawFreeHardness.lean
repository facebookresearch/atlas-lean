/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
import MathlibExt.Combinatorics.SimpleGraph.EulerCircuit
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to HAMILTONIAN CIRCUIT for claw-free graphs

This module proves `satDec_polyManyOneRed_hamiltonianCircuitClawFree`: SAT has a polynomial-time
many-one reduction to HAMILTONIAN CIRCUIT for claw-free graphs. The reduction and its proof are
derived here.

## Construction

The reduction composes the library's reduction from SAT to 3-COLOR
(`Cslib.Complexity.Karp.reduceCol`) with a map that sends a graph `G` to the line graph of a
multigraph `root`. Line graphs are claw-free, and this one has a Hamiltonian cycle exactly when
`root` has a closed trail that meets every edge (`exists_trail`, `isHamiltonian_of_trail`).

The multigraph `root` has a central vertex `hub`, a vertex `node v` for each vertex `v` of `G`, and
a vertex `pair e c` for each edge `e` of `G` and each color `c`. The trail visits each of them,
since each has a pendant edge.

* For each vertex `v` and color `c` there is a path from `node v` to `hub`. The trail follows it
  when `v` has color `c`.
* The path crosses a ladder for each edge `e`. A ladder has two rails of three vertices each and
  three rungs, with a pendant edge at the middle of each rung.
* Each ladder has a bypass, which the trail follows when `v` does not have color `c`. It ends at
  `hub`, and starts at `pair e c` if `v` is an end of `e` and at `hub` otherwise.

Such a trail exists exactly when `G` has a proper 3-coloring (`coloring_of_isHamiltonian`,
`isHamiltonian_of_coloring`).

For the bit strings, the vertices of `root` are named by a tag and two unary numbers. `edgesWord`
lists the edges by loops over the vertices and edges of `G`, and `lineInstance` compares the names
of the ends of all pairs of edges.

## References

For the underlying NP-hardness result:

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (problem GT37, HAMILTONIAN CIRCUIT)][garey1979computers] (not read; unverified)
* A. A. Bertossi, "The edge Hamiltonian path problem is NP-complete", Information Processing
  Letters 13 (1981), 157-159 (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open SimpleGraph

/-! ### Hamiltonian line graphs and closed trails -/

section Trail

variable {V E : Type*} (M : EdgeIndexedMultigraph V E)

/-- The multigraph formed by the edges that satisfy `T`. -/
private def part (T : E → Prop) : EdgeIndexedMultigraph V {e // T e} :=
  ⟨fun e => M.ends e, fun e => M.loopless e⟩

private theorem degree_part (T : E → Prop) (x : V) :
    (part M T).degree x = {e | T e ∧ M.Inc x e}.ncard := by
  rw [EdgeIndexedMultigraph.degree, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h, hx⟩ => ⟨h, hx⟩, fun ⟨h, hx⟩ => ⟨h, hx⟩⟩

/-- A Hamiltonian cycle of the line graph gives a closed trail that meets every edge. Consecutive
edges of the cycle share an end; `W` holds these ends, and `T` the edges at which the end
changes. All degrees of `T` are even, every edge has an end in `W`, every vertex of `W` has two
edges, and `T` connects `W`: a set closed under `T` that meets `W` contains `W`. -/
private theorem exists_trail [Fintype E] [DecidableEq E] [Nontrivial E]
    (h : M.lineGraph.IsHamiltonian) : ∃ (T : E → Prop) (W : V → Prop),
      (∀ x, Even ((part M T).degree x)) ∧ (∀ e, ∃ x, W x ∧ M.Inc x e) ∧
      (∀ x, W x → ∃ e f, e ≠ f ∧ M.Inc x e ∧ M.Inc x f) ∧
      ∀ S : V → Prop, (∀ e, T e → ∀ x y, M.Inc x e → M.Inc y e → S x → S y) →
        (∃ x, W x ∧ S x) → ∀ x, W x → S x := by
  classical
  obtain ⟨a, b, p, hab, hp, -⟩ := isHamiltonian_iff_exists_adj_and_isHamiltonian.1 h
  set N := p.length + 1 with hN
  let c : ℕ → E := fun i => p.getVert (i % N)
  have hpos : 0 < N := Nat.succ_pos _
  have hadj (i : ℕ) : M.lineGraph.Adj (c i) (c (i + 1)) := by
    have hi := Nat.mod_lt i hpos
    by_cases hl : i % N + 1 < N
    · have : (i + 1) % N = i % N + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega), Nat.mod_eq_of_lt hl]
      simp only [c, this]
      exact p.adj_getVert_succ (by omega)
    · have h₁ : i % N = p.length := by omega
      have h₂ : (i + 1) % N = 0 := by
        rw [← Nat.mod_add_div i N, h₁, add_right_comm, ← hN, Nat.add_mul_mod_self_left,
          Nat.mod_self]
      simp only [c, h₁, h₂, p.getVert_length, p.getVert_zero]
      exact hab.symm
  have hall (e : E) : ∃ i < N, c i = e := by
    obtain ⟨i, rfl, hi⟩ := (Walk.mem_support_iff_exists_getVert).1 (hp.mem_support e)
    exact ⟨i, by omega, by simp [c, Nat.mod_eq_of_lt (show i < N by omega)]⟩
  have hinj {i j : ℕ} (hij : c i = c j) : i % N = j % N :=
    hp.isPath.getVert_injOn (by have := Nat.mod_lt i hpos; simp; omega)
      (by have := Nat.mod_lt j hpos; simp; omega) hij
  choose w₀ hw₀ using fun i => (hadj i).2
  let w : ℕ → V := fun i => w₀ (i % N)
  have hw₁ (i : ℕ) : M.Inc (w i) (c i) := by
    have := (hw₀ (i % N)).1
    simpa [w, c] using this
  have hw₂ (i : ℕ) : M.Inc (w i) (c (i + 1)) := by
    have := (hw₀ (i % N)).2
    simpa [w, c] using this
  have wper (i k : ℕ) : w (i + N * k) = w i := by simp [w]
  let T : E → Prop := fun e => ∃ i < N, c (i + 1) = e ∧ w i ≠ w (i + 1)
  refine ⟨T, fun x => ∃ i, w i = x, fun x => ?_, fun e => ?_, ?_, fun S hS hx => ?_⟩
  · let P : ℕ → Prop := fun i => w i ≠ w (i + 1) ∧ (w i = x ∨ w (i + 1) = x)
    have himg : {e | T e ∧ M.Inc x e} =
        (fun i => c (i + 1)) '' ((Finset.range N).filter P : Set ℕ) := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨i, hi, rfl, hne⟩, hx⟩
        refine ⟨i, ⟨hi, hne, ?_⟩, rfl⟩
        have h₁ := hw₂ i
        have h₂ := hw₁ (i + 1)
        rw [EdgeIndexedMultigraph.inc_iff] at h₁ h₂ hx
        rw [(Sym2.mem_and_mem_iff hne).1 ⟨h₁, h₂⟩, Sym2.mem_iff] at hx
        exact hx.imp Eq.symm Eq.symm
      · rintro ⟨i, ⟨hi, hne, hx⟩, rfl⟩
        refine ⟨⟨i, hi, rfl, hne⟩, ?_⟩
        rcases hx with rfl | rfl
        · exact hw₂ i
        · exact hw₁ (i + 1)
    have hci : Set.InjOn (fun i => c (i + 1)) ((Finset.range N).filter P : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      have := Nat.ModEq.add_right_cancel' 1 (hinj hij)
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at this
    rw [degree_part, himg, hci.ncard_image, Set.ncard_coe_finset,
      Finset.card_filter]
    let q : ℕ → ℕ := fun i => if w i = x then 1 else 0
    have hterm (i : ℕ) : (if P i then 1 else 0) + 2 * (q i * q (i + 1)) = q i + q (i + 1) := by
      by_cases h₁ : w i = x <;> by_cases h₂ : w (i + 1) = x
      · simp [P, q, h₁, h₂]
      · simp [P, q, h₁, h₂, Ne.symm h₂]
      · simp [P, q, h₁, h₂]
      · simp [P, q, h₁, h₂]
    have hshift : ∑ i ∈ Finset.range N, q (i + 1) = ∑ i ∈ Finset.range N, q i := by
      have h₁ := Finset.sum_range_succ q N
      have h₂ := Finset.sum_range_succ' q N
      have h₃ : q N = q 0 := by
        have := wper 0 1
        simp only [Nat.zero_add, Nat.mul_one] at this
        simp [q, this]
      omega
    have hsum := Finset.sum_congr (rfl : Finset.range N = _) fun i _ => hterm i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift, ← Finset.mul_sum] at hsum
    simp only [P] at hsum
    rw [Nat.even_iff]
    omega
  · obtain ⟨i, -, rfl⟩ := hall e
    exact ⟨w i, ⟨i, rfl⟩, hw₁ i⟩
  · rintro x ⟨i, rfl⟩
    exact ⟨_, _, (hadj i).1, hw₁ i, hw₂ i⟩
  · obtain ⟨x, ⟨i, rfl⟩, hi⟩ := hx
    have hnext (j : ℕ) (hj : S (w j)) : S (w (j + 1)) := by
      by_cases hne : w j = w (j + 1)
      · rwa [← hne]
      · refine hS (c (j + 1)) ⟨j % N, Nat.mod_lt _ hpos, ?_, ?_⟩ _ _ (hw₂ j) (hw₁ (j + 1)) hj
        · simp [c]
        · simpa [w] using hne
    have hlate (k : ℕ) : S (w (i + k)) := by
      induction k with
      | zero => exact hi
      | succ k ih => exact hnext _ ih
    rintro y ⟨j, rfl⟩
    have h₁ : i ≤ j + N * i := by
      have := Nat.mul_le_mul_right i hpos
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h₁
    rw [← wper j i, hk]
    exact hlate k

/-- The relation between consecutive entries of a list of edges, each with an end it shares with
the next edge. A cyclic order of the edges is a list `h :: t` with `h :: t ++ [h]` a chain. -/
private abbrev Link (a b : E × V) : Prop := M.Inc a.2 a.1 ∧ M.Inc a.2 b.1

/-- An edge at a marked vertex can be inserted into a cyclic order. -/
private theorem insert_edge {h : E × V} {t : List (E × V)}
    (hc : (h :: t ++ [h]).IsChain (Link M)) {f : E} {x : V}
    (hx : x ∈ (h :: t).map Prod.snd) (hf : M.Inc x f) :
    ∃ t', (h :: t' ++ [h]).IsChain (Link M) ∧
      ((h :: t').map Prod.fst).Perm (f :: (h :: t).map Prod.fst) ∧
      ∀ y ∈ (h :: t).map Prod.snd, y ∈ (h :: t').map Prod.snd := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
  obtain ⟨t', ht⟩ : ∃ t', h :: t' = l₁ ++ p :: (f, p.2) :: l₂ := by
    cases l₁ <;> simp_all
  refine ⟨t', ?_, ?_, ?_⟩
  · rw [hl, List.append_assoc, List.cons_append, List.isChain_split] at hc
    rw [ht, List.append_assoc, List.cons_append, List.cons_append, List.isChain_split]
    obtain ⟨b, r, hb⟩ : ∃ b r, l₂ ++ [h] = b :: r := List.exists_cons_of_ne_nil (by simp)
    rw [hb, List.isChain_cons_cons] at hc
    rw [hb, List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨hc.1, ⟨hc.2.1.1, hf⟩, ⟨hf, hc.2.1.2⟩, hc.2.2⟩
  · rw [hl, ht]
    simp only [List.map_append, List.map_cons]
    exact ((List.Perm.swap _ _ _).append_left _).trans List.perm_middle
  · intro y hy
    rw [hl] at hy
    rw [ht]
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hy ⊢
    tauto

private theorem insert_edges (F : List E) {h : E × V} {t : List (E × V)}
    (hc : (h :: t ++ [h]).IsChain (Link M))
    (hF : ∀ f ∈ F, ∃ x ∈ (h :: t).map Prod.snd, M.Inc x f) :
    ∃ t', (h :: t' ++ [h]).IsChain (Link M) ∧
      ((h :: t').map Prod.fst).Perm (F ++ (h :: t).map Prod.fst) := by
  induction F generalizing t with
  | nil => exact ⟨t, hc, .refl _⟩
  | cons f F ih =>
    obtain ⟨x, hx, hf⟩ := hF f List.mem_cons_self
    obtain ⟨t', hc', hp, hs⟩ := insert_edge M hc hx hf
    obtain ⟨t'', hc'', hp'⟩ := ih hc' fun g hg => by
      obtain ⟨y, hy, hg'⟩ := hF g (List.mem_cons_of_mem _ hg)
      exact ⟨y, hs y hy, hg'⟩
    exact ⟨t'', hc'', hp'.trans ((hp.append_left F).trans List.perm_middle)⟩

private theorem walk_links {u v : V} (p : M.IndexedWalk u v) : ∃ l : List (E × V),
    l.map Prod.fst = p.edges ∧ (l ≠ [] → v ∈ l.map Prod.snd) ∧
    (∀ e ∈ p.edges, ∀ x, M.Inc x e → x = u ∨ x ∈ l.map Prod.snd) ∧
    (∀ a ∈ l.head?, M.Inc u a.1) ∧ (l = [] → u = v) ∧
    ∀ q : E × V, M.Inc v q.1 → (l ++ [q]).IsChain (Link M) := by
  induction p with
  | nil v => exact ⟨[], rfl, by simp, by simp, by simp, by simp, fun _ _ => .singleton _⟩
  | @cons u v w e he p ih =>
    obtain ⟨l, hl, hlast, hends, hhead, hnil, hc⟩ := ih
    have hu : M.Inc u e := by simp [he]
    have hv : M.Inc v e := by simp [he]
    refine ⟨(e, v) :: l, by simp [hl], fun _ => ?_, ?_, by simpa, by simp, fun q hq => ?_⟩
    · by_cases h : l = []
      · simp [h, hnil h]
      · exact List.mem_cons_of_mem _ (hlast h)
    · intro f hf x hx
      rw [EdgeIndexedMultigraph.IndexedWalk.edges_cons, List.mem_cons] at hf
      rw [List.map_cons, List.mem_cons]
      rcases hf with rfl | hf
      · rw [EdgeIndexedMultigraph.inc_iff, he, Sym2.mem_iff] at hx
        exact hx.imp_right .inl
      · exact .inr (hends f hf x hx)
    · rw [List.cons_append, List.isChain_cons]
      refine ⟨fun a ha => ⟨hv, ?_⟩, hc q hq⟩
      cases l with
      | nil =>
        obtain rfl : q = a := by simpa using ha
        rwa [hnil rfl]
      | cons b l => exact hhead a (by simpa using ha)

private theorem isHamiltonian_of_links [Fintype E] [DecidableEq E] {h : E × V}
    {t : List (E × V)} (hc : (h :: t ++ [h]).IsChain (Link M))
    (hn : ((h :: t).map Prod.fst).Nodup) (hall : ∀ e, e ∈ (h :: t).map Prod.fst)
    (h3 : 3 ≤ Fintype.card E) : M.lineGraph.IsHamiltonian := by
  have hlen : t.length + 1 = Fintype.card E := by
    simpa using Fintype.card_congr (hn.getEquivOfForallMemList _ hall)
  have hperm : (t.map Prod.fst ++ [h.1]).Perm ((h :: t).map Prod.fst) :=
    List.perm_append_singleton _ _
  have hn' := hperm.nodup_iff.2 hn
  have hshare : (h.1 :: (t.map Prod.fst ++ [h.1])).IsChain
      fun e f => ∃ x, M.Inc x e ∧ M.Inc x f := by
    have := (List.isChain_map (R := fun e f => ∃ x, M.Inc x e ∧ M.Inc x f) Prod.fst).2
      (hc.imp fun a b hab => ⟨a.2, hab⟩)
    simpa using this
  have hne : (h.1 :: (t.map Prod.fst ++ [h.1])).IsChain (· ≠ ·) := by
    cases t with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons b t =>
      refine List.isChain_cons_cons.2 ⟨fun he => ?_, hn'.isChain⟩
      simp [he] at hn
  rw [List.isChain_iff_getElem] at hshare hne
  refine .of_cyclic_list _ (h.1 :: (t.map Prod.fst ++ [h.1])) (List.cons_ne_nil _ _) (by simp)
    (List.isChain_iff_getElem.2 fun i hi => ⟨hne i hi, hshare i hi⟩) hn'
    (fun e => hperm.mem_iff.2 (hall e)) ?_
  simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
  omega

/-- Conversely, let `T` have even degrees and let `x₀` lie on `T`. If every edge has an end that
`T` connects to `x₀`, then the line graph has a Hamiltonian cycle: follow an Euler circuit of `T`
and insert each other edge at one of its ends. -/
private theorem isHamiltonian_of_trail [Finite V] [Fintype E] [DecidableEq E]
    (T : E → Prop) (x₀ : V) (h₀ : ∃ e, T e ∧ M.Inc x₀ e)
    (heven : ∀ x, Even ((part M T).degree x))
    (hreach : ∀ e, ∃ x, M.Inc x e ∧ (part M T).underlying.Reachable x₀ x)
    (h3 : 3 ≤ Fintype.card E) : M.lineGraph.IsHamiltonian := by
  classical
  have hsupp {x : V} : x ∈ (part M T).underlying.support ↔ ∃ e, T e ∧ M.Inc x e := by
    rw [SimpleGraph.mem_support]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨⟨e, he⟩, hxy⟩ := (part M T).underlying_adj.1 hy
      exact ⟨e, he, by change M.ends e = _ at hxy; simp [hxy]⟩
    · rintro ⟨e, he, hx⟩
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hx
      exact ⟨y, (part M T).underlying_adj.2 ⟨⟨e, he⟩, hy⟩⟩
  have hlift {x y : V} {e : E} (he : T e) (hx : M.Inc x e) (hy : M.Inc y e)
      (hr : (part M T).underlying.Reachable x₀ x) :
      (part M T).underlying.Reachable x₀ y := by
    by_cases hxy : x = y
    · rwa [← hxy]
    · exact hr.trans (Adj.reachable ((part M T).underlying_adj.2
        ⟨⟨e, he⟩, (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩⟩))
  have hall {x : V} (hx : x ∈ (part M T).underlying.support) :
      (part M T).underlying.Reachable x₀ x := by
    obtain ⟨e, he, hx⟩ := hsupp.1 hx
    obtain ⟨y, hy, hr⟩ := hreach e
    exact hlift he hy hx hr
  have hback {x : V} (hx : (part M T).underlying.Reachable x₀ x) :
      x ∈ (part M T).underlying.support := by
    rw [reachable_iff_reflTransGen] at hx
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨y, -, hy⟩
    · exact hsupp.2 h₀
    · exact ⟨y, hy.symm⟩
  have hconn : ((part M T).underlying.induce (part M T).underlying.support).Connected := by
    have : Nonempty (part M T).underlying.support := ⟨⟨x₀, hsupp.2 h₀⟩⟩
    refine ⟨fun a b => ?_⟩
    exact ((hall a.2).symm.trans (hall b.2)).induce_support a.2 b.2
  obtain ⟨u, p, hp⟩ := (part M T).exists_indexedEulerian_connectedSupport hconn heven
  rw [EdgeIndexedMultigraph.IndexedWalk.isEulerian_iff,
    EdgeIndexedMultigraph.IndexedWalk.isTrail_iff] at hp
  obtain ⟨l, hl, hlast, hends, hhead, -, hc⟩ := walk_links _ p
  obtain ⟨e₀, he₀, -⟩ := h₀
  obtain ⟨h, t, rfl⟩ : ∃ h t, l = h :: t := List.exists_cons_of_ne_nil fun h => by
    have := hp.2 ⟨e₀, he₀⟩
    simp [← hl, h] at this
  let g : {e // T e} × V → E × V := fun q => (q.1, q.2)
  have hc' : (g h :: t.map g ++ [g h]).IsChain (Link M) := by
    rw [← List.map_cons, ← List.map_singleton, ← List.map_append, List.isChain_map]
    exact hc h (hhead h rfl)
  have hmark (x : V) (hx : ∃ e, T e ∧ M.Inc x e) : x ∈ (g h :: t.map g).map Prod.snd := by
    obtain ⟨e, he, hx⟩ := hx
    have : x ∈ (h :: t).map Prod.snd := by
      rcases hends ⟨e, he⟩ (hp.2 _) x hx with rfl | h
      · exact hlast (List.cons_ne_nil _ _)
      · exact h
    simpa [g, Function.comp_def] using this
  obtain ⟨t', hc'', hperm⟩ := insert_edges M (Finset.univ.filter (¬ T ·)).toList hc' fun f _ => by
    obtain ⟨x, hx, hr⟩ := hreach f
    exact ⟨x, hmark x (hsupp.1 (hback hr)), hx⟩
  have hfst : (g h :: t.map g).map Prod.fst = p.edges.map Subtype.val := by
    rw [← hl]
    simp [g, Function.comp_def]
  rw [hfst] at hperm
  refine isHamiltonian_of_links M hc'' (hperm.nodup_iff.2 ?_) (fun e => hperm.mem_iff.2 ?_) h3
  · refine List.nodup_append.2 ⟨Finset.nodup_toList _, hp.1.map Subtype.val_injective, ?_⟩
    rintro a ha b hb rfl
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    simp [c.2] at ha
  · by_cases he : T e
    · exact List.mem_append_right _ (List.mem_map.2 ⟨⟨e, he⟩, hp.2 _, rfl⟩)
    · exact List.mem_append_left _ (by simpa using he)

end Trail

/-! ### The multigraph of a coloring instance -/

/-- The vertices with a pendant edge, which the trail has to visit. For a graph with `n` vertices
and `m` edges: the hub, a vertex for each vertex, a vertex for each edge and color, and the
middles of the rungs of the ladder of each vertex, color and edge. -/
private inductive Site (n m : ℕ)
  | hub
  | node (v : Fin n)
  | pair (e : Fin m) (c : Fin 3)
  | rung (v : Fin n) (c : Fin 3) (e : Fin m) (k : Fin 3)
  deriving DecidableEq, Fintype

/-- The vertices of the multigraph; `rail v c e r k` is vertex `k` of rail `r` of a ladder. -/
private inductive Vert (n m : ℕ)
  | site (x : Site n m)
  | leaf (x : Site n m)
  | rail (v : Fin n) (c : Fin 3) (e : Fin m) (r : Bool) (k : Fin 3)
  deriving DecidableEq, Fintype

/-- The edges of the multigraph: pendant edges, edges from the hub, the edges along the rails,
the halves of the rungs, the edges of the path of `v` and `c` between ladders, and the first and
last edge of the bypass at each ladder. -/
private inductive Edge (n m : ℕ)
  | pend (x : Site n m)
  | hubNode (v : Fin n)
  | hubPair (e : Fin m) (c : Fin 3)
  | slat (v : Fin n) (c : Fin 3) (e : Fin m) (r : Bool) (k : Fin 2)
  | step (v : Fin n) (c : Fin 3) (e : Fin m) (r : Bool) (k : Fin 3)
  | own (v : Fin n) (c : Fin 3) (e : Fin (m + 1))
  | inn (v : Fin n) (c : Fin 3) (e : Fin m)
  | out (v : Fin n) (c : Fin 3) (e : Fin m)
  deriving DecidableEq, Fintype

section Gadgets

open Site Vert Edge

variable {n m : ℕ} (a b : Fin m → Fin n)

/-- The vertex before edge `e` of the path of `v` and `c`: it leaves a ladder on rail `true`. -/
private def before (v : Fin n) (c : Fin 3) : Fin (m + 1) → Vert n m :=
  Fin.cases (site (node v)) fun e => rail v c e true 2

/-- The vertex after edge `e` of the path of `v` and `c`: it enters a ladder on rail `false`. -/
private def after (v : Fin n) (c : Fin 3) : Fin (m + 1) → Vert n m :=
  Fin.lastCases (site hub) fun e => rail v c e false 0

/-- The start of the bypass at a ladder. The ends of edge `e` of the graph are `a e` and `b e`. -/
private def start (v : Fin n) (c : Fin 3) (e : Fin m) : Vert n m :=
  if v = a e ∨ v = b e then site (pair e c) else site hub

/-- The two ends of an edge of the multigraph. -/
private def ends : Edge n m → Vert n m × Vert n m
  | pend x => (site x, leaf x)
  | hubNode v => (site hub, site (node v))
  | hubPair e c => (site hub, site (pair e c))
  | slat v c e r k => (rail v c e r k.castSucc, rail v c e r k.succ)
  | step v c e r k => (rail v c e r k, site (rung v c e k))
  | own v c e => (before v c e, after v c e)
  | inn v c e => (start a b v c e, rail v c e true 0)
  | out v c e => (rail v c e false 2, site hub)

private theorem before_ne_after (v : Fin n) (c : Fin 3) (e e' : Fin (m + 1)) :
    before v c e ≠ after v c e' := by
  cases e using Fin.cases <;> cases e' using Fin.lastCases <;> simp [before, after]

/-- The multigraph of the graph on `Fin n` whose edge `e` has the ends `a e` and `b e`. -/
private def root : EdgeIndexedMultigraph (Vert n m) (Edge n m) where
  ends e := s((ends a b e).1, (ends a b e).2)
  loopless e v h := by
    rw [Sym2.eq_iff, or_self] at h
    have h := h.1.trans h.2.symm
    revert h
    cases e with
    | own v c e => exact before_ne_after v c e e
    | inn v c e => simp only [ends, start]; split <;> simp
    | slat v c e r k => simp [ends, Fin.ext_iff]
    | _ => simp [ends]

private theorem inc_root {x : Vert n m} {e : Edge n m} :
    (root a b).Inc x e ↔ x = (ends a b e).1 ∨ x = (ends a b e).2 := Sym2.mem_iff

/-- The edges at a vertex other than the hub. -/
private def edgesAt : Vert n m → List (Edge n m)
  | leaf x => [pend x]
  | site hub => []
  | site (node v) => [pend (node v), hubNode v, own v 0 0, own v 1 0, own v 2 0]
  | site (pair e c) => [pend (pair e c), hubPair e c, inn (a e) c e, inn (b e) c e]
  | site (rung v c e k) => [pend (rung v c e k), step v c e false k, step v c e true k]
  | rail v c e false 0 => [slat v c e false 0, step v c e false 0, own v c e.castSucc]
  | rail v c e false 1 => [slat v c e false 0, step v c e false 1, slat v c e false 1]
  | rail v c e false 2 => [slat v c e false 1, step v c e false 2, out v c e]
  | rail v c e true 0 => [slat v c e true 0, step v c e true 0, inn v c e]
  | rail v c e true 1 => [slat v c e true 0, step v c e true 1, slat v c e true 1]
  | rail v c e true 2 => [slat v c e true 1, step v c e true 2, own v c e.succ]

private theorem before_zero (v : Fin n) (c : Fin 3) :
    before v c (0 : Fin (m + 1)) = site (node v) := rfl

private theorem before_succ (v : Fin n) (c : Fin 3) (e : Fin m) :
    before v c e.succ = rail v c e true 2 := rfl

private theorem after_last (v : Fin n) (c : Fin 3) : after v c (Fin.last m) = site hub := by
  simp [after]

private theorem after_castSucc (v : Fin n) (c : Fin 3) (e : Fin m) :
    after v c e.castSucc = rail v c e false 0 := by simp [after]

private theorem mem_edgesAt {x : Vert n m} (hx : x ≠ site hub) (e : Edge n m) :
    e ∈ edgesAt a b x ↔ (root a b).Inc x e := by
  rw [inc_root]
  constructor
  · intro h
    revert e
    rcases x with s | s | ⟨v, c, e, r, k⟩
    · cases s <;> simp [edgesAt, ends, before_zero, start] at hx ⊢
    · simp [edgesAt, ends]
    · cases r <;> fin_cases k <;> simp [edgesAt, ends, before_succ, after_castSucc]
  · rintro (rfl | rfl)
    · cases e with
      | pend s => cases s <;> simp_all [edgesAt, ends]
      | own v c e =>
        cases e using Fin.cases
        · fin_cases c <;> simp [edgesAt, ends, before_zero]
        · simp [edgesAt, ends, before_succ]
      | inn v c e =>
        simp only [ends, start] at hx ⊢
        split at hx <;> rename_i h
        · rcases h with rfl | rfl <;> simp [edgesAt]
        · exact absurd rfl hx
      | slat v c e r k => cases r <;> fin_cases k <;> simp [edgesAt, ends]
      | step v c e r k => cases r <;> fin_cases k <;> simp [edgesAt, ends]
      | _ => simp_all [edgesAt, ends]
    · cases e with
      | own v c e =>
        cases e using Fin.lastCases
        · simp [ends, after_last] at hx
        · simp [edgesAt, ends, after_castSucc]
      | slat v c e r k => cases r <;> fin_cases k <;> simp [edgesAt, ends]
      | step v c e r k => cases r <;> simp [edgesAt, ends]
      | _ => simp_all [edgesAt, ends]

private theorem degree_root (hab : ∀ e, a e ≠ b e) (T : Edge n m → Prop) [DecidablePred T]
    {x : Vert n m} (hx : x ≠ site hub) :
    (part (root a b) T).degree x = ((edgesAt a b x).map fun e => if T e then 1 else 0).sum := by
  have hn : (edgesAt a b x).Nodup := by
    rcases x with s | s | ⟨v, c, e, r, k⟩
    · cases s <;> simp [edgesAt, hab]
    · simp [edgesAt]
    · cases r <;> fin_cases k <;> simp [edgesAt]
  have : {e | T e ∧ (root a b).Inc x e} = (((edgesAt a b x).filter (T ·)).toFinset : Set _) := by
    ext e
    simp [mem_edgesAt a b hx, and_comm]
  rw [degree_part, this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hn.filter _)]
  induction edgesAt a b x with
  | nil => rfl
  | cons d l ih => by_cases hd : T d <;> simp [hd, ih, Nat.add_comm]

/-! #### A Hamiltonian cycle gives a coloring -/

/-- The vertices of a ladder outside its column `j`, pendant ends aside. -/
private def offColumn (v : Fin n) (c : Fin 3) (e : Fin m) (j : Fin 3) : Vert n m → Prop
  | rail v' c' e' _ k => (v' = v ∧ c' = c ∧ e' = e) ∧ k ≠ j
  | site (rung v' c' e' k) => (v' = v ∧ c' = c ∧ e' = e) ∧ k ≠ j
  | _ => False

private theorem offColumn_before {v v' : Fin n} {c c' : Fin 3} {e : Fin m} {e' : Fin (m + 1)}
    {j : Fin 3} : offColumn v c e j (before v' c' e') ↔
      (v' = v ∧ c' = c ∧ e' = e.succ) ∧ 2 ≠ j := by
  cases e' using Fin.cases
  · exact iff_of_false id fun h => (Fin.succ_ne_zero _).symm h.1.2.2
  · rw [Fin.succ_inj]
    exact Iff.rfl

private theorem offColumn_after {v v' : Fin n} {c c' : Fin 3} {e : Fin m} {e' : Fin (m + 1)}
    {j : Fin 3} : offColumn v c e j (after v' c' e') ↔
      (v' = v ∧ c' = c ∧ e' = e.castSucc) ∧ 0 ≠ j := by
  cases e' using Fin.lastCases
  · rw [after_last]
    exact iff_of_false id fun h => (Fin.castSucc_lt_last _).ne h.1.2.2.symm
  · rw [after_castSucc, Fin.castSucc_inj]
    exact Iff.rfl

private theorem not_offColumn_start {v v' : Fin n} {c c' : Fin 3} {e e' : Fin m} {j : Fin 3} :
    ¬ offColumn v c e j (start a b v' c' e') := by
  unfold start
  split <;> exact id

/-- An edge that is not pendant and has exactly one end among two adjacent columns of a ladder is
one of four edges. -/
private theorem mem_of_leaves {v : Fin n} {c : Fin 3} {e : Fin m} {j : Fin 3} {d : Edge n m}
    (hj : j ≠ 1) (hd : ∀ s, d ≠ pend s) (hS : offColumn v c e j (ends a b d).1 ∧
      ¬ offColumn v c e j (ends a b d).2 ∨ ¬ offColumn v c e j (ends a b d).1 ∧
        offColumn v c e j (ends a b d).2) :
    d ∈ if j = 0 then [slat v c e false 0, slat v c e true 0, out v c e, own v c e.succ]
      else [slat v c e false 1, slat v c e true 1, inn v c e, own v c e.castSucc] := by
  cases d with
  | pend s => exact absurd rfl (hd s)
  | hubNode v' => rcases hS with h | h; exacts [h.1.elim, h.2.elim]
  | hubPair e' c' => rcases hS with h | h; exacts [h.1.elim, h.2.elim]
  | slat v' c' e' r k =>
    have hk : v' = v ∧ c' = c ∧ e' = e ∧ (k.castSucc = j ∨ k.succ = j) := by
      rcases hS with ⟨⟨⟨h₁, h₂, h₃⟩, h₄⟩, h⟩ | ⟨h, ⟨h₁, h₂, h₃⟩, h₄⟩
      · exact ⟨h₁, h₂, h₃, .inr (by_contra fun hk => h ⟨⟨h₁, h₂, h₃⟩, hk⟩)⟩
      · exact ⟨h₁, h₂, h₃, .inl (by_contra fun hk => h ⟨⟨h₁, h₂, h₃⟩, hk⟩)⟩
    obtain ⟨rfl, rfl, rfl, hk⟩ := hk
    cases r <;> fin_cases k <;> fin_cases j <;> simp_all
  | step v' c' e' r k => rcases hS with h | h; exacts [(h.2 h.1).elim, (h.1 h.2).elim]
  | own v' c' e' =>
    simp only [ends, offColumn_before, offColumn_after] at hS
    fin_cases j <;> simp_all
  | inn v' c' e' =>
    rcases hS with h | ⟨-, ⟨rfl, rfl, rfl⟩, h⟩
    · exact (not_offColumn_start a b h.1).elim
    · fin_cases j <;> simp_all
  | out v' c' e' =>
    rcases hS with ⟨⟨⟨rfl, rfl, rfl⟩, h⟩, -⟩ | h
    · fin_cases j <;> simp_all
    · exact h.2.elim

/-- The two ways through a ladder: `p` and `q` say that the trail enters and leaves it along the
path, `i` and `o` along the bypass, and the others that it uses the edges of the two rails. -/
private theorem exclusive {s₀ s₁ t₀ t₁ p q i o : Prop} (h₁ : s₀ ↔ ¬ p) (h₂ : s₀ ↔ ¬ s₁)
    (h₃ : s₁ ↔ ¬ o) (h₄ : t₀ ↔ ¬ i) (h₅ : t₀ ↔ ¬ t₁) (h₆ : t₁ ↔ ¬ q)
    (h₇ : s₀ ∨ t₀ ∨ o ∨ q) (h₈ : s₁ ∨ t₁ ∨ i ∨ p) : (p ↔ q) ∧ (i ↔ ¬ p) := by
  grind

private theorem coloring_of_isHamiltonian (hab : ∀ e, a e ≠ b e) (hn : 0 < n)
    (h : (root a b).lineGraph.IsHamiltonian) : ∃ f : Fin n → Fin 3, ∀ e, f (a e) ≠ f (b e) := by
  classical
  have : Nontrivial (Edge n m) := ⟨pend hub, hubNode ⟨0, hn⟩, by simp⟩
  obtain ⟨T, W, heven, hdom, htwo, hcut⟩ := exists_trail (root a b) h
  have hpar {x : Vert n m} (hx : x ≠ site hub) :
      Even ((edgesAt a b x).map fun e => if T e then 1 else 0).sum := by
    rw [← degree_root a b hab T hx]
    exact heven x
  have hpend (s : Site n m) : ¬ T (pend s) := fun hT => by
    have := hpar (x := leaf s) (by simp)
    simp [edgesAt, hT] at this
  have hsite (s : Site n m) : W (site s) := by
    obtain ⟨x, hx, hs⟩ := hdom (pend s)
    rcases (inc_root a b).1 hs with rfl | rfl
    · exact hx
    · obtain ⟨e, f, hne, he, hf⟩ := htwo _ hx
      rw [← mem_edgesAt a b (by simp [ends])] at he hf
      simp only [ends, edgesAt, List.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hne
  have hout (S : Vert n m → Prop) (hhub : ¬ S (site hub)) {s : Site n m} (hs : S (site s)) :
      ∃ e, T e ∧ (S (ends a b e).1 ∧ ¬ S (ends a b e).2 ∨
        ¬ S (ends a b e).1 ∧ S (ends a b e).2) := by
    by_contra! hno
    refine hhub (hcut S (fun e he x y hx hy hxS => ?_) ⟨_, hsite s, hs⟩ _ (hsite hub))
    have := hno e he
    rcases (inc_root a b).1 hx with rfl | rfl <;> rcases (inc_root a b).1 hy with rfl | rfl <;>
      tauto
  have hsome {s : Site n m} (hs : s ≠ hub) : ∃ e ∈ edgesAt a b (site s), T e := by
    obtain ⟨e, he, hS⟩ := hout (· = site s) (by simpa using hs.symm) rfl
    refine ⟨e, (mem_edgesAt a b (by simpa using hs) e).2 ((inc_root a b).2 ?_), he⟩
    tauto
  -- The trail visits `s`, by parity along an edge other than `pend s` and `d₀`.
  have hother {s : Site n m} {d₀ : Edge n m} {l : List (Edge n m)} (hs : s ≠ hub)
      (hl : edgesAt a b (site s) = pend s :: d₀ :: l) : ∃ d ∈ l, T d := by
    by_contra! hno
    have h₁ := hpar (x := site s) (by simpa using hs)
    obtain ⟨d, hd, hT⟩ := hsome hs
    have h₂ : (l.map fun e => if T e then 1 else 0).sum = 0 :=
      List.sum_eq_zero fun k hk => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
        exact ite_eq_right (hno e he)
    rw [hl] at h₁ hd
    by_cases h₀ : T d₀
    · simp [hpend, h₀, h₂] at h₁
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact hpend s hT
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact h₀ hT
        · exact hno d hd hT
  have hstep (v c e r k) : T (step v c e r k) := by
    obtain ⟨d, hd, hT⟩ := hother (s := rung v c e k) (by simp) rfl
    obtain rfl := List.mem_singleton.1 hd
    have h := hpar (x := site (rung v c e k)) (by simp)
    have h' : T (step v c e false k) := by_contra fun h' => by simp [edgesAt, hpend, hT, h'] at h
    cases r
    exacts [h', hT]
  -- The trail crosses each ladder along the path or along the bypass, not both.
  have hrail (v c e) : (T (own v c e.castSucc) ↔ T (own v c e.succ)) ∧
      (T (inn v c e) ↔ ¬ T (own v c e.castSucc)) := by
    have three {d₁ d₂ d₃ : Edge n m} (h₂ : T d₂)
        (h : Even ([d₁, d₂, d₃].map fun e => if T e then 1 else 0).sum) :
        T d₁ ↔ ¬ T d₃ := by
      by_cases h₁ : T d₁ <;> by_cases h₃ : T d₃ <;>
        simp [h₁, h₂, h₃, Nat.even_iff] at h ⊢
    have p₀ := three (hstep ..) (hpar (x := rail v c e false 0) (by simp))
    have p₁ := three (hstep ..) (hpar (x := rail v c e false 1) (by simp))
    have p₂ := three (hstep ..) (hpar (x := rail v c e false 2) (by simp))
    have q₀ := three (hstep ..) (hpar (x := rail v c e true 0) (by simp))
    have q₁ := three (hstep ..) (hpar (x := rail v c e true 1) (by simp))
    have q₂ := three (hstep ..) (hpar (x := rail v c e true 2) (by simp))
    -- Two adjacent columns are not a component of the trail.
    have cut (j : Fin 3) (hj : j ≠ 1) := hout (offColumn v c e j) id (s := rung v c e 1)
      ⟨⟨rfl, rfl, rfl⟩, hj.symm⟩
    have c₀ : T (slat v c e false 0) ∨ T (slat v c e true 0) ∨ T (out v c e) ∨
        T (own v c e.succ) := by
      obtain ⟨d, hd, hS⟩ := cut 0 (by decide)
      have := mem_of_leaves a b (by decide) (fun s hs => hpend s (hs ▸ hd)) hS
      simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp only [hd, true_or, or_true]
    have c₂ : T (slat v c e false 1) ∨ T (slat v c e true 1) ∨ T (inn v c e) ∨
        T (own v c e.castSucc) := by
      obtain ⟨d, hd, hS⟩ := cut 2 (by decide)
      have := mem_of_leaves a b (by decide) (fun s hs => hpend s (hs ▸ hd)) hS
      simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false, List.mem_cons, List.not_mem_nil,
        or_false] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp only [hd, true_or, or_true]
    exact exclusive p₀ p₁ p₂ q₀ q₁ q₂ c₀ c₂
  have hown (v c e) : T (own v c e) ↔ T (own v c 0) := by
    induction e using Fin.induction with
    | zero => rfl
    | succ e ih => exact (hrail v c e).1.symm.trans ih
  have hnode (v) : ∃ c, T (own v c 0) := by
    obtain ⟨d, hd, hT⟩ := hother (s := node v) (by simp) rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact ⟨_, hT⟩
  choose f hf using hnode
  refine ⟨f, fun e he => ?_⟩
  obtain ⟨d, hd, hT⟩ := hother (s := pair e (f (a e))) (by simp) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact (hrail _ _ _).2.1 hT ((hown _ _ _).2 (hf _))
  · exact (hrail _ _ _).2.1 hT ((hown _ _ _).2 (he ▸ hf _))

/-! #### A coloring gives a Hamiltonian cycle -/

/-- The edges of the closed trail of a coloring `f`. -/
private def trail (f : Fin n → Fin 3) : Edge n m → Prop
  | pend _ => False
  | hubNode _ => True
  | hubPair e c => f (a e) = c ∨ f (b e) = c
  | slat v c _ r k => f v = c ↔ (r = true ↔ k = 0)
  | step .. => True
  | own v c _ => f v = c
  | inn v c _ => f v ≠ c
  | out v c _ => f v ≠ c

private theorem three_le_card (hn : 0 < n) : 3 ≤ Fintype.card (Edge n m) :=
  Fintype.two_lt_card_iff.2 ⟨pend hub, hubNode ⟨0, hn⟩, pend (node ⟨0, hn⟩), by simp⟩

private theorem isHamiltonian_of_coloring (hn : 0 < n) {f : Fin n → Fin 3}
    (hf : ∀ e, f (a e) ≠ f (b e)) : (root a b).lineGraph.IsHamiltonian := by
  classical
  have hab (e : Fin m) : a e ≠ b e := fun h => hf e (congrArg f h)
  set M := part (root a b) (trail a b f)
  have hdeg {x : Vert n m} (hx : x ≠ site hub) : Even (M.degree x) := by
    rw [degree_root a b hab _ hx]
    rcases x with s | s | ⟨v, c, e, r, k⟩
    · cases s with
      | hub => exact absurd rfl hx
      | node v =>
        obtain h | h | h : f v = 0 ∨ f v = 1 ∨ f v = 2 := by
          generalize f v = c
          revert c
          decide
        all_goals simp [edgesAt, trail, h]
      | pair e c =>
        by_cases h₁ : f (a e) = c
        · simp [edgesAt, trail, h₁,
            show f (b e) ≠ c from fun h => hf e (h₁.trans h.symm)]
        · by_cases h₂ : f (b e) = c <;> simp [edgesAt, trail, h₁, h₂]
      | rung v c e k => simp [edgesAt, trail]
    · simp [edgesAt, trail]
    · by_cases h : f v = c <;> cases r <;> fin_cases k <;>
        simp [edgesAt, trail, h]
  have heven (x : Vert n m) : Even (M.degree x) := by
    by_cases hx : x = site hub
    · have := M.even_sum_degree
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at this
      refine (Nat.even_add.1 this).2 (even_iff_two_dvd.2 (Finset.dvd_sum fun y hy => ?_))
      exact (hdeg (hx ▸ Finset.ne_of_mem_erase hy)).two_dvd
    · exact hdeg hx
  let R (x : Vert n m) : Prop := M.underlying.Reachable (site hub) x
  have hub₀ : R (site hub) := .refl _
  have hlink (e : Edge n m) (he : trail a b f e) : R (ends a b e).1 ↔ R (ends a b e).2 := by
    have : M.underlying.Adj (ends a b e).1 (ends a b e).2 :=
      M.underlying_adj.2 ⟨⟨e, he⟩, rfl⟩
    exact ⟨fun h => h.trans this.reachable, fun h => h.trans this.symm.reachable⟩
  have hnode (v : Fin n) : R (site (node v)) := (hlink (hubNode v) trivial).1 hub₀
  have hstep (v c e) (r r' : Bool) (k : Fin 3) (h : R (rail v c e r k)) :
      R (site (rung v c e k)) ∧ R (rail v c e r' k) := by
    have h := (hlink (step v c e r k) trivial).1 h
    exact ⟨h, (hlink (step v c e r' k) trivial).2 h⟩
  have hgadget (v c e) (h : f v = c → R (rail v c e false 0)) :
      (∀ r k, R (rail v c e r k)) ∧ ∀ k, R (site (rung v c e k)) := by
    have key : R (rail v c e false 0) ∧ R (rail v c e false 1) ∧ R (rail v c e false 2) := by
      by_cases hc : f v = c
      · have h₀ := h hc
        have h₁ := (hlink (slat v c e true 0) (by simp [trail, hc])).1 (hstep _ _ _ _ _ _ h₀).2
        have h₁ := (hstep _ _ _ _ false _ h₁).2
        exact ⟨h₀, h₁, (hlink (slat v c e false 1) (by simp [trail, hc])).1 h₁⟩
      · have h₂ := (hlink (out v c e) hc).2 hub₀
        have h₁ := (hlink (slat v c e true 1) (by simp [trail, hc])).2 (hstep _ _ _ _ _ _ h₂).2
        have h₁ := (hstep _ _ _ _ false _ h₁).2
        exact ⟨(hlink (slat v c e false 0) (by simp [trail, hc])).2 h₁, h₁, h₂⟩
    have hk (k : Fin 3) : R (rail v c e false k) := by
      fin_cases k
      exacts [key.1, key.2.1, key.2.2]
    exact ⟨fun r k => (hstep _ _ _ _ _ _ (hk k)).2, fun k => (hstep _ _ _ _ false _ (hk k)).1⟩
  have hbefore (v c e) (hc : f v = c) : R (before v c e) := by
    induction e using Fin.induction with
    | zero => exact hnode v
    | succ e ih =>
      refine (hgadget v c e fun _ => ?_).1 true 2
      rw [← after_castSucc]
      exact (hlink (own v c e.castSucc) hc).1 ih
  have hall (v c e) := hgadget v c e fun hc => by
    rw [← after_castSucc]
    exact (hlink (own v c e.castSucc) hc).1 (hbefore v c e.castSucc hc)
  have hsite (s : Site n m) : R (site s) := by
    cases s with
    | hub => exact hub₀
    | node v => exact hnode v
    | rung v c e k => exact (hall v c e).2 k
    | pair e c =>
      by_cases hc : f (a e) = c
      · exact (hlink (hubPair e c) (.inl hc)).1 hub₀
      · have := (hlink (inn (a e) c e) hc).2 ((hall _ _ _).1 _ _)
        simpa [ends, start] using this
  refine isHamiltonian_of_trail (root a b) (trail a b f) (site hub)
    ⟨hubNode ⟨0, hn⟩, trivial, (inc_root a b).2 (.inl rfl)⟩ heven (fun e => ?_) ?_
  · suffices R (ends a b e).1 ∨ R (ends a b e).2 by
      rcases this with h | h
      · exact ⟨_, (inc_root a b).2 (.inl rfl), h⟩
      · exact ⟨_, (inc_root a b).2 (.inr rfl), h⟩
    cases e with
    | pend s => exact .inl (hsite s)
    | hubNode v => exact .inl hub₀
    | hubPair e c => exact .inl hub₀
    | slat v c e r k => exact .inl ((hall v c e).1 _ _)
    | step v c e r k => exact .inl ((hall v c e).1 _ _)
    | own v c e =>
      cases e using Fin.cases with
      | zero => exact .inl (hnode v)
      | succ e => exact .inl ((hall v c e).1 _ _)
    | inn v c e => exact .inr ((hall v c e).1 _ _)
    | out v c e => exact .inl ((hall v c e).1 _ _)
  · exact three_le_card hn

end Gadgets

/-! ### Listing the edges -/

section Listing

open Site Vert Edge

variable {n m : ℕ}

/-- Every edge of the multigraph once. -/
private def edgeList (n m : ℕ) : List (Edge n m) :=
  [pend hub] ++
  ((List.finRange n).flatMap fun v => [pend (node v), hubNode v]) ++
  ((List.finRange m).flatMap fun e => (List.finRange 3).flatMap fun c =>
    [pend (pair e c), hubPair e c]) ++
  ((List.finRange n).flatMap fun v => (List.finRange (m + 1)).flatMap fun e =>
    (List.finRange 3).flatMap fun c => [own v c e]) ++
  (List.finRange n).flatMap fun v => (List.finRange m).flatMap fun e =>
    (List.finRange 3).flatMap fun c => [inn v c e, out v c e] ++
      ((List.finRange 3).flatMap fun k => [pend (rung v c e k), step v c e false k,
        step v c e true k]) ++
      (List.finRange 2).flatMap fun k => [slat v c e false k, slat v c e true k]

private theorem mem_edgeList (d : Edge n m) : d ∈ edgeList n m := by
  cases d with
  | pend s => cases s <;> simp [edgeList]
  | slat v c e r k => cases r <;> simp [edgeList]
  | step v c e r k => cases r <;> simp [edgeList]
  | _ => simp [edgeList]

/-- A concatenation of blocks without duplicates has none if each member determines its
block. -/
private theorem nodup_blocks {ι β : Type*} {l : List ι} {f : ι → List β} (hl : l.Nodup)
    (hf : ∀ i, (f i).Nodup) (hd : ∀ i j x, x ∈ f i → x ∈ f j → i = j) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.2 ⟨fun i _ => hf i, hl.pairwise_of_forall_ne fun i _ j _ hij =>
    List.disjoint_left.2 fun x hx hx' => hij (hd i j x hx hx')⟩

private theorem nodup_edgeList : (edgeList n m).Nodup := by
  simp only [edgeList, List.nodup_append]
  refine ⟨⟨⟨⟨by simp, nodup_blocks (List.nodup_finRange _) (by simp) ?_, ?_⟩,
    nodup_blocks (List.nodup_finRange _) (fun e => nodup_blocks (List.nodup_finRange _)
      (by simp) ?_) ?_, ?_⟩,
    nodup_blocks (List.nodup_finRange _) (fun v => nodup_blocks (List.nodup_finRange _)
      (fun e => nodup_blocks (List.nodup_finRange _) (by simp) ?_) ?_) ?_, ?_⟩,
    nodup_blocks (List.nodup_finRange _) (fun v => nodup_blocks (List.nodup_finRange _)
      (fun e => nodup_blocks (List.nodup_finRange _) (fun c => ?_) ?_) ?_) ?_, ?_⟩
  case refine_10 => simp [List.finRange_succ]
  all_goals
    intro i j x hi hj
    rcases x with ⟨_ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp_all <;> grind

end Listing

/-! ### Writing a line graph as an instance -/

section Instance

open MetaMathlibExt.BitstringEncoding (delimit undelimitBlocks_flatten_delimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame frameAt)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Computability (encodeNat)

private abbrev Word := List Bool

/-- Whether two edges, written as a framed end followed by the other end, share an end. -/
private def meet (p q : Word) : Bool :=
  decide (firstFrame p = firstFrame q) || decide (firstFrame p = afterFrame q) ||
    decide (afterFrame p = firstFrame q) || decide (afterFrame p = afterFrame q)

/-- The `i`-th frame of a word. -/
private def cell (w : Word) (i : ℕ) : Word := frameAt (encodeNat i) w

/-- The number of frames of a word. -/
private def size (w : Word) : ℕ := (frameMarks w).length

/-- The line graph of a list of framed edges. -/
private def lineInstance (w : Word) : HamiltonianCycleUndirectedInstance :=
  (size w, (List.range (size w)).flatMap fun j => (List.range j).flatMap fun i =>
    if meet (cell w i) (cell w j) then [(i, j)] else [])

private theorem size_frames (ws : List Word) : size (ws.flatMap delimit) = ws.length := by
  rw [size, List.flatMap_def, frameMarks_frames, List.length_replicate]

private theorem cell_frames (ws : List Word) (i : ℕ) :
    cell (ws.flatMap delimit) i = ws[i]?.getD [] := by
  simp [cell, frameAt, List.flatMap_def, undelimitBlocks_flatten_delimit]

private theorem mem_lineInstance {w : Word} {i j : ℕ} :
    (i, j) ∈ (lineInstance w).2 ↔ i < j ∧ j < size w ∧ meet (cell w i) (cell w j) = true := by
  simp only [lineInstance, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j', hj, i', hi, h⟩
    split at h
    · obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by simpa using h
      exact ⟨hi, hj, by assumption⟩
    · simp at h
  · rintro ⟨hi, hj, h⟩
    exact ⟨j, hj, i, hi, by simp [h]⟩

private theorem wellFormed_lineInstance {w : Word} (hw : 0 < size w) :
    HamiltonianCycleUndirected.WellFormed (lineInstance w) := by
  have single {c : Bool} {p x : ℕ × ℕ} (h : x ∈ if c then [p] else []) : x = p := by
    split at h
    · simpa using h
    · simp at h
  refine ⟨hw, ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun j _ => List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩, ?_⟩
    · split <;> simp
    · refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ h => List.disjoint_left.2 ?_
      intro x hx hx'
      exact h (congrArg Prod.fst ((single hx).symm.trans (single hx')))
    · refine List.nodup_range.pairwise_of_forall_ne fun j _ j' _ h => List.disjoint_left.2 ?_
      intro x hx hx'
      obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨i', -, hx'⟩ := List.mem_flatMap.1 hx'
      exact h (congrArg Prod.snd ((single hx).symm.trans (single hx')))
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj, -⟩ := mem_lineInstance.1 h
    refine ⟨hi.trans hj, hj, hi.ne, fun h' => ?_⟩
    exact absurd (mem_lineInstance.1 h').1 hi.not_gt

private theorem lineInstance_iso {E : Type*} (G : SimpleGraph E) (word : E → Word) {L : List E}
    (hn : L.Nodup) (hall : ∀ e, e ∈ L)
    (hG : ∀ e f, G.Adj e f ↔ e ≠ f ∧ meet (word e) (word f) = true) :
    Nonempty (Graph (lineInstance ((L.map word).flatMap delimit)) ≃g G) := by
  classical
  set w := (L.map word).flatMap delimit with hw
  have hs : size w = L.length := by rw [hw, size_frames, List.length_map]
  have hc {i : ℕ} (hi : i < L.length) : word L[i] = cell w i := by simp [hw, cell_frames, hi]
  let φ : Fin (lineInstance w).1 ≃ E :=
    (finCongr hs).trans (hn.getEquivOfForallMemList L hall)
  have hφ (i : Fin (lineInstance w).1) : word (φ i) = cell w i := hc (hs ▸ i.isLt)
  have lt_of {i j : ℕ} (h : (i, j) ∈ (lineInstance w).2) : i < j := (mem_lineInstance.1 h).1
  have adj {i j : Fin (lineInstance w).1} (h : i < j) :
      G.Adj (φ i) (φ j) ↔ (i.val, j.val) ∈ (lineInstance w).2 := by
    rw [hG, φ.injective.ne_iff, mem_lineInstance, hφ, hφ]
    exact ⟨fun h' => ⟨h, j.isLt, h'.2⟩, fun h' => ⟨h.ne, h'.2.2⟩⟩
  refine ⟨⟨φ, @fun i j => ?_⟩⟩
  change G.Adj (φ i) (φ j) ↔ (Cslib.Complexity.Karp.edgeGraph _ _).Adj i j
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [adj h, or_iff_left fun h' => h.not_gt (lt_of h'), and_iff_right h.ne]
  · exact iff_of_false (G.irrefl) fun h => h.1 rfl
  · rw [G.adj_comm, adj h, or_iff_right fun h' => h.not_gt (lt_of h'), and_iff_right h.ne']

private theorem isHamiltonian_congr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (h : G.IsHamiltonian) :
    H.IsHamiltonian := fun hc => by
  obtain ⟨a, p, hp⟩ := h (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨_, p.map e.toHom, hp.map e.bijective⟩

private theorem isClawFree_multigraph_lineGraph {V E : Type*} (M : EdgeIndexedMultigraph V E) :
    M.lineGraph.IsClawFree := by
  rintro ⟨c, x, y, z, -, -, -, hxy, hxz, hyz, ⟨-, p, hp, hx⟩, ⟨-, q, hq, hy⟩, ⟨-, r, hr, hz⟩,
    h₁, h₂, h₃⟩
  have hpq : p ≠ q := by
    rintro rfl
    exact h₁ ⟨hxy, _, hx, hy⟩
  have hpr : p ≠ r := by
    rintro rfl
    exact h₂ ⟨hxz, _, hx, hz⟩
  have hqr : q ≠ r := by
    rintro rfl
    exact h₃ ⟨hyz, _, hy, hz⟩
  rw [EdgeIndexedMultigraph.inc_iff] at hp hq hr
  rw [(Sym2.mem_and_mem_iff hpq).1 ⟨hp, hq⟩, Sym2.mem_iff] at hr
  tauto

end Instance

/-! ### Words for the edges -/

section Words

open Site Vert Edge
open MetaMathlibExt.BitstringEncoding (delimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame firstFrame_delimit
  afterFrame_delimit)

variable {n m : ℕ} (a b : Fin m → Fin n)

/-- The name of a vertex: a tag and two numbers, in unary. -/
private def name (t v e : ℕ) : Word :=
  delimit (List.replicate t false) ++
    (delimit (List.replicate v false) ++ List.replicate e false)

private theorem name_inj {t v e t' v' e' : ℕ} (h : name t v e = name t' v' e') :
    t = t' ∧ v = v' ∧ e = e' := by
  have h₁ := congrArg (fun s => (firstFrame s).length) h
  have h₂ := congrArg (fun s => (firstFrame (afterFrame s)).length) h
  have h₃ := congrArg (fun s => (afterFrame (afterFrame s)).length) h
  simp only [name, firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

private def rungTag (c k : ℕ) : ℕ := 5 + 3 * c + k

private def railTag (c r k : ℕ) : ℕ := 6 * c + 3 * r + k

private def siteLabel : Site n m → ℕ × ℕ × ℕ
  | hub => (0, 0, 0)
  | node v => (1, v, 0)
  | pair e c => (2 + c, e, 0)
  | rung v c e k => (rungTag c k, v, e)

/-- The tag and the two numbers that name a vertex. -/
private def label : Vert n m → ℕ × ℕ × ℕ
  | site s => (3 * (siteLabel s).1, (siteLabel s).2)
  | leaf s => (3 * (siteLabel s).1 + 1, (siteLabel s).2)
  | rail v c e r k => (3 * railTag c r.toNat k + 2, v, e)

private theorem label_injective : Function.Injective (label : Vert n m → ℕ × ℕ × ℕ) := by
  have hs {s s' : Site n m} (h₁ : (siteLabel s).1 = (siteLabel s').1)
      (h₂ : (siteLabel s).2 = (siteLabel s').2) : s = s' := by
    cases s <;> cases s' <;> simp only [siteLabel, rungTag, Prod.mk.injEq] at h₁ h₂ <;>
      simp only [node.injEq, pair.injEq, rung.injEq, Fin.ext_iff, reduceCtorEq] <;> omega
  rintro (s | s | ⟨v, c, e, r, k⟩) (s' | s' | ⟨v', c', e', r', k'⟩) h <;>
    simp only [label, Prod.mk.injEq] at h
  · exact congrArg site (hs (by omega) h.2)
  · omega
  · omega
  · omega
  · exact congrArg leaf (hs (by omega) h.2)
  · omega
  · omega
  · omega
  · simp only [railTag] at h
    simp only [rail.injEq, Fin.ext_iff]
    cases r <;> cases r' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
      simp <;> omega

/-- The name of a vertex of the multigraph. -/
private def code (x : Vert n m) : Word := name (label x).1 (label x).2.1 (label x).2.2

private theorem code_injective : Function.Injective (code : Vert n m → Word) := fun x y h => by
  obtain ⟨h₁, h₂, h₃⟩ := name_inj h
  exact label_injective (Prod.ext h₁ (Prod.ext h₂ h₃))

/-- An edge as a word: its framed first end, then its second end. -/
private def word (d : Edge n m) : Word := delimit (code (ends a b d).1) ++ code (ends a b d).2

private theorem lineGraph_adj_iff (d d' : Edge n m) : (root a b).lineGraph.Adj d d' ↔
    d ≠ d' ∧ meet (word a b d) (word a b d') = true := by
  rw [EdgeIndexedMultigraph.lineGraph_adj]
  refine and_congr_right fun _ => ?_
  simp only [inc_root, meet, word, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    decide_eq_true_eq, code_injective.eq_iff]
  constructor
  · rintro ⟨x, rfl | rfl, h | h⟩ <;> simp [h]
  · rintro (((h | h) | h) | h)
    · exact ⟨_, .inl rfl, .inl h⟩
    · exact ⟨_, .inl rfl, .inr h⟩
    · exact ⟨_, .inr rfl, .inl h⟩
    · exact ⟨_, .inr rfl, .inr h⟩

/-! #### The same words from the input

The input `y` is a list of framed unary numbers, as written by `read` below: first the number of
vertices, then the two ends of each edge. -/

/-- The `i`-th number of the input. The ends of edge `e` have the indices `2 * e + 1` and
`2 * e + 2`. -/
private def num (y : Word) (i : ℕ) : ℕ := (cell y i).length

/-- The framed word of the edge with ends `p` and `q`. -/
private def frame (p q : Word) : Word := delimit (delimit p ++ q)

private def siteName (t v e : ℕ) : Word := name (3 * t) v e

private def leafName (t v e : ℕ) : Word := name (3 * t + 1) v e

private def railName (c : Fin 3) (r k v e : ℕ) : Word := name (3 * railTag c r k + 2) v e

private def hubName : Word := siteName 0 0 0

private def ownWord (m : ℕ) (c : Fin 3) (v e : ℕ) : Word :=
  frame (if decide (e = 0) then siteName 1 v 0 else railName c 1 2 v (e - 1))
    (if decide (e < m) then railName c 0 0 v e else hubName)

private def innWord (y : Word) (c : Fin 3) (v e : ℕ) : Word :=
  frame (if decide (v = num y (e + e + 1)) || decide (v = num y (e + e + 2)) then
    siteName (2 + c) e 0 else hubName) (railName c 1 0 v e)

private def rungWord (c k : Fin 3) (v e : ℕ) : Word :=
  frame (siteName (rungTag c k) v e) (leafName (rungTag c k) v e) ++
    (frame (railName c 0 k v e) (siteName (rungTag c k) v e) ++
      frame (railName c 1 k v e) (siteName (rungTag c k) v e))

private def slatWord (c : Fin 3) (k : Fin 2) (v e : ℕ) : Word :=
  frame (railName c 0 k v e) (railName c 0 (k + 1) v e) ++
    frame (railName c 1 k v e) (railName c 1 (k + 1) v e)

/-- The framed edges of the multigraph, in the order of `edgeList`. The graph gets one vertex
more than the input says, so that it has a vertex. -/
private def edgesWord (y : Word) : Word :=
  frame hubName (leafName 0 0 0) ++
  (List.range (num y 0 + 1)).flatMap (fun v =>
    frame (siteName 1 v 0) (leafName 1 v 0) ++ frame hubName (siteName 1 v 0)) ++
  (List.range (size y / 2)).flatMap (fun e => (List.finRange 3).flatMap fun c : Fin 3 =>
    frame (siteName (2 + c) e 0) (leafName (2 + c) e 0) ++
      frame hubName (siteName (2 + c) e 0)) ++
  (List.range (num y 0 + 1)).flatMap (fun v =>
    (List.range (size y / 2 + 1)).flatMap fun e => (List.finRange 3).flatMap fun c =>
      ownWord (size y / 2) c v e) ++
  (List.range (num y 0 + 1)).flatMap fun v =>
    (List.range (size y / 2)).flatMap fun e => (List.finRange 3).flatMap fun c =>
      innWord y c v e ++ frame (railName c 0 2 v e) hubName ++
        ((List.finRange 3).flatMap fun k => rungWord c k v e) ++
        (List.finRange 2).flatMap fun k => slatWord c k v e

private theorem code_before (v : Fin n) (c : Fin 3) (e : Fin (m + 1)) :
    code (before v c e) =
      if decide (e.val = 0) then siteName 1 v 0 else railName c 1 2 v (e.val - 1) := by
  cases e using Fin.cases <;> simp [before, code, label, siteLabel, siteName, railName]

private theorem code_after (v : Fin n) (c : Fin 3) (e : Fin (m + 1)) :
    code (after v c e) =
      if decide (e.val < m) then railName c 0 0 v e.val else hubName := by
  cases e using Fin.lastCases <;>
    simp [after, code, label, siteLabel, siteName, railName, hubName]

private theorem edgesWord_eq {y : Word} (hn : num y 0 + 1 = n) (hm : size y / 2 = m)
    (ha : ∀ e : Fin m, num y (e + e + 1) = a e) (hb : ∀ e : Fin m, num y (e + e + 2) = b e) :
    edgesWord y = ((edgeList n m).map (word a b)).flatMap delimit := by
  have hr (k : ℕ) (F : ℕ → Word) :
      (List.range k).flatMap F = (List.finRange k).flatMap fun i : Fin k => F i := by
    rw [show List.range k = (List.finRange k).map Fin.val from
      List.ext_getElem (by simp) (by simp), List.flatMap_map]
  unfold edgesWord edgeList
  rw [hn, hm]
  simp only [hr, List.map_append, List.flatMap_append, List.map_flatMap, List.flatMap_assoc,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have ho (v : Fin n) (c : Fin 3) (e : Fin (m + 1)) :
      ownWord m c v e = delimit (word a b (own v c e)) := by
    rw [ownWord, ← code_before, ← code_after]
    rfl
  have hi (v : Fin n) (c : Fin 3) (e : Fin m) :
      innWord y c v e = delimit (word a b (inn v c e)) := by
    rw [innWord, ha, hb]
    simp only [word, ends, start, frame, ← Bool.decide_or, ← Fin.ext_iff, decide_eq_true_eq]
    split <;> rfl
  simp only [ho, hi]
  rfl

end Words

/-! ### Polynomial time -/

section PolyTime

open MetaMathlibExt.BitstringEncoding (delimit bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding (PolyCount)
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair polyAppend
  polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame afterFrame polyFirstFrame
  polyAfterFrame polyPack polyIte polyTail polyFrameAt)
open Cslib.Complexity.Karp (encodeE)

private theorem polyWords {ι : Type*} (l : List ι) {F : ι → Word → Word}
    (hF : ∀ i, IsPolyTime (F i)) : IsPolyTime fun s => l.flatMap fun i => F i s := by
  induction l with
  | nil => exact polyConst []
  | cons i l ih => exact polyAppend (hF i) ih

private theorem polyRange {N : Word → ℕ} {F : Word → ℕ → Word} (hN : PolyCount N)
    (hF : ∀ {Y : Word → Word} {i : Word → ℕ}, IsPolyTime Y → PolyCount i →
      IsPolyTime fun s => F (Y s) (i s)) : IsPolyTime fun y => (List.range (N y)).flatMap (F y) :=
  Cslib.Complexity.PolynomialEncoding.polyFlatMapRange hN
    (hF polyAfterFrame (.length polyFirstFrame))

private theorem polyNest {N : Word → ℕ} {K : Word → ℕ → ℕ} {F : Word → ℕ → ℕ → Word}
    (hN : PolyCount N)
    (hK : ∀ {Y : Word → Word} {i : Word → ℕ}, IsPolyTime Y → PolyCount i →
      PolyCount fun s => K (Y s) (i s))
    (hF : ∀ {Y : Word → Word} {i j : Word → ℕ}, IsPolyTime Y → PolyCount i → PolyCount j →
      IsPolyTime fun s => F (Y s) (i s) (j s)) :
    IsPolyTime fun y => (List.range (N y)).flatMap fun i =>
      (List.range (K y i)).flatMap (F y i) := by
  refine Cslib.Complexity.PolynomialEncoding.polyFlatMapRange hN ?_
  have hl := PolyCount.length polyFirstFrame
  exact Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (hK polyAfterFrame hl)
    (f := fun s => F (afterFrame s) (firstFrame s).length)
    (hF (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp hl) hl)

private theorem polySize {w : Word → Word} (hw : IsPolyTime w) :
    PolyCount fun s => size (w s) :=
  .length (hw.comp (polyScan _ _ _))

private theorem polyCell {w : Word → Word} {i : Word → ℕ} (hw : IsPolyTime w)
    (hi : PolyCount i) : IsPolyTime fun s => cell (w s) (i s) :=
  polyFrameAt hi.binary hw

private theorem polyNum {y : Word → Word} {i : Word → ℕ} (hy : IsPolyTime y)
    (hi : PolyCount i) : PolyCount fun s => num (y s) (i s) :=
  .length (polyCell hy hi)

private theorem polyHalf {k : Word → ℕ} (hk : PolyCount k) : PolyCount fun s => k s / 2 := by
  -- Write every second bit.
  let half := scan (fun (q : Bool) _ => (!q, if q then [false] else [])) (fun _ => [])
  have h (k : ℕ) (q : Bool) :
      half q (List.replicate k false) = List.replicate ((k + q.toNat) / 2) false := by
    induction k generalizing q with
    | zero => cases q <;> rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change (if q then [false] else []) ++ half (!q) _ = _
      rw [ih]
      cases q
      · rfl
      · change List.replicate (k / 2 + 1) false = _
        rw [← Nat.add_div_right k two_pos]
        rfl
  have hp : IsPolyTime (half false) := polyScan _ _ _
  simpa [PolyCount, Function.comp_def, h] using hk.comp hp

private theorem polyMeet {p q : Word → Word} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => meet (p s) (q s) := by
  have eq {u v : Word → Word} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => decide (u s = v s) :=
    (polyPair hu hv).comp MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP.polyListEq
  have hp₁ := hp.comp polyFirstFrame
  have hp₂ := hp.comp polyAfterFrame
  have hq₁ := hq.comp polyFirstFrame
  have hq₂ := hq.comp polyAfterFrame
  exact combine Bool.or (combine Bool.or (combine Bool.or (eq hp₁ hq₁) (eq hp₁ hq₂))
    (eq hp₂ hq₁)) (eq hp₂ hq₂)

private theorem polyLineInstance : IsPolyTime fun w : Word => bitEncode (lineInstance w) := by
  have h := polyNest (N := size) (K := fun _ j => j) (F := fun w j i =>
      if meet (cell w i) (cell w j) then delimit (bitEncode (i, j)) else [])
    (polySize ⟨Turing.idComputableInPolyTime _⟩) (fun _ hi => hi) fun hY hj hi =>
      polyIte (polyMeet (polyCell hY hi) (polyCell hY hj))
        ((polyPack hi.binary hj.binary).comp polyDelimit) (polyConst [])
  convert polyPack (polySize ⟨Turing.idComputableInPolyTime _⟩).binary h using 2 with w
  change delimit (bitEncode (size w)) ++ bitEncode (lineInstance w).2 = _
  congr 1
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, lineInstance]
  simp only [List.flatMap_assoc]
  refine List.flatMap_congr fun j _ => List.flatMap_congr fun i _ => ?_
  split <;> simp

private theorem polyName (t : ℕ) {v e : Word → ℕ} (hv : PolyCount v) (he : PolyCount e) :
    IsPolyTime fun s => name t (v s) (e s) :=
  polyPack (polyConst _) (polyPack hv he)

private theorem polyFrame {p q : Word → Word} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => frame (p s) (q s) :=
  (polyPack hp hq).comp polyDelimit

private theorem polyPred {e : Word → ℕ} (he : PolyCount e) : PolyCount fun s => e s - 1 := by
  simpa [PolyCount, Function.comp_def] using he.comp polyTail

private theorem polyEdgesWord : IsPolyTime edgesWord := by
  have zero : PolyCount fun _ => 0 := .const 0
  have hy : IsPolyTime fun y : Word => y := ⟨Turing.idComputableInPolyTime _⟩
  have hn : PolyCount fun y => num y 0 + 1 := (polyNum hy zero).add (.const 1)
  have hm : PolyCount fun y => size y / 2 := polyHalf (polySize hy)
  have hub : IsPolyTime fun _ : Word => hubName := polyConst _
  refine polyAppend (polyAppend (polyAppend (polyAppend (polyConst _)
    (polyRange hn fun _ hv => ?_)) (polyRange hm fun _ he => polyWords _ fun c => ?_))
    (polyNest hn (K := fun y _ => size y / 2 + 1) (fun hY _ => ?_)
      fun hY hv he => polyWords _ fun c => ?_))
    (polyNest hn (K := fun y _ => size y / 2) (fun hY _ => hY.comp hm)
      fun hY hv he => polyWords _ fun c => polyAppend (polyAppend (polyAppend ?_ ?_) ?_) ?_)
  · exact polyAppend (polyFrame (polyName _ hv zero) (polyName _ hv zero))
      (polyFrame hub (polyName _ hv zero))
  · exact polyAppend (polyFrame (polyName _ he zero) (polyName _ he zero))
      (polyFrame hub (polyName _ he zero))
  · exact PolyCount.add (hY.comp hm) (.const 1)
  · exact polyFrame (polyIte (he.eq zero) (polyName _ hv zero) (polyName _ hv (polyPred he)))
      (polyIte (PolyCount.le (he.add (.const 1)) (hY.comp hm)) (polyName _ hv he) hub)
  · have hc (k : ℕ) := hv.eq (polyNum hY ((he.add he).add (.const k)))
    exact polyFrame (polyIte (combine Bool.or (hc 1) (hc 2)) (polyName _ he zero) hub)
      (polyName _ hv he)
  · exact polyFrame (polyName _ hv he) hub
  · refine polyWords _ fun k => polyAppend ?_ (polyAppend ?_ ?_) <;>
      exact polyFrame (polyName _ hv he) (polyName _ hv he)
  · refine polyWords _ fun k => polyAppend ?_ ?_ <;>
      exact polyFrame (polyName _ hv he) (polyName _ hv he)

/-! ### Reading the coloring instance -/

/-- Frames each of the unary numbers by which `encodeE` writes a graph. -/
private def read : Word → Word :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem polyRead : IsPolyTime read := polyScan _ _ _

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : read (encodeE n es) =
    (List.replicate n true :: es.flatMap fun e =>
      [List.replicate e.1 true, List.replicate e.2 true]).flatMap delimit := by
  have h₁ (x : Word) : read x = x.flatMap fun b => if b then [true, true] else [false] := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [List.flatMap_cons, ← ih]
      rfl
  have h₂ (k : ℕ) : (List.replicate k true ++ [false]).flatMap
      (fun b => if b then [true, true] else [false]) = delimit (List.replicate k true) := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, delimit] using ih
  have h₃ : encodeE n es = List.replicate n true ++ [false] ++ es.flatMap fun e =>
      List.replicate e.1 true ++ [false] ++ (List.replicate e.2 true ++ [false]) := by
    simp [encodeE]
  rw [h₁, h₃, List.flatMap_append, h₂, List.flatMap_assoc, List.flatMap_cons, List.flatMap_assoc]
  simp only [List.flatMap_append, h₂, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem read_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    num (read (encodeE n es)) 0 = n ∧ size (read (encodeE n es)) / 2 = es.length ∧
      ∀ k (hk : k < es.length), num (read (encodeE n es)) (k + k + 1) = es[k].1 ∧
        num (read (encodeE n es)) (k + k + 2) = es[k].2 := by
  have h {α β : Type} (l : List α) (f g : α → β) (k : ℕ) :
      (l.flatMap fun e => [f e, g e])[k + k]? = l[k]?.map f ∧
        (l.flatMap fun e => [f e, g e])[k + k + 1]? = l[k]?.map g := by
    induction l generalizing k with
    | nil => simp
    | cons e l ih =>
      cases k with
      | zero => simp
      | succ k => simpa [show k + 1 + (k + 1) = k + k + 1 + 1 by omega] using ih k
  simp only [num, read_encodeE, cell_frames, size_frames]
  refine ⟨by simp, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · simp only [List.length_cons, List.length_flatMap, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    omega
  · rw [List.getElem?_cons_succ, (h es _ _ k).1]
    simp [hk]
  · rw [List.getElem?_cons_succ, (h es _ _ k).2]
    simp [hk]

end PolyTime

/-! ### The reduction -/

section Reduction

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)
open Cslib.Complexity.Karp (reduceCol isPolyTime_reduceCol satDec_eq_col3Dec_reduceCol
  col3Dec_encodeE_eq_true colorable_iff_exists_colProper encodeE)

private theorem lineInstance_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (WellFormed (lineInstance (edgesWord (read (encodeE n es)))) ∧
      HamiltonianCycleUndirectedFeasible (lineInstance (edgesWord (read (encodeE n es))))) ↔
      ∃ f, Cslib.Complexity.Karp.ColProper f es := by
  have hlt (e : Fin es.length) : es[e].1 < n + 1 ∧ es[e].2 < n + 1 := by
    have := hes _ (es.get_mem e)
    exact ⟨this.1.trans (Nat.lt_succ_self n), this.2.1.trans (Nat.lt_succ_self n)⟩
  let a (e : Fin es.length) : Fin (n + 1) := ⟨es[e].1, (hlt e).1⟩
  let b (e : Fin es.length) : Fin (n + 1) := ⟨es[e].2, (hlt e).2⟩
  have hab (e) : a e ≠ b e := fun h => (hes _ (es.get_mem e)).2.2 (Fin.val_eq_of_eq h)
  obtain ⟨hn, hm, hends⟩ := read_spec n es
  have hw := edgesWord_eq a b (congrArg (· + 1) hn) hm (fun e => (hends e e.isLt).1)
    fun e => (hends e e.isLt).2
  obtain ⟨φ⟩ := lineInstance_iso (root a b).lineGraph (word a b) nodup_edgeList mem_edgeList
    (lineGraph_adj_iff a b)
  rw [← hw] at φ
  set i := lineInstance (edgesWord (read (encodeE n es)))
  have h3 : 3 ≤ i.1 := by
    have := three_le_card (m := es.length) n.succ_pos
    rwa [← Fintype.card_congr φ.toEquiv, Fintype.card_fin] at this
  constructor
  · rintro ⟨-, -, h⟩
    obtain ⟨f, hf⟩ := coloring_of_isHamiltonian a b hab n.succ_pos (isHamiltonian_congr φ h)
    let g (k : ℕ) : Fin 3 := if h : k < n + 1 then f ⟨k, h⟩ else 0
    have hg (v : Fin (n + 1)) : g v = f v := dite_eq_left v.isLt
    refine ⟨g, fun e he => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have := hf ⟨k, hk⟩
    rwa [← hg, ← hg] at this
  · rintro ⟨f, hf⟩
    have h := isHamiltonian_of_coloring a b n.succ_pos (f := fun v => f v)
      fun e => hf _ (es.get_mem e)
    refine ⟨⟨wellFormed_lineInstance (show 0 < i.1 by omega), ?_⟩, h3,
      isHamiltonian_congr φ.symm h⟩
    exact (isClawFree_multigraph_lineGraph _).of_isIndContained ⟨φ.toEmbedding⟩

/-- **SAT reduces to HAMILTONIAN CIRCUIT for claw-free graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Bertossi (1981). -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitClawFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitClawFreeDec := by
  refine ⟨(fun w => bitEncode (lineInstance w)) ∘ edgesWord ∘ read ∘ reduceCol,
    ((isPolyTime_reduceCol.comp polyRead).comp polyEdgesWord).comp polyLineInstance, fun x => ?_⟩
  obtain ⟨n, es, hx, hes⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, hx, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper hes, and_iff_right fun e he => ⟨(hes e he).1, (hes e he).2.1⟩,
    ← lineInstance_iff hes]
  simp only [Function.comp_apply, hx, hamiltonianCircuitClawFreeDec, bitDecode_bitEncode,
    decide_eq_true_eq]

end Reduction

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree
