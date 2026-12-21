/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to undirected Hamiltonian path

Start with the directed path instance produced by `reduceHam`. Split each vertex into an
entry, a middle and an exit, and give the prescribed start and end one leaf each. The leaves
force the orientation up to reversal; the two neighbours of each middle force its triple.

For the bit complexity we reuse the graph-coloring transducer: it already writes a fresh
triple of consecutive binary numbers for each unary edge, as well as both original endpoints.
Two projections of its output give the internal edges and the connections between triples.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Logic.LegacyPL
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Edges := List (ℕ × ℕ)

private def entry (i : ℕ) := 3 * i + 2
private def mid (i : ℕ) := 3 * i + 3
private def exitV (i : ℕ) := 3 * i + 4

private def links (i : ℕ) : Edges := [(entry i, mid i), (exitV i, mid i)]

private def joins (s t : ℕ) (es : Edges) : Edges :=
  (0, entry s) :: (1, exitV t) :: es.map fun e => (exitV e.1, entry e.2)

private def splitGraph (s t n : ℕ) (es : Edges) : HamiltonianPathUndirectedInstance :=
  (3 * n + 2, (List.range n).flatMap links ++ joins s t es)

private theorem mem_split {s t n u v : ℕ} {es : Edges} :
    (u, v) ∈ (splitGraph s t n es).2 ↔
      (∃ i < n, (u = entry i ∨ u = exitV i) ∧ v = mid i) ∨
      (u = 0 ∧ v = entry s) ∨ (u = 1 ∧ v = exitV t) ∨
      ∃ i j, (i, j) ∈ es ∧ u = exitV i ∧ v = entry j := by
  simp only [splitGraph, List.mem_append, List.mem_flatMap, List.mem_range, links, joins,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_map, Prod.exists]
  simp only [← or_and_right, @eq_comm ℕ u, @eq_comm ℕ v]

private theorem split_wf {s t n : ℕ} {es : Edges} (hs : s < n) (ht : t < n)
    (hd : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (splitGraph s t n es) := by
  have hm {u v : ℕ} (h : (u, v) ∈ (splitGraph s t n es).2) :
      u < 3 * n + 2 ∧ v < 3 * n + 2 ∧ u ≠ v ∧ (v, u) ∉ (splitGraph s t n es).2 := by
    rw [mem_split] at h
    rw [mem_split]
    rcases h with ⟨i, hi, hu, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    case' inr.inr.inr => have hh : i < n ∧ j < n := hb _ hij
    all_goals
      simp only [entry, exitV, mid] at *
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, l, _, _, _⟩) <;> omega
  refine ⟨Nat.zero_lt_succ _, ?_, fun e he => hm he⟩
  apply List.nodup_append.mpr
  refine ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i _
    simp [links, entry, exitV]
  · apply List.nodup_range.pairwise_of_forall_ne
    intro i _ j _ h
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hi hj
    simp [links, mid] at hi hj
    omega
  · have hmap := hd.map_on (f := fun e => (exitV e.1, entry e.2)) (by
      rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq, exitV, entry] at h ⊢
      omega)
    rw [joins, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hmap⟩ <;> simp [exitV]
  · rintro ⟨u, v⟩ hi _ hj rfl
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hi
    simp only [links, joins, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.mem_map, Prod.exists, mid, entry, exitV] at hi hj
    rcases hj with _ | _ | ⟨a, b, _, _⟩ <;> omega

/-! ### Paths on natural-number labels -/

private def near (E : Edges) (u v : ℕ) := (u, v) ∈ E ∨ (v, u) ∈ E

private theorem feasible_iff {g : HamiltonianPathUndirectedInstance} (hw : WellFormed g) :
    HamiltonianPathUndirectedFeasible g ↔ ∃ p : List ℕ, p.Nodup ∧ p.length = g.1 ∧
      (∀ v < g.1, v ∈ p) ∧ p.IsChain (near g.2) := by
  constructor
  · rintro ⟨p, hd, hl, hm, ha⟩
    refine ⟨p.map Fin.val, hd.map Fin.val_injective, by simpa, fun v h =>
      List.mem_map.mpr ⟨⟨v, h⟩, hm _, rfl⟩, ?_⟩
    rw [List.isChain_map, List.isChain_iff_getElem]
    exact fun i hi => ((SimpleGraph.fromRel_adj _ _ _).mp (ha i hi)).2
  · rintro ⟨p, hd, hl, hm, ha⟩
    have hp := ((List.nodup_range (n := g.1)).subperm (l₂ := p)
      (fun _ h => hm _ (List.mem_range.mp h))).perm_of_length_le (by simp [hl])
    have hb (x) (h : x ∈ p) : x < g.1 := List.mem_range.mp (hp.mem_iff.mpr h)
    let q : List (Fin g.1) := (p.attachWith (· < g.1) hb).map fun x => ⟨x.1, x.2⟩
    have hq : q.map Fin.val = p := by
      simp only [q, List.map_map, Function.comp_def]
      exact (List.attachWith_map_val (f := id) hb).trans (List.map_id _)
    rw [← hq] at hd hl hm ha
    refine ⟨q, List.Nodup.of_map _ hd, by simpa using hl, fun v => ?_, ?_⟩
    · obtain ⟨w, hw', he⟩ := List.mem_map.mp (hm v v.isLt)
      exact Fin.ext he ▸ hw'
    · rw [List.isChain_map, List.isChain_iff_getElem] at ha
      intro j hj
      apply (SimpleGraph.fromRel_adj _ _ _).mpr
      refine ⟨fun h => ?_, ha j hj⟩
      have h' := ha j hj
      rw [h] at h'
      exact (hw.2.2 _ (h'.elim id id)).2.2.1 rfl

private def block (i : ℕ) := [entry i, mid i, exitV i]

private theorem blocks_length (p : List ℕ) : (p.flatMap block).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [block, Nat.mul_succ, Nat.add_comm]

private theorem expand_chain {t n : ℕ} {es : Edges} (s : ℕ) (u : ℕ) (l : List ℕ)
    (hb : ∀ v ∈ u :: l, v < n) (ht : (u :: l).getLast? = some t)
    (ha : (u :: l).IsChain (Path.arc n es)) :
    (((u :: l).flatMap block) ++ [1]).IsChain (near (splitGraph s t n es).2) := by
  induction l generalizing u
  all_goals
    have hu := hb u (by simp)
    rw [List.flatMap_cons, block, List.append_assoc, List.cons_append, List.cons_append,
      List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_cons_cons]
    refine ⟨Or.inl (mem_split.mpr (.inl ⟨u, hu, .inl rfl, rfl⟩)),
      Or.inr (mem_split.mpr (.inl ⟨u, hu, .inr rfl, rfl⟩)), ?_⟩
  case nil =>
    obtain rfl := Option.some.inj ht
    exact List.isChain_pair.mpr (.inr (mem_split.mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
  case cons v l ih =>
    obtain ⟨huv, htail⟩ := List.isChain_cons_cons.mp ha
    apply List.isChain_cons_cons.mpr
    exact ⟨.inl (mem_split.mpr (.inr (.inr (.inr ⟨u, v, huv.1, rfl, rfl⟩)))),
      ih v (fun w h => hb w (List.mem_cons_of_mem _ h)) ht htail⟩

private theorem expand {s t n : ℕ} {es : Edges} (hw : WellFormed (splitGraph s t n es))
    {p : List ℕ} (h : IsHamPath n es s t p) :
    HamiltonianPathUndirectedFeasible (splitGraph s t n es) := by
  let q := 0 :: (p.flatMap block ++ [1])
  have hl : q.length = 3 * n + 2 := by
    simp only [q, List.length_cons, List.length_append, blocks_length, h.2.1, List.length_nil]
  have hm (v : ℕ) (hv : v < 3 * n + 2) : v ∈ q := by
    simp only [q, List.mem_cons, List.mem_append, List.mem_flatMap]
    by_cases hv' : v < 2
    · omega
    refine .inr (.inl ⟨(v - 2) / 3, mem_of_isHamPath h (by omega), ?_⟩)
    simp only [block, entry, mid, exitV, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hd := ((List.nodup_range (n := 3 * n + 2)).subperm (l₂ := q)
    (fun _ hv => hm _ (List.mem_range.mp hv))).perm_of_length_le (by simp [hl])
  refine (feasible_iff hw).mpr ⟨q, hd.nodup List.nodup_range, hl, hm, ?_⟩
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp h.2.2.2.1
  exact List.isChain_cons_cons.mpr ⟨.inl (mem_split.mpr (.inr (.inl ⟨rfl, rfl⟩))),
    expand_chain s s l h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩

/-! ### Recovering the directed path -/

private theorem neighbours {p : List ℕ} {E : Edges} {v : ℕ} (hd : p.Nodup)
    (ha : p.IsChain (near E)) (hv : v ∈ p) (hh : p.head? ≠ some v)
    (hl : p.getLast? ≠ some v) :
    ∃ x y, [x, v] <:+: p ∧ [v, y] <:+: p ∧ x ≠ y ∧ near E v x ∧ near E v y := by
  obtain ⟨x, hx⟩ := exists_pair_infix_right (List.mem_reverse.mpr hv) (by simpa using hh)
  have hx' : [x, v] <:+: p := by simpa using hx.reverse
  obtain ⟨y, hy⟩ := exists_pair_infix_right hv hl
  exact ⟨x, y, hx', hy, fun h => not_pair_infix_swap hd hx' (h.symm ▸ hy),
    (List.isChain_pair.mp (ha.infix hx')).symm, List.isChain_pair.mp (ha.infix hy)⟩

private theorem leaf_ends {p : List ℕ} {E : Edges} {v w : ℕ} (hd : p.Nodup)
    (ha : p.IsChain (near E)) (hv : v ∈ p) (h : ∀ u, near E v u → u = w) :
    p.head? = some v ∨ p.getLast? = some v := by
  by_contra! he
  obtain ⟨x, y, _, _, hne, hx, hy⟩ := neighbours hd ha hv he.1 he.2
  exact hne ((h _ hx).trans (h _ hy).symm)

private theorem leaf_zero {s t n u : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 0 u) : u = entry s := by
  simp only [near, mem_split, entry, mid, exitV] at h ⊢
  rcases h with (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) |
    (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) <;> omega

private theorem leaf_one {s t n u : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 1 u) : u = exitV t := by
  simp only [near, mem_split, entry, mid, exitV] at h ⊢
  rcases h with (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) |
    (⟨i, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨i, j, _, _, _⟩) <;> omega

private theorem middle_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (mid i) u) : u = entry i ∨ u = exitV i := by
  simp only [near, mem_split, entry, mid, exitV] at h ⊢
  rcases h with (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) |
    (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> omega

private theorem exit_near {s t n u i : ℕ} {es : Edges}
    (h : near (splitGraph s t n es).2 (exitV i) u) (hne : u ≠ mid i) :
    (u = 1 ∧ i = t) ∨ ∃ j, (i, j) ∈ es ∧ u = entry j := by
  simp only [near, mem_split, entry, mid, exitV] at h hne ⊢
  rcases h with (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, hkj, he, hu⟩) |
    (⟨k, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨k, j, _, _, _⟩) <;> try omega
  obtain rfl : k = i := by omega
  exact .inr ⟨j, hkj, hu⟩

-- At a middle vertex both neighbours must be used. A path arriving at the entry
-- from outside the triple must therefore traverse the triple in the forward direction.
private theorem forced {p : List ℕ} {s t n : ℕ} {es : Edges} (hd : p.Nodup)
    (ha : p.IsChain (near (splitGraph s t n es).2)) (hh : p.head? = some 0)
    (hl : p.getLast? = some 1) (hm : ∀ v < 3 * n + 2, v ∈ p)
    {i z : ℕ} (hi : i < n) (hz : z ≠ mid i) (he : [z, entry i] <:+: p) :
    [entry i, mid i] <:+: p ∧ [mid i, exitV i] <:+: p := by
  obtain ⟨x, y, hx, hy, hxy, ax, ay⟩ := neighbours hd ha (hm (mid i) (by unfold mid; omega))
    (by simp [hh, mid]) (by simp [hl, mid])
  rcases middle_near ax with rfl | rfl <;> rcases middle_near ay with rfl | rfl
  · exact (hxy rfl).elim
  · exact ⟨hx, hy⟩
  · exact (hz (pair_infix_left_unique hd he hy)).elim
  · exact (hxy rfl).elim

-- Peel triples from a suffix, keeping the preceding label `z` to exclude a backward step.
private theorem contract_tail {p : List ℕ} {s t n : ℕ} {es : Edges} (hd : p.Nodup)
    (ha : p.IsChain (near (splitGraph s t n es).2)) (hh : p.head? = some 0)
    (hl : p.getLast? = some 1) (hm : ∀ v < 3 * n + 2, v ∈ p)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (k : ℕ) (i z : ℕ) (l : List ℕ)
    (hk : l.length ≤ k) (hi : i < n) (hz : z ≠ mid i)
    (hs : z :: entry i :: l <:+ p) (ht : (entry i :: l).getLast? = some 1) :
    ∃ q : List ℕ, entry i :: l = q.flatMap block ++ [1] ∧ q.head? = some i ∧
      q.getLast? = some t ∧ (∀ u ∈ q, u < n) ∧ q.IsChain (Path.arc n es) := by
  induction k using Nat.strong_induction_on generalizing i z l with
  | ind k ih =>
    have first : [z, entry i] <:+: p := (show [z, entry i] <+: z :: entry i :: l from
      ⟨l, rfl⟩).isInfix.trans hs.isInfix
    obtain ⟨h₁, h₂⟩ := forced hd ha hh hl hm hi hz first
    obtain _ | ⟨x, l⟩ := l
    · simp [entry] at ht
    have hx : [entry i, x] <:+: p := (show [entry i, x] <:+: z :: entry i :: x :: l from
      ⟨[z], l, rfl⟩).trans hs.isInfix
    obtain rfl := pair_infix_right_unique hd hx h₁
    obtain _ | ⟨y, l⟩ := l
    · simp [mid] at ht
    have hy : [mid i, y] <:+: p := (show [mid i, y] <:+: z :: entry i :: mid i :: y :: l from
      ⟨[z, entry i], l, rfl⟩).trans hs.isInfix
    obtain rfl := pair_infix_right_unique hd hy h₂
    obtain _ | ⟨w, l⟩ := l
    · simp [exitV] at ht
    have hs' : exitV i :: w :: l <:+ p :=
      (show exitV i :: w :: l <:+ z :: entry i :: mid i :: exitV i :: w :: l from
        ⟨[z, entry i, mid i], rfl⟩).trans hs
    have hw : [exitV i, w] <:+: p := (show [exitV i, w] <+: exitV i :: w :: l from
      ⟨l, rfl⟩).isInfix.trans hs'.isInfix
    have hne : w ≠ mid i := fun he => not_pair_infix_swap hd h₂ (he ▸ hw)
    rcases exit_near (List.isChain_pair.mp (ha.infix hw)) hne with ⟨rfl, rfl⟩ | ⟨j, hij, rfl⟩
    · have hn := (List.nodup_cons.mp (List.nodup_cons.mp (hs'.nodup hd)).2).1
      have he : l = [] := by
        cases l with
        | nil => rfl
        | cons a l =>
          have hlast : (a :: l).getLast? = some 1 := ht
          obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp hlast
          exact (hn (by simp [hr])).elim
      subst l
      exact ⟨[i], rfl, rfl, rfl, by simpa, by simp⟩
    · have hj : j < n := (hb _ hij).2
      obtain ⟨q, hq, hhead, hlast, hbound, hchain⟩ := ih l.length (by simp at hk; omega)
        j (exitV i) l le_rfl hj (by unfold exitV mid; omega) hs' ht
      refine ⟨i :: q, ?_, rfl, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, List.append_assoc, ← hq]; rfl
      · obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hhead
        exact hlast
      · simpa using And.intro hi hbound
      · obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hhead
        exact List.isChain_cons_cons.mpr ⟨⟨hij, hi, hj⟩, hchain⟩

private theorem contract {s t n : ℕ} {es : Edges} (hs : s < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hw : WellFormed (splitGraph s t n es))
    (h : HamiltonianPathUndirectedFeasible (splitGraph s t n es)) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨p, hd, hl, hm, ha⟩ := (feasible_iff hw).mp h
  change p.length = 3 * n + 2 at hl
  change ∀ v < 3 * n + 2, v ∈ p at hm
  have h₀ := leaf_ends hd ha (hm 0 (by omega)) (fun _ h => leaf_zero h)
  have h₁ := leaf_ends hd ha (hm 1 (by omega)) (fun _ h => leaf_one h)
  obtain ⟨q, hd', hl', hm', ha', hh, ht⟩ : ∃ q : List ℕ, q.Nodup ∧ q.length = 3 * n + 2 ∧
      (∀ v < 3 * n + 2, v ∈ q) ∧ q.IsChain (near (splitGraph s t n es).2) ∧
      q.head? = some 0 ∧ q.getLast? = some 1 := by
    rcases h₀ with h₀ | h₀
    · exact ⟨p, hd, hl, hm, ha, h₀, h₁.resolve_left (by simp [h₀])⟩
    · refine ⟨p.reverse, by simpa, by simpa, fun v hv => List.mem_reverse.mpr (hm v hv),
        List.isChain_reverse.mpr (ha.imp fun _ _ h => h.symm), by simpa, ?_⟩
      rw [List.getLast?_reverse]
      exact h₁.resolve_right (by simp [h₀])
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
  obtain _ | ⟨x, l⟩ := l
  · simp at ht
  obtain rfl := leaf_zero (List.isChain_cons_cons.mp ha').1
  obtain ⟨r, hr, hrh, hrt, hrb, hra⟩ := contract_tail hd' ha' rfl ht hm' hb l.length s 0 l
    le_rfl hs (by simp [mid]) ⟨[], rfl⟩ ht
  refine ⟨r, ?_, ?_, hrb, hrh, hrt, hra⟩
  · have hn := (List.nodup_cons.mp hd').2
    rw [hr] at hn
    have hdis := (List.nodup_flatMap.mp (List.nodup_append.mp hn).1).2
    apply List.Pairwise.imp _ hdis
    intro a b hdis' he
    subst b
    exact (List.disjoint_left.mp hdis' (show entry a ∈ block a by simp [block])) (by simp [block])
  · rw [List.length_cons, hr, List.length_append, blocks_length] at hl'
    simp only [List.length_cons, List.length_nil] at hl'
    omega

/-! ### The directed instances produced from SAT have no repeated arcs -/

-- Even at a top shared by successive diamonds, the larger endpoint identifies the diamond.
private theorem diamond_interval {φ : CNF} {x i u v : ℕ} (h : (u, v) ∈ diamondEdges φ i x) :
    hpT φ.length i < max u v ∧ max u v ≤ hpT φ.length (i + 1) := by
  have := le_hpT φ.length i
  rw [hpT_succ]
  simp only [diamondEdges, hpR, hpT_succ, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_ite_nil_right] at h
  rcases h with (h | ⟨l, hl, h⟩) | ⟨j, hj, h⟩ <;> omega

private theorem diamond_nodup (φ : CNF) (i x : ℕ) (hm : 0 < φ.length) :
    (diamondEdges φ i x).Nodup := by
  have := le_hpT φ.length i
  unfold diamondEdges
  dsimp only
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hpR, hpT_succ, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    omega
  · apply List.nodup_flatMap.mpr
    refine ⟨fun l _ => by simp [hpR], List.nodup_range.pairwise_of_forall_ne ?_⟩
    intro j _ k _ hjk
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hj hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, hpR] at hj hk
    omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    obtain ⟨l, hl, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      hpR, hpT_succ] at hu hv hl
    omega
  · apply List.nodup_flatMap.mpr
    refine ⟨?_, List.nodup_range.pairwise_of_forall_ne ?_⟩
    · intro j hj
      rw [List.mem_range] at hj
      split <;> split <;> simp only [hpR, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, not_false_eq_true, and_true] <;> omega
    · intro j hj k hk hjk
      apply List.disjoint_left.mpr
      rintro ⟨u, v⟩ hu hv
      simp only [List.mem_range, List.mem_append, List.mem_ite_nil_right, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, hpR] at hj hk hu hv
      omega
  · rintro ⟨u, v⟩ hu _ hv rfl
    obtain ⟨j, hj, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_range, List.mem_append, List.mem_flatMap, List.mem_ite_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, hpR, hpT_succ] at hu hj hv
    rcases hu with hu | ⟨l, hl, hu⟩ <;> omega

private theorem hamEdges_nodup (φ : CNF) : (hamEdges φ).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i hi
    apply diamond_nodup
    cases φ with
    | nil => simp [hamVars, Cslib.CookLevin.varsOf] at hi
    | cons => simp
  · apply List.pairwise_lt_range.imp_of_mem
    intro i j _ _ hij
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hi hj
    exact (diamond_interval hj).1.not_ge ((diamond_interval hi).2.trans (hpT_mono hij))

private theorem ham_range (x : List Bool) :
    ∃ s t n es, reduceHam x = Path.encodeP s t n es ∧ s < n ∧ t < n ∧ es.Nodup ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceHam
  split
  · rename_i φ _
    refine ⟨_, _, _, _, show toHam φ = _ from rfl, Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)),
      Nat.lt_succ_self _, hamEdges_nodup φ, ?_⟩
    rintro ⟨u, v⟩ h
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp h
    have hb := (diamond_interval he).2.trans (hpT_mono (List.mem_range.mp hi))
    exact ⟨Nat.lt_succ_of_le (le_trans (le_max_left _ _) hb),
      Nat.lt_succ_of_le (le_trans (le_max_right _ _) hb)⟩
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide, List.nodup_nil, by simp⟩

/-! ### Two unary inputs to the graph-coloring transducer -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons length_bitEncode_list)
open GraphColoring.Hardness (gad gadget target convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Word := List Bool

-- States 0, 1, 2 read the header; 3 and 4 alternate over the endpoints of arcs.
-- In one pass emit two zeros per vertex; in the other emit the two leaf edges
-- and scale and offset the arc endpoints.
private def unaryStep (internal : Bool) (q : Fin 5) (b : Bool) : Fin 5 × Word :=
  if internal then
    if b then (q, if q = 2 then [false, false] else [])
    else (if q = 0 then 1 else if q = 1 then 2 else 3, [])
  else if b then (q, if q = 2 then [] else [true, true, true])
  else match q with
    | 0 => (1, [true, true, false, true, false])
    | 1 => (2, [true, true, true, true, false])
    | 2 => (3, [])
    | 3 => (4, [true, true, true, true, false])
    | 4 => (3, [true, true, false])

private def unary (internal : Bool) (x : Word) : Word :=
  (if internal then [true, true, false] else [false, false]) ++
    scan (unaryStep internal) (fun _ => []) 0 x

private theorem unary_poly (b : Bool) : IsPolyTime (unary b) :=
  polyAppend (polyConst _) (polyScan _ _ _)

private theorem scan_run {b : Bool} {q q' : Fin 5} {k : ℕ} {a : Bool} {w : Word}
    (h : unaryStep b q true = (q, List.replicate k a)) (h' : unaryStep b q false = (q', w))
    (n : ℕ) (r : Word) : scan (unaryStep b) (fun _ => []) q
      (List.replicate n true ++ false :: r) = List.replicate (k * n) a ++ w ++
        scan (unaryStep b) (fun _ => []) q' r := by
  induction n with
  | zero => simp [scan, h']
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, h, Nat.mul_succ, Nat.add_comm,
      List.replicate_add]
    simp only [ih, List.append_assoc]

private theorem scan_arcs (es : Edges) :
    scan (unaryStep false) (fun _ => []) 3 (edgeBits es) =
      edgeBits (es.map fun e => (exitV e.1, entry e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have cons (a b : ℕ) (l : Edges) : edgeBits ((a, b) :: l) =
        List.replicate a true ++ false :: (List.replicate b true ++ false :: edgeBits l) := by
      simp [edgeBits, List.append_assoc]
    obtain ⟨a, b⟩ := e
    rw [cons, scan_run (k := 3) (a := true) (q' := 4) (w := [true, true, true, true, false])
      rfl rfl, scan_run (k := 3) (a := true) (q' := 3) (w := [true, true, false]) rfl rfl, ih,
      List.map_cons, cons]
    simp only [exitV, entry, List.replicate_add, List.append_assoc]
    rfl

private theorem unary_joins (s t n : ℕ) (es : Edges) :
    unary false (Path.encodeP s t n es) = encodeE 0 (joins s t es) := by
  rw [unary, Path.encodeP, encodeE_eq, encodeE_eq,
    scan_run (k := 3) (a := true) (q' := 1) (w := [true, true, false, true, false]) rfl rfl,
    scan_run (k := 3) (a := true) (q' := 2) (w := [true, true, true, true, false]) rfl rfl,
    scan_run (k := 0) (a := true) (q' := 3) (w := []) rfl rfl, scan_arcs]
  simp only [joins, edgeBits, List.flatMap_cons, Nat.zero_mul, List.replicate_zero,
    List.nil_append, entry, exitV, List.replicate_add, List.append_assoc, List.cons_append]
  rfl

private theorem unary_links (s t n : ℕ) (es : Edges) :
    unary true (Path.encodeP s t n es) = encodeE 2 (List.replicate n (0, 0)) := by
  have skip (r : Word) : scan (unaryStep true) (fun _ => []) 3 r = [] := by
    induction r with
    | nil => rfl
    | cons b r ih => cases b <;> exact ih
  have rep (m : ℕ) : edgeBits (List.replicate m (0, 0)) = List.replicate (2 * m) false := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, Nat.mul_succ, Nat.add_comm, List.replicate_add, ← ih]
      rfl
  rw [unary, Path.encodeP, encodeE_eq, encodeE_eq,
    scan_run (k := 0) (a := true) (q' := 1) (w := []) rfl rfl,
    scan_run (k := 0) (a := true) (q' := 2) (w := []) rfl rfl,
    scan_run (k := 2) (a := false) (q' := 3) (w := []) rfl rfl, skip, rep]
  simp only [Nat.zero_mul, List.replicate_zero, List.nil_append, List.append_nil]
  rfl

/-! ### Projecting six-edge gadgets from the binary output -/

private def skipFrames : ℕ → Word → Word
  | 0, w => w
  | n + 1, w => afterFrame (skipFrames n w)

private theorem skip_poly (i : ℕ) : IsPolyTime (skipFrames i) := by
  induction i with
  | zero => exact ⟨Turing.idComputableInPolyTime bitEncode⟩
  | succ i ih => exact ih.comp polyAfterFrame

-- In internal mode keep the third and fifth edges. Otherwise the first edge
-- gives the original source and the sixth gives the original destination.
private def extract (internal : Bool) (w : Word) : Word :=
  if internal then
    delimit (firstFrame (skipFrames 2 w)) ++ delimit (firstFrame (skipFrames 4 w))
  else
    delimit (delimit (firstFrame (firstFrame w)) ++ afterFrame (firstFrame (skipFrames 5 w)))

private theorem extract_poly (b : Bool) : IsPolyTime (extract b) := by
  cases b with
  | true =>
    exact polyPack ((skip_poly 2).comp polyFirstFrame)
      (((skip_poly 4).comp polyFirstFrame).comp polyDelimit)
  | false =>
    exact (polyPack (polyFirstFrame.comp polyFirstFrame)
      (((skip_poly 5).comp polyFirstFrame).comp polyAfterFrame)).comp polyDelimit

-- Loop state: the remaining gadget frames, delimited together, followed by the output so far.
private def advance (b : Bool) (s : Word) : Word :=
  if (firstFrame s).isEmpty then s
  else delimit (skipFrames 6 (firstFrame s)) ++ (afterFrame s ++ extract b (firstFrame s))

private theorem advance_poly (b : Bool) : IsPolyTime (advance b) :=
  polyIte (polyFirstFrame.comp polyIsEmpty) (skip_poly 0)
    (polyPack (polyFirstFrame.comp (skip_poly 6))
      (polyAppend polyAfterFrame (polyFirstFrame.comp (extract_poly b))))

-- The length bound must hold even on malformed states, not just the transducer output.
private theorem advance_size (b : Bool) (s : Word) :
    (advance b s).length ≤ s.length + 4 := by
  unfold advance
  split
  · omega
  have h := length_frames s
  have hi (i : ℕ) : 2 * (firstFrame (skipFrames i (firstFrame s))).length +
      (skipFrames (i + 1) (firstFrame s)).length ≤ (skipFrames i (firstFrame s)).length :=
    length_frames _
  have h₀ : 2 * (firstFrame (firstFrame s)).length + (skipFrames 1 (firstFrame s)).length ≤
      (firstFrame s).length := hi 0
  have h₁ := hi 1
  have h₂ := hi 2
  have h₃ := hi 3
  have h₄ := hi 4
  have h₅ := hi 5
  norm_num only at h₁ h₂ h₃ h₄ h₅
  have hf := length_frames (firstFrame (firstFrame s))
  have ha := length_afterFrame_le (firstFrame (skipFrames 5 (firstFrame s)))
  cases b <;> simp only [extract, Bool.false_eq_true, ite_false, ite_true, List.length_append,
    length_delimit] <;> omega

private def project (b : Bool) (w : Word) : Word :=
  afterFrame ((advance b)^[(bitEncode (delimit w)).length + 1] (delimit w))

private theorem project_poly (b : Bool) : IsPolyTime (project b) := by
  have hi := (advance_poly b).iterate 12 (fun s => by
    rw [length_bitEncode_list, length_bitEncode_list]
    have := advance_size b s
    omega)
  exact (polyDelimit.comp hi).comp polyAfterFrame

private def piece (b : Bool) (c u v : ℕ) : Edges :=
  if b then [(c, c + 1), (c + 2, c + 1)] else [(u, v)]

private def pieces (b : Bool) : ℕ → Edges → Edges
  | _, [] => []
  | c, (u, v) :: es => piece b c u v ++ pieces b (c + 3) es

private theorem encode_append (es fs : Edges) :
    bitEncode (es ++ fs) = bitEncode es ++ bitEncode fs := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [List.cons_append, bitEncode_cons, ih, bitEncode_cons, List.append_assoc]

private theorem advance_gad (b : Bool) (c u v : ℕ) (es : Edges) (acc : Word) :
    advance b (delimit (bitEncode (gad c ((u, v) :: es))) ++ acc) =
      delimit (bitEncode (gad (c + 3) es)) ++ (acc ++ bitEncode (piece b c u v)) := by
  have pair (x y : ℕ) : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  have empty (l : Word) : (delimit l).isEmpty = false := by cases l <;> rfl
  have nil : bitEncode ([] : Edges) = [] := rfl
  cases b <;> simp only [advance, firstFrame_delimit, afterFrame_delimit, gad, gadget,
    List.cons_append, List.nil_append, bitEncode_cons, List.isEmpty_append, empty, Bool.false_and,
    Bool.false_eq_true, ite_false, ite_true, skipFrames, piece, extract, pair, nil, List.append_nil]

private theorem project_run (b : Bool) (es : Edges) (c : ℕ) (acc : Word) (k : ℕ)
    (hk : es.length ≤ k) : (advance b)^[k] (delimit (bitEncode (gad c es)) ++ acc) =
      delimit [] ++ (acc ++ bitEncode (pieces b c es)) := by
  induction es generalizing k c acc with
  | nil =>
    have fix : advance b (delimit [] ++ acc) = delimit [] ++ acc := by
      simp [advance]
    change (advance b)^[k] (delimit [] ++ acc) = delimit [] ++ (acc ++ [])
    rw [List.append_nil, Function.iterate_fixed fix]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain _ | k := k
    · simp at hk
    rw [Function.iterate_succ_apply, advance_gad, ih _ _ _ (by simpa using hk), pieces,
      encode_append, List.append_assoc]

private theorem project_gad (b : Bool) (c : ℕ) (es : Edges) :
    project b (bitEncode (gad c es)) = bitEncode (pieces b c es) := by
  have bound : es.length ≤ (bitEncode (gad c es)).length := by
    induction es generalizing c with
    | nil => simp
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      have := ih (c + 3)
      rw [gad, encode_append, List.length_append, gadget, bitEncode_cons, List.length_append,
        length_delimit, List.length_cons]
      omega
  have h := project_run b es c [] ((bitEncode (delimit (bitEncode (gad c es)))).length + 1)
    (by rw [length_bitEncode_list, length_delimit]; omega)
  simp only [List.append_nil, List.nil_append] at h
  rw [project, h, afterFrame_delimit]

private theorem pieces_joins (es : Edges) (c : ℕ) : pieces false c es = es := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih => obtain ⟨u, v⟩ := e; rw [pieces, ih]; rfl

private theorem pieces_links (n k : ℕ) :
    pieces true (entry k) (List.replicate n (0, 0)) = (List.range' k n).flatMap links := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pieces, show entry k + 3 = entry (k + 1) by unfold entry; omega,
      ih, List.range'_succ, List.flatMap_cons]
    rfl

-- The first run also supplies the new vertex count: two leaves plus three vertices per edge
-- in the list of dummy edges. The second run supplies only the connections.
private def convert (x : Word) : Word :=
  let a := convF (unary true x)
  let b := convF (unary false x)
  delimit (firstFrame a) ++ (project true (firstFrame (afterFrame a)) ++
    project false (firstFrame (afterFrame b)))

private theorem convert_poly : IsPolyTime convert := by
  have h (b : Bool) := (unary_poly b).comp isPolyTime_convF
  have hp (b : Bool) := (((h b).comp polyAfterFrame).comp polyFirstFrame).comp (project_poly b)
  exact polyPack ((h true).comp polyFirstFrame) (polyAppend (hp true) (hp false))

private theorem convert_encode (s t n : ℕ) (es : Edges) :
    convert (Path.encodeP s t n es) = bitEncode (splitGraph s t n es) := by
  have enc (m : ℕ) (l : Edges) : bitEncode (target m l) =
      delimit (bitEncode (m + 3 * l.length)) ++ (delimit (bitEncode (gad m l)) ++
        bitEncode (3 : ℕ)) := rfl
  have hl : pieces true 2 (List.replicate n (0, 0)) = (List.range n).flatMap links := by
    rw [List.range_eq_range']
    exact pieces_links n 0
  unfold convert
  simp only [unary_links, unary_joins, convF_encodeE, enc, firstFrame_delimit, afterFrame_delimit,
    project_gad, hl, pieces_joins, List.length_replicate, ← encode_append, Nat.add_comm 2]
  rfl

/-- **SAT reduces to HAMILTONIAN PATH (UNDIRECTED).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), HAMILTONIAN PATH. -/
public theorem satDec_polyManyOneRed_hamiltonianPathUndirected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathUndirectedDec := by
  refine ⟨convert ∘ reduceHam, isPolyTime_reduceHam.comp convert_poly, fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hs, ht, hd, hb⟩ := ham_range x
  have hw := split_wf hs ht hd hb
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx, convert_encode, Bool.eq_iff_iff,
    hamPathDec_encodeP, hamiltonianPathUndirectedDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, hw, true_and]
  exact ⟨fun ⟨_, h⟩ => expand hw h, contract hs hb hw⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
