/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeDefs

import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness

/-!
# SAT reduces to MINIMUM CYCLE BASIS SPANNING TREE

The reduction starts from 3-colorability. It gives each input vertex a chain of three
color vertices and uses root edges to select colors.
For each input edge and color, a clause vertex must lie two steps from the root
through an endpoint assigned a different color. Bundles of three-edge paths enforce these
distance requirements through their contribution to the total fundamental cycle length.

The polynomial-time encoder enumerates the vertices and edges using bounded iterations
on the encoding of the 3-colorability instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree

open SimpleGraph Finset

/-- The contribution of a graph edge to the fundamental cycle length. -/
private noncomputable def edgeCost {V : Type*} (T : SimpleGraph V) (a b : V) : ℕ :=
  open scoped Classical in
  if T.Adj a b then 0 else T.dist a b + 1

private theorem edgeCost_comm {V : Type*} (T : SimpleGraph V) (a b : V) :
    edgeCost T a b = edgeCost T b a := by
  rw [edgeCost, edgeCost, adj_comm, dist_comm]

private theorem dist_leaf {V : Type*} {T : SimpleGraph V} (hT : T.Connected)
    {x y z : V} (hxz : x ≠ z) (hx : ∀ u, T.Adj x u → u = y) :
    T.dist z x = T.dist z y + 1 := by
  obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent hT hxz
  rw [hx u hu] at hd
  exact hd.symm

private theorem dist_leafPair {V : Type*} {T : SimpleGraph V} (hT : T.Connected)
    {x y a b : V} (hxa : x ≠ a) (hya : y ≠ a)
    (hx : ∀ u, T.Adj x u → u = y) (hy : ∀ u, T.Adj y u → u = x ∨ u = b) :
    T.dist a x = T.dist a b + 2 := by
  have hd := dist_leaf hT hxa hx
  obtain ⟨u, hu, he⟩ := SimpleGraph.exists_parent hT hya
  rcases hy u hu with rfl | rfl <;> omega

/-- A three-edge path with private internal vertices contributes either zero or the distance
between its endpoints plus three. Connectivity forces at least two of its edges into the tree. -/
private theorem pathCost {V : Type*} {T : SimpleGraph V} (hT : T.Connected)
    {a x y b : V} (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) (hxb : x ≠ b) (hyb : y ≠ b)
    (hx : ∀ u, T.Adj x u → u = a ∨ u = y)
    (hy : ∀ u, T.Adj y u → u = x ∨ u = b) :
    edgeCost T a x + edgeCost T x y + edgeCost T y b =
      open scoped Classical in
      if T.Adj a x ∧ T.Adj x y ∧ T.Adj y b then 0 else T.dist a b + 3 := by
  classical
  by_cases hl : T.Adj a x
  · by_cases hm : T.Adj x y
    · by_cases hr : T.Adj y b
      · simp [edgeCost, hl, hm, hr]
      · have hd := dist_leafPair hT hyb hxb
          (fun u hu => (hy u hu).resolve_right (fun h => hr (h ▸ hu)))
          (fun u hu => (hx u hu).symm)
        rw [dist_comm (u := b) (v := y), dist_comm (u := b) (v := a)] at hd
        simp [edgeCost, hl, hm, hr, hd, Nat.add_assoc]
    · have hx' (u) (hu : T.Adj x u) : u = a :=
        (hx u hu).resolve_right (fun h => hm (h ▸ hu))
      have hy' (u) (hu : T.Adj y u) : u = b :=
        (hy u hu).resolve_left (fun h => hm (h ▸ hu).symm)
      have hr : T.Adj y b := by
        obtain ⟨u, hu, _⟩ := SimpleGraph.exists_parent hT hya
        rwa [← hy' u hu]
      have hd₂ := dist_leaf hT hya hy'
      have hd₁ := dist_leaf hT hxy hx'
      rw [dist_comm (u := y) (v := x), dist_comm (u := y) (v := a)] at hd₁
      simp [edgeCost, hl, hm, hr, hd₁, hd₂, Nat.add_assoc]
  · have hx' (u) (hu : T.Adj x u) : u = y :=
      (hx u hu).resolve_left (fun h => hl (h ▸ hu).symm)
    obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent hT hxa
    have he := hx' u hu
    subst u
    have hr : T.Adj y b := by
      obtain ⟨v, hv, hdist⟩ := SimpleGraph.exists_parent hT hya
      rcases hy v hv with rfl | rfl
      · omega
      · exact hv
    have hax := dist_leafPair hT hxa hya hx' hy
    simp [edgeCost, hl, hu, hr, hax, Nat.add_assoc]

private theorem threeEdgePath {V : Type*} {T : SimpleGraph V}
    {a x y b : V} (hax : T.Adj a x) (hxy : T.Adj x y) (hyb : T.Adj y b)
    (hay : a ≠ y) (hab : a ≠ b) (hxb : x ≠ b) :
    (Walk.cons hax (.cons hxy (.cons hyb .nil))).IsPath := by
  simp [Walk.isPath_def, hax.ne, hxy.ne, hyb.ne, hay, hab, hxb]

private theorem isPath_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} {p : T.Walk a b} (hp : p.IsPath) : p.length = T.dist a b := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a b
  rw [(hT.existsUnique_path a b).unique hp (q.isPath_of_length_eq_dist hq), hq]

/-- Since a bundle contains at most one complete path, a distance above its lower bound
increases the cost by at least the bundle size minus six. -/
private theorem bundle_gap {k d l : ℕ} {full : Fin k → Prop} [DecidablePred full]
    (hld : l ≤ d) (hl : l ≤ 2) (hk : 6 ≤ k)
    (hd : ∀ j, full j → d = 3)
    (hu : ∀ i j, full i → full j → i = j) :
    k * (l + 3) + (if l < d then k - 6 else 0) ≤
      ∑ j : Fin k, if full j then 0 else d + 3 := by
  classical
  by_cases h : ∃ j, full j
  · obtain ⟨j, hj⟩ := h
    have hdist := hd j hj
    have hlt : l < d := by omega
    rw [ite_eq_left hlt, ← Finset.sum_erase_add _ _ (mem_univ j), ite_eq_left hj, add_zero]
    have he (i : Fin k) (hi : i ∈ (univ : Finset (Fin k)).erase j) :
        (if full i then 0 else d + 3) = 6 := by
      rw [ite_eq_right (fun hi' => (mem_erase.mp hi).1 (hu i j hi' hj)), hdist]
    rw [Finset.sum_congr rfl he, Finset.sum_const, card_erase_of_mem (mem_univ j),
      card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      k * (l + 3) + (k - 6) ≤ k * 5 + (k - 6) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = (k - 1) * 6 := by omega
  · have hn (j : Fin k) : ¬full j := fun hj => h ⟨j, hj⟩
    simp only [hn, ite_false, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    split
    · rename_i hlt
      have hm := Nat.mul_le_mul_left k (show l + 3 + 1 ≤ d + 3 by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · simpa using Nat.mul_le_mul_left k (Nat.add_le_add_right hld 3)

/-! ### The graph and its distance requirements -/

private abbrev Core (n m : ℕ) := Fin 1 ⊕ ((Fin n × Fin 3) ⊕ (Fin m × Fin 3))

private abbrev Demand (n m : ℕ) := (Fin n × Fin 2) ⊕ (Fin m × Fin 3)

private abbrev Vertex (n m k : ℕ) := Core n m ⊕ ((Demand n m × Fin k) × Fin 2)

private def root {n m k : ℕ} : Vertex n m k := .inl (.inl 0)

private def lit {n m k : ℕ} (v : Fin n) (c : Fin 3) : Vertex n m k :=
  .inl (.inr (.inl (v, c)))

private def clause {n m k : ℕ} (j : Fin m) (c : Fin 3) : Vertex n m k :=
  .inl (.inr (.inr (j, c)))

private def inner {n m k : ℕ} (d : Demand n m) (j : Fin k) (i : Fin 2) : Vertex n m k :=
  .inr ((d, j), i)

private def leftCore {n m : ℕ} : Demand n m → Core n m
  | .inl (v, i) => .inr (.inl (v, i.castSucc))
  | .inr _ => .inl 0

private def rightCore {n m : ℕ} : Demand n m → Core n m
  | .inl (v, i) => .inr (.inl (v, i.succ))
  | .inr p => .inr (.inr p)

private def left {n m k : ℕ} (d : Demand n m) : Vertex n m k := .inl (leftCore d)

private def right {n m k : ℕ} (d : Demand n m) : Vertex n m k := .inl (rightCore d)

private def goalDist {n m : ℕ} : Demand n m → ℕ
  | .inl _ => 1
  | .inr _ => 2

private inductive Link {n m k : ℕ} (s t : Fin m → Fin n) :
    Vertex n m k → Vertex n m k → Prop
  | spoke (v : Fin n) (c : Fin 3) : Link s t root (lit v c)
  | spine (v : Fin n) (i : Fin 2) : Link s t (lit v i.castSucc) (lit v i.succ)
  | first (j : Fin m) {c d : Fin 3} (h : d ≠ c) : Link s t (lit (s j) d) (clause j c)
  | second (j : Fin m) {c d : Fin 3} (h : d ≠ c) : Link s t (lit (t j) d) (clause j c)
  | enter (d : Demand n m) (j : Fin k) : Link s t (left d) (inner d j 0)
  | cross (d : Demand n m) (j : Fin k) : Link s t (inner d j 0) (inner d j 1)
  | exit (d : Demand n m) (j : Fin k) : Link s t (right d) (inner d j 1)

private def demandGraph {n m k : ℕ} (s t : Fin m → Fin n) : SimpleGraph (Vertex n m k) :=
  SimpleGraph.fromRel (Link s t)

private theorem left_ne_right {n m k : ℕ} (d : Demand n m) :
    (left d : Vertex n m k) ≠ right d := by
  rcases d with ⟨v, i⟩ | ⟨j, c⟩
  · intro he
    have h := congrArg Fin.val ((Prod.mk.inj (Sum.inl.inj
      (Sum.inr.inj (Sum.inl.inj he)))).2)
    simp at h
  · simp [left, right, leftCore, rightCore]

private theorem left_ne_inner {n m k : ℕ} (d e : Demand n m) (j : Fin k) (i : Fin 2) :
    left d ≠ inner e j i := by
  cases d <;> exact Sum.inl_ne_inr

private theorem right_ne_inner {n m k : ℕ} (d e : Demand n m) (j : Fin k) (i : Fin 2) :
    right d ≠ inner e j i := by
  cases d <;> exact Sum.inl_ne_inr

private theorem inner_inj {n m k : ℕ} {d e : Demand n m} {j j' : Fin k} {i i' : Fin 2} :
    inner d j i = inner e j' i' ↔ d = e ∧ j = j' ∧ i = i' := by
  simp [inner, and_assoc]

private theorem neighbors_interior {n m k : ℕ} {s t : Fin m → Fin n}
    {d : Demand n m} {j : Fin k} {u : Vertex n m k} {i : Fin 2}
    (h : (demandGraph s t).Adj (inner d j i) u) :
    (i = 0 ∧ (u = left d ∨ u = inner d j 1)) ∨
      (i = 1 ∧ (u = right d ∨ u = inner d j 0)) := by
  rw [demandGraph, fromRel_adj] at h
  rcases h.2 with h | h
  · cases h; simp
  · cases h <;> simp

private theorem demand_lower {n m k : ℕ} {s t : Fin m → Fin n}
    {T : SimpleGraph (Vertex n m k)} (hle : T ≤ demandGraph s t) (ht : T.Connected)
    (d : Demand n m) : goalDist d ≤ T.dist (left d) (right d) := by
  have hn : T.dist (left d) (right d) ≠ 0 :=
    fun h => left_ne_right d (ht.dist_eq_zero_iff.mp h)
  rcases d with p | ⟨j, c⟩
  · change 1 ≤ _
    omega
  · have hnc : ¬ (demandGraph (k := k) s t).Adj root (clause j c) := by
      rw [demandGraph, fromRel_adj]
      have aux {u v : Vertex n m k} (h : Link s t u v) :
          ¬ (u = root ∧ v = clause j c) ∧ ¬ (u = clause j c ∧ v = root) := by
        cases h <;> simp [root, lit, clause, inner, left, right]
      rintro ⟨_, h | h⟩
      · exact (aux h).1 ⟨rfl, rfl⟩
      · exact (aux h).2 ⟨rfl, rfl⟩
    have h1 : T.dist root (clause j c) ≠ 1 :=
      fun h => hnc (hle (dist_eq_one_iff_adj.mp h))
    change 2 ≤ T.dist root (clause j c)
    change T.dist root (clause j c) ≠ 0 at hn
    omega

private theorem twoEdgePath {V : Type*} {T : SimpleGraph V} {a b c : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : a ≠ c) :
    (Walk.cons hab (.cons hbc .nil)).IsPath := by
  simp [Walk.isPath_def, hab.ne, hbc.ne, hac]

private theorem no_triangle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r a b : V}
    (hra : T.Adj r a) (hrb : T.Adj r b) (hab : T.Adj a b) : False := by
  have hlen := isPath_length_eq_dist hT (twoEdgePath hra.symm hrb hab.ne)
  simp only [Walk.length_cons, Walk.length_nil, dist_eq_one_iff_adj.mpr hab] at hlen
  omega

private theorem unique_middle {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b x y : V} (hab : a ≠ b) (hax : T.Adj a x) (hxb : T.Adj x b)
    (hay : T.Adj a y) (hyb : T.Adj y b) : x = y := by
  have he := (hT.existsUnique_path a b).unique
    (twoEdgePath hax hxb hab) (twoEdgePath hay hyb hab)
  simpa using congrArg (fun p : T.Walk a b => p.support) he

private theorem rootColor_unique {n m k : ℕ} {T : SimpleGraph (Vertex n m k)}
    (hT : T.IsTree) {v : Fin n}
    (h01 : T.Adj (lit v 0) (lit v 1)) (h12 : T.Adj (lit v 1) (lit v 2))
    {c d : Fin 3} (hc : T.Adj root (lit v c)) (hd : T.Adj root (lit v d)) : c = d := by
  have h02 (h0 : T.Adj root (lit v 0)) (h2 : T.Adj root (lit v 2)) : False := by
    have he := unique_middle hT (by simp [lit] : lit v 0 ≠ lit v 2)
      h0.symm h2 h01 h12
    exact Sum.inl_ne_inr (Sum.inl.inj he)
  fin_cases c <;> fin_cases d
  · rfl
  · exact (no_triangle hT hc hd h01).elim
  · exact (h02 hc hd).elim
  · exact (no_triangle hT hd hc h01).elim
  · rfl
  · exact (no_triangle hT hc hd h12).elim
  · exact (h02 hd hc).elim
  · exact (no_triangle hT hd hc h12).elim
  · rfl

private theorem root_neighbors {n m k : ℕ} {s t : Fin m → Fin n} {u : Vertex n m k}
    (h : (demandGraph s t).Adj root u) :
    (∃ v c, u = lit v c) ∨ ∃ e i, u = inner e i 0 := by
  rw [demandGraph, fromRel_adj] at h
  have forward {a b : Vertex n m k} (h : Link s t a b) (ha : a = root) :
      (∃ v c, b = lit v c) ∨ ∃ e i, b = inner e i 0 := by
    cases h with
    | spoke v c => exact Or.inl ⟨v, c, rfl⟩
    | enter e i => exact Or.inr ⟨e, i, rfl⟩
    | cross | spine | first | second => simp [root, lit, inner] at ha
    | exit e i => cases e <;> simp [root, right, rightCore] at ha
  have backward {a b : Vertex n m k} (h : Link s t a b) : b ≠ root := by
    cases h <;> simp [root, lit, clause, inner]
  rcases h.2 with h | h
  · exact forward h rfl
  · exact (backward h rfl).elim

private theorem clause_neighbors {n m k : ℕ} {s t : Fin m → Fin n}
    {j : Fin m} {c : Fin 3} {u : Vertex n m k}
    (h : (demandGraph s t).Adj u (clause j c)) :
    (∃ v d, u = lit v d ∧ (v = s j ∨ v = t j) ∧ d ≠ c) ∨
      ∃ i, u = inner (.inr (j, c)) i 1 := by
  rw [demandGraph, fromRel_adj] at h
  have incoming {a b : Vertex n m k} (h : Link s t a b) (hb : b = clause j c) :
      ∃ v d, a = lit v d ∧ (v = s j ∨ v = t j) ∧ d ≠ c := by
    cases h with
    | first j' hn =>
      simp only [clause, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨_, _, rfl, Or.inl rfl, hn⟩
    | second j' hn =>
      simp only [clause, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨_, _, rfl, Or.inr rfl, hn⟩
    | spoke | spine | enter | cross | exit => simp [lit, clause, inner] at hb
  have outgoing {a b : Vertex n m k} (h : Link s t a b) (ha : a = clause j c) :
      ∃ i, b = inner (.inr (j, c)) i 1 := by
    cases h with
    | exit e i =>
      rcases e with ⟨v, d⟩ | ⟨j', c'⟩
      · simp [right, rightCore, clause] at ha
      · simp only [right, rightCore, clause, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact ⟨i, rfl⟩
    | enter e i => cases e <;> simp [left, leftCore, clause] at ha
    | spoke | spine | first | second | cross => simp [root, lit, clause, inner] at ha
  exact h.2.imp (fun h => incoming h rfl) (fun h => outgoing h rfl)

private theorem clause_middle {n m k : ℕ} {s t : Fin m → Fin n}
    {j : Fin m} {c : Fin 3} {u : Vertex n m k}
    (h₁ : (demandGraph s t).Adj root u) (h₂ : (demandGraph s t).Adj u (clause j c)) :
    ∃ v d, u = lit v d ∧ (v = s j ∨ v = t j) ∧ d ≠ c := by
  rcases clause_neighbors h₂ with h | ⟨i, rfl⟩
  · exact h
  · rcases root_neighbors h₁ with ⟨v, d, h⟩ | ⟨e, j', h⟩
    · cases h
    · simp [inner_inj] at h

private theorem coloring_of_demands {n m k : ℕ} {s t : Fin m → Fin n}
    {T : SimpleGraph (Vertex n m k)} (hle : T ≤ demandGraph s t) (hT : T.IsTree)
    (h : ∀ d, T.dist (left d) (right d) ≤ goalDist d) :
    ∃ f : Fin n → Fin 3, ∀ j, f (s j) ≠ f (t j) := by
  classical
  have hs (v : Fin n) (i : Fin 2) : T.Adj (lit v i.castSucc) (lit v i.succ) :=
    dist_eq_one_iff_adj.mp (le_antisymm (h (.inl (v, i)))
      (demand_lower hle hT.connected (.inl (v, i))))
  let f (v : Fin n) := if hv : ∃ c, T.Adj root (lit v c) then hv.choose else 0
  have hc (v : Fin n) (c : Fin 3) (ha : T.Adj root (lit v c)) : f v = c := by
    have hv : ∃ d, T.Adj root (lit v d) := ⟨c, ha⟩
    simpa only [f, dite_eq_left hv] using rootColor_unique hT (hs v 0) (hs v 1) hv.choose_spec ha
  refine ⟨f, fun j he => ?_⟩
  let c := f (s j)
  have hd : T.dist root (clause j c) = 2 :=
    le_antisymm (h (.inr (j, c))) (demand_lower hle hT.connected (.inr (j, c)))
  obtain ⟨u, hu, hdu⟩ := SimpleGraph.exists_parent hT.connected
    (Sum.inl.inj.mt Sum.inr_ne_inl : clause j c ≠ root)
  change T.dist root u + 1 = T.dist root (clause j c) at hdu
  rw [hd] at hdu
  have hra := dist_eq_one_iff_adj.mp (show T.dist root u = 1 by omega)
  obtain ⟨v, d, rfl, hv, hdc⟩ := clause_middle (hle hra) (hle hu.symm)
  rcases hv with rfl | rfl
  · exact hdc (hc _ _ hra).symm
  · exact hdc ((hc _ _ hra).symm.trans he.symm)

/-! ### A spanning tree from a proper coloring -/

private def parentGraph {V : Type*} (p : V → V) : SimpleGraph V :=
  fromRel fun a b => p a = b

private theorem parent_adj {V : Type*} {p : V → V} {r v : V} {rank : V → ℕ}
    (hr : ∀ u, u ≠ r → rank (p u) < rank u) (hv : v ≠ r) :
    (parentGraph p).Adj v (p v) :=
  ⟨fun h => (hr v hv).ne (congrArg rank h.symm), Or.inl rfl⟩

private theorem parent_walk {V : Type*} {p : V → V} {r : V} {rank : V → ℕ}
    (h : ∀ v, v ≠ r → rank (p v) + 1 = rank v) (v : V) :
    ∃ w : (parentGraph p).Walk v r, w.length ≤ rank v := by
  have ha (v : V) (hv : v ≠ r) : rank (p v) < rank v := by have := h v hv; omega
  by_cases hv : v = r
  · subst v
    exact ⟨.nil, Nat.zero_le _⟩
  · obtain ⟨w, hw⟩ := parent_walk h (p v)
    exact ⟨.cons (parent_adj ha hv) w, by simpa [Walk.length_cons, ← h v hv] using hw⟩
termination_by rank v
decreasing_by exact ha v hv

private theorem parent_isTree {V : Type*} [Finite V] {p : V → V} {r : V} {rank : V → ℕ}
    (hp : p r = r) (h : ∀ v, v ≠ r → rank (p v) + 1 = rank v) :
    (parentGraph p).IsTree := by
  have ha (v : V) (hv : v ≠ r) : rank (p v) < rank v := by have := h v hv; omega
  have hc : (parentGraph p).Connected := (connected_iff_exists_forall_reachable _).mpr
    ⟨r, fun v => ⟨(parent_walk h v).choose.reverse⟩⟩
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  classical
  let instLocalAuto1 := Fintype.ofFinite V
  let e (u : {v // v ≠ r}) : (parentGraph p).edgeSet :=
    ⟨s(u.val, p u.val), parent_adj ha u.property⟩
  have he : Function.Surjective e := by
    rintro ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ u v =>
      change (parentGraph p).Adj u v at hq
      rw [parentGraph, fromRel_adj] at hq
      rcases hq with ⟨hn, huv | hvu⟩
      · have hu : u ≠ r := fun hr => hn (hr.trans (hp.symm.trans (hr ▸ huv)))
        exact ⟨⟨u, hu⟩, Subtype.ext (by simp [e, huv])⟩
      · have hv : v ≠ r := fun hr => hn.symm (hr.trans (hp.symm.trans (hr ▸ hvu)))
        exact ⟨⟨v, hv⟩, Subtype.ext (by simp [e, hvu, Sym2.eq_swap])⟩
  have hb := Nat.card_le_card_of_surjective e he
  rw [Nat.card_eq_fintype_card (α := {v // v ≠ r}),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hb
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  simpa only [Nat.card_eq_fintype_card (α := V)] using
    (show Nat.card (parentGraph p).edgeSet + 1 ≤ Fintype.card V by omega)

private def towards (q c : Fin 3) : Fin 3 := if c < q then c + 1 else c - 1

private def litDepth (q c : Fin 3) : ℕ := (c.val - q.val) + (q.val - c.val) + 1

private theorem towards_step : ∀ q c : Fin 3, c ≠ q →
    litDepth q (towards q c) + 1 = litDepth q c ∧
      ∃ i : Fin 2, (c = i.castSucc ∧ towards q c = i.succ) ∨
        (c = i.succ ∧ towards q c = i.castSucc) := by
  decide

private theorem towards_spine : ∀ (q : Fin 3) (i : Fin 2),
    (i.castSucc ≠ q ∧ towards q i.castSucc = i.succ) ∨
      (i.succ ≠ q ∧ towards q i.succ = i.castSucc) := by
  decide

private theorem litDepth_le : ∀ q c : Fin 3, litDepth q c ≤ 3 := by decide

private def clauseSource {n m : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3)
    (j : Fin m) (c : Fin 3) : Fin n :=
  if f (s j) ≠ c then s j else t j

private theorem clauseSource_ne {n m : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3)
    (hf : ∀ j, f (s j) ≠ f (t j)) (j : Fin m) (c : Fin 3) :
    f (clauseSource s t f j c) ≠ c := by
  unfold clauseSource
  split
  · assumption
  · rename_i h
    exact (not_not.mp h) ▸ (hf j).symm

private def coloredParent {n m k : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3) :
    Vertex n m k → Vertex n m k
  | .inl (.inl _) => root
  | .inl (.inr (.inl (v, c))) => if c = f v then root else lit v (towards (f v) c)
  | .inl (.inr (.inr (j, c))) =>
    let v := clauseSource s t f j c
    lit v (f v)
  | .inr ((d, _), i) => if i = 0 then left d else right d

private def depthCore {n m : ℕ} (f : Fin n → Fin 3) : Core n m → ℕ
  | .inl _ => 0
  | .inr (.inl (v, c)) => litDepth (f v) c
  | .inr (.inr _) => 2

private def coloredDepth {n m k : ℕ} (f : Fin n → Fin 3) : Vertex n m k → ℕ
  | .inl v => depthCore f v
  | .inr ((d, _), i) => depthCore f (if i = 0 then leftCore d else rightCore d) + 1

private theorem coloredParent_depth {n m k : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3)
    (v : Vertex n m k) (hv : v ≠ root) :
    coloredDepth f (coloredParent s t f v) + 1 = coloredDepth f v := by
  rcases v with (z | (⟨v, c⟩ | ⟨j, c⟩)) | ⟨⟨d, a⟩, i⟩
  · exact (hv (congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim z 0)))).elim
  · by_cases he : c = f v
    · simp [coloredDepth, coloredParent, he, litDepth, root, depthCore]
    · simpa [coloredDepth, coloredParent, he, lit, depthCore] using (towards_step (f v) c he).1
  · simp [coloredDepth, coloredParent, lit, depthCore, litDepth]
  · by_cases hi : i = 0 <;> simp [coloredParent, coloredDepth, hi, left, right]

private theorem coloredParent_link {n m k : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3)
    (hf : ∀ j, f (s j) ≠ f (t j)) (v : Vertex n m k) (hv : v ≠ root) :
    Link s t v (coloredParent s t f v) ∨ Link s t (coloredParent s t f v) v := by
  rcases v with (z | (⟨v, c⟩ | ⟨j, c⟩)) | ⟨⟨d, a⟩, i⟩
  · exact (hv (congrArg Sum.inl (congrArg Sum.inl (Subsingleton.elim z 0)))).elim
  · change Link s t (lit v c) _ ∨ Link s t _ (lit v c)
    simp only [lit, coloredParent]
    by_cases he : c = f v
    · rw [ite_eq_left he]
      exact Or.inr (Link.spoke v c)
    · rw [ite_eq_right he]
      obtain ⟨i, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := (towards_step (f v) c he).2
      · exact Or.inl (by simpa only [h₂] using h₁.symm ▸ Link.spine (s := s) (t := t) v i)
      · exact Or.inr (by simpa only [h₂] using h₁.symm ▸ Link.spine (s := s) (t := t) v i)
  · have hn := clauseSource_ne s t f hf j c
    by_cases h : f (s j) ≠ c
    · exact Or.inr (by simpa [coloredParent, clauseSource, clause, h] using
        (Link.first (k := k) (t := t) j h))
    · have ht : f (t j) ≠ c := by simpa [clauseSource, h] using hn
      exact Or.inr (by simpa [coloredParent, clauseSource, clause, h] using
        (Link.second (k := k) (s := s) j ht))
  · fin_cases i
    · exact Or.inr (Link.enter d a)
    · exact Or.inr (Link.exit d a)

private theorem coloredTree_le {n m k : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3)
    (hf : ∀ j, f (s j) ≠ f (t j)) :
    parentGraph (coloredParent (k := k) s t f) ≤ demandGraph s t := by
  intro a b h
  rw [parentGraph, fromRel_adj] at h
  rw [demandGraph, fromRel_adj]
  rcases h with ⟨hn, h | h⟩
  · have ha : a ≠ root := by rintro rfl; exact hn h
    exact ⟨hn, h ▸ coloredParent_link s t f hf a ha⟩
  · have hb : b ≠ root := by rintro rfl; exact hn.symm h
    exact ⟨hn, (h ▸ coloredParent_link s t f hf b hb).symm⟩

private theorem coloredTree_spine {n m k : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3)
    (v : Fin n) (i : Fin 2) :
    (parentGraph (coloredParent (k := k) s t f)).Adj (lit v i.castSucc) (lit v i.succ) := by
  have hn : (lit (m := m) (k := k) v i.castSucc) ≠ lit v i.succ := left_ne_right (.inl (v, i))
  rw [parentGraph, fromRel_adj]
  refine ⟨hn, ?_⟩
  rcases towards_spine (f v) i with ⟨he, h⟩ | ⟨he, h⟩
  · exact Or.inl (by simp [lit, coloredParent, he, h])
  · exact Or.inr (by simp [lit, coloredParent, he, h])

private theorem coloredTree_distance {n m k : ℕ} (s t : Fin m → Fin n) (f : Fin n → Fin 3)
    (d : Demand n m) :
    (parentGraph (coloredParent (k := k) s t f)).dist (left d) (right d) ≤ goalDist d := by
  rcases d with ⟨v, i⟩ | ⟨j, c⟩
  · exact le_of_eq (dist_eq_one_iff_adj.mpr (coloredTree_spine s t f v i))
  · let T := parentGraph (coloredParent (k := k) s t f)
    let v := clauseSource s t f j c
    have he₁ : T.Adj root (lit v (f v)) := by
      simp [T, parentGraph, fromRel_adj, coloredParent, root, lit]
    have he₂ : T.Adj (lit v (f v)) (clause j c) := by
      simp [T, parentGraph, fromRel_adj, coloredParent, clause, lit, v]
    exact T.dist_le (Walk.cons he₁ (.cons he₂ .nil))

/-! ### Counting fundamental cycles -/

private abbrev CoreEdge (n m : ℕ) :=
  ((Fin n × Fin 3) ⊕ (Fin n × Fin 2)) ⊕ (Fin m × (Fin 3 × (Fin 2 × Fin 2)))

private abbrev Edge (n m k : ℕ) := CoreEdge n m ⊕ (Demand n m × (Fin k × Fin 3))

private def endOf {n m : ℕ} (s t : Fin m → Fin n) (j : Fin m) (b : Fin 2) : Fin n :=
  if b = 0 then s j else t j

private def anotherColor (c : Fin 3) (i : Fin 2) : Fin 3 := c + i.succ

private theorem anotherColor_ne : ∀ c i, anotherColor c i ≠ c := by decide

private theorem anotherColor_inj :
    ∀ (c : Fin 3) (i j : Fin 2), anotherColor c i = anotherColor c j → i = j := by decide

private theorem anotherColor_surj :
    ∀ c a : Fin 3, a ≠ c → ∃ i, anotherColor c i = a := by decide

private def corePair {n m k : ℕ} (s t : Fin m → Fin n) :
    CoreEdge n m → Vertex n m k × Vertex n m k
  | .inl (.inl (v, c)) => (root, lit v c)
  | .inl (.inr (v, i)) => (lit v i.castSucc, lit v i.succ)
  | .inr (j, c, b, i) => (lit (endOf s t j b) (anotherColor c i), clause j c)

private def pathPair {n m k : ℕ} (d : Demand n m) (j : Fin k) (i : Fin 3) :
    Vertex n m k × Vertex n m k :=
  if i = 0 then (left d, inner d j 0)
  else if i = 1 then (inner d j 0, inner d j 1) else (right d, inner d j 1)

private def pairOf {n m k : ℕ} (s t : Fin m → Fin n) :
    Edge n m k → Vertex n m k × Vertex n m k
  | .inl e => corePair s t e
  | .inr (d, j, i) => pathPair d j i

private theorem link_iff_pair {n m k : ℕ} {s t : Fin m → Fin n} {a b : Vertex n m k} :
    Link s t a b ↔ ∃ e : Edge n m k, pairOf s t e = (a, b) := by
  constructor
  · intro h
    cases h with
    | spoke v c => exact ⟨.inl (.inl (.inl (v, c))), rfl⟩
    | spine v i => exact ⟨.inl (.inl (.inr (v, i))), rfl⟩
    | @first j c d h =>
      obtain ⟨i, rfl⟩ := anotherColor_surj c d h
      exact ⟨.inl (.inr (j, c, 0, i)), rfl⟩
    | @second j c d h =>
      obtain ⟨i, rfl⟩ := anotherColor_surj c d h
      exact ⟨.inl (.inr (j, c, 1, i)), rfl⟩
    | enter d j => exact ⟨.inr (d, j, 0), rfl⟩
    | cross d j => exact ⟨.inr (d, j, 1), rfl⟩
    | exit d j => exact ⟨.inr (d, j, 2), rfl⟩
  · rintro ⟨e, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he.symm
    rcases e with ((⟨v, c⟩ | ⟨v, i⟩) | ⟨j, c, p, i⟩) | ⟨d, j, i⟩
    · exact .spoke v c
    · exact .spine v i
    · fin_cases p
      · exact .first j (anotherColor_ne c i)
      · exact .second j (anotherColor_ne c i)
    · fin_cases i
      · exact .enter d j
      · exact .cross d j
      · exact .exit d j

private theorem path_full {n m k : ℕ}
    {T : SimpleGraph (Vertex n m k)} (ht : T.IsTree) (d : Demand n m) (j : Fin k)
    (h : T.Adj (left d) (inner d j 0) ∧ T.Adj (inner d j 0) (inner d j 1) ∧
      T.Adj (inner d j 1) (right d)) :
    T.dist (left d) (right d) = 3 := by
  exact (isPath_length_eq_dist ht (threeEdgePath h.1 h.2.1 h.2.2
    (left_ne_inner d d j 1) (left_ne_right d) (right_ne_inner d d j 0).symm)).symm

private theorem path_full_unique {n m k : ℕ} {T : SimpleGraph (Vertex n m k)}
    (ht : T.IsTree) (d : Demand n m) {i j : Fin k}
    (hi : T.Adj (left d) (inner d i 0) ∧ T.Adj (inner d i 0) (inner d i 1) ∧
      T.Adj (inner d i 1) (right d))
    (hj : T.Adj (left d) (inner d j 0) ∧ T.Adj (inner d j 0) (inner d j 1) ∧
      T.Adj (inner d j 1) (right d)) : i = j := by
  have walk (j : Fin k) (h : T.Adj (left d) (inner d j 0) ∧
      T.Adj (inner d j 0) (inner d j 1) ∧ T.Adj (inner d j 1) (right d)) :=
    threeEdgePath h.1 h.2.1 h.2.2 (left_ne_inner d d j 1) (left_ne_right d)
      (right_ne_inner d d j 0).symm
  have he := (ht.existsUnique_path (left d) (right d)).unique (walk i hi) (walk j hj)
  have hx : some (inner d i 0 : Vertex n m k) = some (inner d j 0) :=
    congrArg (fun p : T.Walk (left d) (right d) => p.support[1]?) he
  exact ((inner_inj.mp (Option.some.inj hx)).2.1)

private theorem pathPair_sum {n m k : ℕ} {s t : Fin m → Fin n}
    {T : SimpleGraph (Vertex n m k)} (hle : T ≤ demandGraph s t) (ht : T.Connected)
    (d : Demand n m) (j : Fin k) :
    (∑ i : Fin 3, edgeCost T (pathPair d j i).1 (pathPair d j i).2) =
      open scoped Classical in
      if T.Adj (left d) (inner d j 0) ∧ T.Adj (inner d j 0) (inner d j 1) ∧
        T.Adj (inner d j 1) (right d) then 0 else T.dist (left d) (right d) + 3 := by
  classical
  have hx (u) (hu : T.Adj (inner d j 0) u) : u = left d ∨ u = inner d j 1 := by
    rcases neighbors_interior (hle hu) with h | h
    · exact h.2
    · exact (by decide : (0 : Fin 2) ≠ 1) h.1 |>.elim
  have hy (u) (hu : T.Adj (inner d j 1) u) : u = inner d j 0 ∨ u = right d := by
    rcases neighbors_interior (hle hu) with h | h
    · exact (by decide : (1 : Fin 2) ≠ 0) h.1 |>.elim
    · exact h.2.symm
  rw [Fin.sum_univ_three]
  change edgeCost T (left d) (inner d j 0) + edgeCost T (inner d j 0) (inner d j 1) +
    edgeCost T (right d) (inner d j 1) = _
  rw [edgeCost_comm T (right d) (inner d j 1)]
  exact pathCost ht (by simp [inner_inj]) (left_ne_inner d d j 0).symm
    (left_ne_inner d d j 1).symm (right_ne_inner d d j 0).symm
    (right_ne_inner d d j 1).symm hx hy

private def slack (n m : ℕ) := 7 * (5 * n + 12 * m) + 1

private def copies (n m : ℕ) := slack n m + 7

private def budget (n m : ℕ) := copies n m * (8 * n + 15 * m) + slack n m

private theorem sum_goal (n m : ℕ) :
    (∑ d : Demand n m, (goalDist d + 3)) = 8 * n + 15 * m := by
  simp [Fintype.sum_sum_type, goalDist, Fintype.card_prod]
  omega

private noncomputable def totalCost {n m k : ℕ} (s t : Fin m → Fin n)
    (T : SimpleGraph (Vertex n m k)) : ℕ :=
  ∑ e : Edge n m k, edgeCost T (pairOf s t e).1 (pairOf s t e).2

private theorem totalCost_split {n m k : ℕ} {s t : Fin m → Fin n}
    {T : SimpleGraph (Vertex n m k)} :
    totalCost s t T =
      (∑ e : CoreEdge n m, edgeCost T (corePair s t e).1 (corePair s t e).2) +
        ∑ d : Demand n m, ∑ j : Fin k, ∑ i : Fin 3,
          edgeCost T (pathPair d j i).1 (pathPair d j i).2 := by
  simp only [totalCost, Fintype.sum_sum_type, pairOf, Fintype.sum_prod_type]

private theorem demands_of_budget {n m : ℕ} {s t : Fin m → Fin n}
    {T : SimpleGraph (Vertex n m (copies n m))} (hle : T ≤ demandGraph s t)
    (ht : T.IsTree) (hb : totalCost s t T ≤ budget n m) :
    ∀ d, T.dist (left d) (right d) ≤ goalDist d := by
  classical
  let k := copies n m
  let extra (d : Demand n m) := if goalDist d < T.dist (left d) (right d) then k - 6 else 0
  have hsum (d : Demand n m) :
      k * (goalDist d + 3) + extra d ≤
        ∑ j : Fin k, ∑ i : Fin 3, edgeCost T (pathPair d j i).1 (pathPair d j i).2 := by
    simp only [pathPair_sum hle ht.connected]
    have hd : goalDist d ≤ 2 := by
      cases d
      · exact Nat.le_succ 1
      · exact le_rfl
    apply bundle_gap (demand_lower hle ht.connected d) hd (by simp [copies])
      (fun j => path_full ht d j)
    exact fun _ _ => path_full_unique ht d
  have hall := Finset.sum_le_sum (s := univ) (fun d _ => hsum d)
  rw [sum_add_distrib, ← mul_sum, sum_goal] at hall
  rw [totalCost_split] at hb
  change k * (8 * n + 15 * m) + slack n m ≥ _ at hb
  intro d
  by_contra! hd
  have hsingle := single_le_sum (f := extra) (fun _ _ => Nat.zero_le _) (mem_univ d)
  rw [show extra d = k - 6 by simp [extra, hd]] at hsingle
  have hk : k = slack n m + 7 := rfl
  dsimp only [k] at *
  omega

private theorem tree_of_coloring {n m : ℕ} {s t : Fin m → Fin n}
    (f : Fin n → Fin 3) (hf : ∀ j, f (s j) ≠ f (t j)) :
    ∃ T : SimpleGraph (Vertex n m (copies n m)),
      T ≤ demandGraph s t ∧ T.IsTree ∧ totalCost s t T ≤ budget n m := by
  classical
  let k := copies n m
  let T := parentGraph (coloredParent (k := k) s t f)
  have ht : T.IsTree := parent_isTree (p := coloredParent s t f) (r := root)
    (rank := coloredDepth f) rfl (coloredParent_depth s t f)
  have hle : T ≤ demandGraph s t := coloredTree_le s t f hf
  have hp (u : Vertex n m k) : T.dist u root ≤ coloredDepth f u := by
    obtain ⟨p, hp⟩ := parent_walk (p := coloredParent s t f) (r := root)
      (coloredParent_depth s t f) u
    exact (T.dist_le p).trans hp
  have hc (u : Core n m) : coloredDepth f (Sum.inl u : Vertex n m k) ≤ 3 := by
    rcases u with a | (⟨v, c⟩ | a)
    · exact Nat.zero_le _
    · exact litDepth_le (f v) c
    · exact Nat.le_succ _
  have hs (e : CoreEdge n m) :
      edgeCost T (corePair s t e).1 (corePair s t e).2 ≤ 7 := by
    suffices ∃ a b : Core n m, corePair (k := k) s t e = (.inl a, .inl b) by
      obtain ⟨a, b, he⟩ := this
      rw [he]
      have ha := (hp (.inl a)).trans (hc a)
      have hb := (hp (.inl b)).trans (hc b)
      have htri := ht.connected.dist_triangle (u := Sum.inl a) (v := root) (w := Sum.inl b)
      rw [dist_comm (u := root)] at htri
      simp only [edgeCost]
      split <;> omega
    rcases e with ((⟨v, c⟩ | ⟨v, i⟩) | ⟨j, c, p, i⟩) <;> exact ⟨_, _, rfl⟩
  have hcore := sum_le_sum (s := univ) (fun e _ => hs e)
  simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hcore
  have hc' : (∑ e : CoreEdge n m, edgeCost T (corePair s t e).1 (corePair s t e).2) ≤
      slack n m := by
    unfold slack
    omega
  have hd (d : Demand n m) (j : Fin k) :
      (∑ i : Fin 3, edgeCost T (pathPair d j i).1 (pathPair d j i).2) ≤ goalDist d + 3 := by
    rw [pathPair_sum hle ht.connected]
    split
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right (coloredTree_distance s t f d) _
  have hall := sum_le_sum (s := univ) (fun (d : Demand n m) _ =>
    sum_le_sum (s := univ) (fun (j : Fin k) _ => hd d j))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, sum_goal] at hall
  refine ⟨T, hle, ht, ?_⟩
  rw [totalCost_split]
  exact (Nat.add_le_add hc' hall).trans_eq (Nat.add_comm _ _)

/-! ### Encoding the graph instance -/

private def numVertices (n m k : ℕ) := (1 + (n * 3 + m * 3)) + (n * 2 + m * 3) * k * 2

private def demandIndex (n m : ℕ) : Demand n m ≃ Fin (n * 2 + m * 3) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def label (n m k : ℕ) : Vertex n m k ≃ Fin (numVertices n m k) :=
  let core :=
    (Equiv.sumCongr (Equiv.refl (Fin 1))
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv
  let copies := ((demandIndex n m).prodCongr (Equiv.refl (Fin k))).trans finProdFinEquiv
  let privateVertices := (copies.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv
  (Equiv.sumCongr core privateVertices).trans finSumFinEquiv

private theorem root_label (n m k : ℕ) : (label n m k root).val = 0 := rfl

private theorem lit_label {n m k : ℕ} (v : Fin n) (c : Fin 3) :
    (label n m k (lit v c)).val = 1 + (c.val + 3 * v.val) := by
  rfl

private theorem clause_label {n m k : ℕ} (j : Fin m) (c : Fin 3) :
    (label n m k (clause j c)).val = 1 + (n * 3 + (c.val + 3 * j.val)) := by
  rfl

private theorem inner_label {n m k : ℕ} (d : Demand n m) (j : Fin k) (i : Fin 2) :
    (label n m k (inner d j i)).val =
      (1 + (n * 3 + m * 3)) + (i.val + 2 * (j.val + k * (demandIndex n m d).val)) := by
  rfl

private theorem label_core_lt_inner {n m k : ℕ}
    (a : Core n m) (d : Demand n m) (j : Fin k) (i : Fin 2) :
    (label n m k (.inl a)).val < (label n m k (inner d j i)).val := by
  rw [inner_label]
  rcases a with z | (⟨v, c⟩ | ⟨p, c⟩)
  · have hz : z = 0 := Subsingleton.elim _ _
    subst z
    change (label n m k root).val < _
    rw [root_label]
    omega
  · change (label n m k (lit v c)).val < _
    rw [lit_label]
    have := v.isLt
    have := c.isLt
    omega
  · change (label n m k (clause p c)).val < _
    rw [clause_label]
    have := p.isLt
    have := c.isLt
    omega

private theorem link_ordered {n m k : ℕ} {s t : Fin m → Fin n} {a b : Vertex n m k}
    (h : Link s t a b) : (label n m k a).val < (label n m k b).val := by
  cases h with
  | spoke v c => rw [root_label, lit_label]; omega
  | spine v i =>
    rw [lit_label, lit_label]
    simp
  | @first j c d h =>
    rw [lit_label, clause_label]
    have hv := (s j).isLt
    have hd := d.isLt
    omega
  | @second j c d h =>
    rw [lit_label, clause_label]
    have hv := (t j).isLt
    have hd := d.isLt
    omega
  | enter d j => exact label_core_lt_inner (leftCore d) d j 0
  | exit d j => exact label_core_lt_inner (rightCore d) d j 1
  | cross d j => rw [inner_label, inner_label]; simp

private theorem endOf_inj {n m : ℕ} {s t : Fin m → Fin n} {j : Fin m}
    (h : s j ≠ t j) : Function.Injective (endOf s t j) := by
  intro a b he
  fin_cases a <;> fin_cases b <;> first | rfl | exact (h he).elim | exact (h he.symm).elim

private theorem corePair_inj {n m k : ℕ} {s t : Fin m → Fin n}
    (hne : ∀ j, s j ≠ t j) : Function.Injective (corePair (k := k) s t) := by
  intro a b h
  rcases a with ((⟨v, c⟩ | ⟨v, i⟩) | ⟨j, c, p, i⟩) <;>
    rcases b with ((⟨v', c'⟩ | ⟨v', i'⟩) | ⟨j', c', p', i'⟩)
  all_goals simp only [corePair, root, lit, clause, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_self, and_false, false_and, true_and,
    Fin.castSucc_inj, Fin.succ_inj, eq_self] at h ⊢
  · exact h
  · exact ⟨h.1, by omega⟩
  · rcases h with ⟨⟨he, hc⟩, hj, hd⟩
    subst j'
    subst c'
    exact ⟨rfl, rfl, endOf_inj (hne j) he, anotherColor_inj _ _ _ hc⟩

private theorem pathPair_inj {n m k : ℕ} :
    Function.Injective (fun e : Demand n m × (Fin k × Fin 3) => pathPair e.1 e.2.1 e.2.2) := by
  rintro ⟨d, j, i⟩ ⟨d', j', i'⟩ h
  fin_cases i <;> fin_cases i'
  all_goals simp [pathPair, left, right, inner] at h ⊢
  all_goals tauto

private theorem pairOf_inj {n m k : ℕ} {s t : Fin m → Fin n}
    (hne : ∀ j, s j ≠ t j) :
    Function.Injective (pairOf (k := k) s t) := by
  intro a b h
  have nes {e : CoreEdge n m} {d : Demand n m} {j : Fin k} {i : Fin 3} :
      (corePair s t e).2 ≠ (pathPair d j i).2 := by
    rcases e with ((⟨v, c⟩ | ⟨v, i'⟩) | ⟨j', c, p, i'⟩) <;> fin_cases i <;>
      exact Sum.inl_ne_inr
  rcases a with a | ⟨d, j, i⟩ <;> rcases b with b | ⟨d', j', i'⟩
  · exact congrArg Sum.inl (corePair_inj hne h)
  · exact (nes (congrArg Prod.snd h)).elim
  · exact (nes (congrArg Prod.snd h.symm)).elim
  · exact congrArg Sum.inr (pathPair_inj (a₁ := (d, j, i)) (a₂ := (d', j', i')) h)

private structure Enumeration (α : Type*) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a, a ∈ elems

private def Enumeration.fin (n : ℕ) : Enumeration (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange _, List.mem_finRange⟩

private def Enumeration.sum {α β : Type*} (xs : Enumeration α) (ys : Enumeration β) :
    Enumeration (α ⊕ β) where
  elems := xs.elems.map Sum.inl ++ ys.elems.map Sum.inr
  nodup := by
    rw [List.nodup_append]
    refine ⟨xs.nodup.map Sum.inl_injective, ys.nodup.map Sum.inr_injective, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    exact Sum.inl_ne_inr hab
  complete a := by cases a <;> simp [xs.complete, ys.complete]

private def Enumeration.prod {α β : Type*} (xs : Enumeration α) (ys : Enumeration β) :
    Enumeration (α × β) where
  elems := xs.elems.flatMap fun a => ys.elems.map (a, ·)
  nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun a _ => ys.nodup.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    apply xs.nodup.imp
    intro a b hab x hx hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, he⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst he).symm
  complete a := by simp [xs.complete, ys.complete]

private def edgeEnumeration (n m k : ℕ) : Enumeration (Edge n m k) :=
  let a := Enumeration.fin n
  let b := Enumeration.fin m
  let i := Enumeration.fin 2
  let c := Enumeration.fin 3
  let core := ((a.prod c).sum (a.prod i)).sum (b.prod (c.prod (i.prod i)))
  let demands := (a.prod i).sum (b.prod c)
  core.sum (demands.prod ((Enumeration.fin k).prod c))

open ShortestTotalPathLengthSpanningTree (ShortestTotalPathLengthSpanningTreeInstance Graph
  WellFormed)

open Cslib.Complexity.Karp (edgeGraph)

private def labelPair {n m k : ℕ} (s t : Fin m → Fin n) (e : Edge n m k) :
    Fin (numVertices n m k) × Fin (numVertices n m k) :=
  (label n m k (pairOf s t e).1, label n m k (pairOf s t e).2)

private theorem labelPair_ordered {n m k : ℕ} {s t : Fin m → Fin n} (e : Edge n m k) :
    (labelPair s t e).1 < (labelPair s t e).2 :=
  link_ordered (link_iff_pair.mpr ⟨e, rfl⟩)

private theorem labelPair_inj {n m k : ℕ} {s t : Fin m → Fin n} (h : ∀ j, s j ≠ t j) :
    Function.Injective (labelPair (k := k) s t) := by
  intro a b hab
  apply pairOf_inj h
  exact Prod.ext ((label n m k).injective (congrArg Prod.fst hab))
    ((label n m k).injective (congrArg Prod.snd hab))

private def edgeCode {n m k : ℕ} (s t : Fin m → Fin n) (e : Edge n m k) : ℕ × ℕ :=
  ((labelPair s t e).1.val, (labelPair s t e).2.val)

private def target {n m : ℕ} (s t : Fin m → Fin n) : ShortestTotalPathLengthSpanningTreeInstance :=
  let k := copies n m
  (numVertices n m k, (edgeEnumeration n m k).elems.map (edgeCode s t), budget n m)

private theorem target_wellFormed {n m : ℕ} {s t : Fin m → Fin n} (h : ∀ j, s j ≠ t j) :
    WellFormed (target s t) := by
  refine ⟨⟨(edgeEnumeration n m _).nodup.map ?_, ?_⟩, ?_⟩
  · intro a b hab
    apply labelPair_inj h
    exact Prod.ext (Fin.ext (congrArg Prod.fst hab)) (Fin.ext (congrArg Prod.snd hab))
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    have ha := labelPair_ordered (s := s) (t := t) a
    have ha' : (edgeCode s t a).1 < (edgeCode s t a).2 := ha
    refine ⟨(labelPair s t a).1.isLt, (labelPair s t a).2.isLt, ha'.ne, ?_⟩
    intro hb
    obtain ⟨b, _, hh⟩ := List.mem_map.mp hb
    have hb' := labelPair_ordered (s := s) (t := t) b
    change (edgeCode s t b).1 < (edgeCode s t b).2 at hb'
    rw [hh] at hb'
    exact ha'.not_gt hb'
  · simp [target, budget, slack]

private theorem target_adj {n m : ℕ} {s t : Fin m → Fin n}
    (a b : Vertex n m (copies n m)) :
    (Graph (target s t)).Adj (label n m _ a) (label n m _ b) ↔ (demandGraph s t).Adj a b := by
  simp only [Graph, target, edgeGraph, demandGraph, fromRel_adj, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  have aux (a b : Vertex n m (copies n m)) :
      ((label n m _ a).val, (label n m _ b).val) ∈
        (edgeEnumeration n m (copies n m)).elems.map (edgeCode s t) ↔ Link s t a b := by
    rw [link_iff_pair]
    constructor
    · rintro h
      obtain ⟨d, _, he⟩ := List.mem_map.mp h
      exact ⟨d, Prod.ext ((label n m _).injective (Fin.ext (congrArg Prod.fst he)))
        ((label n m _).injective (Fin.ext (congrArg Prod.snd he)))⟩
    · rintro ⟨d, he⟩
      exact List.mem_map.mpr ⟨d, (edgeEnumeration n m _).complete d, by
        simp [edgeCode, labelPair, he]⟩
  rw [aux, aux]

open scoped Classical in
private theorem fundamentalCycleLength_eq_sum {n : ℕ} (G T : SimpleGraph (Fin n)) :
    fundamentalCycleLength G T =
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
        edgeCost T p.1 p.2 := by
  rw [sum_filter, Fintype.sum_prod_type]
  unfold fundamentalCycleLength
  simp only [sum_filter]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ho : a < b <;> by_cases hg : G.Adj a b <;> by_cases ht : T.Adj a b <;>
    simp [edgeCost, ho, hg, ht]

private theorem cost_encoded {n m : ℕ} {s t : Fin m → Fin n}
    (hne : ∀ j, s j ≠ t j) {T : SimpleGraph (Fin (numVertices n m (copies n m)))} :
    fundamentalCycleLength (Graph (target s t)) T =
      totalCost s t (T.comap (label n m (copies n m))) := by
  classical
  let k := copies n m
  let e : Edge n m k ↪ Fin (numVertices n m k) × Fin (numVertices n m k) :=
    ⟨labelPair s t, labelPair_inj hne⟩
  let S := (univ.map e : Finset (Fin (numVertices n m k) × Fin (numVertices n m k)))
  have hS : (univ.filter (fun p : Fin (numVertices n m k) × Fin (numVertices n m k) =>
      p.1 < p.2 ∧ (Graph (target s t)).Adj p.1 p.2)) = S := by
    ext p
    obtain ⟨a, ha⟩ := (label n m k).surjective p.1
    obtain ⟨b, hb⟩ := (label n m k).surjective p.2
    have hp : p = (label n m k a, label n m k b) := Prod.ext ha.symm hb.symm
    rw [hp]
    simp only [S, mem_filter, mem_univ, true_and, mem_map, e, Function.Embedding.coeFn_mk]
    change ((label n m (copies n m) a) < (label n m (copies n m) b) ∧
      (Graph (target s t)).Adj (label n m (copies n m) a) (label n m (copies n m) b)) ↔ _
    rw [target_adj a b]
    simp only [demandGraph, fromRel_adj, link_iff_pair]
    constructor
    · rintro ⟨hlt, _, ⟨d, hd⟩ | ⟨d, hd⟩⟩
      · exact ⟨d, by simp [labelPair, hd]⟩
      · have ho := labelPair_ordered (s := s) (t := t) d
        simp only [labelPair, hd] at ho
        exact (hlt.not_gt ho).elim
    · rintro ⟨d, hd⟩
      have hd' : pairOf s t d = (a, b) := by
        simpa only [labelPair, Prod.mk.injEq, Equiv.apply_eq_iff_eq, Prod.ext_iff] using hd
      have ho := labelPair_ordered (s := s) (t := t) d
      simp only [labelPair, hd'] at ho
      exact ⟨ho, fun he => ho.ne (congrArg (label n m k) he), Or.inl ⟨d, hd'⟩⟩
  refine (fundamentalCycleLength_eq_sum (n := numVertices n m k) (Graph (target s t)) T).trans ?_
  rw [hS]
  change (∑ p ∈ univ.map e, edgeCost T p.1 p.2) = _
  rw [sum_map, totalCost]
  apply sum_congr rfl
  intro d _
  let iso := SimpleGraph.Iso.comap (label n m k) T
  have hd := congrArg ENat.toNat (iso.edist_eq (pairOf s t d).1 (pairOf s t d).2)
  simp only [e, Function.Embedding.coeFn_mk, labelPair, edgeCost, comap_adj]
  congr 1
  exact congrArg (· + 1) hd

private theorem target_feasible {n m : ℕ} {s t : Fin m → Fin n}
    (hne : ∀ j, s j ≠ t j) :
    MinimumCycleBasisSpanningTreeFeasible (target s t) ↔
      ∃ f : Fin n → Fin 3, ∀ j, f (s j) ≠ f (t j) := by
  let e := label n m (copies n m)
  constructor
  · rintro ⟨T, hle, ht, hb⟩
    let U := T.comap e
    have h : U ≤ demandGraph s t := fun a b h => (target_adj a b).mp (hle h)
    have hu : U.IsTree := (SimpleGraph.Iso.comap e T).isTree_iff.mpr ht
    rw [cost_encoded hne (T := T)] at hb
    exact coloring_of_demands h hu (demands_of_budget h hu hb)
  · rintro ⟨f, hf⟩
    obtain ⟨U, hle, hu, hb⟩ := tree_of_coloring f hf
    let T := U.comap e.symm
    have ht : T.IsTree := (SimpleGraph.Iso.comap e.symm U).isTree_iff.mpr hu
    have h (a b) (h : T.Adj a b) : (Graph (target s t)).Adj a b := by
      have hh := (target_adj (e.symm a) (e.symm b)).mpr (hle h)
      simpa only [e, Equiv.apply_symm_apply] using hh
    refine ⟨T, h, ht, ?_⟩
    have hU : T.comap e = U := by
      ext a b
      simp [T, e]
    change fundamentalCycleLength (Graph (target s t)) T ≤ budget n m
    rwa [cost_encoded hne (T := T), hU]

/-! ### Polynomial-time enumeration -/

open MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity (IsPolyTime isPolyTime_id)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open Cslib.Complexity.Karp (encodeE encodeE_eq)
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE)

private def skipBit (w : Bits) : Bits :=
  delimit (firstFrame w).tail ++
    (if (firstFrame w).isEmpty then afterFrame w else (afterFrame w).tail)

private theorem skipBit_iter (n : ℕ) (c w : Bits) (hn : c.length ≤ n) :
    afterFrame (skipBit^[n] (delimit c ++ w)) = w.drop c.length := by
  induction n generalizing c w with
  | zero =>
    have hc : c = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    simp [hc]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases c with
    | nil => simpa [skipBit] using ih [] w (Nat.zero_le n)
    | cons b c =>
      have hc : c.length ≤ n := Nat.le_of_succ_le_succ hn
      simp only [skipBit, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.tail_cons, ih c w.tail hc, List.length_cons]
      cases w <;> simp

private theorem polySkip {count data : Bits → Bits}
    (hc : IsPolyTime count) (hd : IsPolyTime data) :
    IsPolyTime (fun w => (data w).drop (count w).length) := by
  have hs : IsPolyTime skipBit := polyPack (polyFirstFrame.comp polyTail)
    (polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame (polyAfterFrame.comp polyTail))
  have hi := hs.iterate 3 (fun w => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have h := length_frames w
    simp only [skipBit, List.length_append, length_delimit, List.length_tail]
    split
    · omega
    · rw [List.length_tail]
      omega)
  convert ((polyPack hc hd).comp hi).comp polyAfterFrame using 2 with w
  dsimp only [Function.comp_apply]
  symm
  apply skipBit_iter
  simp only [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private def emitStep (f : Bits → ℕ → Bits) (w : Bits) : Bits :=
  let reserve := firstFrame w
  let ctx := firstFrame (afterFrame w)
  let rest := afterFrame (afterFrame w)
  let clock := firstFrame rest
  let block := f ctx clock.tail.length
  if clock.isEmpty then w
  else if decide (block.length ≤ reserve.length) then
    delimit (reserve.drop block.length) ++
      (delimit ctx ++ (delimit clock.tail ++ (block ++ afterFrame rest)))
  else []

private theorem polyEmitStep {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun w => f (firstFrame w) (afterFrame w).length)) :
    IsPolyTime (emitStep f) := by
  have hctx := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hclock := hr.comp polyFirstFrame
  have htail := hclock.comp polyTail
  have hblock : IsPolyTime (fun w =>
      f (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w))).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hctx htail).comp hf
  exact polyIte (hclock.comp polyIsEmpty) isPolyTime_id
    (polyIte ((polyPair polyFirstFrame hblock).comp polyLengthLe)
      (polyPack (polySkip hblock polyFirstFrame)
        (polyPack hctx (polyPack htail (polyAppend hblock (hr.comp polyAfterFrame)))))
      (polyConst []))

private theorem emitStep_growth (f : Bits → ℕ → Bits) (w : Bits) :
    (emitStep f w).length ≤ w.length + 3 := by
  have h₀ := length_frames w
  have h₁ := length_frames (afterFrame w)
  have h₂ := length_frames (afterFrame (afterFrame w))
  simp only [emitStep]
  split
  · omega
  · split
    · rename_i h
      simp only [decide_eq_true_eq, List.length_tail] at h
      simp only [List.length_append, List.length_drop, List.length_tail, length_delimit]
      omega
    · exact Nat.zero_le _

private def emitted (f : Bits → ℕ → Bits) (ctx : Bits) (n : ℕ) : Bits :=
  (List.range n).flatMap (f ctx)

private theorem emitStep_iter (f : Bits → ℕ → Bits) (ctx : Bits) (steps : ℕ)
    (r c o : Bits) (hc : c.length ≤ steps) (hr : (emitted f ctx c.length).length ≤ r.length) :
    afterFrame (afterFrame (afterFrame ((emitStep f)^[steps]
      (delimit r ++ (delimit ctx ++ (delimit c ++ o)))))) = emitted f ctx c.length ++ o := by
  induction steps generalizing r c o with
  | zero =>
    have he : c = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hc)
    simp [he, emitted]
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    cases c with
    | nil =>
      simpa [emitStep] using ih r [] o (Nat.zero_le _) (by simp [emitted])
    | cons b c =>
      have he : emitted f ctx (b :: c).length = emitted f ctx c.length ++ f ctx c.length := by
        simp [emitted, List.range_succ]
      have hstep : (f ctx c.length).length ≤ r.length := by
        simp only [he, List.length_append] at hr
        omega
      have hs : (emitted f ctx c.length).length ≤ (r.drop (f ctx c.length).length).length := by
        simp only [he, List.length_append] at hr
        simp only [List.length_drop]
        omega
      have hc' : c.length ≤ steps := Nat.le_of_succ_le_succ hc
      simp only [emitStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.tail_cons, hstep, decide_true, ite_true, he]
      rw [ih _ _ _ hc' hs, List.append_assoc]

private theorem polyEmitted {f : Bits → ℕ → Bits} {c : Bits → Bits}
    (hf : IsPolyTime (fun w => f (firstFrame w) (afterFrame w).length))
    (hc : IsPolyTime c) : IsPolyTime (fun w => emitted f w (c w).length) := by
  obtain ⟨q, hq⟩ := ComplexityTheory.IsPolyTime.length_bound hf
  let size (w : Bits) := (delimit w ++ c w).length
  let pad (w : Bits) := List.replicate ((Polynomial.X * q).eval (size w)) false
  have hp : IsPolyTime pad := (polyPack isPolyTime_id hc).comp (polySize _)
  have init := polyPack hp (polyPack isPolyTime_id (polyPack hc (polyConst [])))
  have hl := (polyEmitStep hf).iterate 9 fun w => by
    simp only [length_bitEncode_bits]
    have h := emitStep_growth f w
    omega
  have hb (w : Bits) : (emitted f w (c w).length).length ≤ (pad w).length := by
    have h (i : ℕ) (hi : i ∈ List.range (c w).length) :
        (f w i).length ≤ q.eval (size w) := by
      have hi' := List.mem_range.mp hi
      have hh := hq (delimit w ++ (c w).take i)
      simp only [firstFrame_delimit, afterFrame_delimit, List.length_take, min_eq_left hi'.le] at hh
      apply hh.trans (TM2Composition.eval_mono q ?_)
      simp only [size, List.length_append, List.length_take, min_eq_left hi'.le]
      omega
    unfold emitted
    rw [List.length_flatMap]
    refine (List.sum_le_sum h).trans ?_
    simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul,
      pad, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by simp [size])
  convert (init.comp hl).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with w
  dsimp only [Function.comp_apply]
  symm
  simpa only [List.append_nil, id_eq] using emitStep_iter f w _ (pad w) (c w) []
    (by simp only [length_bitEncode_bits, List.length_append, length_delimit]; omega) (hb w)

private theorem polyStatic {A : Type*} (as : List A) (f : A → Bits → Bits)
    (hf : ∀ a ∈ as, IsPolyTime (f a)) : IsPolyTime (fun w => as.flatMap fun a => f a w) := by
  induction as with
  | nil => exact polyConst []
  | cons a as ih =>
    exact polyAppend (hf a (List.mem_cons_self ..))
      (ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)))

private theorem polyLen : IsPolyTime (fun w : Bits => encodeNat w.length) := by
  let f : Bits → Bits := scan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false]) ()
  have hf : IsPolyTime f := polyScan _ _ _
  have h (w : Bits) : f w = encodeE w.length [] := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      have hstep : f (b :: w) = true :: f w := rfl
      rw [hstep, ih, encodeE_eq, encodeE_eq, List.length_cons, List.replicate_succ]
      rfl
  convert (hf.comp isPolyTime_convF).comp polyFirstFrame using 2 with w
  rw [Function.comp_apply, Function.comp_apply, h, convF_encodeE]
  change encodeNat w.length = firstFrame (delimit (encodeNat (w.length + 3 * 0)) ++ _)
  rw [firstFrame_delimit, Nat.mul_zero, Nat.add_zero]

private theorem polyNatC (n : ℕ) : IsPolyTime (fun _ : Bits => encodeNat n) :=
  polyConst _

private theorem polyNatAdd {a b : Bits → ℕ}
    (ha : IsPolyTime (fun w => encodeNat (a w))) (hb : IsPolyTime (fun w => encodeNat (b w))) :
    IsPolyTime (fun w => encodeNat (a w + b w)) := by
  simpa only [decode_encodeNat] using polyEncodeAdd ha hb

private theorem polyNatMul {a b : Bits → ℕ}
    (ha : IsPolyTime (fun w => encodeNat (a w))) (hb : IsPolyTime (fun w => encodeNat (b w))) :
    IsPolyTime (fun w => encodeNat (a w * b w)) := by
  simpa only [decode_encodeNat] using polyEncodeMul ha hb

private def encodeEdge (a b : ℕ) : Bits := delimit (delimit (encodeNat a) ++ encodeNat b)

private theorem delimit_encode_pair (a b : ℕ) :
    delimit (bitEncode (a, b)) = encodeEdge a b := rfl

private theorem polyEncodeEdge {a b : Bits → ℕ}
    (ha : IsPolyTime (fun w => encodeNat (a w))) (hb : IsPolyTime (fun w => encodeNat (b w))) :
    IsPolyTime (fun w => encodeEdge (a w) (b w)) :=
  (polyPack ha hb).comp polyDelimit

/-! ### Assembly and correctness -/

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open GraphColoring.Hardness (gad gad_good reduceCol_range colorable_target_iff)
open Cslib.Complexity.Karp (ColProper colorable_iff_exists_colProper col3Dec_encodeE_eq_true
  reduceCol isPolyTime_reduceCol satDec_eq_col3Dec_reduceCol edgeBits)

private def vertexClock (w : Bits) := w ++ (w ++ w)

private def edgeWord (w : Bits) := firstFrame (afterFrame (convF w))

private def edgeClock (w : Bits) := frameMarks (edgeWord w)

private def repeatWord (r : ℕ) (w : Bits) := (List.replicate r w).flatten

private theorem repeatWord_length (r : ℕ) (w : Bits) : (repeatWord r w).length = r * w.length := by
  simp [repeatWord, List.length_flatten, List.map_replicate]

private theorem polyRepeatWord (r : ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun w => repeatWord r (f w)) := by
  induction r with
  | zero => exact polyConst []
  | succ r ih =>
    simpa only [repeatWord, List.replicate_succ, List.flatten_cons] using polyAppend hf ih

private def copyClock (w : Bits) :=
  repeatWord 7 (repeatWord 5 (vertexClock w) ++ repeatWord 12 (edgeClock w)) ++
    List.replicate 8 false

private theorem length_copyClock (w : Bits) :
    (copyClock w).length = copies (vertexClock w).length (edgeClock w).length := by
  simp [copyClock, repeatWord_length, copies, slack]

private theorem polyVertexClock : IsPolyTime vertexClock :=
  polyAppend isPolyTime_id (polyAppend isPolyTime_id isPolyTime_id)

private theorem polyEdgeWord : IsPolyTime edgeWord :=
  (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

private theorem polyEdgeClock : IsPolyTime edgeClock :=
  polyEdgeWord.comp (polyScan _ _ _)

private theorem polyCopyClock : IsPolyTime copyClock :=
  polyAppend (polyRepeatWord 7 (polyAppend (polyRepeatWord 5 polyVertexClock)
    (polyRepeatWord 12 polyEdgeClock))) (polyConst _)

private def endpoint (w : Bits) (j : ℕ) (b : Fin 2) : ℕ :=
  let p := frameAt (encodeNat j) (edgeWord w)
  decodeNat (if b = 0 then firstFrame p else afterFrame p)

private theorem polyEndpoint (b : Fin 2) :
    IsPolyTime (fun w : Bits => encodeNat (endpoint (firstFrame w) (afterFrame w).length b)) := by
  have h := polyFrameAt (polyAfterFrame.comp polyLen) (polyFirstFrame.comp polyEdgeWord)
  by_cases hb : b = 0
  · simpa only [endpoint, hb, ite_true, Function.comp_def, normalizeNat_eq_encode_decode] using
      (h.comp polyFirstFrame).comp isPolyTime_normalizeNat
  · simpa only [endpoint, hb, ite_false, Function.comp_def, normalizeNat_eq_encode_decode] using
      (h.comp polyAfterFrame).comp isPolyTime_normalizeNat

private def litNum (v c : ℕ) := 1 + (c + 3 * v)

private def clauseNum (n j c : ℕ) := 1 + (n * 3 + (c + 3 * j))

private def innerNum (n m k d j i : ℕ) := (1 + (n * 3 + m * 3)) + (i + 2 * (j + k * d))

private theorem polyLitNum {v : Bits → ℕ} (hv : IsPolyTime (fun w => encodeNat (v w))) (c : ℕ) :
    IsPolyTime (fun w => encodeNat (litNum (v w) c)) :=
  polyNatAdd (polyNatC 1) (polyNatAdd (polyNatC c) (polyNatMul (polyNatC 3) hv))

private theorem polyClauseNum {n j : Bits → ℕ}
    (hn : IsPolyTime (fun w => encodeNat (n w))) (hj : IsPolyTime (fun w => encodeNat (j w)))
    (c : ℕ) : IsPolyTime (fun w => encodeNat (clauseNum (n w) (j w) c)) :=
  polyNatAdd (polyNatC 1) (polyNatAdd (polyNatMul hn (polyNatC 3))
    (polyNatAdd (polyNatC c) (polyNatMul (polyNatC 3) hj)))

private theorem polyInnerNum {n m k d j : Bits → ℕ}
    (hn : IsPolyTime (fun w => encodeNat (n w))) (hm : IsPolyTime (fun w => encodeNat (m w)))
    (hk : IsPolyTime (fun w => encodeNat (k w))) (hd : IsPolyTime (fun w => encodeNat (d w)))
    (hj : IsPolyTime (fun w => encodeNat (j w))) (i : ℕ) :
    IsPolyTime (fun w => encodeNat (innerNum (n w) (m w) (k w) (d w) (j w) i)) :=
  polyNatAdd (polyNatAdd (polyNatC 1)
    (polyNatAdd (polyNatMul hn (polyNatC 3)) (polyNatMul hm (polyNatC 3))))
    (polyNatAdd (polyNatC i) (polyNatMul (polyNatC 2) (polyNatAdd hj (polyNatMul hk hd))))

private theorem polyNumVertices {n m k : Bits → ℕ}
    (hn : IsPolyTime (fun w => encodeNat (n w))) (hm : IsPolyTime (fun w => encodeNat (m w)))
    (hk : IsPolyTime (fun w => encodeNat (k w))) :
    IsPolyTime (fun w => encodeNat (numVertices (n w) (m w) (k w))) :=
  polyNatAdd (polyNatAdd (polyNatC 1)
    (polyNatAdd (polyNatMul hn (polyNatC 3)) (polyNatMul hm (polyNatC 3))))
    (polyNatMul (polyNatMul (polyNatAdd (polyNatMul hn (polyNatC 2))
      (polyNatMul hm (polyNatC 3))) hk) (polyNatC 2))

private theorem polyBudget : IsPolyTime (fun w =>
    encodeNat (budget (vertexClock w).length (edgeClock w).length)) := by
  have hn := polyVertexClock.comp polyLen
  have hm := polyEdgeClock.comp polyLen
  have hk : IsPolyTime (fun w =>
      encodeNat (copies (vertexClock w).length (edgeClock w).length)) := by
    simpa only [Function.comp_def, length_copyClock] using polyCopyClock.comp polyLen
  exact polyNatAdd (polyNatMul hk (polyNatAdd (polyNatMul (polyNatC 8) hn)
    (polyNatMul (polyNatC 15) hm))) (polyNatAdd (polyNatMul (polyNatC 7)
      (polyNatAdd (polyNatMul (polyNatC 5) hn) (polyNatMul (polyNatC 12) hm))) (polyNatC 1))

private def pathBits (n m k d a b j : ℕ) : Bits :=
  let p := innerNum n m k d j 0
  let q := innerNum n m k d j 1
  encodeEdge a p ++ (encodeEdge p q ++ encodeEdge b q)

private def bundleBits (w : Bits) (d a b : ℕ) : Bits :=
  let n := (vertexClock w).length
  let m := (edgeClock w).length
  let k := (copyClock w).length
  emitted (fun _ j => pathBits n m k d a b j) [] k

private theorem polyBundleBits {x : Bits → Bits} {d a b : Bits → ℕ} (hx : IsPolyTime x)
    (hd : IsPolyTime (fun w => encodeNat (d w))) (ha : IsPolyTime (fun w => encodeNat (a w)))
    (hb : IsPolyTime (fun w => encodeNat (b w))) :
    IsPolyTime (fun w => bundleBits (x w) (d w) (a w) (b w)) := by
  have hn := (polyFirstFrame.comp (hx.comp polyVertexClock)).comp polyLen
  have hm := (polyFirstFrame.comp (hx.comp polyEdgeClock)).comp polyLen
  have hk := (polyFirstFrame.comp (hx.comp polyCopyClock)).comp polyLen
  have hj := polyAfterFrame.comp polyLen
  have hp := polyInnerNum hn hm hk (polyFirstFrame.comp hd) hj 0
  have hq := polyInnerNum hn hm hk (polyFirstFrame.comp hd) hj 1
  have hstep := polyAppend (polyEncodeEdge (polyFirstFrame.comp ha) hp)
    (polyAppend (polyEncodeEdge hp hq) (polyEncodeEdge (polyFirstFrame.comp hb) hq))
  have h := polyEmitted (f := fun w j => pathBits (vertexClock (x w)).length
    (edgeClock (x w)).length (copyClock (x w)).length (d w) (a w) (b w) j)
    hstep (hx.comp polyCopyClock)
  simpa only [bundleBits, emitted, Function.comp_def] using h

private def spokeBits (v : ℕ) : Bits :=
  (List.finRange 3).flatMap fun c => encodeEdge 0 (litNum v c.val)

private def spineBits (v : ℕ) : Bits :=
  (List.finRange 2).flatMap fun i => encodeEdge (litNum v i.val) (litNum v i.succ.val)

private def clauseBits (w : Bits) (j : ℕ) : Bits :=
  (List.finRange 3).flatMap fun c => (List.finRange 2).flatMap fun b =>
    (List.finRange 2).flatMap fun i =>
      encodeEdge (litNum (endpoint w j b) (anotherColor c i).val)
        (clauseNum (vertexClock w).length j c.val)

private def spineBundleBits (w : Bits) (v : ℕ) : Bits :=
  (List.finRange 2).flatMap fun i =>
    bundleBits w (i.val + 2 * v) (litNum v i.val) (litNum v i.succ.val)

private def clauseBundleBits (w : Bits) (j : ℕ) : Bits :=
  let n := (vertexClock w).length
  (List.finRange 3).flatMap fun c =>
    bundleBits w (n * 2 + (c.val + 3 * j)) 0 (clauseNum n j c.val)

private def coreBits (w : Bits) :=
  (emitted (fun _ v => spokeBits v) w (vertexClock w).length ++
    emitted (fun _ v => spineBits v) w (vertexClock w).length) ++
    emitted clauseBits w (edgeClock w).length

private def demandBits (w : Bits) :=
  emitted spineBundleBits w (vertexClock w).length ++
    emitted clauseBundleBits w (edgeClock w).length

private theorem coreBits_poly : IsPolyTime coreBits := by
  have hj := polyAfterFrame.comp polyLen
  have hn := (polyFirstFrame.comp polyVertexClock).comp polyLen
  have h₁ : IsPolyTime (fun w : Bits => spokeBits (afterFrame w).length) :=
    polyStatic _ _ (fun c _ => polyEncodeEdge (polyNatC 0) (polyLitNum hj c.val))
  have h₂ : IsPolyTime (fun w : Bits => spineBits (afterFrame w).length) :=
    polyStatic _ _ (fun i _ => polyEncodeEdge (polyLitNum hj i.val) (polyLitNum hj i.succ.val))
  have h₃ : IsPolyTime (fun w : Bits => clauseBits (firstFrame w) (afterFrame w).length) :=
    polyStatic _ _ (fun c _ => polyStatic _ _ (fun b _ => polyStatic _ _ (fun i _ =>
      polyEncodeEdge (polyLitNum (polyEndpoint b) (anotherColor c i).val)
        (polyClauseNum hn hj c.val))))
  exact polyAppend
    (polyAppend (polyEmitted h₁ polyVertexClock) (polyEmitted h₂ polyVertexClock))
    (polyEmitted h₃ polyEdgeClock)

private theorem demandBits_poly : IsPolyTime demandBits := by
  have hj := polyAfterFrame.comp polyLen
  have hn := (polyFirstFrame.comp polyVertexClock).comp polyLen
  have h₄ : IsPolyTime (fun w : Bits => spineBundleBits (firstFrame w) (afterFrame w).length) :=
    polyStatic _ _ (fun i _ => polyBundleBits polyFirstFrame
      (polyNatAdd (polyNatC i.val) (polyNatMul (polyNatC 2) hj)) (polyLitNum hj i.val)
      (polyLitNum hj i.succ.val))
  have h₅ : IsPolyTime (fun w : Bits => clauseBundleBits (firstFrame w) (afterFrame w).length) :=
    polyStatic _ _ (fun c _ => polyBundleBits polyFirstFrame
      (polyNatAdd (polyNatMul hn (polyNatC 2))
        (polyNatAdd (polyNatC c.val) (polyNatMul (polyNatC 3) hj)))
      (polyNatC 0)
      (polyClauseNum hn hj c.val))
  exact polyAppend (polyEmitted h₄ polyVertexClock) (polyEmitted h₅ polyEdgeClock)

private def assemble (w : Bits) : Bits :=
  let header := encodeNat (numVertices (vertexClock w).length (edgeClock w).length
    (copyClock w).length)
  let edges := coreBits w ++ demandBits w
  let bound := budget (vertexClock w).length (edgeClock w).length
  delimit header ++ (delimit edges ++ encodeNat bound)

private theorem edgeWord_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeWord (encodeE n es) = bitEncode (gad n es) := by
  unfold edgeWord
  rw [convF_encodeE]
  have he : bitEncode (GraphColoring.Hardness.target n es) =
      delimit (bitEncode (n + 3 * es.length)) ++
        (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)) := rfl
  rw [he]
  rw [afterFrame_delimit, firstFrame_delimit]

private theorem length_edgeClock (n : ℕ) (es : List (ℕ × ℕ)) :
    (edgeClock (encodeE n es)).length = (gad n es).length := by
  rw [edgeClock, edgeWord_eq]
  change (frameMarks (((gad n es).map bitEncode).map delimit).flatten).length = _
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private theorem endpoint_eq (n : ℕ) (es : List (ℕ × ℕ)) (j : Fin (gad n es).length)
    (b : Fin 2) :
    endpoint (encodeE n es) j.val b =
      if b = 0 then ((gad n es).get j).1 else ((gad n es).get j).2 := by
  have hj : decodeNat (encodeNat j.val) < (gad n es).length := by
    simpa only [decode_encodeNat] using j.isLt
  have h := frameAt_decode (bitDecode_bitEncode (gad n es)) hj
  simp only [decode_encodeNat] at h
  change bitDecode (frameAt (encodeNat j.val) (bitEncode (gad n es))) =
    some ((gad n es).get j) at h
  have hp := decode_pair_fields h
  unfold endpoint
  rw [edgeWord_eq]
  by_cases hb : b = 0 <;> simp only [hb, ite_true, ite_false]
  · exact Option.some.inj hp.1
  · exact Option.some.inj hp.2

private theorem emitted_finRange (f : Bits → ℕ → Bits) (w : Bits) (n : ℕ) :
    emitted f w n = (List.finRange n).flatMap fun i => f w i.val := by
  have h : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [emitted, ← h, List.flatMap_map]

private def sourceStart {n : ℕ} (es : List (ℕ × ℕ))
    (hs : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) (j : Fin es.length) : Fin n :=
  ⟨(es.get j).1, (hs _ (List.get_mem _ _)).1⟩

private def sourceEnd {n : ℕ} (es : List (ℕ × ℕ))
    (hs : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) (j : Fin es.length) : Fin n :=
  ⟨(es.get j).2, (hs _ (List.get_mem _ _)).2.1⟩

private theorem source_ne {n : ℕ} (es : List (ℕ × ℕ))
    (hs : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) (j : Fin es.length) :
    sourceStart es hs j ≠ sourceEnd es hs j :=
  fun h => (hs _ (List.get_mem _ _)).2.2 (congrArg Fin.val h)

private theorem demandIndex_left {n m : ℕ} (v : Fin n) (i : Fin 2) :
    (demandIndex n m (.inl (v, i))).val = i.val + 2 * v.val := by
  simp [demandIndex, Equiv.sumCongr, finProdFinEquiv_apply_val]

private theorem demandIndex_right {n m : ℕ} (j : Fin m) (c : Fin 3) :
    (demandIndex n m (.inr (j, c))).val = n * 2 + (c.val + 3 * j.val) := by
  simp [demandIndex, Equiv.sumCongr, finProdFinEquiv_apply_val]

private theorem encode_target {a : ℕ} {old : List (ℕ × ℕ)}
    {n : ℕ} (hn : n = (vertexClock (encodeE a old)).length)
    (hs : ∀ x ∈ gad a old, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    assemble (encodeE a old) =
      bitEncode (target (sourceStart (gad a old) hs) (sourceEnd (gad a old) hs)) := by
  let w := encodeE a old
  let es := gad a old
  let m := es.length
  let k := copies n m
  let s := sourceStart es hs
  let t := sourceEnd es hs
  have hm : (edgeClock w).length = m := length_edgeClock a old
  have hclock : (vertexClock w).length = n := hn.symm
  have hk : (copyClock w).length = k := by rw [length_copyClock, hclock, hm]
  change assemble w = bitEncode (target s t)
  unfold assemble
  simp only [hclock, hm, hk]
  change delimit (encodeNat (numVertices n m k)) ++
      (delimit (coreBits w ++ demandBits w) ++ encodeNat (budget n m))
    = delimit (encodeNat (numVertices n m k)) ++
      (delimit (bitEncode ((edgeEnumeration n m k).elems.map (edgeCode s t))) ++
        encodeNat (budget n m))
  congr 3
  have hEnd (j : Fin m) (b : Fin 2) : endpoint w j.val b = (endOf s t j b).val := by
    rw [endpoint_eq]
    fin_cases b <;> rfl
  simp only [coreBits, demandBits, hclock, hm, emitted_finRange, spokeBits, spineBits, clauseBits,
    spineBundleBits,
    clauseBundleBits, bundleBits, hk, pathBits, hEnd, bitEncode_eq_flatMap, List.flatMap_map,
    edgeEnumeration, Enumeration.fin, Enumeration.sum, Enumeration.prod, List.flatMap_append,
    List.flatMap_assoc, edgeCode, labelPair, pairOf, corePair, pathPair,
    root_label, lit_label, clause_label, litNum, clauseNum, delimit_encode_pair]
  simp only [inner_label, demandIndex_left, demandIndex_right,
    show List.finRange 3 = [0, 1, 2] by rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Fin.val_zero, Fin.val_one, Fin.val_two, innerNum,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true]
  rfl

private theorem colProper_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hs : ∀ x ∈ es, x.1 < n ∧ x.2 < n ∧ x.1 ≠ x.2) :
    (∃ f, ColProper f es) ↔
      ∃ f : Fin n → Fin 3, ∀ j, f (sourceStart es hs j) ≠ f (sourceEnd es hs j) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun v => f v.val, fun j => hf _ (List.get_mem _ _)⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun v => if hv : v < n then f ⟨v, hv⟩ else 0, ?_⟩
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
    simpa only [dite_eq_left (hs _ he).1, dite_eq_left (hs _ he).2.1, sourceStart, sourceEnd]
      using hf j

private theorem unary_edges_le (es : List (ℕ × ℕ)) : es.length ≤ (edgeBits es).length := by
  induction es with
  | nil => simp [edgeBits]
  | cons e es ih =>
    simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate] at ih ⊢
    omega

private theorem reduction_correct (w : Bits) :
    Cslib.CookLevin.satDec w = minimumCycleBasisSpanningTreeDec (assemble (reduceCol w)) := by
  obtain ⟨a, es, hword, hs⟩ := reduceCol_range w
  have hs' : ∀ e ∈ es, e.1 < a ∧ e.2 < a := fun e he => ⟨(hs e he).1, (hs e he).2.1⟩
  let n := (vertexClock (encodeE a es)).length
  have hpad : a + 3 * es.length ≤ n := by
    have hl := unary_edges_le es
    simp only [n, vertexClock, encodeE_eq, List.length_append, List.length_replicate,
      List.length_cons]
    omega
  have hlist (e : ℕ × ℕ) (he : e ∈ gad a es) :
      e.1 < a + 3 * es.length ∧ e.2 < a + 3 * es.length ∧ e.1 ≠ e.2 := by
    have h := (gad_good a es a le_rfl hs').2 e he
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hb (e : ℕ × ℕ) (he : e ∈ gad a es) : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 :=
    ⟨(hlist e he).1.trans_le hpad, (hlist e he).2.1.trans_le hpad, (hlist e he).2.2⟩
  have hne := source_ne (gad a es) hb
  rw [satDec_eq_col3Dec_reduceCol, hword, encode_target (n := n) rfl hb]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, minimumCycleBasisSpanningTreeDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, true_and, target_wellFormed hne, target_feasible hne]
  rw [and_iff_right hs', ← colorable_target_iff hs]
  change (edgeGraph (a + 3 * es.length) (gad a es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hlist, colProper_iff hb]

/-- **SAT reduces to MINIMUM CYCLE BASIS SPANNING TREE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), NP-completeness column 14, problem [2];
Deo, Prabhu and Krishnamoorthy (1982). -/
public theorem satDec_polyManyOneRed_minimumCycleBasisSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCycleBasisSpanningTreeDec
    := by
  refine ⟨assemble ∘ reduceCol, isPolyTime_reduceCol.comp ?_, reduction_correct⟩
  apply polyPack (polyNumVertices (polyVertexClock.comp polyLen)
    (polyEdgeClock.comp polyLen) (polyCopyClock.comp polyLen))
  exact polyPack (polyAppend coreBits_poly demandBits_poly) polyBudget

end MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree
