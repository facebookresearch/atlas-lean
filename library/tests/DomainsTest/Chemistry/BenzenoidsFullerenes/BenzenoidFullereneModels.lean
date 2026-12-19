/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Tests for benzenoid systems, Kekulé structures and leapfrogs

The hexagonal lattice is cubic, a lattice hexagon has six vertices, the benzenoid system with a
single hexagon (benzene) exists, has six vertices and its graph is the six-cycle, which has
exactly two perfect matchings; and small checks of the transfer matrices, the Hansen–Zheng
matrix, Clar covers, cuts, intervals and leapfrogs.
-/

namespace DomainsTest.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

open Domains.Chemistry.BenzenoidsFullerenes
open Domains.Chemistry.BenzenoidsFullerenes.BenzenoidSystem

/-! ## The hexagonal lattice -/

/-- Every point of the hexagonal lattice has exactly three neighbours. -/
theorem hexLattice_ncard_neighborSet (p : ℤ × ℤ) : (hexLattice.neighborSet p).ncard = 3 := by
  rw [Set.ncard_eq_three]
  obtain ⟨a, b⟩ := p
  refine ⟨(a + 1, b), (a - 1, b), (a, b + if (a + b) % 2 = 0 then 1 else -1), ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : a + 1 = a - 1 := congrArg Prod.fst h
    omega
  · intro h
    have h1 : a + 1 = a := congrArg Prod.fst h
    omega
  · intro h
    have h1 : a - 1 = a := congrArg Prod.fst h
    omega
  · ext ⟨c, d⟩
    simp only [SimpleGraph.mem_neighborSet, hexLattice, SimpleGraph.fromRel_adj, hexLatticeRel,
      ne_eq, Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs with h <;> omega

/-- Every lattice hexagon has exactly six vertices. -/
theorem card_hexagonVertices (s : ℤ × ℤ) : (hexagonVertices s).card = 6 := by
  obtain ⟨a, b⟩ := s
  simp only [hexagonVertices]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    omega

theorem hexagonGraph_adj_right (a b : ℤ) : hexagonGraph.Adj (a, b) (a + 1, b) := by
  rw [hexagonGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (Or.inl rfl)⟩
  have h1 : a = a + 1 := congrArg Prod.fst h
  omega

theorem hexagonGraph_adj_up (a b : ℤ) : hexagonGraph.Adj (a, b) (a, b + 1) := by
  rw [hexagonGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl (Or.inr (Or.inl rfl))⟩
  have h1 : b = b + 1 := congrArg Prod.snd h
  omega

/-! ## Benzene -/

/-- The hexagon set of benzene. -/
abbrev benzeneHexagons : Finset (ℤ × ℤ) := {(0, 0)}

theorem mem_compl_benzene (a b : ℤ) :
    (a, b) ∈ ((benzeneHexagons : Set (ℤ × ℤ))ᶜ) ↔ ¬ (a = 0 ∧ b = 0) := by
  simp [benzeneHexagons]

/-- The dual lattice with the hexagon of benzene removed. -/
abbrev outside : SimpleGraph ↥((benzeneHexagons : Set (ℤ × ℤ))ᶜ) :=
  hexagonGraph.induce ((benzeneHexagons : Set (ℤ × ℤ))ᶜ)

/-- A base point outside benzene. -/
def basePoint : ↥((benzeneHexagons : Set (ℤ × ℤ))ᶜ) :=
  ⟨(1, 1), (mem_compl_benzene 1 1).2 (by omega)⟩

/-- A label outside benzene is joined to the base point outside benzene. -/
def Good (p : ℤ × ℤ) : Prop :=
  ∀ h : p ∈ ((benzeneHexagons : Set (ℤ × ℤ))ᶜ), outside.Reachable ⟨p, h⟩ basePoint

theorem good_of_adj {p q : ℤ × ℤ} (hq : q ∈ ((benzeneHexagons : Set (ℤ × ℤ))ᶜ))
    (hadj : hexagonGraph.Adj p q) (hg : Good q) : Good p := fun h =>
  (SimpleGraph.Adj.reachable
    (SimpleGraph.induce_adj.mpr hadj : outside.Adj ⟨p, h⟩ ⟨q, hq⟩)).trans (hg hq)

theorem good_row {b : ℤ} (hb : b ≠ 0) {a : ℤ} (h : Good (a, b)) (c : ℤ) : Good (c, b) := by
  have step : ∀ x : ℤ, Good (x, b) ↔ Good (x + 1, b) := fun x =>
    ⟨fun hx => good_of_adj ((mem_compl_benzene x b).2 (by omega))
        (hexagonGraph_adj_right x b).symm hx,
      fun hx => good_of_adj ((mem_compl_benzene (x + 1) b).2 (by omega))
        (hexagonGraph_adj_right x b) hx⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, c = a + k := ⟨c - a, by omega⟩
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ i ih =>
    rw [← add_assoc]
    exact (step _).1 ih
  | pred i ih =>
    apply (step _).2
    rw [show a + (-(i : ℤ) - 1) + 1 = a + -(i : ℤ) by omega]
    exact ih

theorem good_col {a : ℤ} (ha : a ≠ 0) {b : ℤ} (h : Good (a, b)) (c : ℤ) : Good (a, c) := by
  have step : ∀ x : ℤ, Good (a, x) ↔ Good (a, x + 1) := fun x =>
    ⟨fun hx => good_of_adj ((mem_compl_benzene a x).2 (by omega))
        (hexagonGraph_adj_up a x).symm hx,
      fun hx => good_of_adj ((mem_compl_benzene a (x + 1)).2 (by omega))
        (hexagonGraph_adj_up a x) hx⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, c = b + k := ⟨c - b, by omega⟩
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ i ih =>
    rw [← add_assoc]
    exact (step _).1 ih
  | pred i ih =>
    apply (step _).2
    rw [show b + (-(i : ℤ) - 1) + 1 = b + -(i : ℤ) by omega]
    exact ih

theorem good_one_one : Good (1, 1) := fun _ => SimpleGraph.Reachable.refl _

theorem good_all (a b : ℤ) (hab : ¬ (a = 0 ∧ b = 0)) : Good (a, b) := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun ha => hab ⟨ha, rfl⟩
    exact good_col ha (good_row one_ne_zero good_one_one a) 0
  · exact good_row hb (good_col one_ne_zero good_one_one b) a

/-- The complement of the hexagon of benzene is connected in the dual triangular lattice. -/
theorem benzene_noHoles :
    (hexagonGraph.induce ((benzeneHexagons : Set (ℤ × ℤ))ᶜ)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨basePoint⟩⟩
  obtain ⟨⟨a, b⟩, hu⟩ := u
  obtain ⟨⟨c, d⟩, hv⟩ := v
  exact (good_all a b ((mem_compl_benzene a b).1 hu) hu).trans
    (good_all c d ((mem_compl_benzene c d).1 hv) hv).symm

/-- A single hexagon is connected in the dual triangular lattice. -/
theorem benzene_connected : (hexagonGraph.induce (benzeneHexagons : Set (ℤ × ℤ))).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨⟨(0, 0), by simp [benzeneHexagons]⟩⟩⟩
  have hu := u.2
  have hv := v.2
  simp only [benzeneHexagons, Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
  have huv : u = v := Subtype.ext (hu.trans hv.symm)
  subst huv
  exact SimpleGraph.Reachable.refl _

/-- Benzene: the benzenoid system whose only hexagon has label (0, 0). -/
def benzene : BenzenoidSystem where
  hexagons := benzeneHexagons
  connected := benzene_connected
  noHoles := benzene_noHoles

theorem benzene_vertices : benzene.vertices = hexagonVertices (0, 0) := by
  simp [benzene, benzeneHexagons, BenzenoidSystem.vertices]

/-- Benzene has six vertices. -/
theorem benzene_card_vertices : benzene.vertices.card = 6 := by
  rw [benzene_vertices]
  exact card_hexagonVertices _

theorem benzene_mem (w : benzene.Vertex) : w.1 ∈ hexagonVertices (0, 0) := by
  rw [← benzene_vertices]
  exact w.2

theorem benzene_graph_adj (u v : benzene.Vertex) :
    benzene.graph.Adj u v ↔ hexLattice.Adj u.1 v.1 := by
  rw [BenzenoidSystem.graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun huv => h.ne (congrArg Subtype.val huv),
      Or.inl ⟨h, (0, 0), Finset.mem_singleton_self _, benzene_mem u, benzene_mem v⟩⟩

/-! ## The six-cycle and its two perfect matchings -/

/-- The cycle graph on the six vertices $0, 1, \dots, 5$, joining $i$ and $i + 1$ modulo $6$. -/
def hexCycle : SimpleGraph (Fin 6) where
  Adj i j := (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance : DecidableRel hexCycle.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val))

instance : DecidableRel hexLatticeRel := fun p q =>
  inferInstanceAs (Decidable ((q.2 = p.2 ∧ q.1 = p.1 + 1) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ (p.1 + p.2) % 2 = 0)))

/-- The vertices of benzene in cyclic order. -/
def benzenePoint : Fin 6 → ℤ × ℤ := ![(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1)]

theorem benzenePoint_mem : ∀ i, benzenePoint i ∈ hexagonVertices (0, 0) := by decide

theorem benzenePoint_injective : ∀ i j, benzenePoint i = benzenePoint j → i = j := by decide

theorem benzenePoint_surjective : ∀ p ∈ hexagonVertices (0, 0), ∃ i, benzenePoint i = p := by
  decide

theorem benzenePoint_adj : ∀ i j : Fin 6,
    (benzenePoint i ≠ benzenePoint j ∧ (hexLatticeRel (benzenePoint i) (benzenePoint j) ∨
      hexLatticeRel (benzenePoint j) (benzenePoint i))) ↔ hexCycle.Adj i j := by
  decide

/-- The vertices of benzene listed in cyclic order. -/
def benzeneVertex (i : Fin 6) : benzene.Vertex :=
  ⟨benzenePoint i, by rw [benzene_vertices]; exact benzenePoint_mem i⟩

/-- The graph of benzene is the six-cycle. -/
noncomputable def benzeneIso : hexCycle ≃g benzene.graph where
  toEquiv := Equiv.ofBijective benzeneVertex
    ⟨fun i j h => benzenePoint_injective i j (congrArg Subtype.val h), fun v => by
      obtain ⟨i, hi⟩ := benzenePoint_surjective v.1 (benzene_mem v)
      exact ⟨i, Subtype.ext hi⟩⟩
  map_rel_iff' := by
    intro i j
    show benzene.graph.Adj (benzeneVertex i) (benzeneVertex j) ↔ hexCycle.Adj i j
    rw [benzene_graph_adj, hexLattice, SimpleGraph.fromRel_adj]
    exact benzenePoint_adj i j

/-- The partner map of the perfect matching with edges $01$, $23$, $45$. -/
def partnerOne : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

/-- The partner map of the perfect matching with edges $12$, $34$, $50$. -/
def partnerTwo : Fin 6 → Fin 6 := ![5, 2, 1, 4, 3, 0]

theorem partnerOne_adj : ∀ i, hexCycle.Adj i (partnerOne i) := by decide

theorem partnerOne_inv : ∀ i, partnerOne (partnerOne i) = i := by decide

theorem partnerTwo_adj : ∀ i, hexCycle.Adj i (partnerTwo i) := by decide

theorem partnerTwo_inv : ∀ i, partnerTwo (partnerTwo i) = i := by decide

/-- The spanning subgraph of the six-cycle matching each vertex with its image under $p$. -/
def matchingOf (p : Fin 6 → Fin 6) (hadj : ∀ i, hexCycle.Adj i (p i))
    (hinv : ∀ i, p (p i) = i) : hexCycle.Subgraph where
  verts := Set.univ
  Adj v w := w = p v
  adj_sub h := by
    rw [h]
    exact hadj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun {v w} h => by rw [h, hinv]⟩

theorem matchingOf_perfect (p : Fin 6 → Fin 6) (hadj : ∀ i, hexCycle.Adj i (p i))
    (hinv : ∀ i, p (p i) = i) : (matchingOf p hadj hinv).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨p v, rfl, fun w hw => hw⟩

/-- An involution of the six-cycle moving every vertex to a neighbour is one of the two
partner maps. -/
theorem partner_cases (q : Fin 6 → Fin 6) (hadj : ∀ v, hexCycle.Adj v (q v))
    (hinv : ∀ v, q (q v) = v) : q = partnerOne ∨ q = partnerTwo := by
  have n0 : ∀ w, hexCycle.Adj 0 w → w = 1 ∨ w = 5 := by decide
  have n1 : ∀ w, hexCycle.Adj 1 w → w = 0 ∨ w = 2 := by decide
  have n2 : ∀ w, hexCycle.Adj 2 w → w = 1 ∨ w = 3 := by decide
  have n3 : ∀ w, hexCycle.Adj 3 w → w = 2 ∨ w = 4 := by decide
  have n4 : ∀ w, hexCycle.Adj 4 w → w = 3 ∨ w = 5 := by decide
  have hall : ∀ v : Fin 6, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by decide
  rcases n0 _ (hadj 0) with h0 | h0
  · left
    have h1 : q 1 = 0 := by
      have := hinv 0
      rwa [h0] at this
    have h2 : q 2 = 3 := by
      rcases n2 _ (hadj 2) with h | h
      · exfalso
        have := hinv 2
        rw [h, h1] at this
        exact absurd this (by decide)
      · exact h
    have h3 : q 3 = 2 := by
      have := hinv 2
      rwa [h2] at this
    have h4 : q 4 = 5 := by
      rcases n4 _ (hadj 4) with h | h
      · exfalso
        have := hinv 4
        rw [h, h3] at this
        exact absurd this (by decide)
      · exact h
    have h5 : q 5 = 4 := by
      have := hinv 4
      rwa [h4] at this
    funext v
    rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.trans (by decide)
    · exact h1.trans (by decide)
    · exact h2.trans (by decide)
    · exact h3.trans (by decide)
    · exact h4.trans (by decide)
    · exact h5.trans (by decide)
  · right
    have h5 : q 5 = 0 := by
      have := hinv 0
      rwa [h0] at this
    have h1 : q 1 = 2 := by
      rcases n1 _ (hadj 1) with h | h
      · exfalso
        have := hinv 1
        rw [h, h0] at this
        exact absurd this (by decide)
      · exact h
    have h2 : q 2 = 1 := by
      have := hinv 1
      rwa [h1] at this
    have h3 : q 3 = 4 := by
      rcases n3 _ (hadj 3) with h | h
      · exfalso
        have := hinv 3
        rw [h, h2] at this
        exact absurd this (by decide)
      · exact h
    have h4 : q 4 = 3 := by
      have := hinv 3
      rwa [h3] at this
    funext v
    rcases hall v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.trans (by decide)
    · exact h1.trans (by decide)
    · exact h2.trans (by decide)
    · exact h3.trans (by decide)
    · exact h4.trans (by decide)
    · exact h5.trans (by decide)

/-- Every perfect matching of the six-cycle is one of the two matchings above. -/
theorem perfectMatching_cases (M : hexCycle.Subgraph) (hM : M.IsPerfectMatching) :
    M = matchingOf partnerOne partnerOne_adj partnerOne_inv ∨
      M = matchingOf partnerTwo partnerTwo_adj partnerTwo_inv := by
  have hu : ∀ v, ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w := fun v =>
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v
  choose q hq huq using hu
  have hadj : ∀ v, hexCycle.Adj v (q v) := fun v => M.adj_sub (hq v)
  have hinv : ∀ v, q (q v) = v := fun v => (huq (q v) v (hq v).symm).symm
  have hiff : ∀ v w, M.Adj v w ↔ w = q v := fun v w =>
    ⟨fun h => huq v w h, fun h => h ▸ hq v⟩
  have hverts : M.verts = Set.univ := Set.eq_univ_of_forall hM.2
  rcases partner_cases q hadj hinv with h | h
  · subst h
    exact Or.inl (SimpleGraph.Subgraph.ext hverts
      (funext fun v => funext fun w => propext (hiff v w)))
  · subst h
    exact Or.inr (SimpleGraph.Subgraph.ext hverts
      (funext fun v => funext fun w => propext (hiff v w)))

/-- The six-cycle has exactly two Kekulé structures. -/
theorem kekuleCount_hexCycle : kekuleCount hexCycle = 2 := by
  unfold kekuleCount
  rw [Nat.card_eq_two_iff' (⟨matchingOf partnerOne partnerOne_adj partnerOne_inv,
    matchingOf_perfect _ _ _⟩ : {M : hexCycle.Subgraph // M.IsPerfectMatching})]
  refine ⟨⟨matchingOf partnerTwo partnerTwo_adj partnerTwo_inv, matchingOf_perfect _ _ _⟩,
    ?_, ?_⟩
  · intro h
    have h1 : matchingOf partnerTwo partnerTwo_adj partnerTwo_inv =
        matchingOf partnerOne partnerOne_adj partnerOne_inv := congrArg Subtype.val h
    have hp : (matchingOf partnerTwo partnerTwo_adj partnerTwo_inv).Adj 0 5 :=
      (by decide : (5 : Fin 6) = partnerTwo 0)
    have hq : (matchingOf partnerOne partnerOne_adj partnerOne_inv).Adj 0 5 := h1 ▸ hp
    exact absurd (show (5 : Fin 6) = partnerOne 0 from hq) (by decide)
  · rintro ⟨M, hM⟩ hne
    rcases perfectMatching_cases M hM with h | h
    · exact absurd (Subtype.ext h) hne
    · exact Subtype.ext h

/-! ## Transfer matrices -/

/-- A linear chain of three hexagons (anthracene) has transfer matrix $\mathsf L$ and
$K = (1\ 1)\, \mathsf L \binom{2}{1} = 4$. -/
example : transferProduct (fun i => ((i : ℤ), 0)) 1 = linearTransfer := by decide

example : Matrix.mulVec (transferProduct (fun i => ((i : ℤ), 0)) 1) ![2, 1] 0 +
    Matrix.mulVec (transferProduct (fun i => ((i : ℤ), 0)) 1) ![2, 1] 1 = 4 := by decide

/-- The labels of an angular chain of three hexagons (phenanthrene). -/
def angularChain : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | _ => (1, 1)

/-- An angular chain of three hexagons (phenanthrene) has transfer matrix $\mathsf A$ and
$K = (1\ 1)\, \mathsf A \binom{2}{1} = 5$. -/
example : transferProduct angularChain 1 = angularTransfer := by decide

example : Matrix.mulVec (transferProduct angularChain 1) ![2, 1] 0 +
    Matrix.mulVec (transferProduct angularChain 1) ![2, 1] 1 = 5 := by decide

/-- For two hexagons (naphthalene) the product of transfer matrices is empty: the identity. -/
example (H : ℕ → ℤ × ℤ) : transferProduct H 0 = 1 := rfl

/-! ## Further checks of the shared definitions -/

/-- The Hansen–Zheng matrix of benzene has a $1$ in the hexagon column at every vertex. -/
example (v : benzene.Vertex) :
    clarFriesMatrix benzene v (Sum.inl ⟨(0, 0), Finset.mem_singleton_self _⟩) = 1 := by
  simp [clarFriesMatrix, benzene_mem v]

/-- Every vertex of benzene lies on its hexagon. -/
example : hexagonVertexSet benzene (0, 0) = Set.univ :=
  Set.eq_univ_of_forall fun v => benzene_mem v

/-- The peak–valley matrix records numbers of monotone walks. -/
example (B : BenzenoidSystem) {k : ℕ} (P Q : Fin k → B.Vertex) (i j : Fin k) :
    peakValleyMatrix B P Q i j = (B.monotonePathCount (P i) (Q j) : ℤ) := rfl

example : rayEdge (0, 0) 0 = s((2, 0), (2, 1)) := by decide

/-- The trivial closed walk encloses no hexagon and no vertex. -/
example (B : BenzenoidSystem) (v : B.Vertex) (s : ℤ × ℤ) :
    ¬ Encloses B (SimpleGraph.Walk.nil : B.graph.Walk v v) s := by
  simp [Encloses, Nat.odd_iff]

example (B : BenzenoidSystem) (v : B.Vertex) :
    innerVertices B (SimpleGraph.Walk.nil : B.graph.Walk v v) = ∅ := by
  ext w
  simp [innerVertices, Encloses, Nat.odd_iff]

/-- The number of Kekulé structures of a benzenoid system is that of its graph. -/
example (B : BenzenoidSystem) : Nat.card (KekuleStructure B) = kekuleCount B.graph := rfl

example (B : BenzenoidSystem) (M : KekuleStructure B) : ¬ (resonanceGraph B).Adj M M :=
  (resonanceGraph B).irrefl

/-- Every hexagon of a benzenoid system has all its edges in the whole graph. -/
example (B : BenzenoidSystem) : hexagonsOf B ⊤ = (B.hexagons : Set (ℤ × ℤ)) := by
  ext s
  simp only [hexagonsOf, Set.mem_ofPred_eq, Finset.mem_coe, SimpleGraph.Subgraph.edgeSet_top,
    and_iff_left_iff_imp]
  intro _ e he
  exact he.1

/-- The empty subgraph has the empty Clar cover. -/
example (B : BenzenoidSystem) : Nonempty (ClarCover B ⊥) :=
  ⟨⟨(∅, ⊥), by simp, by simp, le_rfl, by intro v hv; simp at hv, by simp⟩⟩

/-- The constant term of the Clar covering polynomial counts the Clar covers without hexagons. -/
example (B : BenzenoidSystem) (G : B.graph.Subgraph) :
    (clarCoveringPolynomial B G).coeff 0 = Nat.card {C : ClarCover B G // C.1.1.card = 0} := by
  simp only [clarCoveringPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (h (by omega)).elim

/-- The Clar number and the Fries number are at most the number of hexagons. -/
example (B : BenzenoidSystem) : B.clarNumber ≤ B.hexagons.card := by
  apply csSup_le'
  rintro n ⟨S, hS, rfl⟩
  exact Finset.card_le_card hS.1

example (B : BenzenoidSystem) : B.friesNumber ≤ B.hexagons.card := by
  apply csSup_le'
  rintro n ⟨M, -, rfl⟩
  calc Set.ncard {s : ℤ × ℤ | B.IsAlternatingHexagon M s}
      ≤ Set.ncard (B.hexagons : Set (ℤ × ℤ)) :=
        Set.ncard_le_ncard (fun s hs => hs.1) (Finset.finite_toSet _)
    _ = B.hexagons.card := Set.ncard_coe_finset _

example : cutDirections.card = 3 := by decide

example (s d : ℤ × ℤ) : hexStep s d 0 = s := by simp [hexStep]

example (B : BenzenoidSystem) (d s : ℤ × ℤ) (m : ℕ) : cutEdges B d s m ⊆ B.graph.edgeSet :=
  fun _ he => he.1

example (B : BenzenoidSystem) : colourExcess B ∅ = 0 := by simp [colourExcess]

/-- Every vertex lies in the interval between itself and any vertex. -/
example {W : Type*} (G : SimpleGraph W) (a b : W) : a ∈ graphInterval G a b := by
  simp [graphInterval]

/-! ## Leapfrogs and Fries numbers of cubic polyhedra -/

/-- Adjacent leapfrog vertices share their face or their edge. -/
example {V : Type*} (P : CubicPolyhedron V) (a b : LeapfrogVertex P)
    (h : (leapfrogGraph P).Adj a b) : a.1.1 = b.1.1 ∨ a.1.2 = b.1.2 := by
  rw [leapfrogGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with (⟨h1, -⟩ | ⟨h1, -⟩) | (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact Or.inl h1
  · exact Or.inr h1
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

/-- The Fries number of a cubic polyhedron is at most its number of faces. -/
example {V : Type*} (P : CubicPolyhedron V) : P.friesNumber ≤ P.faces.card := by
  apply csSup_le'
  rintro k ⟨M, -, rfl⟩
  calc Set.ncard {f : Finset V | IsAlternatingFace P M f}
      ≤ Set.ncard (P.faces : Set (Finset V)) :=
        Set.ncard_le_ncard (fun f hf => hf.1) (Finset.finite_toSet _)
    _ = P.faces.card := Set.ncard_coe_finset _

end DomainsTest.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels
