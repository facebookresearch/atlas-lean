/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.FinCases

/-!
# Arbitrarily large Snort second-player-winning trees

This module defines the bounded Snort outcome, its second-player-win predicate and the
`n`-firework of a graph, and proves the existence of arbitrarily large trees with that outcome:
fireworks of one fixed tree at two hubs.

Source: Rylo Ashmore, Beth Ann Austin, Alfie M. Davies, Danny Dyer, and
William Kellough, "On Graph Automorphisms Related to SNORT", *INTEGERS* 26
(2026), Article G2 (arXiv:2506.20669), Corollary 2 (Corollary 3.6 in arXiv v1).
-/

namespace MetaMathlibExt

@[expose] public section

variable {V W : Type*}

/-- **Snort positions with a move bound.** Let $G$ be a finite simple graph, let $k$ be a natural
number, and let $A$ and $B$ be finite sets of vertices of $G$, the vertices coloured so far by
the player to move and by the opponent. A legal move colours a vertex $v$ that lies in neither
$A$ nor $B$ and has no neighbour in $B$. With move bound $0$ the player to move loses. With move
bound $k + 1$ the player to move wins at $(A, B)$ exactly when some legal move $v$ leaves a
position $(B, A \cup \{v\})$ that the opponent, now to move with move bound $k$, does not win.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 1 (rules of
Snort). -/
def snortMoverWins [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Finset V → Finset V → Bool
  | 0, _, _ => false
  | k + 1, mine, theirs =>
      decide (∃ v : V, v ∉ mine ∧ v ∉ theirs ∧ (∀ w ∈ theirs, ¬ G.Adj v w) ∧
        snortMoverWins G k theirs (insert v mine) = false)

/-- **Second-player win in Snort.** Let $G$ be a finite simple graph. In Snort on $G$, two
players alternately colour a vertex of $G$ that is not yet coloured, each with their own
colour, and a player may not colour a vertex adjacent to a vertex of the opponent's colour; a
player with no legal move loses. The second player wins Snort on $G$ if, starting from the
position in which no vertex is coloured, the player who moves first has no winning strategy.

Every move colours a new vertex, so the game ends after at most $|V(G)|$ moves and has no
draws; hence this says that the second player has a winning strategy.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 1. -/
def SnortSecondPlayerWins [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  snortMoverWins G (Fintype.card V) ∅ ∅ = false

/-- **Firework of a graph.** For a graph $G$, vertices $u$ and $v$ of $G$ and a natural number $n$,
the $n$-firework of $G$ at $(u, v)$ is the graph obtained from $G$ by adding $2n$ new vertices,
$n$ of which are adjacent only to $u$ and the other $n$ adjacent only to $v$.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 3 (the `n`-firework). -/
def firework (G : SimpleGraph V) (u v : V) (n : ℕ) : SimpleGraph (V ⊕ (Fin n × Bool)) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr (_, false) => a = u
    | Sum.inl a, Sum.inr (_, true) => a = v
    | _, _ => False

private def base : SimpleGraph (Fin 14) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ ([(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(6,7),
    (0,8),(8,9),(9,10),(10,11),(3,12),(3,13)] : List (Fin 14 × Fin 14))
private instance : DecidableRel base.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ _))
private def hub (b : Bool) : Fin 14 := if b then 3 else 0
-- The witness tree: the `m`-firework of `base` at its two hubs `0` and `3`.
local notation "extension " m:max => firework base 0 3 m
private instance (m : ℕ) : DecidableRel (extension m).Adj := by
  rintro (a | ⟨i, _ | _⟩) (c | ⟨j, _ | _⟩) <;> exact inferInstanceAs (Decidable (_ ≠ _ ∧ _))
private def position (m : ℕ) (b : Bool) (A : Finset (Fin 14)) (S : Finset (Fin m)) :
    Finset (Fin 14 ⊕ (Fin m × Bool)) :=
  A.image Sum.inl ∪ S.image (fun i => Sum.inr (i, b))
private theorem losing_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A B : Finset V) :
    snortMoverWins G (k + 1) A B = false ↔
      ∀ v, v ∉ A → v ∉ B → (∀ w ∈ B, ¬ G.Adj v w) →
        snortMoverWins G k B (insert v A) = true := by
  simp [snortMoverWins]
private theorem winning_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A B : Finset V) :
    snortMoverWins G (k + 1) A B = true ↔
      ∃ v, v ∉ A ∧ v ∉ B ∧ (∀ w ∈ B, ¬ G.Adj v w) ∧
        snortMoverWins G k B (insert v A) = false := by
  simp [snortMoverWins]
private theorem colored_card_insert {V : Type*} [DecidableEq V]
    (A B : Finset V) (v : V) (ha : v ∉ A) (hb : v ∉ B) :
    (B ∪ insert v A).card = (A ∪ B).card + 1 := by
  rw [Finset.union_insert, Finset.union_comm B A, Finset.card_insert_of_notMem]
  simp [ha, hb]
private theorem fuel_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) (A B : Finset V)
    (hbound : Fintype.card V ≤ k + (A ∪ B).card) (hkl : k ≤ l) :
    snortMoverWins G l A B = snortMoverWins G k A B := by
  induction k generalizing l A B with
  | zero =>
    have hab : A ∪ B = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by simpa using hbound)
    cases l with
    | zero => rfl
    | succ l =>
      refine (losing_iff G l A B).mpr fun v ha hb _ => ?_
      have hv : v ∈ A ∪ B := hab ▸ Finset.mem_univ v
      simp [ha, hb] at hv
  | succ k ih =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_of_lt hkl)
    refine decide_eq_decide.mpr (exists_congr fun v =>
      and_congr_right fun ha => and_congr_right fun hb => ?_)
    have hc := colored_card_insert A B v ha hb
    rw [ih l B (insert v A) (by omega) (by omega)]
private theorem fuel_stable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A B : Finset V)
    (h : Fintype.card V ≤ k + (A ∪ B).card) :
    snortMoverWins G k A B = snortMoverWins G (k + 1) A B :=
  (fuel_ge G k (k + 1) A B h k.le_succ).symm

private theorem extension_base_adj (m : ℕ) (u v : Fin 14) :
    (extension m).Adj (Sum.inl u) (Sum.inl v) ↔ base.Adj u v := by
  simp only [firework, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq]
  rw [base.adj_comm v u, or_self]
  exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
private theorem legal_base (m : ℕ) (b : Bool) (A B : Finset (Fin 14))
    (S T : Finset (Fin m)) (hv : hub (!b) ∈ B) (v : Fin 14) :
    Sum.inl v ∉ position m b A S ∧ Sum.inl v ∉ position m (!b) B T ∧
      (∀ w ∈ position m (!b) B T, ¬ (extension m).Adj (Sum.inl v) w) ↔
    v ∉ A ∧ v ∉ B ∧ (∀ w ∈ B, ¬ base.Adj v w) := by
  have hne (h : v ∉ B) : v ≠ hub (!b) := fun he => h (he ▸ hv)
  simp only [position, Finset.forall_mem_union, Finset.forall_mem_image, extension_base_adj]
  cases b <;> simp_all [firework, hub]
private theorem legal_leaf (m : ℕ) (b : Bool) (A B : Finset (Fin 14))
    (S T : Finset (Fin m)) (hu : hub b ∈ A) (hv : hub (!b) ∈ B)
    (hd : Disjoint A B) (i : Fin m) (c : Bool) :
    Sum.inr (i, c) ∉ position m b A S ∧ Sum.inr (i, c) ∉ position m (!b) B T ∧
      (∀ w ∈ position m (!b) B T, ¬ (extension m).Adj (Sum.inr (i, c)) w) ↔
    c = b ∧ i ∉ S := by
  have hnot : hub b ∉ B := fun h => (Finset.disjoint_left.mp hd) hu h
  cases b <;> cases c <;> simp_all [position, firework, hub]
private theorem insert_base (m : ℕ) (b : Bool) (A : Finset (Fin 14))
    (S : Finset (Fin m)) (v : Fin 14) :
    insert (Sum.inl v) (position m b A S) = position m b (insert v A) S := by
  simp [position, Finset.insert_union]
private theorem insert_leaf (m : ℕ) (b : Bool) (A : Finset (Fin 14))
    (S : Finset (Fin m)) (i : Fin m) :
    insert (Sum.inr (i, b)) (position m b A S) = position m b A (insert i S) := by
  simp [position, Finset.union_insert]

private theorem paired_extension (m : ℕ) (b : Bool) (k : ℕ)
    (A B : Finset (Fin 14)) (S T : Finset (Fin m))
    (hu : hub b ∈ A) (hv : hub (!b) ∈ B) (hd : Disjoint A B)
    (heq : S.card = T.card)
    (hsize : 2 * m + 14 ≤ k + (A ∪ B).card + S.card + T.card)
    (hbase : snortMoverWins base k A B = false) :
    snortMoverWins (extension m) k (position m b A S) (position m (!b) B T) = false := by
  induction k using Nat.strong_induction_on generalizing b A B S T with
  | ind k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      apply (losing_iff (extension m) k _ _).mpr
      intro x hxa hxb hxadj
      cases x with
      | inl v =>
        obtain ⟨ha, hb, hadj⟩ := (legal_base m b A B S T hv v).mp ⟨hxa, hxb, hxadj⟩
        have hnext := (losing_iff base k A B).mp hbase v ha hb hadj
        cases k with
        | zero => simp [snortMoverWins] at hnext
        | succ k =>
          obtain ⟨y, hyb, hya, hyadj, hlose⟩ := (winning_iff base k B (insert v A)).mp hnext
          rw [insert_base]
          apply (winning_iff (extension m) k _ _).mpr
          have hubA : hub (!(!b)) ∈ insert v A := by simpa using Finset.mem_insert_of_mem hu
          have hy := (legal_base m (!b) B (insert v A) T S hubA y).mpr ⟨hyb, hya, hyadj⟩
          simp only [Bool.not_not] at hy
          refine ⟨Sum.inl y, hy.1, hy.2.1, hy.2.2, ?_⟩
          rw [insert_base]
          apply ih k (by omega) b (insert v A) (insert y B) S T
          · exact Finset.mem_insert_of_mem hu
          · exact Finset.mem_insert_of_mem hv
          · simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
            exact ⟨hya, hb, hd⟩
          · exact heq
          · have hc := colored_card_insert A B v ha hb
            have hc' := colored_card_insert B (insert v A) y hyb hya
            omega
          · exact hlose
      | inr p =>
        obtain ⟨i, c⟩ := p
        obtain ⟨hcb, hi⟩ := (legal_leaf m b A B S T hu hv hd i c).mp ⟨hxa, hxb, hxadj⟩
        subst c
        have hs : S.card < m := by simpa using Finset.card_lt_univ_of_notMem hi
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show T.card < (Finset.univ : Finset (Fin m)).card by simpa [← heq] using hs)
        have hc : (A ∪ B).card ≤ 14 := by
          simpa using Finset.card_le_card (Finset.subset_univ (A ∪ B))
        cases k with
        | zero => omega
        | succ k =>
          rw [insert_leaf]
          apply (winning_iff (extension m) k _ _).mpr
          have hubA : hub (!(!b)) ∈ A := by simpa using hu
          have hy := (legal_leaf m (!b) B A T (insert i S) hv hubA hd.symm j (!b)).mpr ⟨rfl, hj⟩
          simp only [Bool.not_not] at hy
          refine ⟨Sum.inr (j, !b), hy.1, hy.2.1, hy.2.2, ?_⟩
          rw [insert_leaf]
          apply ih k (by omega) b A B (insert i S) (insert j T) hu hv hd
          · simp [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj, heq]
          · rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
            omega
          · rwa [← fuel_ge base k (k + 2) A B (by rw [Fintype.card_fin]; omega) (by omega)]
private def Legal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (v : V) : Prop :=
  v ∉ A ∧ v ∉ B ∧ ∀ w ∈ B, ¬ G.Adj v w
private theorem legal_anti {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B A' B' : Finset V) (ha : A ⊆ A') (hb : B ⊆ B') (v : V)
    (h : Legal G A' B' v) : Legal G A B v :=
  ⟨fun hv => h.1 (ha hv), fun hv => h.2.1 (hb hv), fun w hw => h.2.2 w (hb hw)⟩
private structure ReserveGeometry {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B C R U : Finset V) : Prop where
  disjointCU : Disjoint C U
  disjointCR : Disjoint C R
  disjointRU : Disjoint R U
  legalR : ∀ r ∈ R, Legal G B A r
  legalU : ∀ u ∈ U, Legal G A B u ∧ Legal G B A u
  forbiddenR : ∀ r ∈ R, ¬ Legal G A B r
  coverage : ∀ v, Legal G A B v → v ∈ C ∪ U
  isolated : ∀ u ∈ R ∪ U, ∀ v, (Legal G A B v ∨ Legal G B A v) → ¬ G.Adj u v
private theorem reserve_step {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B C R U : Finset V) (h : ReserveGeometry G A B C R U)
    (v w : V) (hv : Legal G A B v) (hw : Legal G B (insert v A) w) :
    ReserveGeometry G (insert v A) (insert w B)
      ((C.erase v).erase w) ((R.erase v).erase w) ((U.erase v).erase w) := by
  have sub (X : Finset V) : (X.erase v).erase w ⊆ X :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have legal (x : V) (hxw : x ≠ w) (hxv : x ≠ v) (hx : x ∈ R ∪ U) :
      (Legal G A B x → Legal G (insert v A) (insert w B) x) ∧
        (Legal G B A x → Legal G (insert w B) (insert v A) x) := by
    have hxv' := h.isolated x hx v (Or.inl hv)
    have hxw' := h.isolated x hx w
      (Or.inr (legal_anti G B A B (insert v A) (by rfl) (Finset.subset_insert _ _) w hw))
    simp_all [Legal]
  refine ⟨h.disjointCU.mono (sub C) (sub U), h.disjointCR.mono (sub C) (sub R),
    h.disjointRU.mono (sub R) (sub U), ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_erase] at hr
    exact (legal r hr.1 hr.2.1 (Finset.mem_union_left _ hr.2.2)).2 (h.legalR r hr.2.2)
  · intro u hu
    simp only [Finset.mem_erase] at hu
    exact (legal u hu.1 hu.2.1 (Finset.mem_union_right _ hu.2.2)).imp
      (· (h.legalU u hu.2.2).1) (· (h.legalU u hu.2.2).2)
  · intro r hr hlegal
    exact h.forbiddenR r (sub R hr) (legal_anti G A B _ _
      (Finset.subset_insert _ _) (Finset.subset_insert _ _) r hlegal)
  · intro x hx
    have old := h.coverage x
      (legal_anti G A B _ _ (Finset.subset_insert _ _) (Finset.subset_insert _ _) x hx)
    simp_all [Legal]
  · intro x hx y hy
    exact h.isolated x (Finset.union_subset_union (sub R) (sub U) hx) y (hy.imp
      (legal_anti G A B _ _ (Finset.subset_insert _ _) (Finset.subset_insert _ _) y)
      (legal_anti G B A _ _ (Finset.subset_insert _ _) (Finset.subset_insert _ _) y))
private theorem legal_after {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (v w : V) (hw : Legal G B A w) (hne : w ≠ v)
    (hadj : ¬ G.Adj w v) : Legal G B (insert v A) w := by
  simp_all [Legal]
private theorem reservoir_loses {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (A B C R U : Finset V)
    (h : ReserveGeometry G A B C R U) (hcard : C.card + U.card % 2 ≤ R.card) :
    snortMoverWins G (2 * t) A B = false := by
  induction t generalizing A B C R U with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ]
    apply (losing_iff G (2 * t + 1) A B).mpr
    intro v hva hvb hvadj
    have hv : Legal G A B v := ⟨hva, hvb, hvadj⟩
    have reply (w : V) (hw : Legal G B A w) (hwRU : w ∈ R ∪ U) (hne : w ≠ v)
        (hc : ((C.erase v).erase w).card + ((U.erase v).erase w).card % 2 ≤
          ((R.erase v).erase w).card) :
        snortMoverWins G (2 * t + 1) B (insert v A) = true := by
      have hw := legal_after G A B v w hw hne (h.isolated w hwRU v (Or.inl hv))
      exact (winning_iff G (2 * t) B (insert v A)).mpr ⟨w, hw.1, hw.2.1, hw.2.2,
        ih _ _ _ _ _ (reserve_step G A B C R U h v w hv hw) hc⟩
    have replyR (hvR : v ∉ R) (hc : (C.erase v).card + (U.erase v).card % 2 < R.card) :
        snortMoverWins G (2 * t + 1) B (insert v A) = true := by
      obtain ⟨w, hwR⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hc)
      have hwC : w ∉ C := fun hc => Finset.disjoint_left.mp h.disjointCR hc hwR
      have hwU : w ∉ U := Finset.disjoint_left.mp h.disjointRU hwR
      refine reply w (h.legalR w hwR) (Finset.mem_union_left _ hwR) (fun he => hvR (he ▸ hwR)) ?_
      simp only [Finset.erase_right_comm (b := w), Finset.erase_eq_of_notMem hwC,
        Finset.erase_eq_of_notMem hwU, Finset.erase_eq_of_notMem hvR, Finset.card_erase_of_mem hwR]
      omega
    rcases Finset.mem_union.mp (h.coverage v hv) with hvC | hvU
    · have hvU : v ∉ U := Finset.disjoint_left.mp h.disjointCU hvC
      have hC := Finset.card_erase_add_one hvC
      exact replyR (Finset.disjoint_left.mp h.disjointCR hvC)
        (by rw [Finset.erase_eq_of_notMem hvU]; omega)
    · have hvC : v ∉ C := fun hc => Finset.disjoint_left.mp h.disjointCU hc hvU
      have hvR : v ∉ R := fun hr => Finset.disjoint_left.mp h.disjointRU hr hvU
      have he := Finset.card_erase_add_one hvU
      obtain hempty | ⟨w, hw⟩ := (U.erase v).eq_empty_or_nonempty
      · refine replyR hvR ?_
        rw [Finset.erase_eq_of_notMem hvC]
        simp only [hempty, Finset.card_empty] at he ⊢
        omega
      · obtain ⟨hne, hwU⟩ := Finset.mem_erase.mp hw
        have hwC : w ∉ C := fun hc => Finset.disjoint_left.mp h.disjointCU hc hwU
        have hwR : w ∉ R := fun hr => Finset.disjoint_left.mp h.disjointRU hr hwU
        have he' := Finset.card_erase_add_one hw
        refine reply w (h.legalU w hwU).2 (Finset.mem_union_right _ hwU) hne ?_
        simp only [Finset.erase_eq_of_notMem hvC, Finset.erase_eq_of_notMem hwC,
          Finset.erase_eq_of_notMem hvR, Finset.erase_eq_of_notMem hwR]
        omega

private theorem extension_leaf_adj (m : ℕ) (i : Fin m) (b : Bool)
    (x : Fin 14 ⊕ (Fin m × Bool)) :
    (extension m).Adj (Sum.inr (i, b)) x ↔ x = Sum.inl (hub b) := by
  cases x <;> cases b <;> simp [firework, hub, eq_comm]
private theorem legal_leaf_any (m : ℕ) (b : Bool) (A B : Finset (Fin 14 ⊕ (Fin m × Bool)))
    (i : Fin m) :
    Legal (extension m) A B (Sum.inr (i, b)) ↔
      Sum.inr (i, b) ∉ A ∧ Sum.inr (i, b) ∉ B ∧ Sum.inl (hub b) ∉ B := by
  simp [Legal, extension_leaf_adj]
private theorem reserve_from_hubs (m : ℕ) (hm : 15 ≤ m) (b : Bool) (t : ℕ)
    (A B : Finset (Fin 14 ⊕ (Fin m × Bool))) (hd : Disjoint A B)
    (hv : Sum.inl (hub b) ∈ B)
    (hfresh : ∀ i, Sum.inr (i, b) ∉ A ∧ Sum.inr (i, b) ∉ B)
    (hu : Sum.inl (hub (!b)) ∉ A ∧ ¬ Legal (extension m) A B (Sum.inl (hub (!b))) ∧
      ¬ Legal (extension m) B A (Sum.inl (hub (!b)))) :
    snortMoverWins (extension m) (2 * t) A B = false := by
  let C := (Finset.univ.image (Sum.inl : Fin 14 → Fin 14 ⊕ (Fin m × Bool))) \ (A ∪ B)
  let R : Finset (Fin 14 ⊕ (Fin m × Bool)) :=
    Finset.univ.map ((Function.Embedding.sectL (Fin m) b).trans Function.Embedding.inr)
  let U : Finset (Fin 14 ⊕ (Fin m × Bool)) := if Sum.inl (hub (!b)) ∈ B then ∅ else
    (Finset.univ.image (fun i : Fin m => Sum.inr (i, !b))) \ (A ∪ B)
  have memC (x) : x ∈ C ↔ x ∉ A ∧ x ∉ B ∧ ∃ v, x = Sum.inl v := by
    simp [C, and_comm, and_assoc, eq_comm]
  have memR (x) : x ∈ R ↔ ∃ i, x = Sum.inr (i, b) := by simp [R, Finset.mem_map, eq_comm]
  have memU (x) : x ∈ U ↔ Sum.inl (hub (!b)) ∉ B ∧ x ∉ A ∧ x ∉ B ∧
      ∃ i, x = Sum.inr (i, !b) := by
    by_cases h : Sum.inl (hub (!b)) ∈ B <;> simp [U, h, and_comm, and_assoc, eq_comm]
  have hbnot : Sum.inl (hub b) ∉ A := fun h => Finset.disjoint_left.mp hd h hv
  have hgeom : ReserveGeometry (extension m) A B C R U := by
    constructor
    · simp +contextual [Finset.disjoint_left, memC, memU]
    · simp +contextual [Finset.disjoint_left, memC, memR]
    · simp +contextual [Finset.disjoint_left, memR, memU]
    · intro x hx
      obtain ⟨i, rfl⟩ := (memR x).mp hx
      exact (legal_leaf_any m b B A i).mpr ⟨(hfresh i).2, (hfresh i).1, hbnot⟩
    · intro x hx
      obtain ⟨hnB, hxA, hxB, i, rfl⟩ := (memU x).mp hx
      exact ⟨(legal_leaf_any m (!b) A B i).mpr ⟨hxA, hxB, hnB⟩,
        (legal_leaf_any m (!b) B A i).mpr ⟨hxB, hxA, hu.1⟩⟩
    · intro x hx hlegal
      obtain ⟨i, rfl⟩ := (memR x).mp hx
      exact ((legal_leaf_any m b A B i).mp hlegal).2.2 hv
    · intro x hx
      cases x with
      | inl v => exact Finset.mem_union_left _ ((memC _).mpr ⟨hx.1, hx.2.1, v, rfl⟩)
      | inr p =>
        obtain ⟨i, c⟩ := p
        by_cases hcb : c = b
        · subst c
          exact False.elim (((legal_leaf_any m b A B i).mp hx).2.2 hv)
        · have hc : c = !b := by cases b <;> cases c <;> simp_all
          subst c
          have hnB := ((legal_leaf_any m (!b) A B i).mp hx).2.2
          exact Finset.mem_union_right _ ((memU _).mpr ⟨hnB, hx.1, hx.2.1, i, rfl⟩)
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, rfl⟩ := (memR x).mp hx
        rw [extension_leaf_adj]
        rintro rfl
        exact hy.elim (·.2.1 hv) (·.1 hv)
      · obtain ⟨_, _, _, i, rfl⟩ := (memU x).mp hx
        rw [extension_leaf_adj]
        rintro rfl
        exact hy.elim hu.2.1 hu.2.2
  have hC : C.card ≤ 14 := by
    calc
      C.card ≤ (Finset.univ.image (Sum.inl : Fin 14 → Fin 14 ⊕ (Fin m × Bool))).card :=
        Finset.card_le_card Finset.sdiff_subset
      _ = 14 := by simp [Finset.card_image_of_injective _ Sum.inl_injective]
  have hR : R.card = m := by simp [R]
  apply reservoir_loses (extension m) t A B C R U hgeom
  omega
private theorem paired_outcome (m : ℕ) (b : Bool) (k : ℕ)
    (A B : Finset (Fin 14)) (S T : Finset (Fin m))
    (hu : hub b ∈ A) (hv : hub (!b) ∈ B) (hd : Disjoint A B)
    (heq : S.card = T.card)
    (hsize : 2 * m + 14 ≤ k + (A ∪ B).card + S.card + T.card) :
    snortMoverWins (extension m) k (position m b A S) (position m (!b) B T) =
      snortMoverWins base k A B := by
  cases hbase : snortMoverWins base k A B with
  | false => exact paired_extension m b k A B S T hu hv hd heq hsize hbase
  | true =>
    cases k with
    | zero => simp [snortMoverWins] at hbase
    | succ k =>
      obtain ⟨v, ha, hb, hadj, hlose⟩ := (winning_iff base k A B).mp hbase
      have hlegal := (legal_base m b A B S T hv v).mpr ⟨ha, hb, hadj⟩
      apply (winning_iff (extension m) k _ _).mpr
      refine ⟨Sum.inl v, hlegal.1, hlegal.2.1, hlegal.2.2, ?_⟩
      rw [insert_base]
      have hubA : hub (!(!b)) ∈ insert v A := by simpa using Finset.mem_insert_of_mem hu
      simpa only [Bool.not_not] using paired_extension m (!b) k B (insert v A) T S hv hubA
        (by simp [Finset.disjoint_insert_right, hb, hd.symm]) heq.symm
        (by have hc := colored_card_insert A B v ha hb; omega) hlose
private theorem base_pair (b : Bool) :
    snortMoverWins base 12 {hub b} {hub (!b)} = false := by
  cases b <;> decide +kernel
@[simp] private theorem hubs_ne (b : Bool) : hub b ≠ hub (!b) := by cases b <;> decide
@[simp] private theorem hubs_ne_reverse (b : Bool) : hub (!b) ≠ hub b := (hubs_ne b).symm
private theorem extension_pair (m : ℕ) (b : Bool) :
    snortMoverWins (extension m) (2 * m + 12) {Sum.inl (hub b)} {Sum.inl (hub (!b))} = false := by
  have hbase : snortMoverWins base (2 * m + 12) {hub b} {hub (!b)} = false := by
    rw [fuel_ge base 12 (2 * m + 12) {hub b} {hub (!b)} (by simp) (by omega)]
    exact base_pair b
  simpa [position] using paired_extension m b (2 * m + 12) {hub b} {hub (!b)} ∅ ∅
    (by simp) (by simp) (by simp) (by simp)
    (by simp) hbase

private theorem after_other_hub (m : ℕ) (hm : 15 ≤ m) (b : Bool)
    (x : Fin 14 ⊕ (Fin m × Bool))
    (hreply : Legal (extension m) ∅ {x} (Sum.inl (hub b)))
    (hne : x ≠ Sum.inl (hub (!b))) :
    snortMoverWins (extension m) (2 * m + 11) {Sum.inl (hub b)}
      (insert (Sum.inl (hub (!b))) {x}) = true := by
  have hxv : x ≠ Sum.inl (hub b) := by
    intro he
    exact hreply.2.1 (by simp [he])
  have hxadj : ¬ (extension m).Adj x (Sum.inl (hub b)) :=
    fun h => hreply.2.2 x (by simp) h.symm
  cases x with
  | inl a =>
    have ha : a ≠ hub (!b) := by simpa only [ne_eq, Sum.inl.injEq] using hne
    have ha' : a ≠ hub b := by simpa only [ne_eq, Sum.inl.injEq] using hxv
    have hadj : ¬ base.Adj a (hub b) := fun h => hxadj ((extension_base_adj m _ _).mpr h)
    have hbase : snortMoverWins base 11 {hub b} (insert a {hub (!b)}) = true := by
      have hpair := base_pair (!b)
      simp only [Bool.not_not] at hpair
      exact (losing_iff base 11 _ _).mp hpair a (by simp [ha]) (by simp [ha'])
        (by simpa using hadj)
    have hbound : 14 ≤ 11 + ({hub b} ∪ insert a {hub (!b)} : Finset (Fin 14)).card := by
      simp [ha, ha', Finset.union_insert]
    have hbase' : snortMoverWins base (2 * m + 11) {hub b} (insert a {hub (!b)}) = true := by
      rw [fuel_ge base 11 (2 * m + 11) _ _ (by simpa using hbound) (by omega)]
      exact hbase
    have hout := paired_outcome m b (2 * m + 11) {hub b} (insert a {hub (!b)}) ∅ ∅
      (by simp) (by simp) (by simp [ha'.symm])
      (by simp) (by simp only [Finset.card_empty, Nat.add_zero]; omega)
    simpa [position, Finset.pair_comm] using hout.trans hbase'
  | inr p =>
    obtain ⟨i, c⟩ := p
    have hc : c = !b := by cases b <;> cases c <;> simp_all [extension_leaf_adj, hub]
    subst c
    let j : Fin m := ⟨0, by omega⟩
    apply (winning_iff (extension m) (2 * m + 10) _ _).mpr
    have hlegal : Legal (extension m) {Sum.inl (hub b)}
        (insert (Sum.inl (hub (!b))) {Sum.inr (i, !b)}) (Sum.inr (j, b)) := by
      rw [legal_leaf_any]
      simp
    refine ⟨Sum.inr (j, b), hlegal.1, hlegal.2.1, hlegal.2.2, ?_⟩
    have hbase : snortMoverWins base (2 * m + 10) {hub (!b)} {hub b} = false := by
      rw [fuel_ge base 12 (2 * m + 10) _ _ (by simp) (by omega)]
      simpa using base_pair (!b)
    have hout := paired_extension m (!b) (2 * m + 10) {hub (!b)} {hub b} {i} {j}
      (by simp) (by simp) (by simp)
      (by simp) (by simp) hbase
    simpa [position, Finset.pair_comm] using hout

private theorem fresh_chosen_leaves (m : ℕ) (b : Bool)
    (x y : Fin 14 ⊕ (Fin m × Bool))
    (hx : Legal (extension m) ∅ {x} (Sum.inl (hub b)))
    (hy : Legal (extension m) {x} {Sum.inl (hub b)} y) :
    ∀ i : Fin m, Sum.inr (i, b) ∉ (insert y {x} : Finset (Fin 14 ⊕ (Fin m × Bool))) := by
  intro i
  have hix : Sum.inr (i, b) ≠ x := by
    intro he
    exact hx.2.2 x (by simp) (he ▸ ((extension_leaf_adj m i b _).mpr rfl).symm)
  have hiy : Sum.inr (i, b) ≠ y := by
    intro he
    exact hy.2.2 (Sum.inl (hub b)) (by simp) (he ▸ (extension_leaf_adj m i b _).mpr rfl)
  simpa using And.intro hiy hix
private theorem loses_after_reply (m : ℕ) (hm : 15 ≤ m) (b : Bool)
    (x : Fin 14 ⊕ (Fin m × Bool))
    (hx : Legal (extension m) ∅ {x} (Sum.inl (hub b))) :
    snortMoverWins (extension m) (2 * m + 12) {x} {Sum.inl (hub b)} = false := by
  by_cases hxu : x = Sum.inl (hub (!b))
  · subst x
    simpa using extension_pair m (!b)
  · apply (losing_iff (extension m) (2 * m + 11) _ _).mpr
    intro y hya hyb hyadj
    have hy : Legal (extension m) {x} {Sum.inl (hub b)} y := ⟨hya, hyb, hyadj⟩
    by_cases hyu : y = Sum.inl (hub (!b))
    · subst y
      exact after_other_hub m hm b x hx hxu
    · have hxv : x ≠ Sum.inl (hub b) := by
        intro he
        exact hx.2.1 (by simp [he])
      have hnotA : Sum.inl (hub (!b)) ∉ (insert y {x} : Finset (Fin 14 ⊕ (Fin m × Bool))) := by
        simp [Ne.symm hyu, Ne.symm hxu]
      have reply (z) (hz : Legal (extension m) {Sum.inl (hub b)} (insert y {x}) z)
          (hzb : ∀ i, Sum.inr (i, b) ≠ z)
          (hl : ¬ Legal (extension m) (insert y {x}) (insert z {Sum.inl (hub b)})
            (Sum.inl (hub (!b))))
          (hr : ¬ Legal (extension m) (insert z {Sum.inl (hub b)}) (insert y {x})
            (Sum.inl (hub (!b)))) :
          snortMoverWins (extension m) (2 * m + 11) {Sum.inl (hub b)} (insert y {x}) = true := by
        refine (winning_iff (extension m) (2 * m + 10) _ _).mpr ⟨z, hz.1, hz.2.1, hz.2.2, ?_⟩
        rw [show 2 * m + 10 = 2 * (m + 5) by omega]
        exact reserve_from_hubs m hm b (m + 5) _ _ (Finset.disjoint_insert_right.mpr
          ⟨hz.2.1, by simpa [hxv.symm, eq_comm] using hyb⟩) (by simp)
          (fun i => ⟨fresh_chosen_leaves m b x y hx hy i, by simp [hzb i]⟩) ⟨hnotA, hl, hr⟩
      by_cases hlegal : Legal (extension m) {Sum.inl (hub b)} (insert y {x}) (Sum.inl (hub (!b)))
      · exact reply _ hlegal (by simp) (·.2.1 (by simp)) (·.1 (by simp))
      · obtain ⟨w, hwP, hwA⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (insert y {x} : Finset (Fin 14 ⊕ (Fin m × Bool))).card < (Finset.univ.map
            ((Function.Embedding.sectL (Fin m) (!b)).trans Function.Embedding.inr)).card by
            have := Finset.card_insert_le y {x}
            simp only [Finset.card_singleton, Finset.card_map, Finset.card_univ,
              Fintype.card_fin] at this ⊢
            omega)
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hwP
        exact reply (Sum.inr (i, !b)) ((legal_leaf_any m (!b) _ _ i).mpr ⟨by simp, hwA, hnotA⟩)
          (by simp) (·.2.2 _ (Finset.mem_insert_self _ _)
            ((extension_leaf_adj m i (!b) _).mpr rfl).symm)
          (hlegal <| legal_anti (extension m) _ _ _ _ (Finset.subset_insert _ _) (by rfl) _ ·)
private theorem hub_reply (m : ℕ) (x : Fin 14 ⊕ (Fin m × Bool)) :
    ∃ b, Legal (extension m) ∅ {x} (Sum.inl (hub b)) := by
  cases x with
  | inl a =>
    have h : ∀ a : Fin 14, ∃ b, hub b ≠ a ∧ ¬ base.Adj (hub b) a := by decide +kernel
    obtain ⟨b, hne, hadj⟩ := h a
    exact ⟨b, by simpa [Legal, extension_base_adj] using And.intro hne hadj⟩
  | inr p =>
    obtain ⟨i, c⟩ := p
    refine ⟨!c, ?_⟩
    cases c <;> simp [Legal, firework, hub]
private theorem extension_second (m : ℕ) (hm : 15 ≤ m) : SnortSecondPlayerWins (extension m) := by
  unfold SnortSecondPlayerWins
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  rw [Nat.mul_comm m 2, Nat.add_comm 14 (2 * m)]
  apply (losing_iff (extension m) (2 * m + 13) _ _).mpr
  intro x _ _ _
  obtain ⟨b, hb⟩ := hub_reply m x
  apply (winning_iff (extension m) (2 * m + 12) _ _).mpr
  exact ⟨Sum.inl (hub b), hb.1, hb.2.1, hb.2.2, loses_after_reply m hm b x hb⟩

private theorem base_tree : base.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, ?_⟩
    have parent : ∀ v : Fin 14, v = 0 ∨ ∃ u < v, base.Adj u v := by decide +kernel
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      obtain rfl | ⟨u, huv, hadj⟩ := parent v
      · exact SimpleGraph.Reachable.refl 0
      · exact (ih u huv).trans hadj.reachable
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    decide +kernel

private theorem extension_tree (m : ℕ) : (extension m).IsTree := by
  have hconn : (extension m).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, ?_⟩
    let f : base →g extension m := ⟨Sum.inl, fun {u v} h => (extension_base_adj m u v).mpr h⟩
    intro x
    cases x with
    | inl a => exact (base_tree.connected 0 a).map f
    | inr p =>
      have h : (extension m).Adj (Sum.inr p) (Sum.inl (hub p.2)) :=
        (extension_leaf_adj m p.1 p.2 _).mpr rfl
      exact ((base_tree.connected 0 (hub p.2)).map f).trans h.symm.reachable
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  -- Connectivity gives the lower bound, so it suffices to cover the edges.
  let E := base.edgeFinset.image (Sym2.map (Sum.inl : Fin 14 → Fin 14 ⊕ (Fin m × Bool)))
  let L := (Finset.univ : Finset (Fin m × Bool)).image (fun p => s(Sum.inl (hub p.2), Sum.inr p))
  have hsub : (extension m).edgeFinset ⊆ E ∪ L := by
    have leaf (p : Fin m × Bool) (x) (h : (extension m).Adj (Sum.inr p) x) :
        s(x, Sum.inr p) ∈ E ∪ L := by
      rw [(extension_leaf_adj m p.1 p.2 x).mp h]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    intro e
    refine Sym2.inductionOn e fun x y he => ?_
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rcases x with a | p
    · rcases y with b | p
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr ((extension_base_adj m a b).mp he), rfl⟩)
      · exact leaf p _ he.symm
    · rw [Sym2.eq_swap]
      exact leaf p _ he
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  calc
    _ ≤ E.card + L.card + 1 :=
      Nat.add_le_add_right ((Finset.card_le_card hsub).trans (Finset.card_union_le E L)) 1
    _ ≤ base.edgeFinset.card + (Finset.univ : Finset (Fin m × Bool)).card + 1 :=
      Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
    _ = _ := by rw [Finset.card_univ, add_right_comm, base_tree.card_edgeFinset, Fintype.card_sum]

private theorem snort_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (k : ℕ) (A B : Finset V) :
    snortMoverWins H k (A.image e) (B.image e) = snortMoverWins G k A B := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih =>
    refine decide_eq_decide.mpr (e.surjective.exists.trans (exists_congr fun u => ?_))
    rw [← Finset.image_insert, ih]
    simp [e.injective.eq_iff, e.map_adj_iff]

/-- **Arbitrarily large trees on which the second player wins Snort.** For every natural number
$N$ there is a tree $T$ on $n \ge N$ vertices such that the second player wins Snort on $T$.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Corollary 2. -/
public theorem exists_large_tree_snortSecondPlayerWins (N : ℕ) :
    ∃ n ≥ N, ∃ T : SimpleGraph (Fin n), ∃ _ : DecidableRel T.Adj,
      T.IsTree ∧ SnortSecondPlayerWins T
    := by
  classical
  let m := N + 15
  let n := 2 * m + 14
  have hc : Fintype.card (Fin 14 ⊕ (Fin m × Bool)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    dsimp [n]
    omega
  let T := (extension m).overFin hc
  let e := (extension m).overFinIso hc
  refine ⟨n, by dsimp [n, m]; omega, T, inferInstance, e.isTree_iff.mp (extension_tree m), ?_⟩
  have hg : snortMoverWins (extension m) n ∅ ∅ = false := by
    simpa only [SnortSecondPlayerWins, hc] using extension_second m (by dsimp [m]; omega)
  have h := snort_iso (extension m) T e n ∅ ∅
  simpa only [SnortSecondPlayerWins, Fintype.card_fin, Finset.image_empty] using h.trans hg

end

end MetaMathlibExt
