/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PathGraphCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumLinearArrangement
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Fin

/-!
# SAT reduces to PATH GRAPH COMPLETION

This module proves `satDec_polyManyOneRed_pathGraphCompletion`: SAT has a polynomial-time many-one
reduction to PATH GRAPH COMPLETION, the question whether at most `K` edges can be added to a graph
so that it becomes the intersection graph of a family of paths in an undirected tree.

## References

- [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (problem GT36, p. 199)][garey1979computers] (not read; unverified): cited for
  the NP-completeness of PATH GRAPH COMPLETION, credited there to F. Gavril (1977b, private
  communication), by transformation from INTERVAL GRAPH COMPLETION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion

open Finset
open SimpleGraph (pathGraph Walk mem_of_path_of_connected_induce)
open DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)

private abbrev Edges := List (ℕ × ℕ)

/-! ### Paths in trees -/

-- If four connected vertex sets of a tree meet in cyclic order, then two opposite ones meet.
private theorem opposite_meet {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) {A B C D : Set W}
    (hA : (T.induce A).Connected) (hB : (T.induce B).Connected) (hC : (T.induce C).Connected)
    (hD : (T.induce D).Connected) (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty)
    (hCD : (C ∩ D).Nonempty) (hDA : (D ∩ A).Nonempty) :
    (A ∩ C).Nonempty ∨ (B ∩ D).Nonempty := by
  classical
  obtain ⟨a, ha, ha'⟩ := hAB
  obtain ⟨c, hc, hc'⟩ := hBC
  obtain ⟨z, hz, hz'⟩ := hCD
  obtain ⟨y, hy, hy'⟩ := hDA
  by_cases hcA : c ∈ A
  · exact .inl ⟨c, hcA, hc'⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a c
  obtain ⟨p₁, h₁⟩ := hT.connected.exists_isPath a y
  obtain ⟨p₂, h₂⟩ := hT.connected.exists_isPath y z
  obtain ⟨p₃, h₃⟩ := hT.connected.exists_isPath z c
  obtain ⟨d, hd, hin, hout⟩ := p.exists_boundary_dart A ha hcA
  have hdB := mem_of_path_of_connected_induce hT.isAcyclic hB ha' hc hp
    (p.dart_fst_mem_support_of_mem_darts hd)
  -- The path from `a` to `c` is unique, so it leaves `A` along an edge of the detour.
  have he : d.edge ∈ (p₁.append (p₂.append p₃)).edges := by
    have h : p = (p₁.append (p₂.append p₃)).bypass := congrArg Subtype.val
      ((hT.isAcyclic.subsingleton_path a c).elim ⟨p, hp⟩ ⟨_, Walk.bypass_isPath _⟩)
    exact Walk.edges_bypass_subset_edges _ (h ▸ Walk.edge_mem_edges_of_mem_darts hd)
  rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at he
  rcases he with he | he | he
  · exact (hout (mem_of_path_of_connected_induce hT.isAcyclic hA ha hy' h₁
      (p₁.snd_mem_support_of_mem_edges he))).elim
  · exact .inr ⟨_, hdB, mem_of_path_of_connected_induce hT.isAcyclic hD hy hz' h₂
      (p₂.fst_mem_support_of_mem_edges he)⟩
  · exact .inl ⟨_, hin, mem_of_path_of_connected_induce hT.isAcyclic hC hz hc' h₃
      (p₃.fst_mem_support_of_mem_edges he)⟩

-- An interval of a path graph is the vertex set of a path.
private theorem exists_segment {n : ℕ} (k : ℕ) : ∀ a b : Fin n, a.val + k = b.val →
    ∃ p : (pathGraph n).Walk a b, p.IsPath ∧ p.support.toFinset = Icc a b := by
  induction k with
  | zero =>
    intro a b h
    obtain rfl : a = b := Fin.ext h
    exact ⟨.nil, .nil, by simp⟩
  | succ k ih =>
    intro a b h
    let c : Fin n := ⟨a + 1, by omega⟩
    obtain ⟨p, hp, hs⟩ := ih c b (by simp only [c]; omega)
    have ha : a ∉ p.support := by
      rw [← List.mem_toFinset, hs, mem_Icc, Fin.le_def]
      simp only [c]
      omega
    refine ⟨.cons (SimpleGraph.pathGraph_adj.mpr (.inl rfl)) p, hp.cons ha, ?_⟩
    ext z
    simp only [Walk.support_cons, List.toFinset_cons, hs, mem_insert, mem_Icc, Fin.le_def,
      Fin.ext_iff, c]
    omega

/-! ### Completing two cliques -/

section Completion

variable {N n : ℕ} {Q : Type*}

-- The pairs that `H` joins across the two sides of `e`.
private def cross (e : Fin N ⊕ Q ≃ Fin n) (H : SimpleGraph (Fin n)) : Set (Fin N × Q) :=
  {x | H.Adj (e (.inl x.1)) (e (.inr x.2))}

-- Both sides of `e` are cliques.
private def Cliques (e : Fin N ⊕ Q ≃ Fin n) (G : SimpleGraph (Fin n)) : Prop :=
  (∀ p p', p ≠ p' → G.Adj (e (.inl p)) (e (.inl p'))) ∧
    ∀ q q', q ≠ q' → G.Adj (e (.inr q)) (e (.inr q'))

-- The smallest relation containing `R` whose sections `{p | (p, q) ∈ R}` are initial segments of
-- the order `σ`.
private def fill (σ : Equiv.Perm (Fin N)) (R : Set (Fin N × Q)) : Set (Fin N × Q) :=
  {x | ∃ p, σ x.1 ≤ σ p ∧ (p, x.2) ∈ R}

-- The added edges all run between the two sides.
private theorem added_card [Finite Q] {e : Fin N ⊕ Q ≃ Fin n} {G H : SimpleGraph (Fin n)}
    (hG : Cliques e G) (h : G ≤ H) :
    (H.edgeSet \ G.edgeSet).ncard + (cross e G).ncard = (cross e H).ncard := by
  let f (x : Fin N × Q) : Sym2 (Fin n) := s(e (.inl x.1), e (.inr x.2))
  have hf : Function.Injective f := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ heq
    simpa [f] using heq
  have himg : H.edgeSet \ G.edgeSet = f '' (cross e H \ cross e G) := by
    ext z
    induction z using Sym2.ind with | _ x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    constructor
    · rintro ⟨hH, hn⟩
      rcases x with p | q <;> rcases y with p' | q'
      · exact (hn (hG.1 p p' fun he => hH.ne (by rw [he]))).elim
      · exact ⟨(p, q'), ⟨hH, hn⟩, rfl⟩
      · exact ⟨(p', q), ⟨hH.symm, fun h => hn h.symm⟩, Sym2.eq_swap⟩
      · exact (hn (hG.2 q q' fun he => hH.ne (by rw [he]))).elim
    · rintro ⟨x, hx, heq⟩
      rw [← heq]
      exact hx
  rw [himg, Set.ncard_image_of_injective _ hf]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun _ hx => h hx)

-- Neighborhoods that are nested in pairs are nested along a common order.
private theorem exists_order [Finite Q] {R : Set (Fin N × Q)}
    (h : ∀ p p' q q', (p, q) ∈ R → (p', q') ∈ R → (p, q') ∈ R ∨ (p', q) ∈ R) :
    ∃ σ : Equiv.Perm (Fin N), fill σ R ⊆ R := by
  let r (p : Fin N) := {q | (p, q) ∈ R}.ncard
  refine ⟨(Tuple.sortDesc r).symm, ?_⟩
  rintro ⟨p, q⟩ ⟨p', hle, hq⟩
  by_contra hn
  have hr : r p' ≤ r p := by simpa using Tuple.antitone_sortDesc r hle
  refine hr.not_gt (Set.ncard_lt_ncard ?_ (Set.toFinite _))
  exact (Set.ssubset_iff_of_subset fun q' hq' => (h p p' q' q hq' hq).resolve_left hn).mpr
    ⟨q, hq, hn⟩

-- Completing two cliques to an undirected path graph amounts to filling in the pairs between them
-- along an order of the first side.
private theorem completion_iff [Finite Q] {e : Fin N ⊕ Q ≃ Fin n} {G : SimpleGraph (Fin n)}
    (hG : Cliques e G) (K : ℕ) :
    (∃ H, G ≤ H ∧ (H.edgeSet \ G.edgeSet).ncard ≤ K ∧ IsUndirectedPathGraph H) ↔
      ∃ σ, (fill σ (cross e G)).ncard ≤ K + (cross e G).ncard := by
  classical
  constructor
  · rintro ⟨H, hGH, hK, m, T, hT, P, hP, hadj⟩
    have conn (v : Fin n) : (T.induce (P v : Set (Fin m))).Connected := by
      obtain ⟨a, b, p, -, hp⟩ := hP v
      rw [← hp, List.coe_toFinset]
      exact p.connected_induce_support
    have meet {u v : Fin n} (h : H.Adj u v) : ((P u : Set (Fin m)) ∩ P v).Nonempty := by
      simpa [← Finset.coe_inter] using (hadj u v h.ne).mp h
    have join {u v : Fin n} (hne : u ≠ v) (h : ((P u : Set (Fin m)) ∩ P v).Nonempty) :
        H.Adj u v := (hadj u v hne).mpr (by simpa [← Finset.coe_inter] using h)
    obtain ⟨σ, hσ⟩ := exists_order (R := cross e H) fun p p' q q' hq hq' => by
      by_cases hp : p = p'
      · exact .inl (hp ▸ hq')
      by_cases hqq : q = q'
      · exact .inl (hqq ▸ hq)
      exact (opposite_meet hT (conn _) (conn _) (conn _) (conn _) (meet hq)
        (meet (hGH (hG.2 q q' hqq))) (meet hq'.symm) (meet (hGH (hG.1 p' p (Ne.symm hp))))).imp
        (join (by simp)) fun h => (join (by simp) h).symm
    refine ⟨σ, ?_⟩
    have hsub : fill σ (cross e G) ⊆ cross e H :=
      fun x ⟨p, hp, hx⟩ => hσ ⟨p, hp, hGH hx⟩
    have := added_card hG hGH
    have := Set.ncard_le_ncard hsub
    omega
  · rintro ⟨σ, hσ⟩
    let t (q : Q) : Fin (N + 1) :=
      (univ.filter fun p => (p, q) ∈ cross e G).sup fun p => (σ p).succ
    let I : Fin N ⊕ Q → Finset (Fin (N + 1)) :=
      Sum.elim (fun p => Icc (σ p).succ (Fin.last N)) fun q => Icc 0 (t q)
    let H : SimpleGraph (Fin n) :=
      SimpleGraph.fromRel fun x y => (I (e.symm x) ∩ I (e.symm y)).Nonempty
    have hadj (x y : Fin n) : H.Adj x y ↔ x ≠ y ∧ (I (e.symm x) ∩ I (e.symm y)).Nonempty := by
      rw [SimpleGraph.fromRel_adj, inter_comm (I (e.symm y)), or_self]
    have hcross : cross e H = fill σ (cross e G) := by
      ext ⟨p, q⟩
      have h : (Icc (σ p).succ (Fin.last N) ∩ Icc 0 (t q)).Nonempty ↔ (σ p).succ ≤ t q := by
        constructor
        · rintro ⟨z, hz⟩
          simp only [mem_inter, mem_Icc] at hz
          exact hz.1.1.trans hz.2.2
        · exact fun h => ⟨t q, by simp [h, Fin.le_last]⟩
      change H.Adj _ _ ↔ _
      rw [hadj]
      simp only [Equiv.symm_apply_apply, I, Sum.elim_inl, Sum.elim_inr, h]
      rw [Finset.le_sup_iff (Fin.succ_pos _)]
      simp [fill, and_comm]
    have hGH : G ≤ H := by
      intro x y h
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      have mem {p q} (h : (p, q) ∈ cross e G) : (p, q) ∈ cross e H :=
        hcross ▸ ⟨p, le_rfl, h⟩
      rcases x with p | q <;> rcases y with p' | q'
      · refine (hadj _ _).mpr ⟨h.ne, Fin.last N, ?_⟩
        simp [I, Fin.le_last]
      · exact mem h
      · exact (mem h.symm).symm
      · refine (hadj _ _).mpr ⟨h.ne, 0, ?_⟩
        simp [I]
    refine ⟨H, hGH, ?_, N + 1, pathGraph (N + 1), SimpleGraph.isTree_pathGraph_add_one N,
      fun x => I (e.symm x), fun x => ?_, fun x y hne => by rw [hadj, and_iff_right hne]⟩
    · have := added_card hG hGH
      rw [hcross] at this
      omega
    · have seg (a b : Fin (N + 1)) (hab : a ≤ b) := exists_segment (b.val - a.val) a b (by
        rw [Fin.le_def] at hab
        omega)
      dsimp only
      rcases e.symm x with p | q
      · exact ⟨_, _, seg _ _ (Fin.le_last _)⟩
      · exact ⟨_, _, seg _ _ (Fin.zero_le _)⟩

end Completion

/-! ### Arrangements -/

-- The position of the label `v` under `σ`; zero for labels out of range.
private def pos {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : ℕ) : ℕ :=
  if h : v < N then σ ⟨v, h⟩ else 0

private theorem pos_val {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : Fin N) : pos σ v = σ v :=
  dite_eq_left v.isLt

private theorem pos_injOn {N : ℕ} (σ : Equiv.Perm (Fin N)) : Set.InjOn (pos σ) {v | v < N} := by
  intro u hu v hv h
  rw [pos_val σ ⟨u, hu⟩, pos_val σ ⟨v, hv⟩, Fin.val_inj, σ.injective.eq_iff] at h
  exact congrArg Fin.val h

private def cost (E : Edges) (p : ℕ → ℕ) : ℕ := (E.map fun e => Nat.dist (p e.1) (p e.2)).sum

private theorem add_gap_le {N : ℕ} {f : Fin N → ℕ} (hf : StrictMono f) (k : ℕ) :
    ∀ a b : Fin N, a.val + k = b.val → f a + k ≤ f b := by
  induction k with
  | zero =>
    intro a b h
    exact (congrArg f (Fin.ext h)).le
  | succ k ih =>
    intro a b h
    have h₁ := ih a ⟨a + k, by omega⟩ rfl
    have h₂ : f ⟨a + k, by omega⟩ < f b := hf (Fin.lt_def.mpr (by simp only; omega))
    omega

-- Replace the positions `p` of the labels in `S` by their ranks, which are no further apart. The
-- labels are renamed by `g`, and the new labels it does not use go last.
private theorem exists_arrangement {N : ℕ} {S : Set ℕ} {g p : ℕ → ℕ} (hg : Set.InjOn g S)
    (hN : ∀ v ∈ S, g v < N) (hp : Set.InjOn p S) :
    ∃ σ : Equiv.Perm (Fin N), ∀ u ∈ S, ∀ v ∈ S,
      Nat.dist (pos σ (g u)) (pos σ (g v)) ≤ Nat.dist (p u) (p v) := by
  classical
  have hS : S.Finite := Set.Finite.of_finite_image
    ((Set.finite_Iio N).subset (by rintro _ ⟨v, hv, rfl⟩; exact hN v hv)) hg
  obtain ⟨M, hM⟩ := (hS.image p).bddAbove
  let h (i : Fin N) : ℕ :=
    if i.val ∈ g '' S then p (Function.invFunOn g S i) else M + 1 + i
  have hval (v : ℕ) (hv : v ∈ S) : h ⟨g v, hN v hv⟩ = p v := by
    simp only [h]
    rw [ite_eq_left ⟨v, hv, rfl⟩, hg.leftInvOn_invFunOn hv]
  have hinj : Function.Injective h := by
    intro i j hij
    have old {i : Fin N} (hi : i.val ∈ g '' S) : h i = p (Function.invFunOn g S i) ∧ h i ≤ M :=
      ⟨ite_eq_left hi, (ite_eq_left hi).trans_le (hM ⟨_, Function.invFunOn_mem hi, rfl⟩)⟩
    have new {i : Fin N} (hi : i.val ∉ g '' S) : h i = M + 1 + i := ite_eq_right hi
    by_cases hi : i.val ∈ g '' S <;> by_cases hj : j.val ∈ g '' S
    · rw [(old hi).1, (old hj).1] at hij
      have h := hp (Function.invFunOn_mem hi) (Function.invFunOn_mem hj) hij
      exact Fin.ext (by rw [← Function.invFunOn_eq hi, h, Function.invFunOn_eq hj])
    · have := (old hi).2
      have := new hj
      omega
    · have := (old hj).2
      have := new hi
      omega
    · rw [new hi, new hj] at hij
      exact Fin.ext (by omega)
  let s := Tuple.sort h
  have hs : StrictMono (h ∘ s) :=
    (Tuple.monotone_sort h).strictMono_of_injective (hinj.comp s.injective)
  have gap (i j : Fin N) (hij : s.symm i ≤ s.symm j) :
      h i + ((s.symm j).val - (s.symm i).val) ≤ h j := by
    simpa using add_gap_le hs _ (s.symm i) (s.symm j) (by rw [Fin.le_def] at hij; omega)
  refine ⟨s.symm, fun u hu v hv => ?_⟩
  have e₁ := hval u hu
  have e₂ := hval v hv
  rw [pos_val s.symm ⟨g u, hN u hu⟩, pos_val s.symm ⟨g v, hN v hv⟩]
  unfold Nat.dist
  rcases le_total (s.symm ⟨g u, hN u hu⟩) (s.symm ⟨g v, hN v hv⟩) with hle | hle
  · have := gap _ _ hle
    rw [Fin.le_def] at hle
    omega
  · have := gap _ _ hle
    rw [Fin.le_def] at hle
    omega

/-! ### Counting -/

private def Joined (E : Edges) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

private instance instDecidableJoined (E : Edges) (u v : ℕ) : Decidable (Joined E u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

-- The edge list of a simple graph on the labels below `N`.
private def Simple (N : ℕ) (E : Edges) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

-- Each listed edge is met twice, once in each direction.
private theorem sum_joined {N : ℕ} {E : Edges} (hE : Simple N E) (f : ℕ → ℕ → ℕ) :
    (∑ x : Fin N × Fin N, if Joined E x.1 x.2 then f x.1 x.2 else 0) =
      (E.map fun e => f e.1 e.2 + f e.2 e.1).sum := by
  have split (x : Fin N × Fin N) : (if Joined E x.1 x.2 then f x.1 x.2 else 0) =
      (if (x.1.val, x.2.val) ∈ E then f x.1 x.2 else 0) +
        if (x.2.val, x.1.val) ∈ E then f x.1 x.2 else 0 := by
    unfold Joined
    by_cases h₁ : (x.1.val, x.2.val) ∈ E
    · simp [h₁, (hE.2 _ h₁).2.2.2]
    · simp [h₁]
  have one (f : ℕ → ℕ → ℕ) :
      (∑ x : Fin N × Fin N, if (x.1.val, x.2.val) ∈ E then f x.1 x.2 else 0) =
        (E.map fun e => f e.1 e.2).sum := by
    rw [← List.sum_toFinset _ hE.1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => (x.1.val, x.2.val)) ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      exact List.mem_toFinset.mpr (mem_filter.mp hx).2
    · intro x _ y _ h
      exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
    · intro e he
      have he := List.mem_toFinset.mp he
      exact ⟨(⟨e.1, (hE.2 e he).1⟩, ⟨e.2, (hE.2 e he).2.1⟩), mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  simp_rw [split]
  rw [Finset.sum_add_distrib, one, List.sum_map_add, ← one fun a b => f b a]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

-- The pairs that the gadget below joins between its two cliques. The vertices of the second clique
-- are pairs `(u, v)`; each is joined to `u`, and also to `v` when `u` and `v` are joined in `E`.
private def incidence (N : ℕ) (E : Edges) : Set (Fin N × (Fin N × Fin N)) :=
  {x | x.1 = x.2.1 ∨ (x.1 = x.2.2 ∧ Joined E x.2.1 x.2.2)}

open Classical in
private theorem ncard_fibers {P Q : Type*} [Fintype P] [Fintype Q] (R : Set (P × Q)) :
    R.ncard = ∑ q, #{p | (p, q) ∈ R} := by
  rw [Set.ncard_eq_toFinset_card', ← Set.filter_mem_univ_eq_toFinset, card_filter,
    Fintype.sum_prod_type_right]
  simp only [card_filter]

private theorem card_below {N : ℕ} (σ : Equiv.Perm (Fin N)) (j : Fin N) :
    #{p | σ p ≤ j} = j.val + 1 := by
  rw [← Fin.card_Iic]
  exact card_equiv σ (by simp)

private theorem ncard_incidence {N : ℕ} {E : Edges} (hE : Simple N E) :
    (incidence N E).ncard = N * N + 2 * E.length := by
  classical
  have h (q : Fin N × Fin N) : #{p | (p, q) ∈ incidence N E} =
      1 + if Joined E q.1 q.2 then 1 else 0 := by
    by_cases hj : Joined E q.1 q.2
    · have hne : q.1 ≠ q.2 := fun h => hj.elim (fun h' => (hE.2 _ h').2.2.1 (congrArg Fin.val h))
        fun h' => (hE.2 _ h').2.2.1 (congrArg Fin.val h.symm)
      rw [ite_eq_left hj]
      exact (congrArg card (by ext p; simp [incidence, hj])).trans (card_pair hne)
    · rw [ite_eq_right hj]
      exact card_eq_one.mpr ⟨q.1, by ext p; simp [incidence, hj]⟩
  rw [ncard_fibers, Finset.sum_congr rfl fun q _ => h q, Finset.sum_add_distrib,
    sum_joined hE fun _ _ => 1]
  simp [Nat.mul_comm]

private theorem ncard_fill {N : ℕ} {E : Edges} (hE : Simple N E) (σ : Equiv.Perm (Fin N)) :
    2 * (fill σ (incidence N E)).ncard = N * (N * (N + 1)) + 2 * cost E (pos σ) := by
  classical
  have h (q : Fin N × Fin N) : #{p | (p, q) ∈ fill σ (incidence N E)} =
      (σ q.1 + 1) + if Joined E q.1 q.2 then pos σ q.2 - pos σ q.1 else 0 := by
    have he : ({p | (p, q) ∈ fill σ (incidence N E)} : Finset (Fin N)) =
        ({p | σ p ≤ if Joined E q.1 q.2 then max (σ q.1) (σ q.2) else σ q.1} : Finset _) := by
      ext p
      by_cases hj : Joined E q.1 q.2 <;>
        simp [fill, incidence, hj, and_or_left, exists_or]
    rw [he, card_below, pos_val, pos_val]
    split
    · rw [Fin.val_max]
      omega
    · rfl
  have gauss (n : ℕ) : 2 * ∑ i ∈ range n, (i + 1) = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, Nat.mul_add, ih]
      ring
  have hsum : (∑ q : Fin N × Fin N, ((σ q.1).val + 1)) = N * ∑ i ∈ range N, (i + 1) := by
    rw [Fintype.sum_prod_type_right]
    simp only [Equiv.sum_comp σ fun i => i.val + 1, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, Fin.sum_univ_eq_sum_range fun i => i + 1]
  rw [ncard_fibers, Finset.sum_congr rfl fun q _ => h q, Finset.sum_add_distrib, hsum,
    sum_joined hE fun u v => pos σ v - pos σ u, Nat.mul_add, Nat.mul_left_comm, gauss]
  simp only [cost, Nat.dist, Nat.add_comm]

/-! ### The gadget -/

-- Whether `e.1 < e.2` are joined in the gadget. Its first `N` vertices form one clique. The other
-- one has the vertex `N + (v + N * u)` for each pair `(u, v)`, joined to the first as in
-- `incidence`.
private abbrev Near (N : ℕ) (E : Edges) (e : ℕ × ℕ) : Prop :=
  e.1 < e.2 ∧ (e.2 < N ∨ N ≤ e.1 ∨ e.1 = (e.2 - N) / N ∨
    (e.1 = (e.2 - N) % N ∧ Joined E ((e.2 - N) / N) ((e.2 - N) % N)))

private def gadget (N : ℕ) (E : Edges) : Edges :=
  (List.range (N + N * N) ×ˢ List.range (N + N * N)).filter fun e => Near N E e

private theorem mem_gadget {N : ℕ} {E : Edges} {e : ℕ × ℕ} :
    e ∈ gadget N E ↔ e.2 < N + N * N ∧ Near N E e := by
  obtain ⟨a, b⟩ := e
  rw [gadget, List.mem_filter, decide_eq_true_eq, List.mem_product, List.mem_range, List.mem_range]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.trans h.1, h.1⟩, h.2⟩⟩

private theorem simple_gadget (N : ℕ) (E : Edges) : Simple (N + N * N) (gadget N E) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, fun e he => ?_⟩
  obtain ⟨h, h', -⟩ := mem_gadget.mp he
  exact ⟨h'.trans h, h, h'.ne, fun hr => h'.not_gt (mem_gadget.mp hr).2.1⟩

-- The two cliques of the gadget.
private def sides (N : ℕ) : Fin N ⊕ Fin N × Fin N ≃ Fin (N + N * N) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

private theorem sides_inl {N : ℕ} (p : Fin N) : (sides N (.inl p)).val = p := rfl

private theorem sides_inr {N : ℕ} (q : Fin N × Fin N) :
    (sides N (.inr q)).val = N + (q.2 + N * q.1) := rfl

private theorem gadget_adj {N K : ℕ} {E : Edges} {x y : Fin (N + N * N)} (h : x < y) :
    (Graph (N + N * N, gadget N E, K)).Adj x y ↔ Near N E (x, y) := by
  change x ≠ y ∧ ((x.val, y.val) ∈ gadget N E ∨ (y.val, x.val) ∈ gadget N E) ↔ _
  rw [mem_gadget, mem_gadget, and_iff_right h.ne]
  exact ⟨fun h' => h'.elim And.right fun h' => (h.not_gt h'.2.1).elim, fun h' => .inl ⟨y.isLt, h'⟩⟩

private theorem gadget_cliques (N K : ℕ) (E : Edges) :
    Cliques (sides N) (Graph (N + N * N, gadget N E, K)) := by
  have key {x y : Fin (N + N * N)} (hne : x ≠ y)
      (h : x.val < N ∧ y.val < N ∨ N ≤ x.val ∧ N ≤ y.val) :
      (Graph (N + N * N, gadget N E, K)).Adj x y := by
    rcases hne.lt_or_gt with hlt | hlt
    · exact (gadget_adj hlt).mpr ⟨hlt, h.imp And.right fun h => .inl h.1⟩
    · exact ((gadget_adj hlt).mpr ⟨hlt, h.imp And.left fun h => .inl h.2⟩).symm
  refine ⟨fun p p' h => key (by simpa using h) (.inl ⟨p.isLt, p'.isLt⟩), fun q q' h =>
    key (by simpa using h) (.inr ⟨?_, ?_⟩)⟩ <;> rw [sides_inr] <;> exact Nat.le_add_right _ _

private theorem gadget_cross (N K : ℕ) (E : Edges) :
    cross (sides N) (Graph (N + N * N, gadget N E, K)) = incidence N E := by
  ext ⟨p, u, v⟩
  have hp := p.isLt
  have hv := v.isLt
  have hdiv : (v.val + N * u) / N = u := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hv, Nat.zero_add]
  have hmod : (v.val + N * u) % N = v := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  change (Graph (N + N * N, gadget N E, K)).Adj _ _ ↔ _
  have hlt : sides N (.inl p) < sides N (.inr (u, v)) := by
    rw [Fin.lt_def, sides_inl, sides_inr]
    omega
  rw [gadget_adj hlt]
  simp only [Near, sides_inl, sides_inr, Nat.add_sub_cancel_left, hdiv, hmod, incidence,
    Set.mem_ofPred_eq, Fin.ext_iff]
  constructor
  · rintro ⟨-, h | h | h⟩
    · omega
    · omega
    · exact h
  · exact fun h => ⟨by omega, .inr (.inr h)⟩

/-! ### Bounded labels -/

-- The endpoints of the listed edges, with multiplicity.
private def ends (E : Edges) : List ℕ := E.flatMap fun e => [e.1, e.2]

-- The number of listed endpoints below `v`: an increasing relabeling by numbers below
-- `2 * E.length`, however large the original labels.
private def low (E : Edges) (v : ℕ) : ℕ := ((ends E).filter fun w => w < v).length

private def relabel (E : Edges) : Edges := E.map fun e => (low E e.1, low E e.2)

private theorem length_ends (E : Edges) : (ends E).length = 2 * E.length := by
  simp [ends, List.length_flatMap, Nat.mul_comm]

private theorem fst_mem_ends {E : Edges} {e : ℕ × ℕ} (he : e ∈ E) : e.1 ∈ ends E :=
  List.mem_flatMap.mpr ⟨e, he, by simp⟩

private theorem snd_mem_ends {E : Edges} {e : ℕ × ℕ} (he : e ∈ E) : e.2 ∈ ends E :=
  List.mem_flatMap.mpr ⟨e, he, by simp⟩

private theorem low_lt {E : Edges} {v : ℕ} (hv : v ∈ ends E) : low E v < 2 * E.length := by
  rw [← length_ends]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨v, hv, by simp⟩

private theorem low_lt_low {E : Edges} {u v : ℕ} (hu : u ∈ ends E) (h : u < v) :
    low E u < low E v := by
  have he : (ends E).filter (fun w => w < u) =
      ((ends E).filter fun w => w < v).filter fun w => w < u := by
    rw [List.filter_filter]
    refine List.filter_congr fun w _ => ?_
    rw [← Bool.decide_and, decide_eq_decide]
    omega
  rw [low, he]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨u, List.mem_filter.mpr ⟨hu, by simpa using h⟩, by simp⟩

private theorem low_injOn (E : Edges) : Set.InjOn (low E) {v | v ∈ ends E} := by
  intro u hu v hv h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (low_lt_low hu hlt).ne h
  · exact (low_lt_low hv hlt).ne' h

private theorem simple_relabel {n : ℕ} {E : Edges} (hE : Simple n E) :
    Simple (2 * E.length) (relabel E) := by
  have inj {e f : ℕ × ℕ} (he : e ∈ E) (hf : f ∈ E) (h₁ : low E e.1 = low E f.1)
      (h₂ : low E e.2 = low E f.2) : e = f :=
    Prod.ext (low_injOn E (fst_mem_ends he) (fst_mem_ends hf) h₁)
      (low_injOn E (snd_mem_ends he) (snd_mem_ends hf) h₂)
  constructor
  · exact hE.1.map_on fun e he f hf h => inj he hf (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    refine ⟨low_lt (fst_mem_ends he), low_lt (snd_mem_ends he), fun h => (hE.2 e he).2.2.1
      (low_injOn E (fst_mem_ends he) (snd_mem_ends he) h), fun hr => (hE.2 e he).2.2.2 ?_⟩
    obtain ⟨f, hf, h⟩ := List.mem_map.mp hr
    have h₁ := low_injOn E (fst_mem_ends hf) (snd_mem_ends he) (Prod.mk.inj h).1
    have h₂ := low_injOn E (snd_mem_ends hf) (fst_mem_ends he) (Prod.mk.inj h).2
    rwa [← h₁, ← h₂]

open MinimumLinearArrangement (MinimumLinearArrangementInstance MinimumLinearArrangementFeasible)

private theorem cost_relabel (E : Edges) (p : ℕ → ℕ) :
    cost (relabel E) p = (E.map fun e => Nat.dist (p (low E e.1)) (p (low E e.2))).sum := by
  rw [cost, relabel, List.map_map]
  rfl

-- Isolated vertices do not affect the cost, so the bounded labels suffice.
private theorem feasible_iff {n K : ℕ} {E : Edges} (hE : Simple n E) :
    MinimumLinearArrangementFeasible (n, E, K) ↔
      ∃ σ : Equiv.Perm (Fin (2 * E.length)), cost (relabel E) (pos σ) ≤ K := by
  have small (v : ℕ) (hv : v ∈ ends E) : v < n := by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (hE.2 e he).1
    · exact (hE.2 e he).2.1
  constructor
  · rintro ⟨l, hl, hK⟩
    obtain ⟨σ, hσ⟩ := exists_arrangement (N := 2 * E.length) (p := l.idxOf) (low_injOn E)
      (fun v hv => low_lt hv) (fun u hu v _ h =>
        (List.idxOf_inj (hl.mem_iff.mpr (List.mem_range.mpr (small u hu)))).mp h)
    refine ⟨σ, le_trans ?_ hK⟩
    rw [cost_relabel]
    exact List.sum_le_sum fun e he => hσ _ (fst_mem_ends he) _ (snd_mem_ends he)
  · rintro ⟨σ, hK⟩
    obtain ⟨τ, hτ⟩ := exists_arrangement (N := n) (g := id) (p := fun v => pos σ (low E v))
      (Set.injOn_id _) small ((pos_injOn σ).comp (low_injOn E) fun v hv => low_lt hv)
    have hl : ((List.finRange n).map fun i => (τ.symm i).val).Perm (List.range n) := by
      have := (Equiv.Perm.map_finRange_perm τ.symm).map Fin.val
      rwa [List.map_map, List.map_coe_finRange_eq_range] at this
    have hidx (v : ℕ) (hv : v ∈ ends E) :
        ((List.finRange n).map fun i => (τ.symm i).val).idxOf v = pos τ v := by
      have h := (hl.nodup_iff.mpr List.nodup_range).idxOf_getElem (τ ⟨v, small v hv⟩) (by simp)
      simpa [pos_val τ ⟨v, small v hv⟩] using h
    refine ⟨_, hl, le_trans (List.sum_le_sum fun e he => ?_) (cost_relabel E _ ▸ hK)⟩
    rw [hidx _ (fst_mem_ends he), hidx _ (snd_mem_ends he)]
    exact hτ _ (fst_mem_ends he) _ (snd_mem_ends he)

/-! ### The reduction -/

-- A loop for each listed edge that breaks the rules for well-formed instances.
private def defects (i : MinimumLinearArrangementInstance) : Edges :=
  (i.2.1.filter fun e => ¬ (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ i.2.1.count e = 1 ∧
    i.2.1.count (e.2, e.1) = 0)).map fun _ => (0, 0)

private theorem defects_eq_nil {i : MinimumLinearArrangementInstance} :
    defects i = [] ↔ Simple i.1 i.2.1 := by
  simp only [defects, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_not,
    List.count_eq_zero, Simple, List.nodup_iff_count_eq_one]
  constructor
  · exact fun h => ⟨fun e he => (h e he).2.2.2.1, fun e he =>
      ⟨(h e he).1, (h e he).2.1, (h e he).2.2.1, (h e he).2.2.2.2⟩⟩
  · exact fun h e he => ⟨(h.2 e he).1, (h.2 e he).2.1, (h.2 e he).2.2.1, h.1 e he, (h.2 e he).2.2.2⟩

-- Filling in the gadget along an order adds `N * (m * (N - 1) - 1)` pairs beyond its cost.
private def toPath (i : MinimumLinearArrangementInstance) : PathGraphCompletionInstance :=
  let m := i.2.1.length
  let N := 2 * m
  (N + N * N, gadget N (relabel i.2.1) ++ defects i, i.2.2 + N * (m * (N - 1) - 1))

private theorem wellFormed_toPath {i : MinimumLinearArrangementInstance} :
    WellFormed (toPath i) ↔ Simple i.1 i.2.1 := by
  rw [← defects_eq_nil]
  constructor
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
    obtain ⟨-, -, rfl⟩ := List.mem_map.mp he
    exact (h.2 _ (List.mem_append_right _ he)).2.2.1 rfl
  · intro h
    have := simple_gadget (2 * i.2.1.length) (relabel i.2.1)
    simpa only [WellFormed, Simple, toPath, h, List.append_nil] using this

private theorem feasible_toPath {i : MinimumLinearArrangementInstance} (hi : Simple i.1 i.2.1) :
    PathGraphCompletionFeasible (toPath i) ↔ MinimumLinearArrangementFeasible i := by
  obtain ⟨n, E, K⟩ := i
  rw [feasible_iff hi]
  have hE := simple_relabel hi
  simp only [toPath, defects_eq_nil.mpr hi, List.append_nil]
  refine (completion_iff (gadget_cliques _ _ _) _).trans (exists_congr fun σ => ?_)
  rw [gadget_cross, ncard_incidence hE, ← Nat.mul_le_mul_left_iff (by decide : 0 < 2),
    ncard_fill hE]
  have hlen : (relabel E).length = E.length := List.length_map _
  have total (m : ℕ) : 2 * m * (2 * m * (2 * m + 1)) =
      2 * (2 * m * (m * (2 * m - 1) - 1) + (2 * m * (2 * m) + 2 * m)) := by
    cases m with
    | zero => rfl
    | succ m =>
      have h : (m + 1) * (2 * (m + 1) - 1) = 2 * m * m + 3 * m + 1 := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        ring
      rw [h, Nat.add_sub_cancel]
      ring
  dsimp only
  rw [hlen, total]
  omega

private theorem toPath_correct (i : MinimumLinearArrangementInstance) :
    WellFormed (toPath i) ∧ PathGraphCompletionFeasible (toPath i) ↔
      MinimumLinearArrangement.WellFormed i ∧ MinimumLinearArrangementFeasible i :=
  (and_congr_left' wellFormed_toPath).trans (and_congr_right feasible_toPath)

/-! ### Polynomial time -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (polyDecodable_prod polyDecodable_nat polyDecodable_list)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub natDiv const singleton)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw fun a => (l a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (PolyRaw.ite hp (singleton snd) PolyRaw.nil)).congr fun a => ?_
  generalize l a = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> rfl

private theorem polySquare {l : α → List β} (hl : PolyRaw l) : PolyRaw fun a => l a ×ˢ l a :=
  PolyRaw.listFlatMap (f := fun a b => (l a).map fun c => (b, c)) hl
    (PolyRaw.listMap (f := fun (x : α × β) c => (x.2, c)) (fst.comp hl) (pair (fst.comp snd) snd))

private theorem polyAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∧ q a) :=
  (PolyRaw.boolOp and hp hq).congr fun _ => (Bool.decide_and _ _).symm

private theorem polyOr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∨ q a) :=
  (PolyRaw.boolOp or hp hq).congr fun _ => (Bool.decide_or _ _).symm

private theorem polyNot {p : α → Prop} [DecidablePred p] (hp : PolyRaw fun a => decide (p a)) :
    PolyRaw fun a => decide (¬ p a) :=
  (PolyRaw.boolOp (fun b _ => !b) hp hp).congr fun _ => decide_not.symm

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (pair hf hg).comp PolyRaw.natLt

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (pair hf hg).comp PolyRaw.natEq

private theorem polyCount {E : α → Edges} {u v : α → ℕ} (hE : PolyRaw E) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => (E a).count (u a, v a) := by
  have h := (polyFilter (p := fun a e => decide (e.1 = u a ∧ e.2 = v a)) hE
    (polyAnd (polyEq snd_fst (fst.comp hu)) (polyEq snd_snd (fst.comp hv)))).comp PolyRaw.length
  refine h.congr fun a => ?_
  rw [List.count_eq_length_filter]
  congr 2

private theorem polyJoined {E : α → Edges} {u v : α → ℕ} (hE : PolyRaw E) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => decide (Joined (E a) (u a) (v a)) := by
  refine (polyLt (const 0) (natAdd (polyCount hE hu hv) (polyCount hE hv hu))).congr fun a => ?_
  rw [decide_eq_decide, Nat.add_pos_iff_pos_or_pos, List.count_pos_iff, List.count_pos_iff]
  rfl

private theorem polyRelabel : PolyRaw relabel := by
  have he : PolyRaw ends := PolyRaw.listFlatMap (f := fun _ (e : ℕ × ℕ) => [e.1, e.2]) PolyRaw.id
    (PolyRaw.cons snd_fst (singleton snd_snd))
  have hl : PolyRaw fun x : Edges × ℕ => low x.1 x.2 :=
    (polyFilter (p := fun x w => decide (w < x.2)) (fst.comp he)
      (polyLt snd (fst.comp snd))).comp PolyRaw.length
  exact PolyRaw.listMap (f := fun E (e : ℕ × ℕ) => (low E e.1, low E e.2)) PolyRaw.id
    (pair ((pair fst snd_fst).comp hl) ((pair fst snd_snd).comp hl))

private theorem polyNear :
    PolyRaw fun x : (ℕ × Edges) × (ℕ × ℕ) => decide (Near x.1.1 x.1.2 x.2) := by
  have hN : PolyRaw fun x : (ℕ × Edges) × (ℕ × ℕ) => x.1.1 := fst.comp fst
  have hE : PolyRaw fun x : (ℕ × Edges) × (ℕ × ℕ) => x.1.2 := fst.comp snd
  have hc : PolyRaw fun x : (ℕ × Edges) × (ℕ × ℕ) => x.2.2 - x.1.1 := natSub snd_snd hN
  have hu := natDiv hc hN
  have hv := (pair hc hN).comp BinaryNatArith.natMod_raw
  exact polyAnd (polyLt snd_fst snd_snd) (polyOr (polyLt snd_snd hN)
    (polyOr ((pair hN snd_fst).comp BinaryNatArith.natLe_raw) (polyOr (polyEq snd_fst hu)
      (polyAnd (polyEq snd_fst hv) (polyJoined hE hu hv)))))

private theorem polyDefects : PolyRaw defects := by
  have hn : PolyRaw fun x : MinimumLinearArrangementInstance × (ℕ × ℕ) => x.1.1 := fst.comp fst
  have hE : PolyRaw fun x : MinimumLinearArrangementInstance × (ℕ × ℕ) => x.1.2.1 :=
    fst.comp snd_fst
  exact PolyRaw.listMap (f := fun _ _ => (0, 0)) (polyFilter (p := fun i (e : ℕ × ℕ) =>
    decide (¬ (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ i.2.1.count e = 1 ∧
      i.2.1.count (e.2, e.1) = 0))) snd_fst (polyNot (polyAnd (polyLt snd_fst hn)
    (polyAnd (polyLt snd_snd hn) (polyAnd (polyNot (polyEq snd_fst snd_snd))
      (polyAnd (polyEq (polyCount hE snd_fst snd_snd) (const 1))
        (polyEq (polyCount hE snd_snd snd_fst) (const 0)))))))) (const (0, 0))

private theorem polyToPath : PolyRaw toPath := by
  have hm : PolyRaw fun i : MinimumLinearArrangementInstance => i.2.1.length :=
    snd_fst.comp PolyRaw.length
  have hN := natMul (const 2) hm
  have hV := natAdd hN (natMul hN hN)
  have hR := PolyRaw.range hV (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 2)
    fun i => by
      have h : i.2.1.length ≤ (bitEncode i).length := by
        have := PolyRaw.length_le_encode_list i.2.1
        rw [PolyRaw.encode_prod, PolyRaw.encode_prod i.2]
        simp only [List.length_append, length_delimit]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      nlinarith
  have hG := polyFilter (p := fun (i : MinimumLinearArrangementInstance) e =>
      decide (Near (2 * i.2.1.length) (relabel i.2.1) e)) (polySquare hR)
    ((pair (pair (fst.comp hN) (fst.comp (snd_fst.comp polyRelabel))) snd).comp polyNear)
  exact pair hV (pair (hG.append polyDefects)
    (natAdd snd_snd (natMul hN (natSub (natMul hm (natSub hN (const 1))) (const 1)))))

/-- **SAT reduces to PATH GRAPH COMPLETION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT36], citing Gavril (1977b,
private communication). -/
public theorem satDec_polyManyOneRed_pathGraphCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathGraphCompletionDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    MinimumLinearArrangement.satDec_polyManyOneRed_minimumLinearArrangement
    ⟨_, IsPolyTime.comp (PolyRaw.decodeElim ?_ ?_ polyToPath (0, [(0, 0)], 0)) polyEncode,
      fun x => ?_⟩
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  · exact polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  · rw [Function.comp_apply]
    cases hx : bitDecode (α := MinimumLinearArrangementInstance) x with
    | none =>
      simp [MinimumLinearArrangement.minimumLinearArrangementDec, hx, pathGraphCompletionDec,
        WellFormed]
    | some i =>
      simp only [MinimumLinearArrangement.minimumLinearArrangementDec, hx, Option.elim_some,
        pathGraphCompletionDec, bitDecode_bitEncode, decide_eq_decide]
      exact (toPath_correct i).symm

end MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion
