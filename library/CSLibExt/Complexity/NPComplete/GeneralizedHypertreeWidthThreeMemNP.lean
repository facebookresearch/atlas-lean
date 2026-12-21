/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Max
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine

/-!
# Generalized hypertree width at most three belongs to NP

The certificate lists bags with ranks. A bag must meet the union of the lower ranks
inside a single lower-ranked bag, unless there are no lower ranks. This allows us to
attach it as a leaf. Conversely we prune leaves, retaining a leaf only if it contributes
a label that occurs nowhere else in the remaining tree. Thus the number of bags is
at most one plus the number of distinct labels in the input edges, even when the
binary vertex bound is large. The verifier uses bounded quantification over the actual
input and certificate lists, including a search over triples of edges for each bag.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree

open SimpleGraph
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Row := ℕ × List ℕ
private abbrev Cert := List Row

/-- Equal ranks encode the same set. Each nonminimal rank has a lower-ranked parent
containing all labels shared with lower ranks. No choice of parent is stored. -/
private def OrderedBags (C : Cert) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, x.1 = y.1 → ∀ v ∈ y.2, v ∈ x.2) ∧
    ((∀ z ∈ C, ¬z.1 < x.1) ∨ ∃ y ∈ C, y.1 < x.1 ∧
      ∀ z ∈ C, z.1 < x.1 → ∀ v ∈ x.2, v ∈ z.2 → v ∈ y.2)

private def Guarded (E : List (List ℕ)) (b : List ℕ) : Prop :=
  b = [] ∨ ∃ a ∈ E, ∃ d ∈ E, ∃ e ∈ E, ∀ v ∈ b, v ∈ a ∨ v ∈ d ∨ v ∈ e

private def Accept (i : GeneralizedHypertreeWidthThreeInstance) (C : Cert) : Prop :=
  WellFormed i ∧ (∀ e ∈ i.2, ∃ x ∈ C, ∀ v ∈ e, v ∈ x.2) ∧
    (∀ x ∈ C, Guarded i.2 x.2) ∧ OrderedBags C

/-! ### Reconstructing a tree in increasing rank order -/

/-- A tree for all ranks below `d`. The extra empty bag gives a uniform starting tree,
including for the empty certificate. -/
private structure Realization (C : Cert) (d : ℕ) where
  I : Type
  finite : Fintype I
  T : SimpleGraph I
  tree : T.IsTree
  B : I → List ℕ
  run : ∀ v, (T.induce {j | v ∈ B j}).Preconnected
  covers : ∀ x ∈ C, x.1 < d → ∃ j, ∀ v ∈ x.2, v ∈ B j
  origin : ∀ j, B j = [] ∨ ∃ x ∈ C, x.1 < d ∧ B j = x.2

private theorem realize {C : Cert} (h : OrderedBags C) (d : ℕ) : Nonempty (Realization C d) := by
  classical
  induction d with
  | zero =>
    exact ⟨⟨Unit, inferInstance, ⊥, IsTree.of_subsingleton, fun _ => [],
      fun _ => Preconnected.of_subsingleton, fun _ _ hl => by omega, fun _ => Or.inl rfl⟩⟩
  | succ d ih =>
    obtain ⟨M⟩ := ih
    let := M.finite
    have old (j) : M.B j = [] ∨ ∃ x ∈ C, x.1 < d + 1 ∧ M.B j = x.2 := by
      rcases M.origin j with e | ⟨x, hx, lt, eq⟩
      · exact Or.inl e
      · exact Or.inr ⟨x, hx, by omega, eq⟩
    by_cases present : ∃ x ∈ C, x.1 = d
    · obtain ⟨x, hx, rfl⟩ := present
      have parent : ∃ p, ∀ j v, v ∈ x.2 → v ∈ M.B j → v ∈ M.B p := by
        rcases (h x hx).2 with no | ⟨y, hy, lt, share⟩
        · obtain ⟨p⟩ := M.tree.connected.nonempty
          refine ⟨p, fun j v _ hv => ?_⟩
          rcases M.origin j with e | ⟨z, hz, lz, -⟩
          · simp [e] at hv
          · exact (no z hz lz).elim
        · obtain ⟨p, hp⟩ := M.covers y hy lt
          refine ⟨p, fun j v hv hj => ?_⟩
          rcases M.origin j with e | ⟨z, hz, lz, eq⟩
          · simp [e] at hj
          · exact hp v (share z hz lz v hv (eq ▸ hj))
      obtain ⟨p, hp⟩ := parent
      let B : Option M.I → List ℕ := Option.elim' x.2 M.B
      -- One extra edge keeps the graph connected and preserves the tree edge count.
      let H := M.T.map Function.Embedding.some
      let U := H ⊔ edge none (some p)
      have adj : U.Adj none (some p) := Or.inr (by simp [edge_adj])
      let inc : M.T →g U := ⟨some, fun a => Or.inl
        ((map_adj_apply (f := Function.Embedding.some)).mpr a)⟩
      have tree : U.IsTree := by
        have root (j) : U.Reachable none j := by
          cases j with
          | none => exact .rfl
          | some k => exact adj.reachable.trans ((M.tree.connected p k).map inc)
        have fresh : ¬H.Adj none (some p) := by simp [H, map_adj']
        apply isTree_iff_connected_and_card.mpr
        refine ⟨⟨fun j k => (root j).symm.trans (root k)⟩, ?_⟩
        simp only [Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_option, U,
          H.card_edgeFinset_sup_edge fresh (by simp)]
        rw [show H.edgeFinset.card = M.T.edgeFinset.card from card_edgeFinset_map _ _,
          M.tree.card_edgeFinset]
      refine ⟨⟨Option M.I, inferInstance, U, tree, B, ?_, ?_, ?_⟩⟩
      · intro v
        by_cases occ : ∃ j, v ∈ M.B j
        · obtain ⟨j, hj⟩ := occ
          let f := induceHom inc (s := {k | v ∈ M.B k}) (t := {k | v ∈ B k}) (fun _ h => h)
          let a : {k | v ∈ M.B k} := ⟨j, hj⟩
          have reach (b) : (U.induce {k | v ∈ B k}).Reachable b (f a) := by
            obtain ⟨_ | k, hk⟩ := b
            · let q : {k | v ∈ M.B k} := ⟨p, hp j v hk hj⟩
              have step : (U.induce {k | v ∈ B k}).Adj ⟨none, hk⟩ (f q) := adj
              exact step.reachable.trans ((M.run v q a).map f)
            · exact (M.run v ⟨k, hk⟩ a).map f
          exact fun b c => (reach b).trans (reach c).symm
        · have onlyNone (i : {i | v ∈ B i}) : i.val = none := by
            obtain ⟨_ | j, hj⟩ := i
            · rfl
            · exact (occ ⟨j, hj⟩).elim
          let : Subsingleton {i | v ∈ B i} :=
            ⟨fun a b => Subtype.ext ((onlyNone a).trans (onlyNone b).symm)⟩
          exact Preconnected.of_subsingleton
      · intro y hy lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with ly | eq
        · obtain ⟨j, hj⟩ := M.covers y hy ly
          exact ⟨some j, hj⟩
        · exact ⟨none, (h x hx).1 y hy eq.symm⟩
      · rintro (_ | j)
        · exact Or.inr ⟨x, hx, Nat.lt_succ_self _, rfl⟩
        · exact old j
    · refine ⟨⟨M.I, M.finite, M.T, M.tree, M.B, M.run, ?_, old⟩⟩
      intro x hx lt
      have ne : x.1 ≠ d := fun e => present ⟨x, hx, e⟩
      exact M.covers x hx (by omega)

/-! ### Pruning an arbitrary tree -/

/-- Keep a subfamily dominating all the original bags. A discarded leaf is contained in its
parent. A retained leaf has a label outside its parent, hence outside the entire remaining
tree by connectedness; this pays for the extra row in the cardinality bound. -/
private theorem prune {I : Type} [Finite I] {T : SimpleGraph I} (tree : T.IsTree)
    (B : I → List ℕ) (run : ∀ v, (T.induce {j | v ∈ B j}).Preconnected)
    (S : Finset ℕ) (sub : ∀ j, ∀ v ∈ B j, v ∈ S) :
    ∃ C : Cert, OrderedBags C ∧ C.length ≤ S.card + 1 ∧
      (∀ x ∈ C, x.1 < C.length ∧ ∃ j, x.2 = B j) ∧
      ∀ j, ∃ x ∈ C, ∀ v ∈ B j, v ∈ x.2 := by
  classical
  let _ := Fintype.ofFinite I
  cases subsingleton_or_nontrivial I with
  | inl s =>
    obtain ⟨j⟩ := tree.connected.nonempty
    refine ⟨[(0, B j)], by simp [OrderedBags], by simp, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq, List.length_singleton]
      exact ⟨by decide, j, rfl⟩
    · intro i
      exact ⟨_, List.mem_singleton_self _, by rw [Subsingleton.elim i j]; exact fun _ h => h⟩
  | inr nt =>
    obtain ⟨l, one⟩ := tree.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, lp, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp one
    let J := {i : I // i ≠ l}
    let U := T.induce {l}ᶜ
    let D (j : J) := B j.val
    have ut : U.IsTree := ⟨tree.connected.induce_compl_singleton_of_degree_eq_one one,
      tree.isAcyclic.induce _⟩
    have share (i : J) (v : ℕ) (vl : v ∈ B l) (vi : v ∈ D i) : v ∈ B p := by
      let a : {j | v ∈ B j} := ⟨l, vl⟩
      let b : {j | v ∈ B j} := ⟨i.val, vi⟩
      have : Nontrivial {j | v ∈ B j} :=
        ⟨b, a, fun e => i.property (congrArg Subtype.val e)⟩
      obtain ⟨q, hq⟩ := (run v).exists_adj_of_nontrivial a
      exact uniq q.val hq ▸ q.property
    have run' (v : ℕ) : (U.induce {j | v ∈ D j}).Preconnected := by
      let A := {j : I | v ∈ B j}
      let K := {a : A | a.val ≠ l}
      have hK : ((T.induce A).induce K).Preconnected := by
        apply (run v).induce_of_degree_eq_one
        intro a ha b hb c hc
        have e : a.val = l := not_not.mp ha
        apply Subtype.ext
        exact (uniq b.val (e ▸ (show T.Adj a.val b.val from hb))).trans
          (uniq c.val (e ▸ (show T.Adj a.val c.val from hc))).symm
      let f : ((T.induce A).induce K) →g U.induce {j | v ∈ D j} :=
        ⟨fun a => ⟨⟨a.val.val, a.property⟩, a.val.property⟩, fun h => h⟩
      exact hK.map f fun j => ⟨⟨⟨j.val.val, j.property⟩, j.val.property⟩, rfl⟩
    let S' := Finset.univ.biUnion fun j : J => (D j).toFinset
    have sub' (j : J) (v) (hv : v ∈ D j) : v ∈ S' :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, List.mem_toFinset.mpr hv⟩
    have ss : S' ⊆ S := by
      intro v hv
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
      exact sub j.val v (List.mem_toFinset.mp hj)
    obtain ⟨C, ok, len, src, cover⟩ := prune ut D run' S' sub'
    obtain ⟨y, hy, py⟩ := cover ⟨p, lp.ne.symm⟩
    by_cases small : ∀ v ∈ B l, v ∈ B p
    · refine ⟨C, ok, len.trans (Nat.add_le_add_right (Finset.card_le_card ss) _), ?_, ?_⟩
      · intro x hx
        obtain ⟨lt, j, eq⟩ := src x hx
        exact ⟨lt, j.val, eq⟩
      · intro j
        by_cases jl : j = l
        · subst j; exact ⟨y, hy, fun v hv => py v (small v hv)⟩
        · exact cover ⟨j, jl⟩
    · have strict : S'.card < S.card := by
        apply Finset.card_lt_card ⟨ss, ?_⟩
        intro rev
        apply small
        intro v hv
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (rev (sub l v hv))
        exact share i v hv (List.mem_toFinset.mp hi)
      refine ⟨(C.length, B l) :: C, ?_, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simp only [OrderedBags, List.forall_mem_cons]
        constructor
        · refine ⟨⟨fun _ _ h => h, fun z hz eq => ((src z hz).1.ne eq.symm).elim⟩,
            Or.inr ⟨y, List.mem_cons_of_mem _ hy, (src y hy).1, ?_, ?_⟩⟩
          · exact fun lt => (lt_irrefl _ lt).elim
          · intro z hz _ v hv vz
            obtain ⟨i, eq⟩ := (src z hz).2
            exact py v (share i v hv (eq ▸ vz))
        · intro x hx
          have lt := (src x hx).1
          refine ⟨⟨fun eq => (lt.ne eq).elim, (ok x hx).1⟩, ?_⟩
          rcases (ok x hx).2 with no | ⟨z, hz, lz, hz'⟩
          · exact Or.inl ⟨not_lt_of_ge lt.le, no⟩
          · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, lz, fun e => (lt.asymm e).elim, hz'⟩
      · simp only [List.forall_mem_cons, List.length_cons]
        refine ⟨⟨Nat.lt_succ_self _, l, rfl⟩, fun x hx => ?_⟩
        obtain ⟨lt, j, eq⟩ := src x hx
        exact ⟨Nat.lt_succ_of_lt lt, j.val, eq⟩
      · intro j
        by_cases jl : j = l
        · subst j; exact ⟨_, List.mem_cons_self, fun _ hv => hv⟩
        · obtain ⟨x, hx, subx⟩ := cover ⟨j, jl⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, subx⟩
termination_by Nat.card I
decreasing_by
  classical
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (p := fun i => i ∈ ({l}ᶜ : Set I)) (x := l) (by simp)

/-! ### Passing between list bags and finite sets of vertices -/

private theorem guard_sound {i : GeneralizedHypertreeWidthThreeInstance} {b : List ℕ}
    (h : Guarded i.2 b) : ∃ L : Finset (Fin i.2.length), L.card ≤ 3 ∧
      ∀ v : Fin i.1, v.val ∈ b → v ∈ L.biUnion (edgeSet i) := by
  rcases h with rfl | ⟨a, ha, d, hd, e, he, sub⟩
  · exact ⟨∅, by simp, by simp⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hd
  obtain ⟨l, rfl⟩ := List.mem_iff_get.mp he
  refine ⟨{j, k, l}, Finset.card_le_three, fun v hv => ?_⟩
  simpa [edgeSet, or_assoc] using sub v.val hv

private theorem sound {i : GeneralizedHypertreeWidthThreeInstance} {C : Cert} (h : Accept i C) :
    WellFormed i ∧ GeneralizedHypertreeWidthThreeFeasible i := by
  classical
  obtain ⟨wf, cover, guard, ord⟩ := h
  obtain ⟨M⟩ := realize ord (C.toFinset.sup Prod.fst + 1)
  let _ := M.finite
  let g := Iso.map (Fintype.equivFin M.I) M.T
  let B (j : Fin (Fintype.card M.I)) := Finset.univ.filter fun v : Fin i.1 =>
    v.val ∈ M.B (g.symm j)
  have mb (v : Fin i.1) (j) : v ∈ B j ↔ v.val ∈ M.B (g.symm j) := by simp [B]
  have guards (j) : Guarded i.2 (M.B (g.symm j)) := by
    rcases M.origin (g.symm j) with e | ⟨x, hx, -, eq⟩
    · exact Or.inl e
    · rw [eq]; exact guard x hx
  choose L hL hg using fun j => guard_sound (i := i) (guards j)
  refine ⟨wf, _, _, B, L, g.isTree_iff.mp M.tree, ?_, ?_, ?_, hL⟩
  · intro e
    obtain ⟨x, hx, ex⟩ := cover (i.2.get e) (List.get_mem ..)
    obtain ⟨j, hj⟩ := M.covers x hx (Nat.lt_succ_of_le
      (Finset.le_sup (f := Prod.fst) (List.mem_toFinset.mpr hx)))
    refine ⟨g j, fun v hv => (mb _ _).mpr ?_⟩
    rw [g.symm_apply_apply]
    exact hj _ (ex _ (Finset.mem_filter.mp hv).2)
  · intro v
    have bij : Set.BijOn g.symm {j | v ∈ B j} {j | v.val ∈ M.B j} := by
      refine ⟨fun j hj => (mb v j).mp hj, g.symm.injective.injOn, ?_⟩
      intro j hj
      obtain ⟨k, rfl⟩ := g.symm.surjective j
      exact ⟨k, (mb v k).mpr hj, rfl⟩
    exact (g.symm.induce bij).preconnected_iff.mpr (M.run v.val)
  · exact fun j v hv => hg j v ((mb v j).mp hv)

private theorem guard_complete {i : GeneralizedHypertreeWidthThreeInstance} {b : List ℕ}
    (L : Finset (Fin i.2.length)) (small : L.card ≤ 3)
    (sub : ∀ v ∈ b, ∃ j ∈ L, v ∈ i.2.get j) : Guarded i.2 b := by
  by_cases h : L.card = 0
  · left
    rw [Finset.card_eq_zero.mp h] at sub
    exact List.eq_nil_iff_forall_not_mem.mpr fun v hv => by simpa using sub v hv
  have triple : ∃ j k l, L = {j, k, l} := by
    have : L.card = 1 ∨ L.card = 2 ∨ L.card = 3 := by omega
    rcases this with one | two | three
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp one
      exact ⟨a, a, a, by simp⟩
    · obtain ⟨a, d, -, rfl⟩ := Finset.card_eq_two.mp two
      exact ⟨a, d, d, by simp⟩
    · obtain ⟨a, d, e, -, -, -, eq⟩ := Finset.card_eq_three.mp three
      exact ⟨a, d, e, eq⟩
  obtain ⟨j, k, l, rfl⟩ := triple
  refine Or.inr ⟨_, List.get_mem _ j, _, List.get_mem _ k, _, List.get_mem _ l, ?_⟩
  intro v hv
  obtain ⟨e, he, hv'⟩ := sub v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl hv'
  · exact Or.inr (Or.inl hv')
  · exact Or.inr (Or.inr hv')

private theorem complete {i : GeneralizedHypertreeWidthThreeInstance} (wf : WellFormed i)
    (yes : GeneralizedHypertreeWidthThreeFeasible i) :
    ∃ C, Accept i C ∧ C.length ≤ i.2.flatten.length + 1 ∧
      ∀ x ∈ C, x.1 < C.length ∧ x.2.length ≤ i.2.flatten.length ∧ ∀ v ∈ x.2, v < i.1 := by
  classical
  obtain ⟨N, T, B, L, tree, cover, run, guard, width⟩ := yes
  let D (j) := (B j).toList.map Fin.val
  have mem (v : Fin i.1) (j) : v.val ∈ D j ↔ v ∈ B j := by
    simp [D, Fin.val_inj]
  have sub (j) (v) (hv : v ∈ D j) : ∃ e ∈ L j, v ∈ i.2.get e := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨e, he, ew⟩ := Finset.mem_biUnion.mp (guard j (Finset.mem_toList.mp hw))
    exact ⟨e, he, (Finset.mem_filter.mp ew).2⟩
  have run' (v : ℕ) : (T.induce {j | v ∈ D j}).Preconnected := by
    by_cases lt : v < i.1
    · rw [show {j | v ∈ D j} = {j | (⟨v, lt⟩ : Fin i.1) ∈ B j} from
        Set.ext fun j => mem ⟨v, lt⟩ j]
      exact run _
    · have : IsEmpty {j | v ∈ D j} := by
        constructor
        rintro ⟨j, hj⟩
        obtain ⟨e, -, he⟩ := sub j v hj
        exact lt (wf _ (List.get_mem ..) _ he)
      exact Preconnected.of_subsingleton
  have inc (j) : D j ⊆ i.2.flatten := by
    intro v hv
    obtain ⟨e, -, he⟩ := sub j v hv
    exact List.mem_flatten.mpr ⟨_, List.get_mem _ e, he⟩
  obtain ⟨C, ord, len, src, cov⟩ := prune tree D run' i.2.flatten.toFinset
    (fun j _ hv => List.mem_toFinset.mpr (inc j hv))
  refine ⟨C, ⟨wf, ?_, ?_, ord⟩, len.trans (Nat.add_le_add_right (List.toFinset_card_le _) _), ?_⟩
  · intro e he
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨j, hj⟩ := cover k
    obtain ⟨x, hx, subx⟩ := cov j
    refine ⟨x, hx, fun v hv => subx v ?_⟩
    exact (mem ⟨v, wf _ (List.get_mem ..) _ hv⟩ j).mpr
      (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  · intro x hx
    obtain ⟨-, j, eq⟩ := src x hx
    rw [eq]
    exact guard_complete (i := i) (L j) (width j) (sub j)
  · intro x hx
    obtain ⟨lt, j, eq⟩ := src x hx
    rw [eq]
    have nd : (D j).Nodup := (B j).nodup_toList.map Fin.val_injective
    refine ⟨lt, (List.subperm_of_subset nd (inc j)).length_le, ?_⟩
    intro v hv
    obtain ⟨e, -, he⟩ := sub j v hv
    exact wf _ (List.get_mem ..) _ he

/-! ### Compiling the bounded checks to frame loops

`Reads` and `Tests` require correctness on every successful decode, not just on canonical
encodings. Each quantifier pairs its current environment with one more frame.
-/

private abbrev Bits := List Bool

section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

private def Reads (f : X → A) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Tests (P : X → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s x, bitDecode s = some x → (t s = true ↔ P x)

private theorem decode_join {s t : Bits} {a : A} {b : B}
    (h : bitDecode s = some a) (k : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) => match bitDecode (α := A) p, bitDecode (α := B) r with
      | some x, some y => some (x, y)
      | _, _ => none) = _
  simp [h, k]

private theorem Reads.self : Reads (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.left {f : X → A × B} (h : Reads f) : Reads fun x => (f x).1 := by
  obtain ⟨r, hr, ok⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s x hx => (decode_pair_fields (ok s x hx)).1⟩

private theorem Reads.right {f : X → A × B} (h : Reads f) : Reads fun x => (f x).2 := by
  obtain ⟨r, hr, ok⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s x hx => (decode_pair_fields (ok s x hx)).2⟩

private theorem Tests.and {P Q : X → Prop} (h : Tests P) (k : Tests Q) :
    Tests fun x => P x ∧ Q x := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun s x hx => by simp [ep s x hx, eq s x hx]⟩

private theorem Tests.or {P Q : X → Prop} (h : Tests P) (k : Tests Q) :
    Tests fun x => P x ∨ Q x := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.or hp hq, fun s x hx => by simp [ep s x hx, eq s x hx]⟩

private theorem Tests.neg {P : X → Prop} (h : Tests P) : Tests fun x => ¬P x := by
  obtain ⟨p, hp, ep⟩ := h
  exact ⟨_, polyNotB hp, fun s x hx => by simp [← ep s x hx]⟩

private theorem Tests.imp {P Q : X → Prop} (h : Tests P) (k : Tests Q) :
    Tests fun x => P x → Q x := by
  simp only [imp_iff_not_or]
  exact h.neg.or k

private theorem Tests.lt {a b : X → ℕ} (h : Reads a) (k : Reads b) :
    Tests fun x => a x < b x := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := k
  refine ⟨_, polyNatLt hp hq, fun s x hx => ?_⟩
  have e : decodeNat (p s) = a x := Option.some.inj (ep s x hx)
  have f : decodeNat (q s) = b x := Option.some.inj (eq s x hx)
  simp [e, f]

private theorem Tests.eq {a b : X → ℕ} (h : Reads a) (k : Reads b) :
    Tests fun x => a x = b x := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := k
  refine ⟨_, polyNatEq hp hq, fun s x hx => ?_⟩
  have e : decodeNat (p s) = a x := Option.some.inj (ep s x hx)
  have f : decodeNat (q s) = b x := Option.some.inj (eq s x hx)
  simp [e, f]

private theorem Tests.all {l : X → List A} {P : X → A → Prop} (h : Reads l)
    (k : Tests fun q : X × A => P q.1 q.2) : Tests fun x => ∀ a ∈ l x, P x a := by
  classical
  obtain ⟨r, hr, er⟩ := h
  obtain ⟨t, ht, et⟩ := k
  let f (s b : Bits) := t (delimit s ++ b)
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := f) ((polyPack polyFirstFrame polyAfterFrame).comp ht) hid hr,
    fun s x hx => ?_⟩
  rw [allF_decode (Q := fun a => decide (P x a)) (er s x hx) (fun b a hb =>
    Bool.eq_iff_iff.mpr (by simpa using et _ (x, a) (decode_join hx hb)))]
  simp

private theorem Tests.any {l : X → List A} {P : X → A → Prop} (h : Reads l)
    (k : Tests fun q : X × A => P q.1 q.2) : Tests fun x => ∃ a ∈ l x, P x a := by
  classical
  obtain ⟨r, hr, er⟩ := h
  obtain ⟨t, ht, et⟩ := k
  let f (s b : Bits) := t (delimit s ++ b)
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := f) ((polyPack polyFirstFrame polyAfterFrame).comp ht) hid hr,
    fun s x hx => ?_⟩
  rw [anyF_decode (Q := fun a => decide (P x a)) (er s x hx) (fun b a hb =>
    Bool.eq_iff_iff.mpr (by simpa using et _ (x, a) (decode_join hx hb)))]
  simp

private theorem Tests.mem {v : X → ℕ} {l : X → List ℕ} (h : Reads v) (k : Reads l) :
    Tests fun x => v x ∈ l x := by
  obtain ⟨r, hr, er⟩ := h
  have hv : Reads (fun q : X × ℕ => v q.1) :=
    ⟨_, polyFirstFrame.comp hr, fun s x hx => er _ _ (decode_pair_fields hx).1⟩
  simpa using Tests.any (P := fun x a => a = v x) k (Tests.eq Reads.self.right hv)

private theorem Tests.empty {l : X → List ℕ} (h : Reads l) : Tests fun x => l x = [] := by
  simpa [List.eq_nil_iff_forall_not_mem] using Tests.all (P := fun _ a => ¬a = a) h
    (Tests.eq Reads.self.right Reads.self.right).neg

end

private theorem tests_accept : Tests (fun q : GeneralizedHypertreeWidthThreeInstance × Cert =>
    Accept q.1 q.2) := by
  unfold Accept WellFormed Guarded OrderedBags
  apply Tests.and
  · apply Tests.all Reads.self.left.right
    apply Tests.all Reads.self.right
    exact Tests.lt Reads.self.right Reads.self.left.left.left.left
  apply Tests.and
  · apply Tests.all Reads.self.left.right
    apply Tests.any Reads.self.left.right
    apply Tests.all Reads.self.left.right
    exact Tests.mem Reads.self.right Reads.self.left.right.right
  apply Tests.and
  · apply Tests.all Reads.self.right
    apply Tests.or (Tests.empty Reads.self.right.right)
    apply Tests.any Reads.self.left.left.right
    apply Tests.any Reads.self.left.left.left.right
    apply Tests.any Reads.self.left.left.left.left.right
    apply Tests.all Reads.self.left.left.left.right.right
    exact Tests.or (Tests.mem Reads.self.right Reads.self.left.left.left.right)
      (Tests.or (Tests.mem Reads.self.right Reads.self.left.left.right)
        (Tests.mem Reads.self.right Reads.self.left.right))
  apply Tests.all Reads.self.right
  apply Tests.and
  · apply Tests.all Reads.self.left.right
    apply Tests.imp (Tests.eq Reads.self.left.right.left Reads.self.right.left)
    apply Tests.all Reads.self.right.right
    exact Tests.mem Reads.self.right Reads.self.left.left.right.right
  apply Tests.or
  · apply Tests.all Reads.self.left.right
    exact (Tests.lt Reads.self.right.left Reads.self.left.right.left).neg
  apply Tests.any Reads.self.left.right
  apply Tests.and (Tests.lt Reads.self.right.left Reads.self.left.right.left)
  apply Tests.all Reads.self.left.left.right
  apply Tests.imp (Tests.lt Reads.self.right.left Reads.self.left.left.right.left)
  apply Tests.all Reads.self.left.left.right.right
  exact Tests.imp (Tests.mem Reads.self.right Reads.self.left.right.right)
    (Tests.mem Reads.self.right Reads.self.left.left.right.right)

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
    ∃ i C, bitDecode x = some i ∧ bitDecode w = some C ∧ Accept i C := by
  obtain ⟨t, ht, ok⟩ := tests_accept
  let V (q : Bits × Bits) :=
    (bitDecode (α := GeneralizedHypertreeWidthThreeInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hl := polyDecodable_list polyDecodable_nat
    have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_list hl)
    have hc := polyDecodable_list (polyDecodable_prod polyDecodable_nat hl)
    have hv := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp ht)
    apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hv
    rintro ⟨x, w⟩
    have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [V, pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    cases hx : bitDecode (α := GeneralizedHypertreeWidthThreeInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hx, hw]
      | some C => simp [V, hx, hw, ok _ (i, C) (decode_join hx hw)]

/-! ### Bounding the encoded certificate -/

private theorem cert_length (C : Cert) (m : ℕ)
    (bounds : ∀ x ∈ C, x.1 < m ∧ x.2.length ≤ m ∧ ∀ v ∈ x.2, v.size ≤ m) :
    (bitEncode C).length ≤ C.length * (2 * (2 * m + 1 + m * (2 * m + 1)) + 1) := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons x C ih =>
    obtain ⟨lt, len, size⟩ := bounds x List.mem_cons_self
    have hs : x.1.size ≤ m := Nat.size_le.mpr (lt.trans Nat.lt_two_pow_self)
    have hb := (list_nat_encode_length_le x.2 m size).trans (Nat.mul_le_mul_right _ len)
    have tail := ih fun y hy => bounds y (List.mem_cons_of_mem _ hy)
    change (delimit (delimit (bitEncode x.1) ++ bitEncode x.2) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem short {x : Bits} {i : GeneralizedHypertreeWidthThreeInstance}
    (hx : bitDecode x = some i) (wf : WellFormed i)
    (yes : GeneralizedHypertreeWidthThreeFeasible i) :
    ∃ C, Accept i C ∧ (bitEncode C).length ≤ 13 * (x.length + 1) ^ 3 := by
  obtain ⟨C, h, len, bounds⟩ := complete wf yes
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  have hn : decodeNat p = i.1 := Option.some.inj hp
  have size : i.1.size ≤ p.length + 1 := by
    rw [← hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have total : i.2.flatten.length ≤ r.length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hr
  refine ⟨C, h, ?_⟩
  rw [List.length_append, length_delimit]
  set m := 2 * p.length + 1 + r.length + 1
  have count : C.length ≤ m := by omega
  have bound : ∀ y ∈ C, y.1 < m ∧ y.2.length ≤ m ∧ ∀ v ∈ y.2, v.size ≤ m := by
    intro y hy
    obtain ⟨lt, ly, range⟩ := bounds y hy
    exact ⟨by omega, by omega, fun v hv => (Nat.size_le_size (range v hv).le).trans (by omega)⟩
  apply (cert_length C m bound).trans
  have hm : 1 ≤ m := by omega
  have per : 2 * (2 * m + 1 + m * (2 * m + 1)) + 1 ≤ 13 * m ^ 2 := by nlinarith
  exact (Nat.mul_le_mul count per).trans (by apply le_of_eq; ring)

/-- **GENERALIZED HYPERTREE WIDTH AT MOST 3 belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem generalizedHypertreeWidthThree_mem_NP :
    generalizedHypertreeWidthThreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, poly, spec⟩ := verifier
  refine ⟨Polynomial.C 13 * (Polynomial.X + 1) ^ 3, V, poly, fun x => ?_⟩
  cases hx : bitDecode (α := GeneralizedHypertreeWidthThreeInstance) x with
  | none => simp [generalizedHypertreeWidthThreeDec, hx, spec]
  | some i =>
    simp only [generalizedHypertreeWidthThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨wf, yes⟩
      obtain ⟨C, ok, len⟩ := short hx wf yes
      exact ⟨bitEncode C, by simpa using len, (spec _ _).mpr ⟨i, C, hx, bitDecode_bitEncode _, ok⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨j, C, hj, -, ok⟩ := (spec _ _).mp hv
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact sound ok

end MetaMathlibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree
