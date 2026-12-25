/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSplits
public import Domains.Biology.ComputationalBiology.TBRKernelLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore

/-!
# Edge splits of raw trees

This list program computes the canonical edge splits from a raw tree in polynomial time.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open Cslib.Bioinformatics.Phylogenetics.BranchLengthScore (edgeSide_mem_edgeSplits)

/-! ### The programs -/

/- Membership of a natural number in a list. -/
def memN (z : ℕ) (R : List ℕ) : Bool :=
  decide (0 < (R.flatMap fun w => if decide (w = z) then [true] else []).length)

/- The pair `e` is not the edge `{u, v}`. -/
def avoidE (u v : ℕ) (e : ℕ × ℕ) : Bool :=
  !((decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u)))

/- One pass: add both ends of every listed edge other than `{u, v}` with an end reached. -/
def reachPass (u v : ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) : List ℕ :=
  R ++ es.flatMap fun e => if avoidE u v e && (memN e.1 R || memN e.2 R) then [e.1, e.2] else []

/- The vertices reached from `v` without the edge `{u, v}`, one pass per listed edge. -/
def reach (u v : ℕ) (es : List (ℕ × ℕ)) : List ℕ := (reachPass u v es)^[es.length] [v]

/- The taxa whose leaf is reached from `v` without the edge `{u, v}`, in increasing order. -/
def sideList (u v : ℕ) (es : List (ℕ × ℕ)) (ls : List ℕ) : List ℕ :=
  ls.zipIdx.flatMap fun p => if memN p.1 (reach u v es) then [p.2] else []

/- Both sides of every listed edge of the raw tree. -/
def splitsOf (t : TreeData) : List (List ℕ) :=
  t.2.1.flatMap fun e => [sideList e.1 e.2 t.2.1 t.2.2, sideList e.2 e.1 t.2.1 t.2.2]

/-! ### Their meaning -/

theorem memN_iff (z : ℕ) (R : List ℕ) : memN z R = true ↔ z ∈ R := by
  simp only [memN, decide_eq_true_eq, List.length_pos_iff, ne_eq, List.flatMap_eq_nil_iff,
    ite_eq_right_iff, reduceCtorEq, imp_false, not_forall, not_not, decide_eq_true_eq,
    exists_prop, exists_eq_right]

theorem avoidE_iff (u v : ℕ) (e : ℕ × ℕ) :
    avoidE u v e = true ↔ ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)) := by
  unfold avoidE
  by_cases h1 : e.1 = u <;> by_cases h2 : e.2 = v <;> by_cases h3 : e.1 = v <;>
    by_cases h4 : e.2 = u <;> simp [h1, h2, h3, h4]

theorem mem_reachPass {u v z : ℕ} {es : List (ℕ × ℕ)} {R : List ℕ} :
    z ∈ reachPass u v es R ↔ z ∈ R ∨ ∃ e ∈ es, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)) ∧
      (e.1 ∈ R ∨ e.2 ∈ R) ∧ (z = e.1 ∨ z = e.2) := by
  simp only [reachPass, List.mem_append, List.mem_flatMap]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨e, he, hz⟩
    split_ifs at hz with h
    · simp only [Bool.and_eq_true, avoidE_iff, Bool.or_eq_true, memN_iff] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      exact ⟨e, he, h.1, h.2, hz⟩
    · simp at hz
  · rintro ⟨e, he, h1, h2, hz⟩
    refine ⟨e, he, ?_⟩
    have hc : (avoidE u v e && (memN e.1 R || memN e.2 R)) = true := by
      simp only [Bool.and_eq_true, avoidE_iff, Bool.or_eq_true, memN_iff]
      exact ⟨h1, h2⟩
    simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    exact hz

theorem mem_sideList {u v x : ℕ} {es : List (ℕ × ℕ)} {ls : List ℕ} :
    x ∈ sideList u v es ls ↔ ∃ h : x < ls.length, ls[x] ∈ reach u v es := by
  simp only [sideList, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    split_ifs at hx with h
    · rw [List.mem_singleton] at hx
      subst hx
      rw [memN_iff] at h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zipIdx] at he
      rw [List.length_zipIdx] at hi
      subst he
      exact ⟨by simpa using hi, by simpa using h⟩
    · simp at hx
  · rintro ⟨hx, hr⟩
    refine ⟨(ls[x], x), List.mem_iff_getElem.mpr ⟨x, by simpa using hx, by simp⟩, ?_⟩
    simp only [(memN_iff _ _).mpr hr, ↓reduceIte, List.mem_singleton]

theorem sideList_canon (u v : ℕ) (es : List (ℕ × ℕ)) (ls : List ℕ) :
    (sideList u v es ls).Pairwise (· < ·) ∧ ∀ z ∈ sideList u v es ls, z < ls.length := by
  refine ⟨?_, fun z hz => (mem_sideList.mp hz).1⟩
  unfold sideList
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => by split_ifs <;> simp, ?_⟩
  have hz : ls.zipIdx.Pairwise (fun p q => p.2 < q.2) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij
  refine hz.imp fun {p q} hpq => ?_
  intro a ha b hb
  split_ifs at ha hb <;> simp_all

/-! ### Reaching one side of an edge -/

section Reach

variable {n : ℕ} {es : List (ℕ × ℕ)}

/- Crossing from the side of `v` to the side of `u` of the edge `u v` uses that edge. -/
theorem cross_edge {V : Type} {G : SimpleGraph V} (hG : G.IsTree) {u v a b : V} (huv : G.Adj u v)
    (hab : G.Adj a b) (ha : G.dist a v < G.dist a u) (hb : ¬ G.dist b v < G.dist b u) :
    a = v ∧ b = u := by
  have hb' : G.dist b v = G.dist b u + 1 := by
    rcases hG.dist_eq_dist_add_one_of_adj b huv with h | h <;> omega
  have ha' : G.dist a u = G.dist a v + 1 := by
    rcases hG.dist_eq_dist_add_one_of_adj a huv with h | h <;> omega
  have h := dist_add_dist_of_cross hG huv hb' ha'
  have hab1 : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab
  have hba1 : G.dist b a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab.symm
  have hva : G.dist v a = 0 := by omega
  have hav : a = v := (hG.connected.dist_eq_zero_iff.mp hva).symm
  subst hav
  have hbu : G.dist b u = 0 := by omega
  exact ⟨rfl, hG.connected.dist_eq_zero_iff.mp hbu⟩

theorem iterate_reachPass_mono (u v : ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) {j k : ℕ}
    (hjk : j ≤ k) {z : ℕ} (hz : z ∈ (reachPass u v es)^[j] R) :
    z ∈ (reachPass u v es)^[k] R := by
  induction hjk with
  | refl => exact hz
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact mem_reachPass.mpr (Or.inl ih)

variable {m : ℕ} {t : TreeData}

/- The reached vertices are those on the side of `v`. -/
theorem mem_reach_iff (h : IsPhyloTree m t) {u v : ℕ} (hu : u < t.1) (hv : v < t.1)
    (huv : (graph t).Adj ⟨u, hu⟩ ⟨v, hv⟩) (z : ℕ) :
    z ∈ reach u v t.2.1 ↔ ∃ hz : z < t.1,
      (graph t).dist ⟨z, hz⟩ ⟨v, hv⟩ < (graph t).dist ⟨z, hz⟩ ⟨u, hu⟩ := by
  have hG := h.isTree
  have hadj : ∀ e ∈ t.2.1, ∃ h1 : e.1 < t.1, ∃ h2 : e.2 < t.1,
      (graph t).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := by
    intro e he
    obtain ⟨h1, h2, hne, -⟩ := h.simple.2 e he
    exact ⟨h1, h2, by
      rw [graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩⟩
  constructor
  · -- soundness
    suffices ∀ k, ∀ z ∈ (reachPass u v t.2.1)^[k] [v], ∃ hz : z < t.1,
        (graph t).dist ⟨z, hz⟩ ⟨v, hv⟩ < (graph t).dist ⟨z, hz⟩ ⟨u, hu⟩ from this _ z
    intro k
    induction k with
    | zero =>
      intro z hz
      rw [Function.iterate_zero_apply, List.mem_singleton] at hz
      subst hz
      refine ⟨hv, ?_⟩
      rw [SimpleGraph.dist_self, SimpleGraph.dist_comm, SimpleGraph.dist_eq_one_iff_adj.mpr huv]
      exact Nat.one_pos
    | succ k ih =>
      intro z hz
      rw [Function.iterate_succ_apply', mem_reachPass] at hz
      rcases hz with hz | ⟨e, he, havoid, hin, hze⟩
      · exact ih z hz
      · obtain ⟨h1, h2, hae⟩ := hadj e he
        have side : ∀ {a b : Fin t.1}, (graph t).Adj a b →
            (graph t).dist a ⟨v, hv⟩ < (graph t).dist a ⟨u, hu⟩ →
            ¬ ((a : ℕ) = v ∧ (b : ℕ) = u) →
            (graph t).dist b ⟨v, hv⟩ < (graph t).dist b ⟨u, hu⟩ := by
          intro a b hab ha hn
          by_contra hb
          obtain ⟨rfl, rfl⟩ := cross_edge hG huv hab ha hb
          exact hn ⟨rfl, rfl⟩
        rcases hin with hin | hin
        · obtain ⟨_, hP⟩ := ih e.1 hin
          rcases hze with rfl | rfl
          · exact ⟨h1, hP⟩
          · exact ⟨h2, side hae hP (fun h => havoid (Or.inr h))⟩
        · obtain ⟨_, hP⟩ := ih e.2 hin
          rcases hze with rfl | rfl
          · exact ⟨h1, side hae.symm hP (fun h => havoid (Or.inl ⟨h.2, h.1⟩))⟩
          · exact ⟨h2, hP⟩
  · -- completeness
    rintro ⟨hz, hP⟩
    have key : ∀ d, ∀ w : Fin t.1, (graph t).dist w ⟨v, hv⟩ = d →
        (graph t).dist w ⟨v, hv⟩ < (graph t).dist w ⟨u, hu⟩ →
        (w : ℕ) ∈ (reachPass u v t.2.1)^[d] [v] := by
      intro d
      induction d with
      | zero =>
        intro w hd _
        have : w = ⟨v, hv⟩ := hG.connected.dist_eq_zero_iff.mp hd
        subst this
        exact List.mem_singleton_self _
      | succ d ih =>
        intro w hd hw
        have hne : w ≠ ⟨v, hv⟩ := by
          rintro rfl
          simp at hd
        obtain ⟨p, hwp, hp⟩ := SimpleGraph.exists_parent hG.connected hne
        rw [SimpleGraph.dist_comm (u := ⟨v, hv⟩) (v := p),
          SimpleGraph.dist_comm (u := ⟨v, hv⟩) (v := w)] at hp
        have hpu : (graph t).dist p ⟨v, hv⟩ < (graph t).dist p ⟨u, hu⟩ := by
          have := hG.connected.dist_triangle (u := w) (v := p) (w := ⟨u, hu⟩)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwp] at this
          omega
        have hpR := ih p (by omega) hpu
        rw [Function.iterate_succ_apply', mem_reachPass]
        right
        have hwu : ¬ (((w : ℕ) = u ∧ (p : ℕ) = v) ∨ ((w : ℕ) = v ∧ (p : ℕ) = u)) := by
          rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · have : w = ⟨u, hu⟩ := Fin.ext h1
            subst this
            simp at hw
          · exact hne (Fin.ext h1)
        have hwp' := hwp
        rw [graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hwp'
        rcases hwp'.2 with he | he
        · exact ⟨_, he, hwu, Or.inr hpR, Or.inl rfl⟩
        · refine ⟨_, he, fun h => hwu (h.elim (fun h => Or.inr ⟨h.2, h.1⟩)
            (fun h => Or.inl ⟨h.2, h.1⟩)), Or.inl hpR, Or.inr rfl⟩
    have hR := key _ ⟨z, hz⟩ rfl hP
    refine iterate_reachPass_mono u v t.2.1 [v] ?_ hR
    -- distances are below the number of listed edges
    have hcard := hG.card_edgeFinset
    have hle : (graph t).edgeFinset.card ≤ t.2.1.length := by
      have hn : 0 < t.1 := by omega
      let φ : ℕ × ℕ → Sym2 (Fin t.1) := fun e => s(⟨e.1 % t.1, Nat.mod_lt _ hn⟩,
        ⟨e.2 % t.1, Nat.mod_lt _ hn⟩)
      have hsub : (graph t).edgeFinset ⊆ t.2.1.toFinset.image φ := by
        intro x hx
        rw [SimpleGraph.mem_edgeFinset] at hx
        induction x using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, graph, Cslib.Complexity.Karp.edgeGraph,
            SimpleGraph.fromRel_adj] at hx
          rw [Finset.mem_image]
          rcases hx.2 with he | he
          · refine ⟨_, List.mem_toFinset.mpr he, ?_⟩
            simp [φ, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
          · refine ⟨_, List.mem_toFinset.mpr he, ?_⟩
            simp [φ, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Sym2.eq_swap]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        (List.toFinset_card_le _))
    have hdist : (graph t).dist ⟨z, hz⟩ ⟨v, hv⟩ < t.1 := by
      obtain ⟨q, hq, hl⟩ := hG.connected.exists_path_of_dist ⟨z, hz⟩ ⟨v, hv⟩
      have := hq.length_lt
      rw [Fintype.card_fin] at this
      omega
    rw [Fintype.card_fin] at hcard
    omega

end Reach

/-! ### Splits of raw trees -/

section Splits

variable {m : ℕ} {t : TreeData}

theorem finsetOf_sideList (h : IsPhyloTree m t) {u v : ℕ} (hu : u < t.1) (hv : v < t.1)
    (huv : (graph t).Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    finsetOf m (sideList u v t.2.1 t.2.2) = edgeSide (toTree h) ⟨u, hu⟩ ⟨v, hv⟩ := by
  ext x
  rw [mem_finsetOf, mem_sideList]
  simp only [edgeSide, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : (x : ℕ) < t.2.2.length := by rw [h.length]; exact x.isLt
  constructor
  · rintro ⟨_, hr⟩
    obtain ⟨hz, hP⟩ := (mem_reach_iff h hu hv huv _).1 hr
    exact hP
  · intro hP
    exact ⟨hx, (mem_reach_iff h hu hv huv _).2 ⟨h.lt _ (List.getElem_mem _), hP⟩⟩

theorem graph_adj_of_mem (h : IsPhyloTree m t) {e : ℕ × ℕ} (he : e ∈ t.2.1) :
    ∃ h1 : e.1 < t.1, ∃ h2 : e.2 < t.1, (graph t).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := by
  obtain ⟨h1, h2, hne, -⟩ := h.simple.2 e he
  exact ⟨h1, h2, by
    rw [graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩⟩

theorem mem_splitsOf_of_adj (h : IsPhyloTree m t) (p v : Fin t.1) (hadj : (graph t).Adj p v) :
    ∃ S ∈ splitsOf t, finsetOf m S = edgeSide (toTree h) p v := by
  have hadj' : p ≠ v ∧ (((p : ℕ), (v : ℕ)) ∈ t.2.1 ∨ ((v : ℕ), (p : ℕ)) ∈ t.2.1) := by
    have := hadj
    rw [graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at this
    exact this
  refine ⟨sideList p v t.2.1 t.2.2, ?_, finsetOf_sideList h p.isLt v.isLt hadj⟩
  rcases hadj'.2 with he | he
  · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩
  · exact List.mem_flatMap.mpr ⟨_, he, by simp⟩

/- The list program lists exactly the edge splits of the tree. -/
theorem listsSplits_splitsOf (h : IsPhyloTree m t) : ListsSplits (splitsOf t) (toTree h) := by
  intro A
  constructor
  · intro hA
    obtain ⟨⟨p, v⟩, hpv, rfl⟩ := Finset.mem_image.mp hA
    exact mem_splitsOf_of_adj h p v (Finset.mem_filter.mp hpv).2
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨e, he, hSe⟩ := List.mem_flatMap.mp hS
    obtain ⟨h1, h2, hadj⟩ := graph_adj_of_mem h he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSe
    rcases hSe with rfl | rfl
    · rw [finsetOf_sideList h h1 h2 hadj]
      exact edgeSide_mem_edgeSplits _ hadj
    · rw [finsetOf_sideList h h2 h1 hadj.symm]
      exact edgeSide_mem_edgeSplits _ hadj.symm

/- The listed splits are in canonical form. -/
theorem canon_splitsOf (h : IsPhyloTree m t) : Canon m (splitsOf t) := by
  intro S hS
  obtain ⟨e, -, hSe⟩ := List.mem_flatMap.mp hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hSe
  rcases hSe with rfl | rfl <;>
    exact ⟨(sideList_canon _ _ _ _).1, fun z hz => h.length ▸ (sideList_canon _ _ _ _).2 z hz⟩

end Splits

/-! ### The running time -/

theorem polyRaw_memN : PolyRaw (fun p : ℕ × List ℕ => memN p.1 p.2) := by
  have hf : PolyRaw (fun q : (ℕ × List ℕ) × ℕ =>
      if decide (q.2 = q.1.1) then [true] else ([] : List Bool)) :=
    PolyRaw.ite (PolyRaw.comp (f := fun q : (ℕ × List ℕ) × ℕ => (q.2, q.1.1))
        (g := fun r : ℕ × ℕ => decide (r.1 = r.2))
        (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.fst)) PolyRaw.natEq)
      (PolyRaw.singleton (PolyRaw.const true)) PolyRaw.nil
  have hm : PolyRaw (fun p : ℕ × List ℕ =>
      (p.2.flatMap fun w => if decide (w = p.1) then [true] else ([] : List Bool))) :=
    PolyRaw.listFlatMap (h := fun p : ℕ × List ℕ => p.2)
      (f := fun p w => if decide (w = p.1) then [true] else []) PolyRaw.snd hf
  exact PolyRaw.comp (f := fun p : ℕ × List ℕ =>
      (0, (p.2.flatMap fun w => if decide (w = p.1) then [true] else ([] : List Bool)).length))
    (g := fun r : ℕ × ℕ => decide (r.1 < r.2))
    (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.comp hm PolyRaw.length)) PolyRaw.natLt

/- Contexts of the reaching program: the two ends of the avoided edge and the edge list. -/
abbrev RCtx := ℕ × ℕ × List (ℕ × ℕ)

theorem polyRaw_reachPass :
    PolyRaw (fun p : RCtx × List ℕ => reachPass p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  -- the condition on one edge
  have hu : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.1.1.1) :=
    PolyRaw.comp (f := fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.1.1) (g := fun c : RCtx => c.1)
      (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst
  have hv : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.1.1.2.1) :=
    PolyRaw.comp (f := fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.1.1) (g := fun c : RCtx => c.2.1)
      (PolyRaw.comp PolyRaw.fst PolyRaw.fst) (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
  have he1 : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have he2 : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hR : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have eqN : ∀ {a b : (RCtx × List ℕ) × (ℕ × ℕ) → ℕ}, PolyRaw a → PolyRaw b →
      PolyRaw (fun q => decide (a q = b q)) := fun ha hb =>
    PolyRaw.comp (g := fun r : ℕ × ℕ => decide (r.1 = r.2)) (PolyRaw.pair ha hb) PolyRaw.natEq
  have memq : ∀ {a : (RCtx × List ℕ) × (ℕ × ℕ) → ℕ}, PolyRaw a →
      PolyRaw (fun q => memN (a q) q.1.2) := fun ha =>
    PolyRaw.comp (g := fun r : ℕ × List ℕ => memN r.1 r.2) (PolyRaw.pair ha hR) polyRaw_memN
  have havoid : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => avoidE q.1.1.1 q.1.1.2.1 q.2) :=
    (PolyRaw.boolOp (fun a _ => !a) (PolyRaw.boolOp (· || ·)
      (PolyRaw.boolOp (· && ·) (eqN he1 hu) (eqN he2 hv))
      (PolyRaw.boolOp (· && ·) (eqN he1 hv) (eqN he2 hu))) (PolyRaw.const true)).congr
      fun q => rfl
  have hc : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) =>
      avoidE q.1.1.1 q.1.1.2.1 q.2 && (memN q.2.1 q.1.2 || memN q.2.2 q.1.2)) :=
    PolyRaw.boolOp (· && ·) havoid (PolyRaw.boolOp (· || ·) (memq he1) (memq he2))
  have hfm : PolyRaw (fun p : RCtx × List ℕ => p.1.2.2.flatMap fun e =>
      if avoidE p.1.1 p.1.2.1 e && (memN e.1 p.2 || memN e.2 p.2) then [e.1, e.2] else []) :=
    PolyRaw.listFlatMap (h := fun p : RCtx × List ℕ => p.1.2.2)
      (f := fun p e => if avoidE p.1.1 p.1.2.1 e && (memN e.1 p.2 || memN e.2 p.2) then
        [e.1, e.2] else [])
      (PolyRaw.comp (f := fun p : RCtx × List ℕ => p.1) (g := fun c : RCtx => c.2.2)
        PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.snd))
      (PolyRaw.ite hc (PolyRaw.cons he1 (PolyRaw.singleton he2)) PolyRaw.nil)
  exact PolyRaw.append PolyRaw.snd hfm

theorem len_flatMap_pair_le (c : ℕ × ℕ → Bool) (es : List (ℕ × ℕ)) :
    (bitEncode (es.flatMap fun e => if c e then [e.1, e.2] else [])).length ≤
      (bitEncode es).length := by
  induction es with
  | nil => simp [PolyRaw.encode_nil]
  | cons e es ih =>
    rw [List.flatMap_cons, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append,
      List.length_append, length_delimit]
    have : (bitEncode (if c e then [e.1, e.2] else [])).length ≤
        2 * (bitEncode e).length + 1 := by
      split_ifs
      · simp only [PolyRaw.encode_cons, PolyRaw.encode_nil, List.append_nil, List.length_append,
          length_delimit, PolyRaw.encode_prod]
        omega
      · simp [PolyRaw.encode_nil]
    omega

theorem len_reachPass_le (u v : ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) :
    (bitEncode (reachPass u v es R)).length ≤ (bitEncode R).length + (bitEncode es).length := by
  unfold reachPass
  rw [PolyRaw.encode_append, List.length_append]
  have := len_flatMap_pair_le (fun e => avoidE u v e && (memN e.1 R || memN e.2 R)) es
  omega

theorem len_iterate_reachPass_le (u v : ℕ) (es : List (ℕ × ℕ)) (R : List ℕ) (k : ℕ) :
    (bitEncode ((reachPass u v es)^[k] R)).length ≤
      (bitEncode R).length + k * (bitEncode es).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := len_reachPass_le u v es ((reachPass u v es)^[k] R)
    rw [Nat.succ_mul]
    omega

/- One step of the reaching program, the context carried along. -/
def reachStep (q : (RCtx × List ℕ) × (ℕ × ℕ)) : RCtx × List ℕ :=
  (q.1.1, reachPass q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2)

theorem foldl_reachStep (c : RCtx × List ℕ) (l : List (ℕ × ℕ)) :
    l.foldl (fun c a => reachStep (c, a)) c =
      (c.1, (reachPass c.1.1 c.1.2.1 c.1.2.2)^[l.length] c.2) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.foldl_append, ih, List.length_append, List.length_singleton,
      Function.iterate_succ_apply']
    rfl

theorem polyRaw_reach : PolyRaw (fun c : RCtx => reach c.1 c.2.1 c.2.2) := by
  have hstep : PolyRaw reachStep :=
    PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) (PolyRaw.comp PolyRaw.fst polyRaw_reachPass)
  have hfold := PolyRaw.foldl hstep (Polynomial.X + Polynomial.X ^ 2) (fun c l => by
    obtain ⟨⟨u, v, es⟩, R⟩ := c
    rw [foldl_reachStep]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
    have hlen : ∀ {α β : Type} [MetaMathlibExt.BitstringEncoding α]
        [MetaMathlibExt.BitstringEncoding β] (a : α) (b : β),
        (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
      intro α β _ _ a b
      rw [PolyRaw.encode_pair, List.length_append, length_delimit]
    have hcl := hlen ((u, v, es), R) l
    have hc := hlen (u, v, es) R
    have hc1 := hlen u (v, es)
    have hc12 := hlen v es
    have hl := PolyRaw.length_le_encode_list l
    have h1 := len_iterate_reachPass_le u v es R l.length
    have hout := hlen (u, v, es) ((reachPass u v es)^[l.length] R)
    generalize hM : (bitEncode (((u, v, es), R), l)).length = M at hcl ⊢
    have h3 : l.length * (bitEncode es).length ≤ M * M :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [sq]
    omega)
  have hin : PolyRaw (fun c : RCtx => ((c, [c.2.1]), c.2.2)) :=
    PolyRaw.pair (PolyRaw.pair PolyRaw.id (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd
      PolyRaw.fst))) (PolyRaw.comp PolyRaw.snd PolyRaw.snd)
  refine (PolyRaw.comp (PolyRaw.comp hin hfold) PolyRaw.snd).congr fun c => ?_
  rw [foldl_reachStep]
  rfl

theorem polyRaw_sideList :
    PolyRaw (fun x : RCtx × List ℕ => sideList x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hR : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => reach q.1.1.1 q.1.1.2.1 q.1.1.2.2) :=
    PolyRaw.comp (f := fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.1.1)
      (g := fun c : RCtx => reach c.1 c.2.1 c.2.2)
      (PolyRaw.comp (f := fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.1)
        (g := fun x : RCtx × List ℕ => x.1) PolyRaw.fst PolyRaw.fst) polyRaw_reach
  have hp1 : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.2.1) :=
    PolyRaw.comp (f := fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.2)
      (g := fun r : ℕ × ℕ => r.1) PolyRaw.snd PolyRaw.fst
  have hp2 : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.2.2) :=
    PolyRaw.comp (f := fun q : (RCtx × List ℕ) × (ℕ × ℕ) => q.2)
      (g := fun r : ℕ × ℕ => r.2) PolyRaw.snd PolyRaw.snd
  have hm : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) =>
      memN q.2.1 (reach q.1.1.1 q.1.1.2.1 q.1.1.2.2)) :=
    PolyRaw.comp (f := fun q : (RCtx × List ℕ) × (ℕ × ℕ) =>
        (q.2.1, reach q.1.1.1 q.1.1.2.1 q.1.1.2.2))
      (g := fun r : ℕ × List ℕ => memN r.1 r.2) (PolyRaw.pair hp1 hR) polyRaw_memN
  have hf : PolyRaw (fun q : (RCtx × List ℕ) × (ℕ × ℕ) =>
      if memN q.2.1 (reach q.1.1.1 q.1.1.2.1 q.1.1.2.2) then [q.2.2] else []) :=
    PolyRaw.ite hm (PolyRaw.singleton hp2) PolyRaw.nil
  have hz : PolyRaw (fun x : RCtx × List ℕ => x.2.zipIdx) :=
    PolyRaw.comp (f := fun x : RCtx × List ℕ => x.2) (g := fun l : List ℕ => l.zipIdx)
      PolyRaw.snd PolyRaw.zipIdx
  exact (PolyRaw.listFlatMap (h := fun x : RCtx × List ℕ => x.2.zipIdx)
    (f := fun x p => if memN p.1 (reach x.1.1 x.1.2.1 x.1.2.2) then [p.2] else []) hz hf).congr
    fun x => rfl

theorem polyRaw_splitsOf : PolyRaw splitsOf := by
  have hes : PolyRaw (fun q : TreeData × (ℕ × ℕ) => q.1.2.1) :=
    PolyRaw.comp (f := fun q : TreeData × (ℕ × ℕ) => q.1) (g := fun t : TreeData => t.2.1)
      PolyRaw.fst (PolyRaw.comp (f := fun t : TreeData => t.2)
        (g := fun r : List (ℕ × ℕ) × List ℕ => r.1) PolyRaw.snd PolyRaw.fst)
  have hls : PolyRaw (fun q : TreeData × (ℕ × ℕ) => q.1.2.2) :=
    PolyRaw.comp (f := fun q : TreeData × (ℕ × ℕ) => q.1) (g := fun t : TreeData => t.2.2)
      PolyRaw.fst (PolyRaw.comp (f := fun t : TreeData => t.2)
        (g := fun r : List (ℕ × ℕ) × List ℕ => r.2) PolyRaw.snd PolyRaw.snd)
  have he1 : PolyRaw (fun q : TreeData × (ℕ × ℕ) => q.2.1) :=
    PolyRaw.comp (f := fun q : TreeData × (ℕ × ℕ) => q.2) (g := fun r : ℕ × ℕ => r.1)
      PolyRaw.snd PolyRaw.fst
  have he2 : PolyRaw (fun q : TreeData × (ℕ × ℕ) => q.2.2) :=
    PolyRaw.comp (f := fun q : TreeData × (ℕ × ℕ) => q.2) (g := fun r : ℕ × ℕ => r.2)
      PolyRaw.snd PolyRaw.snd
  have hs1 : PolyRaw (fun q : TreeData × (ℕ × ℕ) => sideList q.2.1 q.2.2 q.1.2.1 q.1.2.2) :=
    PolyRaw.comp (f := fun q : TreeData × (ℕ × ℕ) => ((q.2.1, q.2.2, q.1.2.1), q.1.2.2))
      (g := fun x : RCtx × List ℕ => sideList x.1.1 x.1.2.1 x.1.2.2 x.2)
      (PolyRaw.pair (PolyRaw.pair he1 (PolyRaw.pair he2 hes)) hls) polyRaw_sideList
  have hs2 : PolyRaw (fun q : TreeData × (ℕ × ℕ) => sideList q.2.2 q.2.1 q.1.2.1 q.1.2.2) :=
    PolyRaw.comp (f := fun q : TreeData × (ℕ × ℕ) => ((q.2.2, q.2.1, q.1.2.1), q.1.2.2))
      (g := fun x : RCtx × List ℕ => sideList x.1.1 x.1.2.1 x.1.2.2 x.2)
      (PolyRaw.pair (PolyRaw.pair he2 (PolyRaw.pair he1 hes)) hls) polyRaw_sideList
  have hh : PolyRaw (fun t : TreeData => t.2.1) :=
    PolyRaw.comp (f := fun t : TreeData => t.2) (g := fun r : List (ℕ × ℕ) × List ℕ => r.1)
      PolyRaw.snd PolyRaw.fst
  exact (PolyRaw.listFlatMap (h := fun t : TreeData => t.2.1)
    (f := fun t e => [sideList e.1 e.2 t.2.1 t.2.2, sideList e.2 e.1 t.2.1 t.2.2]) hh
    (PolyRaw.cons hs1 (PolyRaw.singleton hs2))).congr fun t => rfl

end WantedExt.Biology.TBRKernelWanted.Kernel
