/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.PartitionAssembly
public import MathlibExt.GraphTheory.PlanarQueueNumber.BoundaryGrouping

/-! # A nine-label junction made from the boundary and three new vertical paths -/

namespace PlanarQueueNumber

open Set SimpleGraph

private theorem layer_inj {V : Type*} {G : SimpleGraph V} {r a b : V} (T : BFSParents G r)
    {p : G.Walk a b}
    (h : T.Up p) : Set.InjOn (fun v => G.dist v r) {v | v ∈ p.support} := by
  intro x hx y hy he
  induction p with
  | nil => exact (Walk.mem_support_nil_iff.mp hx).trans (Walk.mem_support_nil_iff.mp hy).symm
  | cons e p ih =>
    have hpair := List.pairwise_cons.mp (T.up_pairwise h)
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · exact hx.trans hy.symm
    · subst x; exact ((hpair.1 y hy).ne he.symm).elim
    · subst y; exact ((hpair.1 x hx).ne he).elim
    · exact ih h.2 hx hy

private theorem up_trim {V : Type*} {G : SimpleGraph V} {r a b : V} (T : BFSParents G r)
    {p : G.Walk a b}
    (h : T.Up p) : T.Up p.dropLast := by
  induction p with
  | nil => trivial
  | cons e p ih =>
    cases p with
    | nil => trivial
    | cons e' tail => exact ⟨h.1,ih h.2⟩

private theorem leg_sources {V : Type*} {G K : SimpleGraph V} {D : Set V} {a b : V} (p : G.Walk a b)
    (h : Along (fun u w => u ∉ D ∧ K.Adj u w) p) {x : V} (hx : x ∈ p.support.dropLast) : x ∈
      K.support \ D := by
  induction p with
  | nil => simp at hx
  | cons e p ih =>
    rw [Walk.support_cons,List.dropLast_cons_of_ne_nil p.support_ne_nil] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.2.mem_support_left,h.1.1⟩
    · exact ih h.2 hx

/-- **Junction of three first-contact legs.** Add the three open first-contact legs (their
terminal boundary vertices removed) to a boundary with at most six labels. If its inherited labels
cannot collide with interior vertex identifiers, each new leg is exactly one new vertical class
and the root uses at most nine labels. -/
public theorem junction_of_legs {V : Type} {G K : SimpleGraph V} {r : V} (T : BFSParents G r)
    {D : Set V} (old : V → V) (hd : D ⊆ K.support) (small : (old '' D).encard ≤ 6)
    (reserve : ∀ x ∈ D, old x ∉ K.support \ D)
    (thin : ∀ x ∈ D, ∀ y ∈ D, G.dist x r = G.dist y r → old x = old y → x = y)
    {t s : Fin 3 → V} (Q : ∀ i, G.Walk (t i) (s i)) (up : ∀ i, T.Up (Q i))
    (inside : ∀ i, Along (fun u w => u ∉ D ∧ K.Adj u w) (Q i)) (color : V → Fin 3)
    (paint : ∀ i x, x ∈ (Q i).support → color x = i) :
    ∃ J : Junction T K D old 8, J.J = D ∪ {x | ∃ i, x ∈ (Q i).support.dropLast} ∧
      ∀ i x, x ∈ (Q i).support.dropLast → J.label x = t i := by
  classical
  let S (i : Fin 3) : Set V := {x | x ∈ (Q i).support.dropLast}
  let L x := if h : ∃ i, x ∈ S i then t h.choose else old x
  let B := D ∪ {x | ∃ i, x ∈ S i}
  have location (i) {x} (h : x ∈ S i) := leg_sources _ (inside i) h
  have head (i) {x} (h : x ∈ S i) : t i ∈ S i := by
    change x ∈ (Q i).support.dropLast at h
    have hn : ¬(Q i).Nil := by intro hn; simp [Walk.nil_iff_support_eq.mp hn] at h
    change t i ∈ (Q i).support.dropLast
    rw [← (Q i).support_dropLast hn]; exact (Q i).dropLast.start_mem_support
  have unique (i j) {x} (hx : x ∈ S i) (hy : x ∈ S j) : i = j :=
    (paint i x ((Q i).support.dropLast_subset hx)).symm.trans (paint j x
      ((Q j).support.dropLast_subset hy))
  have fresh (i) {x} (hx : x ∈ S i) := location i (head i hx)
  have oldL {x} (hx : x ∈ D) : L x = old x := by
    have hn : ¬ ∃ i, x ∈ S i := fun ⟨i,hi⟩ => (location i hi).2 hx
    exact dite_eq_right hn
  have newL (i) {x} (hx : x ∈ S i) : L x = t i := by
    have h : ∃ j, x ∈ S j := ⟨i,hx⟩
    simp only [L,dite_eq_left h,unique h.choose i h.choose_spec hx]
  have fib (i) {x} (hx : x ∈ S i) (y : V) : y ∈ S i ↔ y ∈ B ∧ L y = L x := by
    constructor
    · intro hy; exact ⟨Or.inr ⟨i,hy⟩,(newL i hy).trans (newL i hx).symm⟩
    · rintro ⟨hy,eq⟩
      rcases hy with hy | ⟨j,hy⟩
      · exact (reserve _ hy (by rw [← oldL hy,eq,newL i hx]; exact fresh i hx)).elim
      · have e : t j = t i := (newL j hy).symm.trans (eq.trans (newL i hx))
        have idx := (congrArg color e)
        rw [paint j _ (Q j).start_mem_support,paint i _ (Q i).start_mem_support] at idx
        exact idx ▸ hy
  have nlab : (L '' B).encard ≤ (8 : ℕ∞)+1 := by
    have sub : L '' B ⊆ old '' D ∪ Set.range t := by
      rintro z ⟨x,hx,rfl⟩
      rcases hx with hx | ⟨i,hx⟩
      · exact Or.inl ⟨x,hx,(oldL hx).symm⟩
      · exact Or.inr ⟨i,(newL i hx).symm⟩
    have n : (Set.range t).encard ≤ 3 := by
      simpa [Set.image_univ] using Set.encard_image_le t Set.univ
    exact (((Set.encard_mono sub).trans (Set.encard_union_le _ _)).trans (add_le_add small n)).trans
      (by norm_num)
  refine ⟨⟨B,L,nlab,?_,fun _ h => Or.inl h,fun _ h => oldL h,?_,?_,?_⟩,rfl,fun i _ h => newL i h⟩
  · rintro x (hx | ⟨i,hx⟩)
    · exact hd hx
    · exact (location i hx).1
  · rintro x ⟨hx,hn⟩
    obtain ⟨i,hi⟩ := hx.resolve_left hn
    exact (newL i hi) ▸ fresh i hi
  · rintro x ⟨hx,hn⟩
    obtain ⟨i,hi⟩ := hx.resolve_left hn
    have hnil : ¬(Q i).Nil := by
      intro h
      have eq := Walk.nil_iff_support_eq.mp h
      change x ∈ (Q i).support.dropLast at hi
      simp [eq] at hi
    refine ⟨_,_,(Q i).dropLast,up_trim T (up i),fun z => ?_⟩
    rw [(Q i).support_dropLast hnil]; exact fib i hi z
  · intro x hx y hy hL eq
    rcases hx with hx | ⟨i,hx⟩
    · rcases hy with hy | ⟨j,hy⟩
      · exact thin _ hx _ hy hL (by rwa [oldL hx,oldL hy] at eq)
      · have hf := fresh j hy
        exact (reserve _ hx (by rwa [← newL j hy,← eq,oldL hx] at hf)).elim
    · have hy' := (fib i hx y).mpr ⟨hy,eq.symm⟩
      exact layer_inj T (up i) ((Q i).support.dropLast_subset hx) ((Q i).support.dropLast_subset
        hy') hL

end PlanarQueueNumber
