/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Certifying independence by reading membership bits -/

@[expose] public section
namespace MatroidProbe
open Finset

/-- **A certificate fixes the independence verdict for every completion of the observed bits.**
The input subset is unrestricted. A query tells whether one named element belongs
to the input, not whether an auxiliary subset is independent.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies input-coordinate
certificates. The matroid predicate is local. Defined here. -/
def Cert {I : Type*} [DecidableEq I] (M : Matroid I) (X Q : Finset I) :=
  ∀ Y : Finset I,Y ∩ Q=X ∩ Q → (M.Indep (Y : Set I) ↔ M.Indep (X : Set I))

open scoped Classical in
/-- **Base extensions and contained circuits classify the economical probe sets.**
On an independent input, the inclusion-minimal certificates are the complements of
bases containing the input; all have the same size. On a dependent input, they are
precisely the contained circuits, with minimum size the shortest such circuit. Thus
positive minimum certificates are counted by extending bases and negative minimum
certificates by shortest contained circuits. The ground is the whole finite type.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines certificate
complexity. The two matroid descriptions are local. Proved here. -/
theorem describe {I : Type*} [Fintype I] [DecidableEq I] (M : Matroid I) (ground : M.E = Set.univ)
    (X : Finset I) :
    let minimal := fun Q => Cert M X Q ∧ ∀ R ⊆ Q,Cert M X R → Q ⊆ R
    let bases := (univ : Finset (Finset I)).filter (fun (B : Finset I) =>
      M.IsBase (B : Set I) ∧ X ⊆ B)
    let circuits := X.powerset.filter (fun (C : Finset I) => M.IsCircuit (C : Set I))
    let best := fun k => (univ : Finset (Finset I)).filter (fun Q => Cert M X Q ∧ Q.card=k)
    let costs := {k | ∃ Q : Finset I,Cert M X Q ∧ Q.card=k}
    (M.Indep (X : Set I) → bases.Nonempty ∧ (∀ Q,minimal Q ↔ Qᶜ ∈ bases) ∧
      ∀ B ∈ bases,let k := Fintype.card I-B.card
        IsLeast costs k ∧ (best k).card=bases.card) ∧
    (¬M.Indep (X : Set I) → circuits.Nonempty ∧ (∀ Q,minimal Q ↔ Q ∈ circuits) ∧
      ∃ k,IsLeast costs k ∧ best k=circuits.filter (fun C => C.card=k)) := by
  classical
  intro minimal bases circuits best costs
  have extend {S : Finset I} (h : M.Indep (S : Set I)) :
      ∃ B : Finset I,M.IsBase (B : Set I) ∧ S ⊆ B := by
    obtain ⟨B,base,sub⟩ := h.exists_isBase_superset; exact ⟨B.toFinset,by simpa,by simpa using sub⟩
  have subcirc {S : Finset I} (h : ¬M.Indep (S : Set I)) :
      ∃ C : Finset I,C ⊆ S ∧ M.IsCircuit (C : Set I) := by
    obtain ⟨C,sub,circ⟩ := (M.dep_iff.mpr ⟨h,by simp [ground]⟩).exists_isCircuit_subset
    exact ⟨C.toFinset,by simpa using sub,by simpa⟩
  have bm (B : Finset I) : B ∈ bases ↔ M.IsBase (B : Set I) ∧ X ⊆ B := by simp [bases]
  have cm (C : Finset I) : C ∈ circuits ↔ C ⊆ X ∧ M.IsCircuit (C : Set I) := by simp [circuits]
  have positive (ind : M.Indep (X : Set I)) (Q) : Cert M X Q ↔ ∃ B ∈ bases,Bᶜ ⊆ Q := by
    constructor
    · intro c; let top := X ∪ Qᶜ; have eq : top ∩ Q=X ∩ Q := by ext i; simp [top]; tauto
      obtain ⟨B,b,sub⟩ := extend ((c top eq).2 ind)
      refine ⟨B,(bm _).2 ⟨b,subset_union_left.trans sub⟩,?_⟩
      intro i m; by_contra no; exact (mem_compl.mp m) (sub (mem_union_right _ (mem_compl.mpr no)))
    · rintro ⟨B,m,sub⟩ Y eq; refine ⟨fun _ => ind,fun _ => ((bm _).1 m).1.indep.subset ?_⟩
      intro i im; change i ∈ B; by_contra no; have q := sub (mem_compl.mpr no)
      have both : i ∈ Y ∩ Q := mem_inter.mpr ⟨im,q⟩
      rw [eq] at both; exact no (((bm _).1 m).2 (mem_inter.mp both).1)
  have negative (dep : ¬M.Indep (X : Set I)) (Q) : Cert M X Q ↔ ∃ C ∈ circuits,C ⊆ Q := by
    constructor
    · intro c; have no : ¬M.Indep (↑(X ∩ Q) : Set I) := fun h => dep ((c _ (by simp)).1 h)
      obtain ⟨C,sub,v⟩ := subcirc no
      exact ⟨C,(cm _).2 ⟨sub.trans inter_subset_left,v⟩,sub.trans inter_subset_right⟩
    · rintro ⟨C,m,sub⟩ Y eq; refine ⟨?_,fun h => (dep h).elim⟩; intro hy; exfalso
      apply ((cm _).1 m).2.not_indep (hy.subset ?_); intro i im
      have both := mem_inter.mpr ⟨((cm _).1 m).1 im,sub im⟩
      rw [←eq] at both; exact (mem_inter.mp both).1
  have same {B D} (b : B ∈ bases) (d : D ∈ bases) : B.card=D.card := by
    exact_mod_cast (by simpa only [Set.encard_coe_eq_coe_finsetCard] using
      ((bm _).1 b).1.encard_eq_encard_of_isBase ((bm _).1 d).1 : (B.card:ENat)=D.card)
  constructor
  · intro ind; obtain ⟨B,base,sub⟩ := extend ind; refine ⟨⟨B,(bm _).2 ⟨base,sub⟩⟩,?_,?_⟩
    · intro Q; constructor
      · rintro ⟨ok,least⟩; obtain ⟨D,dm,dq⟩ := (positive ind Q).1 ok
        have eq : Q=Dᶜ := Subset.antisymm (least _ dq ((positive ind _).2 ⟨D,dm,Subset.rfl⟩)) dq
        simpa [eq] using dm
      · intro m; refine ⟨(positive ind _).2 ⟨Qᶜ,m,by simp⟩,?_⟩; intro R rq cert
        obtain ⟨D,d,dr⟩ := (positive ind _).1 cert
        have eq := same d m; have s := card_le_card dr; rw [card_compl,eq,card_compl] at s
        exact (eq_of_subset_of_card_le rq (by have := card_le_univ Q; omega)) ▸ Subset.rfl
    · intro D dm k
      have least {Q} (h : Cert M X Q) : k ≤ Q.card := by
        obtain ⟨B,b,sub⟩ := (positive ind _).1 h; have z := card_le_card sub
        rwa [card_compl,same b dm] at z
      have mincert {Q} : Q ∈ best k ↔ Qᶜ ∈ bases := by
        simp only [best,mem_filter,mem_univ,true_and]; constructor
        · rintro ⟨h,sz⟩; obtain ⟨F,f,sub⟩ := (positive ind _).1 h
          have e : Fᶜ=Q := eq_of_subset_of_card_le sub (by rw [sz,card_compl,same f dm])
          simpa [←e] using f
        · intro m; refine ⟨(positive ind _).2 ⟨Qᶜ,m,by simp⟩,?_⟩
          have z := same m dm; rw [card_compl] at z; dsimp [k]; have := card_le_univ Q; omega
      refine ⟨⟨⟨Dᶜ,(positive ind _).2 ⟨D,dm,Subset.rfl⟩,card_compl _⟩,?_⟩,?_⟩
      · rintro _ ⟨Q,c,rfl⟩; exact least c
      · exact card_bij' (fun Q _ => Qᶜ) (fun B _ => Bᶜ)
          (fun _ h => mincert.mp h) (fun B h => (mincert (Q:=Bᶜ)).mpr (by simpa using h))
          (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
  · intro dep; obtain ⟨C,sub,c⟩ := subcirc dep; have non : circuits.Nonempty := ⟨C,(cm _).2 ⟨sub,c⟩⟩
    refine ⟨non,?_,?_⟩
    · intro Q; constructor
      · rintro ⟨v,least⟩; obtain ⟨F,f,sub⟩ := (negative dep _).1 v
        have e := Subset.antisymm (least F sub ((negative dep _).2 ⟨F,f,Subset.rfl⟩)) sub; rwa [e]
      · intro m; refine ⟨(negative dep _).2 ⟨Q,m,Subset.rfl⟩,?_⟩; intro R rq v
        obtain ⟨C,cmem,cr⟩ := (negative dep _).1 v; have h := (cm _).1 cmem
        by_contra bad
        have proper : (C : Set I) ⊂ Q := lt_of_le_of_ne (show (C : Set I) ⊆ Q from cr.trans rq) (by
          intro e; have same : C=Q := Finset.coe_injective e; exact bad (same ▸ cr))
        exact h.2.not_indep (((cm _).1 m).2.ssubset_indep proper)
    · obtain ⟨F,f,minimal'⟩ := exists_min_image circuits Finset.card non
      have ok := (negative dep _).2 ⟨F,f,Subset.rfl⟩
      refine ⟨F.card,⟨⟨F,ok,rfl⟩,?_⟩,?_⟩
      · rintro _ ⟨Q,q,rfl⟩; obtain ⟨D,d,sub⟩ := (negative dep _).1 q
        exact (minimal' D d).trans (card_le_card sub)
      · ext Q; simp only [best,mem_filter,mem_univ,true_and]; constructor
        · rintro ⟨q,sz⟩; obtain ⟨D,d,sub⟩ := (negative dep _).1 q
          have eq := eq_of_subset_of_card_le sub (sz ▸ minimal' D d); exact ⟨eq ▸ d,sz⟩
        · rintro ⟨q,sz⟩; exact ⟨(negative dep _).2 ⟨Q,q,Subset.rfl⟩,sz⟩

end MatroidProbe
