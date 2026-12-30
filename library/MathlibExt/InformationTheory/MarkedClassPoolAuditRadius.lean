/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Basic
import Mathlib.Tactic

namespace InformationTheory

private def solid {I : Type*} (P : I → I → Prop) (S : Set I) := ∀ i∈S,∀ j∈S,P i j
private def regroup {I : Type*} (P : I → I → Prop) (T : Set I) (i j : I) :=
  (i∈T ∧ j∈T) ∨ (i∉T ∧ j∉T ∧ P i j)

private theorem is_regroup {I : Type*} (P : I → I → Prop) (hp : Equivalence P) (T : Set I) :
    Equivalence (regroup P T) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i; by_cases h : i∈T
    · exact Or.inl ⟨h,h⟩
    · exact Or.inr ⟨h,h,hp.refl i⟩
  · rintro i j (⟨h,k⟩|⟨h,k,e⟩)
    · exact Or.inl ⟨k,h⟩
    · exact Or.inr ⟨k,h,hp.symm e⟩
  · rintro i j k (⟨hi,hj⟩|⟨hi,hj,p⟩) (⟨hj',hk⟩|⟨hj',hk,q⟩)
    · exact Or.inl ⟨hi,hk⟩
    · contradiction
    · contradiction
    · exact Or.inr ⟨hi,hk,hp.trans p q⟩

/-- **A two-class witness localizes an erroneous marked-pair verdict in pooled equality audits.**
Fix a reference partition and two named items. A menu tests sets of items, saying yes when all
members belong to one class, including empty or singleton tests. Allow any downward-closed
family of sets of changed test answers. A rival partition that reverses the verdict on the
named pair exists within those tolerances exactly when the following restricted edit works:
take a subset of the union of the two reference classes, make it a single class, and retain
the reference equivalence on its complement. The subset contains the first item, and contains
the second exactly when the reference verdict was negative. In fact every rival partition
that reverses the verdict on the pair, whatever the tolerances, has a restricted witness whose
changed answers form a subset of its own, for the entire menu.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §23.3.1, Remark 23.2(1), p. 451, for zero-error
confusability, which depends only on which outputs each input can produce.
Proved here: a marked-relation witness localized to two old classes for set-unanimity probes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem marked_class_pool_audit_radius {I J : Type*} (P : I → I → Prop) (hp : Equivalence P)
    (a b : I) (menu : J → Set I) (allow : Set J → Prop)
    (down : ∀ U V : Set J, U⊆V → allow V → allow U) :
    let yes := fun (Q : I → I → Prop) j => ∀ i∈menu j,∀ l∈menu j,Q i l
    let bad := fun Q => {j | ¬(yes P j ↔ yes Q j)}
    let edit := fun (T : Set I) i l => (i∈T ∧ l∈T) ∨ (i∉T ∧ l∉T ∧ P i l)
    let localizes := fun (T : Set I) => a∈T ∧ (b∈T ↔ ¬P a b) ∧ ∀ i∈T,P a i ∨ P b i
    (∀ Q,Equivalence Q → (Q a b ↔ ¬P a b) → ∃ T,localizes T ∧ bad (edit T)⊆bad Q) ∧
    ((∃ Q,Equivalence Q ∧ (Q a b ↔ ¬P a b) ∧ allow (bad Q)) ↔
      ∃ T,localizes T ∧ allow (bad (edit T))) := by
  classical
  let bad := fun (Q : I → I → Prop) => {j | ¬(solid P (menu j) ↔ solid Q (menu j))}
  let loc := fun (T : Set I) => a∈T ∧ (b∈T ↔ ¬P a b) ∧ ∀ i∈T,P a i ∨ P b i
  have find (Q : I → I → Prop) (hq : Equivalence Q) (flip : Q a b ↔ ¬P a b) :
      ∃ T,loc T ∧ bad (regroup P T)⊆bad Q := by
    let T := {i | (P a i ∨ P b i) ∧ Q a i}
    have closed {i j} (p : P i j) (q : Q i j) (inT : i∈T) : j∈T := by
      obtain ⟨h,ai⟩ := inT
      exact ⟨h.imp (fun z => hp.trans z p) (fun z => hp.trans z p),hq.trans ai q⟩
    refine ⟨T,⟨⟨Or.inl (hp.refl a),hq.refl a⟩,⟨fun h => flip.mp h.2,fun h =>
      ⟨Or.inr (hp.refl b),flip.mpr h⟩⟩,fun i h => h.1⟩,?_⟩
    intro j err both; apply err; constructor
    · intro p; have q := both.mp p; intro s hs t ht; by_cases hit : s∈T
      · exact Or.inl ⟨hit,closed (p s hs t ht) (q s hs t ht) hit⟩
      · exact Or.inr ⟨hit,fun z => hit (closed (p t ht s hs) (q t ht s hs) z),p s hs t ht⟩
    · intro r; by_cases has : ∃ i∈menu j,i∈T
      · obtain ⟨i,hi,it⟩ := has; have mem (s) (hs : s∈menu j) : s∈T := by
          rcases r i hi s hs with z|z
          · exact z.2
          · exact (z.1 it).elim
        apply both.mpr; intro s hs t ht
        exact hq.trans (hq.symm (mem s hs).2) (mem t ht).2
      · intro i hi l hl; rcases r i hi l hl with z|z
        · exact (has ⟨i,hi,z.1⟩).elim
        · exact z.2.2
  refine ⟨find,⟨?_,?_⟩⟩
  · rintro ⟨Q,hq,flip,ok⟩; obtain ⟨T,t,le⟩ := find Q hq flip
    exact ⟨T,t,down _ _ le ok⟩
  · rintro ⟨T,t,ok⟩; change loc T at t
    exact ⟨regroup P T,is_regroup P hp T,⟨fun e => e.elim (fun h => t.2.1.mp h.2)
      (fun h => (h.1 t.1).elim),fun h => Or.inl ⟨t.1,t.2.1.mpr h⟩⟩,ok⟩

end InformationTheory
