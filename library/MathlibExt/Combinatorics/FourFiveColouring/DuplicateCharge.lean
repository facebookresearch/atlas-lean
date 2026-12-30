/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.BlockerDegree
public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateDiagrams
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Charge duplicate old witnesses to three- and four-label collision diagrams. -/

@[expose] public section

namespace FourFiveColouring

namespace DuplicateDiagrams

open Finset

private def collisions {α β : Type*} [DecidableEq β] (J : Finset α) (f : α → β) :=
  J.offDiag.filter fun p => f p.1 = f p.2

private theorem image_loss {α β : Type*} [DecidableEq β] (J : Finset α)
    (f : α → β) : J.card ≤ (J.image f).card + (collisions J f).card := by
  classical
  let C := collisions J f
  let B := C.image Prod.fst
  have hB : B ⊆ J := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_offDiag.mp (mem_filter.mp hp).1).1
  have inj : Set.InjOn f ↑(J \ B) := by
    intro x hx y hy he
    by_contra hn
    apply (mem_sdiff.mp hx).2
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,hn⟩,he⟩,rfl⟩
  have hg : (J \ B).card ≤ (J.image f).card := (card_image_of_injOn inj).symm.le.trans
    (card_le_card (image_subset_image sdiff_subset))
  have hb : B.card ≤ C.card := card_image_le
  have h := card_sdiff_add_card_eq_card hB
  change J.card ≤ (J.image f).card + C.card
  omega

/-- **Link of a root in the conflict system.** Take $S\setminus\{e\}$ for every conflict $S$
containing the specified root $e$, identifying repeated sets.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def triples {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (e : E) :=
  (C.filter (e ∈ ·)).image (·.erase e)

/-- **Uniformity of the rooted family.** If every member of the original finite conflict system
has size four, every member of the link of $e$ has size three.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem triples_uniform {E : Type*} [DecidableEq E] (C : Finset (Finset E))
    (hC : ∀ S ∈ C, S.card = 4) (e : E) : ∀ s ∈ triples C e, s.card = 3 := by
  intro s hs
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
  rw [card_erase_of_mem (mem_filter.mp hT).2, hC T (mem_filter.mp hT).1]

private def witnessed {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (M : Finset E)
    (k : ℕ) := (rows F k).filter fun u => need u ⊆ M

/-- **Charging repeated residual pairs.** For any four-uniform conflict family and any old and
available sets, the original conflict count yielding pairs through $e$ is at most the distinct
residual-pair count plus the counts of ordered rooted collision diagrams requiring three or four
labels, respectively, all already old.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem originals_le {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (hC : ∀ S ∈ C, S.card = 4)
    (M H : Finset E) (e : E) :
    (RootedPairs.originals C M H e).card ≤ (RootedPairs.pairs C M H e).card +
      ((rows (triples C e) 3).filter fun u => need u ⊆ M).card +
      ((rows (triples C e) 4).filter fun u => need u ⊆ M).card := by
  classical
  let J := RootedPairs.originals C M H e
  let f (S : Finset E) := S \ M
  let F := triples C e
  have memE {S : Finset E} (hS : S ∈ J) : e ∈ S := (mem_sdiff.mp (mem_filter.mp hS).2.1).1
  have root {S : Finset E} (hS : S ∈ J) : S.erase e ∈ F :=
    mem_image.mpr ⟨S,mem_filter.mpr ⟨(mem_filter.mp hS).1, memE hS⟩,rfl⟩
  have single (S : Finset E) (hS : S ∈ J) : ∃ b, (f S).erase e = {b} := by
    apply card_eq_one.mp
    rw [card_erase_of_mem (mem_filter.mp hS).2.1,(mem_filter.mp hS).2.2.2]
  let b (S : Finset E) := if h : S ∈ J then (single S h).choose else e
  have spec {S : Finset E} (hs : S ∈ J) : (f S).erase e = {b S} := by
    simpa only [b, dite_eq_left hs] using (single S hs).choose_spec
  let tag (p : Finset E × Finset E) : Row E := (b p.1,p.1.erase e,p.2.erase e)
  have sub : ∀ p ∈ collisions J f, tag p ∈ witnessed F M 3 ∪ witnessed F M 4 := by
    rintro ⟨R,S⟩ hp
    obtain ⟨ho,heq⟩ := mem_filter.mp hp
    obtain ⟨hr,hs,hne⟩ := mem_offDiag.mp ho
    change f R = f S at heq
    let u := tag (R,S)
    have hb : b R ∈ (f R).erase e := spec hr ▸ mem_singleton_self _
    have hb' : b R ∈ (f S).erase e := heq ▸ hb
    have mem_er {T : Finset E} (h : b R ∈ (f T).erase e) : b R ∈ T.erase e :=
      mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_sdiff.mp (mem_erase.mp h).2).1⟩
    have key (T : Finset E) (h : f T = f R) (x : E) (hx : x ∈ T.erase e) (hn : x ≠ b R) :
        x ∈ M := by
      by_contra hnot
      have hm : x ∈ (f T).erase e := mem_erase.mpr ⟨(mem_erase.mp hx).1,
        mem_sdiff.mpr ⟨(mem_erase.mp hx).2,hnot⟩⟩
      rw [h,spec hr] at hm
      exact hn (mem_singleton.mp hm)
    have old : need u ⊆ M := by
      intro x hx
      obtain ⟨hn,hm⟩ := mem_erase.mp hx
      exact (mem_union.mp hm).elim (fun h => key R rfl x h hn) (fun h => key S heq.symm x h hn)
    have distinct : R.erase e ≠ S.erase e := by
      intro h
      apply hne
      simpa only [insert_erase (memE hr),insert_erase (memE hs)] using congrArg (insert e) h
    have h₁ : (R.erase e).card = 3 := triples_uniform C hC e _ (root hr)
    have h₂ : (S.erase e).card = 3 := triples_uniform C hC e _ (root hs)
    have hsm : (R.erase e).card < (R.erase e ∪ S.erase e).card := by
      by_contra! hh
      have he : R.erase e = R.erase e ∪ S.erase e := eq_of_subset_of_card_le subset_union_left hh
      apply distinct
      exact (eq_of_subset_of_card_le (he ▸ subset_union_right) (by omega)).symm
    have hI : 0 < (R.erase e ∩ S.erase e).card :=
      card_pos.mpr ⟨b R,mem_inter.mpr ⟨mem_er hb,mem_er hb'⟩⟩
    have hi := card_union_add_card_inter (R.erase e) (S.erase e)
    have grad : (need u).card = 3 ∨ (need u).card = 4 := by
      change ((R.erase e ∪ S.erase e).erase (b R)).card = 3 ∨
        ((R.erase e ∪ S.erase e).erase (b R)).card = 4
      rw [card_erase_of_mem (mem_union_left _ (mem_er hb))]
      omega
    have put (k : ℕ) (h : (need u).card = k) : u ∈ witnessed F M k :=
      mem_filter.mpr ⟨mem_rows.mpr ⟨root hr,root hs,mem_er hb,mem_er hb',h⟩,old⟩
    exact grad.elim (fun h => mem_union_left _ (put 3 h)) (fun h => mem_union_right _ (put 4 h))
  have inj : Set.InjOn tag ↑(collisions J f) := by
    rintro ⟨R,S⟩ h ⟨P,Q⟩ h' he
    have h₁ := mem_offDiag.mp (mem_filter.mp h).1
    have h₂ := mem_offDiag.mp (mem_filter.mp h').1
    apply Prod.ext
    · simpa only [tag,insert_erase (memE h₁.1),insert_erase (memE h₂.1)] using
        congrArg (fun u : Row E => insert e u.2.1) he
    · simpa only [tag,insert_erase (memE h₁.2.1),insert_erase (memE h₂.2.1)] using
        congrArg (fun u : Row E => insert e u.2.2) he
  have hcol := (card_le_card_of_injOn tag sub inj).trans (card_union_le ..)
  rw [RootedPairs.pairs_eq_image]
  exact (image_loss J f).trans ((Nat.add_le_add_left hcol _).trans_eq (Nat.add_assoc ..).symm)

end DuplicateDiagrams

end FourFiveColouring
