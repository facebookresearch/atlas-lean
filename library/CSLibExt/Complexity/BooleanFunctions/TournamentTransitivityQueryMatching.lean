/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Certificates for a transitive tournament -/

@[expose] public section
namespace TournamentProbe
open Finset

/-- **The query positions are the unordered pairs of distinct ranks, written smaller first.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean input
coordinates. Defined here. -/
def pairs : Nat → Finset (Nat × Nat)
  | 0 => ∅ | n+1 => pairs n ∪ (range n).image (fun i => (i,n))

/-- **Each completion reverses just the selected edges of the reference order.**
In particular, the possible input tournaments are not promised transitive.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines a certificate by all
consistent inputs. Defined here. -/
def beats (F : Finset (Nat × Nat)) (a b : Nat) := a < b ∧ (a,b) ∉ F ∨ b < a ∧ (b,a) ∈ F

/-- **All completions are transitive exactly when the free edges are disjoint adjacent pairs.**
Take a transitive reference input and number its vertices in increasing order. A
long uninspected edge can alone create a triangle; two consecutive uninspected
edges sharing a vertex can also do so. These are the only obstructions. Thus at
most the floor of half the vertex count can remain free, and this number is
attainable. The conclusion concerns certificates of a positive input, not sorting
under the promise that all input comparisons come from an order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives certificate complexity.
The tournament characterization is local. Proved here. -/
theorem certificate (n : Nat) :
    let cert := fun H : Finset (Nat × Nat) => ∀ F ⊆ H,∀ i < n,∀ j < n,∀ k < n,
      beats F i j → beats F j k → beats F i k
    let matching := fun H : Finset (Nat × Nat) => (∀ e ∈ H,e.2=e.1+1) ∧
      ∀ i,(i,i+1) ∈ H → (i+1,i+2) ∉ H
    (∀ H ⊆ pairs n,cert H ↔ matching H) ∧
    IsLeast {m | ∃ H ⊆ pairs n,cert H ∧ (pairs n \ H).card=m} (n.choose 2-n/2) := by
  classical
  intro cert matching
  have mem (n a b) : (a,b) ∈ pairs n ↔ a < b ∧ b < n := by
    induction n with | zero => simp [pairs] | succ n ih => simp [pairs,ih]; omega
  have card (n) : (pairs n).card=n.choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have dis : Disjoint (pairs n) ((range n).image (fun i => (i,n))) := by
        apply disjoint_left.mpr; rintro ⟨x,y⟩ a b; obtain ⟨i,_,e⟩ := mem_image.mp b
        have := (mem n x y).1 a; simp at e; omega
      rw [pairs,card_union_of_disjoint dis,ih,
        card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
      simp [Nat.choose_succ_succ,Nat.add_comm]
  have crit (H) (sub : H ⊆ pairs n) : cert H ↔ matching H := by
    constructor
    · intro h; constructor
      · rintro ⟨a,b⟩ m; obtain ⟨ab,bn⟩ := (mem ..).1 (sub m); by_contra neq
        have gap : a+1 < b := by omega
        have t := h {(a,b)} (singleton_subset_iff.mpr m) a (by omega) (a+1) (by omega) b bn
        simp [beats,ab,gap] at t; omega
      · intro i a b; let F : Finset (Nat × Nat) := {(i,i+1),(i+1,i+2)}
        have bn := ((mem ..).1 (sub b)).2
        have fs : F ⊆ H := by
          intro z zm; rcases mem_insert.mp zm with rfl|eq; · exact a
          rw [mem_singleton.mp eq]; exact b
        have t := h F fs (i+2) bn (i+1) (by omega) i (by omega)
        simp [F,beats] at t
    · rintro ⟨short,dis⟩ F subF i _ j _ k _ h g
      have near {a b} (m : (a,b) ∈ F) : b=a+1 := short (a,b) (subF m)
      have no {a b c} (m : (a,b) ∈ F) (v : (b,c) ∈ F) : False := by
        have e := near m; have f := near v; subst b; subst c; exact dis a (subF m) (subF v)
      dsimp [beats] at h g ⊢; by_contra! bad; rcases h with h|h <;> rcases g with g|g <;> grind
  have cap (H) (sub : H ⊆ pairs n) (ok : matching H) : H.card≤n/2 := by
    obtain ⟨near,apart⟩ := ok; let L := H.image Prod.fst; let R := H.image Prod.snd
    have l : L.card=H.card := card_image_of_injOn (by
      rintro ⟨a,b⟩ h ⟨c,d⟩ g e; have := near _ h; have := near _ g; simp_all)
    have r : R.card=H.card := card_image_of_injOn (by
      rintro ⟨a,b⟩ h ⟨c,d⟩ g e; have := near _ h; have := near _ g; simp_all)
    have dis : Disjoint L R := by
      apply disjoint_left.mpr; intro x lm rm; obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp lm
      obtain ⟨⟨c,d⟩,g,e⟩ := mem_image.mp rm; have y := near _ h; have z := near _ g
      change d=a at e; change b=a+1 at y; change d=c+1 at z
      subst_vars; exact apart c g h
    have le : L ∪ R ⊆ range n := by
      intro x xm; rcases mem_union.mp xm with lm|rm
      · obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp lm; obtain ⟨ab,bn⟩ := (mem ..).1 (sub m)
        exact mem_range.mpr (by omega)
      · obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp rm; exact mem_range.mpr ((mem ..).1 (sub m)).2
    have bound := card_le_card le; rw [card_union_of_disjoint dis,l,r,card_range] at bound; omega
  let H := (range (n/2)).image (fun i => (2*i,2*i+1))
  have sub : H ⊆ pairs n := by
    rintro _ h; obtain ⟨i,m,rfl⟩ := mem_image.mp h; have := mem_range.mp m
    exact (mem ..).2 ⟨by omega,by omega⟩
  have match' : matching H := by
    constructor
    · intro e m; obtain ⟨i,_,rfl⟩ := mem_image.mp m; rfl
    · intro i m t; obtain ⟨j,_,e⟩ := mem_image.mp m; obtain ⟨k,_,f⟩ := mem_image.mp t
      simp at e f; omega
  have sz : H.card=n/2 := by
    dsimp only [H]; rw [card_image_of_injective,card_range]; intro i j h
    have e := congrArg Prod.fst h; simp at e; omega
  refine ⟨crit,⟨⟨H,sub,(crit _ sub).2 match',by rw [card_sdiff_of_subset sub,card,sz]⟩,?_⟩⟩
  rintro _ ⟨S,sm,ok,rfl⟩; rw [card_sdiff_of_subset sm,card]
  have := cap S sm ((crit _ sm).1 ok); omega

end TournamentProbe
