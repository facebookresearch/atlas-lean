/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SchreierTransversal
public import MathlibExt.RepresentationTheory.InducedCharacterCoinduced
public import Mathlib.Data.Set.Card
import Mathlib.Data.List.Shortlex

/-!
# Generator positions in a coset discovery tree

For a finite-index subgroup, the discovery edges account for one generator position per
nonroot right coset, even when the generating tuple contains repeated entries.

## References

* [A. Hulpke, *Notes on Computational Group Theory* (§I.4, Note I.19; §III.8, p. 82)][hulpke2010cgt]
-/

namespace Subgroup.RightTransversal

open Representation.InducedCharacter

variable {G : Type*} [Group G] {H : Subgroup G} {m : ℕ}

-- The most recent transition is at the head, so removing it recovers the parent word.
private def wordValue (s : Fin m → G) : List (Fin m) → G
  | [] => 1
  | i :: w => wordValue s w * s i

private abbrev endpoint (H : Subgroup G) (s : Fin m → G) (w : List (Fin m)) : RightCosets H :=
  Quotient.mk'' (wordValue s w)

private theorem cosetMul_cancel (q : RightCosets H) (g : G) :
    cosetMul (cosetMul q g) g⁻¹ = q := by
  induction q using Quotient.inductionOn' with
  | h x => simp only [cosetMul_mk, mul_inv_cancel_right]

-- The forward-reachable set is finite, so each generator permutes it and inverse steps stay in it.
private theorem endpoint_surjective [Finite (RightCosets H)] (s : Fin m → G)
    (hgen : closure (Set.range s) = ⊤) : Function.Surjective (endpoint H s) := by
  let R := Set.range (endpoint H s)
  have step (i : Fin m) : Set.BijOn (fun q ↦ cosetMul q (s i)) R R := by
    have forward : Set.MapsTo (fun q ↦ cosetMul q (s i)) R R := by
      rintro _ ⟨w, rfl⟩
      exact ⟨i :: w, rfl⟩
    apply ((Set.toFinite R).injOn_iff_bijOn_of_mapsTo forward).mp
    exact (Function.LeftInverse.injective (g := fun q ↦ cosetMul q (s i)⁻¹)
      (fun q ↦ cosetMul_cancel q (s i))).injOn
  intro q
  induction q using Quotient.inductionOn' with
  | h x =>
    have hx : x ∈ closure (Set.range s) := hgen ▸ mem_top x
    change Quotient.mk'' x ∈ R
    induction hx using closure_induction_right with
    | one => exact ⟨[], rfl⟩
    | mul_right x _ _ hi ih =>
      obtain ⟨i, rfl⟩ := hi
      exact (step i).mapsTo ih
    | mul_inv_cancel x _ _ hi ih =>
      obtain ⟨i, rfl⟩ := hi
      obtain ⟨p, hp, he⟩ := (step i).surjOn ih
      rwa [← cosetMul_mk, ← he, cosetMul_cancel]

-- A shortlex-minimal word stays minimal when its last transition is removed.
private theorem exists_parentClosed_words (s : Fin m → G)
    (hs : Function.Surjective (endpoint H s)) :
    ∃ word : RightCosets H → List (Fin m),
      (∀ q, endpoint H s (word q) = q) ∧ word (endpoint H s []) = [] ∧
      ∀ q i w, word q = i :: w → word (endpoint H s w) = w := by
  let fiber (q : RightCosets H) := {w | endpoint H s w = q}
  let wf := List.Shortlex.wf (wellFounded_lt (α := Fin m))
  let word q := wf.min (fiber q) (hs q)
  have sec (q) : endpoint H s (word q) = q := wf.min_mem (fiber q) (hs q)
  refine ⟨word, sec, wf.min_eq_of_forall_not_lt (s := fiber _) rfl
    (fun _ _ ↦ List.not_shortlex_nil_right), ?_⟩
  intro q i w hword
  apply wf.min_eq_of_forall_not_lt (s := fiber _) rfl
  intro v hv hlt
  have hq : endpoint H s (i :: w) = q := hword ▸ sec q
  have hvq : i :: v ∈ fiber q :=
    (congrArg (fun p ↦ cosetMul p (s i)) (show endpoint H s v = endpoint H s w from hv)).trans hq
  apply wf.not_lt_min (fiber q) hvq
  change List.Shortlex (· < ·) (i :: v) (word q)
  rw [hword]
  exact hlt.cons

private abbrev advance (s : Fin m → G) (p : RightCosets H × Fin m) : RightCosets H :=
  cosetMul p.1 (s p.2)

-- Exactly one final letter enters each nonroot coset; two equal generator values need not
-- be equal letters.
private theorem bijOn_wordEdges (s : Fin m → G) (word : RightCosets H → List (Fin m))
    (sec : Function.LeftInverse (endpoint H s) word) (hroot : word (endpoint H s []) = [])
    (hparent : ∀ q i w, word q = i :: w → word (endpoint H s w) = w) :
    Set.BijOn (advance s) {p | word (advance s p) = p.2 :: word p.1}
      {q | q ≠ endpoint H s []} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp he
    change word (advance s p) = _ at hp
    rw [he, hroot] at hp
    contradiction
  · intro p hp r hr he
    obtain ⟨hi, hw⟩ := List.cons.inj (hp.symm.trans ((congrArg word he).trans hr))
    exact Prod.ext (sec.injective hw) hi
  · intro q hq
    cases he : word q with
    | nil => exact (hq ((sec q).symm.trans (congrArg (endpoint H s) he))).elim
    | cons i w =>
      have hnext : advance s (endpoint H s w, i) = q :=
        (congrArg (endpoint H s) he).symm.trans (sec q)
      refine ⟨(endpoint H s w, i), ?_, hnext⟩
      change word (advance s (endpoint H s w, i)) = i :: word (endpoint H s w)
      rw [hnext, he, hparent q i w he]

-- Coset multiplication and Schreier reduction give the same representative on every edge.
private theorem rep_cosetMul (T : H.RightTransversal) (q : RightCosets H) (g : G) :
    T.2.rightQuotientEquiv (cosetMul q g) = T.schreierRep (T.2.rightQuotientEquiv q) g := by
  let t := T.2.rightQuotientEquiv q
  apply T.2.rightQuotientEquiv.eq_symm_apply.mp
  change cosetMul q g = Quotient.mk'' (T.schreierRep t g : G)
  calc
    cosetMul q g = Quotient.mk'' ((t : G) * g) :=
      congrArg (fun p ↦ cosetMul p g) (T.2.mk''_rightQuotientEquiv q).symm
    _ = _ := by
      apply Quotient.sound'
      rw [QuotientGroup.rightRel_r_eq_rightCosetEquivalence]
      exact T.2.rightCosetEquivalence_equiv_snd _

/-- **Counting the generator positions outside the coset tree.** If `s : Fin m → G`
generates `G` and `H` has finite index `n`, there are representatives rooted at the identity
coset and a discovery tree with one defining transition into each nonroot right coset.
A natural-valued depth increases along tree transitions, so these transitions form a rooted
tree reaching every coset. The chosen representatives have identity Schreier factors on the
tree transitions. Of the `n * m` coset–generator positions, the tree uses `n - 1`, leaving
exactly `n * m - (n - 1)` positions. Repeated entries of `s` retain their distinct indices;
only the tree positions are discarded, even if other positions also have identity factors.

Source: A. Hulpke, *Notes on Computational Group Theory*, Spring 2010, §I.4, Note I.19,
p. 10, and §III.8, the paragraph before Theorem III.30, p. 82:
https://www.math.colostate.edu/~hulpke/CGT/cgtnotes.pdf. -/
public theorem exists_cosetDiscoveryTree_ncard
    (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex]
    (m n : ℕ) (s : Fin m → G)
    (hgen : Subgroup.closure (Set.range s) = ⊤) (hindex : H.index = n) :
    let Q := Representation.InducedCharacter.RightCosets H
    let root : Q := Quotient.mk'' (1 : G)
    let next : Q × Fin m → Q := fun p ↦
      Representation.InducedCharacter.cosetMul p.1 (s p.2)
    ∃ (T : H.RightTransversal) (tree : Set (Q × Fin m)) (depth : Q → ℕ),
      let rep : Q ≃ (T : Set G) := T.2.rightQuotientEquiv
      (rep root : G) = 1 ∧
      Set.BijOn next tree {q | q ≠ root} ∧
      depth root = 0 ∧
      (∀ p ∈ tree, depth p.1 < depth (next p)) ∧
      (∀ p : Q × Fin m, rep (next p) = T.schreierRep (rep p.1) (s p.2)) ∧
      (∀ p ∈ tree, T.schreierFactor (rep p.1) (s p.2) = 1) ∧
      Nat.card (Q × Fin m) = n * m ∧
      tree.ncard = n - 1 ∧
      (Set.univ \ tree).ncard = n * m - (n - 1) := by
  intro Q root next
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  have finCosets : Finite Q := e.finite_iff.mpr inferInstance
  obtain ⟨word, sec, hroot, hparent⟩ :=
    exists_parentClosed_words s (endpoint_surjective (H := H) s hgen)
  let tree : Set (Q × Fin m) := {p | word (next p) = p.2 :: word p.1}
  have bij : Set.BijOn next tree {q | q ≠ root} := bijOn_wordEdges s word sec hroot hparent
  let value (q : Q) := wordValue s (word q)
  let T : H.RightTransversal := ⟨Set.range value, isComplement_range_right sec⟩
  have hrep (q : Q) : (T.2.rightQuotientEquiv q : G) = value q :=
    IsComplement.rightQuotientEquiv_apply (f := value) sec q
  have cardQ : Nat.card Q = n := (Nat.card_congr e).trans hindex
  have cardPos : Nat.card (Q × Fin m) = n * m := by rw [Nat.card_prod, cardQ, Nat.card_fin]
  have cardTree : tree.ncard = n - 1 := by
    rw [bij.ncard_eq]
    change ({root}ᶜ : Set Q).ncard = n - 1
    rw [Set.ncard_compl, cardQ, Set.ncard_singleton]
  refine ⟨T, tree, fun q ↦ (word q).length, ?_, bij, ?_, ?_, ?_, ?_, cardPos, cardTree, ?_⟩
  · change (T.2.rightQuotientEquiv root : G) = 1
    rw [hrep]
    exact congrArg (wordValue s) hroot
  · exact congrArg List.length hroot
  · intro p hp
    change word (next p) = _ at hp
    simp [hp]
  · exact fun p ↦ rep_cosetMul T p.1 (s p.2)
  · intro p hp
    apply T.2.equiv_fst_eq_one_of_mem_of_one_mem H.one_mem
    refine ⟨next p, ?_⟩
    rw [hrep]
    exact congrArg (wordValue s) hp
  · rw [Set.sdiff_eq, Set.univ_inter, Set.ncard_compl, cardPos, cardTree]

end Subgroup.RightTransversal
