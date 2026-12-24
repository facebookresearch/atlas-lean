/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.DehnPresentation
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Computability.Primrec.List

/-!
# Dehn's algorithm

For a Dehn presentation `(u j, v j)` on a finite alphabet, a replacement step turns a word
`l ++ u j ++ r` into `l ++ v j ++ r`. Every step shortens the word, so a word `w` admits at most
`w.length` steps in a row. The steps keep the element of the presented group that a word
represents, and the Dehn condition gives a step on every nonempty word that represents `1`. So a
word reached from `w` on which no step applies is empty exactly when `w` represents `1`.

To decide the word problem on words over `Fin n`, the rules are renamed along a numbering of the
alphabet, and a primitive recursive run applies, as long as one applies and at most
`w.length + 1` times, the first rule that applies at the leftmost possible position.

## Main result

* `IsDehnPresentation.dehn_algorithm`: Dehn's algorithm stops after at most `w.length` steps,
  ends at the empty word exactly when `w` represents `1`, and the word problem of the presented
  group is solvable.
-/

public section

namespace MetaMathlibExt

open PresentedGroup
open MathlibExt.GroupTheory.WordProblemSolvableShared (WordProblemSolvable)

local notation "rels(" u "," v ")" =>
  Set.range (fun j ↦ FreeGroup.mk (u j) * (FreeGroup.mk (v j))⁻¹)

section Run

variable {α : Type*} [DecidableEq α]

-- The first rule `(p, q)` of `R` whose left side `p` begins the word, applied there.
private def rewriteHead (R : List (List α × List α)) (w : List α) : Option (List α) :=
  R.foldr (fun p o => if w.take p.1.length = p.1 then some (p.2 ++ w.drop p.1.length) else o)
    none

-- `rewriteHead` at the leftmost position of the word where it applies.
private def rewriteFirst (R : List (List α × List α)) : List α → Option (List α)
  | [] => rewriteHead R []
  | a :: t => rewriteHead R (a :: t) <|> (rewriteFirst R t).map (a :: ·)

-- One run step: `rewriteFirst`, or nothing when no rule applies.
private def rewriteStep (R : List (List α × List α)) (x : List α) : List α :=
  (rewriteFirst R x).getD x

-- Rewrite with `rewriteFirst` as long as a rule applies, at most `w.length + 1` times.
private def rewriteRun (R : List (List α × List α)) (w : List α) : List α :=
  (rewriteStep R)^[w.length + 1] w

private theorem rewriteHead_some {R : List (List α × List α)} {w w' : List α}
    (h : rewriteHead R w = some w') : ∃ p ∈ R, ∃ r, w = p.1 ++ r ∧ w' = p.2 ++ r := by
  induction R with
  | nil => simp [rewriteHead] at h
  | cons p R ih =>
    simp only [rewriteHead, List.foldr_cons] at h
    by_cases hp : w.take p.1.length = p.1
    · rw [ite_eq_left hp, Option.some.injEq] at h
      refine ⟨p, by simp, w.drop p.1.length, ?_, h.symm⟩
      conv_lhs => rw [← List.take_append_drop p.1.length w, hp]
    · rw [ite_eq_right hp] at h
      obtain ⟨q, hq, r, h₁, h₂⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, r, h₁, h₂⟩

private theorem rewriteHead_none {R : List (List α × List α)} {w : List α}
    (h : rewriteHead R w = none) : ∀ p ∈ R, ∀ r, w ≠ p.1 ++ r := by
  induction R with
  | nil => simp
  | cons p R ih =>
    simp only [rewriteHead, List.foldr_cons] at h
    by_cases hp : w.take p.1.length = p.1
    · rw [ite_eq_left hp] at h
      exact absurd h (by simp)
    · rw [ite_eq_right hp] at h
      intro q hq r hw
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp (by rw [hw]; simp)
      · exact ih h q hq r hw

private theorem rewriteFirst_some {R : List (List α × List α)} {w w' : List α}
    (h : rewriteFirst R w = some w') :
    ∃ p ∈ R, ∃ l r, w = l ++ p.1 ++ r ∧ w' = l ++ p.2 ++ r := by
  induction w generalizing w' with
  | nil =>
    obtain ⟨p, hp, r, h₁, h₂⟩ := rewriteHead_some h
    exact ⟨p, hp, [], r, by simpa using h₁, by simpa using h₂⟩
  | cons a t ih =>
    rw [rewriteFirst] at h
    cases hh : rewriteHead R (a :: t) with
    | some x =>
      rw [hh] at h
      obtain ⟨p, hp, r, h₁, h₂⟩ := rewriteHead_some hh
      have hx : x = w' := Option.some.inj h
      exact ⟨p, hp, [], r, by simpa using h₁, by simpa [← hx] using h₂⟩
    | none =>
      rw [hh] at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨p, hp, l, r, h₁, h₂⟩ := ih hy
      exact ⟨p, hp, a :: l, r, by simp [h₁], by simp [h₂]⟩

private theorem rewriteFirst_none {R : List (List α × List α)} {w : List α}
    (h : rewriteFirst R w = none) : ∀ p ∈ R, ∀ l r, w ≠ l ++ p.1 ++ r := by
  induction w with
  | nil =>
    intro p hp l r hw
    have h₀ := List.append_eq_nil_iff.1 hw.symm
    have hl : l = [] := (List.append_eq_nil_iff.1 h₀.1).1
    subst hl
    exact rewriteHead_none h p hp r (by simpa using hw)
  | cons a t ih =>
    rw [rewriteFirst] at h
    cases hh : rewriteHead R (a :: t) with
    | some x => rw [hh] at h; exact absurd h (by simp)
    | none =>
      rw [hh] at h
      have ht : rewriteFirst R t = none := Option.map_eq_none_iff.1 h
      intro p hp l r hw
      cases l with
      | nil => exact rewriteHead_none hh p hp r (by simpa using hw)
      | cons b l =>
        simp only [List.cons_append, List.cons.injEq] at hw
        exact ih ht p hp l r hw.2

-- If every rule shortens, `rewriteRun` ends at a word on which no rule applies.
private theorem rewriteFirst_rewriteRun {R : List (List α × List α)}
    (hR : ∀ p ∈ R, p.2.length < p.1.length) (w : List α) :
    rewriteFirst R (rewriteRun R w) = none := by
  have key (k : ℕ) : rewriteFirst R ((rewriteStep R)^[k] w) = none ∨
      ((rewriteStep R)^[k] w).length + k ≤ w.length := by
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      cases hx : rewriteFirst R ((rewriteStep R)^[k] w) with
      | none =>
        left
        rw [rewriteStep, hx, Option.getD_none, hx]
      | some x =>
        rw [rewriteStep, hx, Option.getD_some]
        rcases ih with h | h
        · rw [hx] at h
          exact absurd h (by simp)
        · obtain ⟨p, hp, l, r, h₁, h₂⟩ := rewriteFirst_some hx
          have := hR p hp
          right
          rw [h₁] at h
          rw [h₂]
          simp only [List.length_append] at h ⊢
          omega
  rcases key (w.length + 1) with h | h
  · exact h
  · omega

-- Each run step is a rewrite with a rule of `R`, or no step at all.
private theorem rewriteRun_reach (R : List (List α × List α)) (w : List α) :
    Relation.ReflTransGen (fun x y => ∃ p ∈ R, ∃ l r, x = l ++ p.1 ++ r ∧ y = l ++ p.2 ++ r)
      w (rewriteRun R w) := by
  have key (k : ℕ) : Relation.ReflTransGen
      (fun x y => ∃ p ∈ R, ∃ l r, x = l ++ p.1 ++ r ∧ y = l ++ p.2 ++ r) w
        ((rewriteStep R)^[k] w) := by
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      cases hx : rewriteFirst R ((rewriteStep R)^[k] w) with
      | none =>
        rw [rewriteStep, hx, Option.getD_none]
        exact ih
      | some x =>
        rw [rewriteStep, hx, Option.getD_some]
        exact ih.tail (rewriteFirst_some hx)
  exact key _

private theorem primrec_rewriteHead [Primcodable α] (R : List (List α × List α)) :
    Primrec (rewriteHead R) := by
  open Primrec in
  have hc : PrimrecPred fun q : List α × (List α × List α) × Option (List α) =>
      q.1.take q.2.1.1.length = q.2.1.1 :=
    Primrec.eq.comp (list_take.comp (list_length.comp (fst.comp (fst.comp snd))) fst)
      (fst.comp (fst.comp snd))
  have hs : Primrec fun q : List α × (List α × List α) × Option (List α) =>
      some (q.2.1.2 ++ q.1.drop q.2.1.1.length) :=
    option_some.comp (list_append.comp (snd.comp (fst.comp snd))
      (list_drop.comp (list_length.comp (fst.comp (fst.comp snd))) fst))
  have hh : Primrec₂ fun (w : List α) (b : (List α × List α) × Option (List α)) =>
      if w.take b.1.1.length = b.1.1 then some (b.1.2 ++ w.drop b.1.1.length) else b.2 :=
    Primrec.ite hc hs (snd.comp snd)
  exact (list_foldr (const R) (const none) hh).of_eq fun w => rfl

private theorem primrec_rewriteFirst [Primcodable α] (R : List (List α × List α)) :
    Primrec (rewriteFirst R) := by
  open Primrec in
  have hh : Primrec₂ fun (_ : List α) (b : α × List α × Option (List α)) =>
      (rewriteHead R (b.1 :: b.2.1) <|> b.2.2.map (b.1 :: ·)) :=
    option_orElse.comp
      ((primrec_rewriteHead R).comp (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))))
      (option_map (snd.comp (snd.comp snd))
        (list_cons.comp₂ ((fst.comp snd).comp₂ Primrec₂.left) Primrec₂.right))
  refine (list_rec Primrec.id (const (rewriteHead R [])) hh).of_eq fun w => ?_
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [rewriteFirst, ← ih]
    rfl

private theorem primrec_rewriteRun [Primcodable α] (R : List (List α × List α)) :
    Primrec (rewriteRun R) :=
  Primrec.nat_iterate (Primrec.succ.comp Primrec.list_length) Primrec.id
    ((Primrec.option_getD.comp (primrec_rewriteFirst R) Primrec.id).comp Primrec.snd)

end Run

namespace IsDehnPresentation

variable {S ι : Type*}

/-- **Dehn's algorithm.** Let $S$ be a finite set and let $(u_j, v_j)_{j \in J}$, indexed by a
finite set $J$, be a Dehn presentation on $S$: $J$ is nonempty, each word $v_j$ is shorter than
$u_j$, and every nonempty word that represents $1$ in the group
$G = \langle S \mid u_j v_j^{-1}\ (j \in J)\rangle$ contains some $u_j$ as a block of consecutive
letters. Here a word is a finite sequence of letters $s$ and $s^{-1}$ with $s \in S$, taken as
written, without free reduction, and $|w|$ is the number of letters of a word $w$. A replacement
step turns a word $l\,u_j\,r$ into the word $l\,v_j\,r$. Then:

* every sequence of replacement steps that starts at a word $w$ has at most $|w|$ steps;
* from every word $w$, zero or more replacement steps lead to a word that contains no $u_j$;
* a word $w'$ that is obtained from a word $w$ by zero or more replacement steps and contains no
  $u_j$ is empty exactly when $w$ represents $1$ in $G$;
* the word problem of $G$ with respect to $S$ is solvable: for every numbering $e$ of $S$ by
  $0, \dots, n - 1$, an algorithm decides, given a word in the letters $0, \dots, n - 1$ and their
  inverses, whether the word obtained by renaming its letters through $e$ represents $1$ in $G$.

Source: derived here.
-/
theorem dehn_algorithm [Finite S] [Finite ι] {u v : ι → List (S × Bool)}
    (h : IsDehnPresentation u v) :
    (∀ (w : List (S × Bool)) (ws : List (List (S × Bool))),
      (w :: ws).IsChain (fun x y => ∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) →
        ws.length ≤ w.length) ∧
    (∀ w : List (S × Bool), ∃ w', Relation.ReflTransGen
        (fun x y => ∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) w w' ∧
      ∀ j l r, w' ≠ l ++ u j ++ r) ∧
    (∀ w w' : List (S × Bool), Relation.ReflTransGen
        (fun x y => ∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) w w' →
      (∀ j l r, w' ≠ l ++ u j ++ r) →
        (w' = [] ↔ mk rels(u, v) (FreeGroup.mk w) = 1)) ∧
    ∀ (n : ℕ) (e : Fin n ≃ S),
      WordProblemSolvable ((PresentedGroup.mk rels(u, v)).comp (FreeGroup.map e)) := by
  classical
  obtain ⟨-, hshort, hdehn⟩ := h
  -- A step keeps the represented element.
  have hstep : ∀ x y : List (S × Bool), (∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) →
      mk rels(u, v) (FreeGroup.mk y) = mk rels(u, v) (FreeGroup.mk x) := by
    rintro x y ⟨j, l, r, rfl, rfl⟩
    have hrel : mk rels(u, v) (FreeGroup.mk (u j)) = mk rels(u, v) (FreeGroup.mk (v j)) := by
      have h1 := PresentedGroup.one_of_mem (rels := rels(u, v)) (Set.mem_range_self j)
      rwa [map_mul, map_inv, mul_inv_eq_one] at h1
    simp only [← FreeGroup.mul_mk, map_mul, hrel]
  have hreach : ∀ x y : List (S × Bool), Relation.ReflTransGen
      (fun x y => ∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) x y →
      mk rels(u, v) (FreeGroup.mk y) = mk rels(u, v) (FreeGroup.mk x) := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hbc ih => exact (hstep _ _ hbc).trans ih
  have hcorrect : ∀ w w' : List (S × Bool), Relation.ReflTransGen
      (fun x y => ∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) w w' →
      (∀ j l r, w' ≠ l ++ u j ++ r) →
        (w' = [] ↔ mk rels(u, v) (FreeGroup.mk w) = 1) := by
    intro w w' hw ht
    rw [← hreach w w' hw]
    constructor
    · rintro rfl
      rw [← FreeGroup.one_eq_mk, map_one]
    · intro h1
      by_contra hne
      obtain ⟨j, l, r, hjl⟩ := hdehn w' hne h1
      exact ht j l r hjl
  refine ⟨?_, ?_, hcorrect, ?_⟩
  · intro w ws hc
    induction ws generalizing w with
    | nil => simp
    | cons w₁ ws ih =>
      rw [List.isChain_cons_cons] at hc
      obtain ⟨⟨j, l, r, rfl, rfl⟩, hc⟩ := hc
      have h₁ := ih _ hc
      have h₂ := hshort j
      simp only [List.length_append, List.length_cons] at h₁ ⊢
      omega
  · intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      by_cases hw : ∃ j l r, w = l ++ u j ++ r
      · obtain ⟨j, l, r, rfl⟩ := hw
        have h₂ := hshort j
        obtain ⟨w', hr, ht⟩ := ih (l ++ v j ++ r).length
          (by simp only [List.length_append] at hn ⊢; omega) _ rfl
        exact ⟨w', Relation.ReflTransGen.head ⟨j, l, r, rfl, rfl⟩ hr, ht⟩
      · simp only [not_exists] at hw
        exact ⟨w, Relation.ReflTransGen.refl, hw⟩
  · intro n e
    let _ := Fintype.ofFinite ι
    -- Rename the rules into words over `Fin n`.
    let g : S × Bool → Fin n × Bool := fun x => (e.symm x.1, x.2)
    let f : Fin n × Bool → S × Bool := fun x => (e x.1, x.2)
    have hfg : ∀ x : List (S × Bool), (x.map g).map f = x := fun x => by
      simp [List.map_map, Function.comp_def, f, g]
    have hgf : ∀ x : List (Fin n × Bool), (x.map f).map g = x := fun x => by
      simp [List.map_map, Function.comp_def, f, g]
    let R : List (List (Fin n × Bool) × List (Fin n × Bool)) :=
      (Finset.univ : Finset ι).toList.map fun j => ((u j).map g, (v j).map g)
    have hR : ∀ p ∈ R, p.2.length < p.1.length := by
      intro p hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      simpa using hshort j
    -- A rewrite with a renamed rule is a replacement step on the renamed words.
    have hmap : ∀ x y : List (Fin n × Bool),
        (∃ p ∈ R, ∃ l r, x = l ++ p.1 ++ r ∧ y = l ++ p.2 ++ r) →
        ∃ j l r, x.map f = l ++ u j ++ r ∧ y.map f = l ++ v j ++ r := by
      rintro x y ⟨p, hp, l, r, rfl, rfl⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨j, l.map f, r.map f, by simp [hfg], by simp [hfg]⟩
    -- No renamed rule applies to `x` exactly when no `u j` occurs in the renamed word.
    have hstop : ∀ x : List (Fin n × Bool), (∀ p ∈ R, ∀ l r, x ≠ l ++ p.1 ++ r) →
        ∀ j l r, x.map f ≠ l ++ u j ++ r := by
      intro x hx j l r hjl
      refine hx ((u j).map g, (v j).map g) (List.mem_map.2 ⟨j, by simp, rfl⟩) (l.map g)
        (r.map g) ?_
      rw [← hgf x, hjl]
      simp
    refine (Primrec.eq.comp (primrec_rewriteRun R) (Primrec.const [])).computablePred.of_eq
      fun w => ?_
    rw [MonoidHom.comp_apply, FreeGroup.map.mk]
    have hrun : Relation.ReflTransGen
        (fun x y => ∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) (w.map f)
          ((rewriteRun R w).map f) :=
      Relation.ReflTransGen.lift
        (p := fun x y => ∃ j l r, x = l ++ u j ++ r ∧ y = l ++ v j ++ r) (List.map f)
        (fun x y hxy => hmap x y hxy) _ _ (rewriteRun_reach R w)
    have hend := hstop _ (rewriteFirst_none (rewriteFirst_rewriteRun hR w))
    rw [← hcorrect _ _ hrun hend, List.map_eq_nil_iff]

end IsDehnPresentation

end MetaMathlibExt
