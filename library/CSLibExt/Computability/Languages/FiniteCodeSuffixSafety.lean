/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.Coding.UniquelyDecodable
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! # A finite safety certificate for unique codeword factorization -/

@[expose] public section
namespace CodeSuffix
open Finset InformationTheory

/-- **An initial remainder compares two distinct codewords at the first disagreement.**
One of the codewords must begin with the whole of the other.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2; §1.5, prefixes and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
word concatenation and prefixes. Defined here. -/
def Initial {A : Type*} (C : Finset (List A)) (r : List A) :=
  ∃ x ∈ C,∃ y ∈ C,x≠y ∧ y=x++r

/-- **A residual transition cancels one more codeword against the current remainder.**
Either the remainder or the new codeword can be longer; equality leaves an empty suffix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2; §1.5, prefixes and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the word and suffix relations. Defined here. -/
def Step {A : Type*} (C : Finset (List A)) (r s : List A) :=
  ∃ x ∈ C,r=x++s ∨ x=r++s

/-- **Unique factorization is equivalent to a finite closed set excluding the empty suffix.**
No word in the finite codebook may be empty. A collision between two different
sequences of codewords exists exactly when some initial remainder can reach the empty
word. A safe certificate may use only suffixes of actual codewords, must include all
initial remainders and must retain every possible next remainder. No finiteness of the
letter type is needed, and the empty codebook is allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words and concatenation, p. 2; §1.5, prefixes and suffixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies concatenation and suffixes. Proved here. -/
theorem criterion {A : Type*} [DecidableEq A] (C : Finset (List A)) (pos : [] ∉ C) :
    let pool := C.biUnion (fun w => w.tails.toFinset)
    let collision := ∃ r,Initial C r ∧ Relation.ReflTransGen (Step C) r []
    (¬IsUniquelyDecodable (C : Set (List A)) ↔ collision) ∧
    (IsUniquelyDecodable (C : Set (List A)) ↔ ∃ K ⊆ pool,[] ∉ K ∧
      (∀ r,Initial C r → r ∈ K) ∧ ∀ r ∈ K,∀ s,Step C r s → s ∈ K) := by
  classical
  intro pool collision
  let good := fun L : List (List A) => ∀ w ∈ L,w ∈ C
  let finish := fun r : List A => ∃ L R : List (List A),good L ∧ good R ∧ r++L.flatten=R.flatten
  have backward {r s} (e : Step C r s) (ok : finish s) : finish r := by
    obtain ⟨x,xm,h|h⟩ := e; all_goals obtain ⟨L,R,lg,rg,eq⟩ := ok
    · subst r; exact ⟨L,x::R,lg,by simpa [good] using And.intro xm rg,by simp [eq]⟩
    · subst x; exact ⟨R,(r++s)::L,rg,by simpa [good] using And.intro xm lg,by simp [eq]⟩
  have path (r) (L R : List (List A)) (lg : good L) (rg : good R) (eq : r++L.flatten=R.flatten) :
      Relation.ReflTransGen (Step C) r [] := by
    induction n : L.length+R.length using Nat.strong_induction_on generalizing L R r with
    | ind n ih =>
      by_cases e : r=[]; · subst r; exact .refl
      cases R with
      | nil => exact (e (List.append_eq_nil_iff.mp eq).1).elim
      | cons x xs =>
        have xm := rg x (by simp); have g : good xs := fun w m => rg w (by simp [m])
        change r++L.flatten=x++xs.flatten at eq
        rcases List.append_eq_append_iff.mp eq with ⟨s,h,k⟩|⟨s,h,k⟩
        · apply Relation.ReflTransGen.head (show Step C r s from ⟨x,xm,Or.inr h⟩)
          exact ih _ (by simp at n; omega) s xs L g lg k.symm rfl
        · apply Relation.ReflTransGen.head (show Step C r s from ⟨x,xm,Or.inl h⟩)
          exact ih _ (by simp at n; omega) s L xs lg g k.symm rfl
  have diff (L R : List (List A)) (lg : good L) (rg : good R) (eq : L.flatten=R.flatten)
      (ne : L≠R) :
      collision := by
    induction L generalizing R with
    | nil => cases R with
      | nil => exact (ne rfl).elim
      | cons y ys => have e : y=[] := by simpa using (List.append_eq_nil_iff.mp eq.symm).1
                     exact (pos (e ▸ rg y (by simp))).elim
    | cons x xs ih => cases R with
      | nil => have e : x=[] := (List.append_eq_nil_iff.mp eq).1
               exact (pos (e ▸ lg x (by simp))).elim
      | cons y ys =>
        have xm := lg x (by simp); have ym := rg y (by simp)
        have gx : good xs := fun w m => lg w (by simp [m])
        have gy : good ys := fun w m => rg w (by simp [m])
        change x++xs.flatten=y++ys.flatten at eq
        by_cases same : x=y
        · subst y; exact ih _ gx gy (List.append_cancel_left eq) (fun e => ne (e ▸ rfl))
        · rcases List.append_eq_append_iff.mp eq with ⟨s,h,k⟩|⟨s,h,k⟩
          · exact ⟨s,⟨x,xm,y,ym,same,h⟩,path s ys xs gy gx k.symm⟩
          · exact ⟨s,⟨y,ym,x,xm,Ne.symm same,h⟩,path s xs ys gx gy k.symm⟩
  have cert : ¬IsUniquelyDecodable (C : Set (List A)) ↔ collision := by
    constructor
    · intro bad; by_contra no; apply bad; intro L R lg rg eq; by_contra ne
      exact no (diff L R lg rg eq ne)
    · rintro ⟨r,⟨x,xm,y,ym,ne,eq⟩,reach⟩ ud
      have transfer {a b} (h : Relation.ReflTransGen (Step C) a b) : finish b → finish a := by
        induction h with | refl => exact id | tail _ s ih => exact ih ∘ backward s
      obtain ⟨L,R,lg,rg,done⟩ := transfer reach ⟨[],[],by simp [good],by simp [good],rfl⟩
      apply ne; have same := ud (x::R) (y::L) (by simpa [good] using And.intro xm rg)
        (by simpa [good] using And.intro ym lg) (by simp [eq,done]); exact (List.cons.inj same).1
  refine ⟨cert,?_⟩; constructor
  · intro ud; let K := pool.filter (fun s => ∃ r,Initial C r ∧ Relation.ReflTransGen (Step C) r s)
    refine ⟨K,filter_subset ..,fun m => (cert.2 (mem_filter.mp m).2) ud,?_,?_⟩
    · intro r h; obtain ⟨x,_,y,ym,_,eq⟩ := (show Initial C r from h)
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,ym,?_⟩,r,h,.refl⟩
      exact List.mem_toFinset.mpr ((List.mem_tails ..).2 ⟨x,eq.symm⟩)
    · intro r rm s e; obtain ⟨pm,a,seed,h⟩ := mem_filter.mp rm
      obtain ⟨w,wm,sm⟩ := mem_biUnion.mp pm
      obtain ⟨v,ve⟩ := (List.mem_tails ..).1 (List.mem_toFinset.mp sm)
      refine mem_filter.mpr ⟨?_,a,seed,h.tail e⟩; obtain ⟨x,xm,re|xe⟩ := e
      · apply mem_biUnion.mpr; refine ⟨w,wm,List.mem_toFinset.mpr ((List.mem_tails ..).2 ⟨v++x,?_⟩)⟩
        simpa [List.append_assoc,re] using ve
      · exact mem_biUnion.mpr ⟨x,xm,List.mem_toFinset.mpr ((List.mem_tails ..).2 ⟨r,xe.symm⟩)⟩
  · rintro ⟨K,_,safe,start,closed⟩; by_contra h; obtain ⟨r,ini,reach⟩ := cert.1 h; apply safe
    have walk {s} (h : Relation.ReflTransGen (Step C) r s) : s ∈ K := by
      induction h with | refl => exact start _ ini | tail _ step ih => exact closed _ ih _ step
    exact walk reach

end CodeSuffix
