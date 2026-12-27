/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Infix
public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # A finite dictionary of suffixes represents a prefix state -/

@[expose] public section
namespace DictionaryResidual

/-- **Remove a specified prefix from all matching dictionary entries.**
Entries not starting with the prefix contribute nothing. Empty suffixes remain, so a
prefix that is itself a listed word is distinguished from one having only longer matches.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.23 and 2.26, p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This constructs a
finite representation of the continuation language in the exercise. -/
def rest {A : Type*} [DecidableEq A] (d : Finset (List A)) (u : List A) :=
  d.biUnion fun w => if u <+: w then {w.drop u.length} else ∅

/-- **Collect the non-dead candidate states by traversing prefixes of dictionary words.**
Equal remaining dictionaries are merged by the finite-set image. The empty dictionary
of candidates is possible if there were no input entries, and the dead state itself is
handled separately by the reachability theorem.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.23 and 2.26, p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This inventory
refines regularity of finite languages to an explicit set of states. -/
def live {A : Type*} [DecidableEq A] (d : Finset (List A)) :=
  (d.biUnion fun w => w.inits.toFinset).image (rest d)

private theorem mem {A : Type*} [DecidableEq A] (d : Finset (List A)) (u x : List A) :
    x ∈ rest d u ↔ u++x ∈ d := by
  constructor
  · intro h; obtain ⟨w,m,j⟩ := Finset.mem_biUnion.mp h
    by_cases p : u <+: w
    · obtain ⟨v,rfl⟩ := p; have eq : x=v := by simpa using j
      simpa [eq] using m
    · simp [p] at j
  · intro h; apply Finset.mem_biUnion.mpr; exact ⟨u++x,h,by simp⟩

/-- **Two reachable prefix states coincide exactly when no continuation separates them.**
For any finite dictionary, the nonempty residuals are exactly the residuals of prefixes of
entries, so all nonempty reachable states occur in the finite inventory. Its size is a lower
bound for every equivalent DFA. If the alphabet is nonempty, some word has the empty residual,
even if the dictionary is empty. No sink is presumed reachable
for a dictionary containing the empty word over an empty alphabet.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.23 and 2.26, p. 88,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source asks about
finite languages and defines continuation equivalence. Exercise 2.28(1), p. 89: words that lead a
DFA accepting the language to the same state are related by the relation of Exercise 2.26; this
gives the lower bound. The suffix inventory and the dead-state qualification are obtained here.
-/
theorem inventory {A Q : Type*} [DecidableEq A] [Fintype Q] (d : Finset (List A)) (M : DFA A Q)
    (recognizes : ∀ x, x ∈ M.accepts ↔ x ∈ d) :
    (∀ u v, rest d u=rest d v ↔ ∀ x, u++x ∈ d ↔ v++x ∈ d) ∧
    (∀ R, R ∈ live d ↔ R.Nonempty ∧ ∃ u, R=rest d u) ∧
    (live d).card ≤ Fintype.card Q ∧ (Nonempty A → ∃ u, rest d u=∅) := by
  classical
  have eqv (u v : List A) : rest d u=rest d v ↔ ∀ x, u++x ∈ d ↔ v++x ∈ d := by
    constructor
    · intro e x; rw [←mem d u,←mem d v,e]
    · intro h; ext x; simp [mem,h]
  have inv (R : Finset (List A)) : R ∈ live d ↔ R.Nonempty ∧ ∃ u, R=rest d u := by
    constructor
    · intro h; obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨w,hw,j⟩ := Finset.mem_biUnion.mp m
      obtain ⟨v,rfl⟩ := (List.mem_inits _ _).1 (List.mem_toFinset.mp j)
      exact ⟨⟨v,(mem ..).2 hw⟩,u,rfl⟩
    · rintro ⟨⟨x,hx⟩,u,rfl⟩; apply Finset.mem_image.mpr; refine ⟨u,?_,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨u++x,(mem ..).1 hx,by simp [List.mem_inits]⟩
  let word (R : ↥(live d)) := ((inv R).1 R.property).2.choose
  have repr (R : ↥(live d)) : R.val=rest d (word R) := ((inv R).1 R.property).2.choose_spec
  refine ⟨eqv,inv,?_,?_⟩
  · have inj : Function.Injective (fun R => M.eval (word R)) := by
      intro R S e; apply Subtype.ext; rw [repr R,repr S]; apply (eqv ..).2; intro x
      rw [←recognizes,←recognizes]; change M.evalFrom M.start (_++_) ∈ M.accept ↔
        M.evalFrom M.start (_++_) ∈ M.accept
      rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]; exact Iff.of_eq (congrArg (fun q =>
        M.evalFrom q x ∈ M.accept) e)
    simpa using Fintype.card_le_of_injective _ inj
  · rintro ⟨a⟩; let L := d.sup List.length; refine ⟨List.replicate (L+1) a,?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro x hx
    have h := Finset.le_sup (f:=List.length) ((mem d (List.replicate (L+1) a) x).1 hx)
    simp only [List.length_append,List.length_replicate] at h; change L+1+x.length ≤ L at h; omega

end DictionaryResidual
