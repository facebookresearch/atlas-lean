/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Quotient
public import CSLibExt.Computability.Languages.Congruences.Minimality
import Mathlib.Tactic

/-! # Repeating a letter in arbitrary language contexts -/

@[expose] public section
namespace LetterPeriod
open Finset Function

/-- **Right-equivalent states give identical acceptance verdicts on every continuation.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic runs and final-state acceptance. See `Cslib.Language.StateEquivalent`. -/
abbrev right {A Q : Type*} (M : DFA A Q) : Setoid Q := Setoid.ker M.acceptsFrom

/-- **The one-letter action advances the state on the quotient by continuation verdicts.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
word transitions. The quotient action is local. Defined here. -/
def act {A Q : Type*} (M : DFA A Q) (a : A) : Quotient (right M) → Quotient (right M) :=
  Quotient.map (fun p => M.step p a) (fun x y h =>
    (Cslib.Language.stateEquivalent_iff (M := M) (p := M.step x a) (q := M.step y a)).mpr
      fun w => (Cslib.Language.stateEquivalent_iff (M := M) (p := x) (q := y)).mp h (a :: w))

/-- **A repeat budget is safe if inserting the extra copies never changes a contextual verdict.**
The distinguished occurrence is already present. The prefix and suffix are arbitrary
and only the selected occurrence is lengthened.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic runs. This contextual stretch test is local. Defined here. -/
def Safe {A Q : Type*} (M : DFA A Q) (a : A) (d : Nat) := ∀ u v : List A,
  M.evalFrom M.start (u++a::v) ∈ M.accept ↔
    M.evalFrom M.start (u++a::(List.replicate d a++v)) ∈ M.accept

open scoped Classical in
/-- **Safe extra lengths are multiples of the joint period of all reachable letter successors.**
Discard unreachable starts, advance once by the chosen letter, then forget state
differences invisible to every suffix. A transient successor rules out every positive
extra length. Otherwise the least safe positive length is the least common multiple
of the successor periods. Zero extra letters always works.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
deterministic runs. The joint period and transient obstruction are local. Proved here. -/
theorem spectrum {A Q : Type*} [Fintype Q] (M : DFA A Q) (a : A) :
    let live := univ.filter (fun q => ∃ u,M.evalFrom M.start u=q)
    let tag := Quotient.mk (right M); let F := act M a
    let S := live.image (fun q => tag (M.step q a)); let D := S.lcm (minimalPeriod F)
    (∀ d,Safe M a d ↔ D ∣ d) ∧
      ((∃ d,0 < d ∧ Safe M a d) ↔ ∀ c ∈ S,c ∈ periodicPts F) ∧
      (D=0 → ∀ d,Safe M a d ↔ d=0) ∧ (0 < D → IsLeast {d | 0 < d ∧ Safe M a d} D) := by
  classical
  intro live tag F S D
  have cat (x : Q) (u v : List A) : M.evalFrom x (u++v)=M.evalFrom (M.evalFrom x u) v := by
    induction u generalizing x with | nil => rfl | cons b u ih => exact ih _
  have many (d x) : tag (M.evalFrom x (List.replicate d a))=F^[d] (tag x) := by
    induction d generalizing x with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply]; exact ih (M.step x a)
  have fixed (d) : Safe M a d ↔ ∀ c ∈ S,IsPeriodicPt F d c := by
    constructor
    · intro h c m; obtain ⟨q,qm,rfl⟩ := mem_image.mp m
      obtain ⟨u,rfl⟩ := (mem_filter.mp qm).2
      change F^[d] _=_; rw [←many]; apply Quotient.sound
      apply (Cslib.Language.stateEquivalent_iff (M := M)).mpr; intro v
      have e := (h u v).symm; rw [cat,cat] at e
      simpa only [DFA.evalFrom_cons,cat] using e
    · intro h u v; let q := M.evalFrom M.start u
      have qm : q ∈ live := mem_filter.mpr ⟨mem_univ _,⟨u,rfl⟩⟩
      have eq := h _ (mem_image_of_mem (fun t => tag (M.step t a)) qm)
      change F^[d] _=_ at eq; rw [←many] at eq
      have ans := (Cslib.Language.stateEquivalent_iff (M := M)).mp (Quotient.exact eq) v
      rw [cat,cat]; simp only [DFA.evalFrom_cons,cat]; exact ans.symm
  have law d : Safe M a d ↔ D ∣ d := by
    rw [fixed]; simp only [D,Finset.lcm_dvd_iff,isPeriodicPt_iff_minimalPeriod_dvd]
  have zero : D=0 ↔ ∃ c ∈ S,c ∉ periodicPts F := by
    rw [show D=S.lcm (minimalPeriod F) from rfl,Finset.lcm_eq_zero_iff]
    simp only [←minimalPeriod_pos_iff_mem_periodicPts,Nat.not_lt,nonpos_iff_eq_zero]
  refine ⟨law,⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨d,pos,safe⟩ c m; exact mem_periodicPts.mpr ⟨d,pos,(fixed d).1 safe c m⟩
  · intro h
    have pos : 0 < D := by
      by_contra! bad; obtain ⟨c,m,out⟩ := zero.1 (by omega); exact out (h c m)
    exact ⟨D,pos,(law _).2 dvd_rfl⟩
  · intro z d; rw [law,z,Nat.zero_dvd]
  · intro pos; exact ⟨⟨pos,(law _).2 dvd_rfl⟩,fun _ h => Nat.le_of_dvd h.1 ((law _).1 h.2)⟩

end LetterPeriod
