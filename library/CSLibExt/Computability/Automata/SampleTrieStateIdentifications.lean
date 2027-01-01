/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # State identifications consistent with a finite labelled prefix sample -/

@[expose] public section
namespace TrieFit
open Finset

/-- **A prefix coloring must respect sampled successors and separate opposite labels.**
Two observed prefixes of one color reading the same letter must lead to one color if
both extended words occur. Unsampled transitions impose no restriction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic state transitions and final verdicts, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic transitions and final states. Defined here. -/
def Compatible {A Q : Type*} (P Y N : Finset (List A)) (c : List A → Q) :=
  (∀ u ∈ P,∀ v ∈ P,∀ a,u++[a] ∈ P → v++[a] ∈ P → c u=c v → c (u++[a])=c (v++[a])) ∧
  ∀ u ∈ Y,∀ v ∈ N,c u≠c v

/-- **A machine fits the sample if it accepts its positive words and rejects its negatives.**
Unlabelled sampled prefixes need not have a prescribed verdict.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic state transitions and final verdicts, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
acceptance of words. Defined here. -/
def Fits {A B : Type*} (Y N : Finset (List A)) (M : DFA A B) :=
  (∀ w ∈ Y,w ∈ M.accepts) ∧ ∀ w ∈ N,w ∉ M.accepts

private theorem extend {A B : Type*} (P Y N : Finset (List A))
    (closed : ∀ w a, w ++ [a] ∈ P → w ∈ P) (yp : Y ⊆ P) (np : N ⊆ P) (f : List A → B) :
    Compatible P Y N f ↔
      ∃ M : DFA A B,((∀ w ∈ Y,w ∈ M.accepts) ∧ ∀ w ∈ N,w ∉ M.accepts) ∧ ∀ w ∈ P,M.eval w=f w := by
    classical
    constructor
    · rintro ⟨edges,labels⟩
      let step (q : B) (a : A) := if h : ∃ u ∈ P,f u=q ∧ u++[a] ∈ P
        then f (h.choose++[a]) else f []
      let M : DFA A B := ⟨step,f [],{q | ∃ w ∈ Y,f w=q}⟩
      have run (w) (m : w ∈ P) : M.eval w=f w := by
        induction w using List.reverseRecOn with
        | nil => rfl
        | append_singleton w a ih =>
          have wm := closed w a m; rw [DFA.eval_append_singleton,ih wm]; change step (f w) a=_
          have ex : ∃ u ∈ P,f u=f w ∧ u++[a] ∈ P := ⟨w,wm,rfl,m⟩
          dsimp only [step]; rw [dite_eq_left ex]; obtain ⟨um,eq,em⟩ := ex.choose_spec
          exact edges _ um _ wm a em m eq
      refine ⟨M,⟨?_,?_⟩,run⟩
      · intro w wm; change ∃ u ∈ Y,f u=M.eval w; exact ⟨w,wm,(run w (yp wm)).symm⟩
      · intro w wm; rintro ⟨v,vm,eq⟩; exact labels v vm w wm (eq.trans (run w (np wm)))
    · rintro ⟨M,⟨yes,no⟩,run⟩; constructor
      · intro u um v vm a ua va eq; rw [←run _ ua,←run _ va,DFA.eval_append_singleton,
          DFA.eval_append_singleton,run u um,run v vm,eq]
      · intro u um v vm eq; apply no v vm; have h := yes u um
        change M.eval v ∈ M.accept; change M.eval u ∈ M.accept at h
        rw [run _ (yp um),eq,←run _ (np vm)] at h; exact h

/-- **Compatibility exactly characterizes the state assignments of consistent automata.**
The finite sample contains the empty word, is closed under dropping the last letter,
and contains all labelled words. Each compatible coloring is realizable with just the
colors used on sampled prefixes, every one reached there. For a given finite state
budget, a consistent machine exists exactly when a compatible coloring into that many
colors exists; the states along the observed words are not part of the input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic state transitions and final verdicts, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic word evaluation and acceptance. Proved here. -/
theorem realizations {A Q : Type*} [DecidableEq Q] (P Y N : Finset (List A)) (empty : [] ∈ P)
    (closed : ∀ w a, w ++ [a] ∈ P → w ∈ P) (yp : Y ⊆ P) (np : N ⊆ P) (c : List A → Q) :
    (Compatible P Y N c ↔ ∃ M : DFA A Q,Fits Y N M ∧ ∀ w ∈ P,M.eval w=c w) ∧
    (Compatible P Y N c → ∃ M : DFA A (P.image c),Fits Y N M ∧
      (∀ w ∈ P,(M.eval w).val=c w) ∧ ∀ q,∃ w ∈ P,M.eval w=q) ∧
    ∀ k : Nat,(∃ M : DFA A (Fin k),Fits Y N M) ↔ ∃ f : List A → Fin k,Compatible P Y N f := by
  classical
  refine ⟨extend P Y N closed yp np c,?_,?_⟩
  · intro ok
    let color (w : List A) : P.image c := if h : w ∈ P then ⟨c w,mem_image_of_mem _ h⟩
      else ⟨c [],mem_image_of_mem _ empty⟩
    have ec {w} (wm : w ∈ P) : (color w).val=c w := by simp [color,wm]
    have valid : Compatible P Y N color := by
      constructor
      · intro u um v vm a ua va eq; apply Subtype.ext; rw [ec ua,ec va]
        apply ok.1 _ um _ vm a ua va
        simpa only [ec um,ec vm] using congrArg Subtype.val eq
      · intro u um v vm eq; apply ok.2 _ um _ vm
        simpa only [ec (yp um),ec (np vm)] using congrArg Subtype.val eq
    obtain ⟨M,ok,run⟩ := (extend P Y N closed yp np color).1 valid
    refine ⟨M,ok,fun w wm => (congrArg Subtype.val (run w wm)).trans (ec wm),?_⟩
    rintro ⟨q,qm⟩; obtain ⟨w,wm,rfl⟩ := mem_image.mp qm
    exact ⟨w,wm,Subtype.ext (by rw [run _ wm,ec wm])⟩
  · intro k; constructor
    · rintro ⟨M,h⟩; exact ⟨M.eval,(extend P Y N closed yp np M.eval).2 ⟨M,h,fun _ _ => rfl⟩⟩
    · rintro ⟨f,h⟩; obtain ⟨M,ok,_⟩ := (extend P Y N closed yp np f).1 h; exact ⟨M,ok⟩

end TrieFit
