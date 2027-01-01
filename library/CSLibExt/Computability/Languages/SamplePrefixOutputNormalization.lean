/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # Earliest safe word output on a finite functional sample -/

@[expose] public section
namespace StreamPrefix
open Finset

/-- **The live continuations of a history are the sampled inputs extending that history.**
The output directive assigns one finite word to each input; it need not have the same
length as the input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
prefixes of words. Defined here. -/
def live {A : Type*} [DecidableEq A] (D : Finset (List A)) (h : List A) :=
  D.filter (fun u => h <+: u)

/-- **A sound cumulative emission is a prefix of every target still possible at that history.**
For a dead history this predicate is vacuous, so greatest emission is claimed only on
live histories.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
prefix order. Defined here. -/
def Safe {A B : Type*} [DecidableEq A] (D : Finset (List A)) (out : List A → List B)
    (h : List A) (w : List B) := ∀ u ∈ live D h,w <+: out u

/-- **There is a pointwise greatest safe emitter on live histories.** Its initial output, its edge
increments and the final flush together recover each sampled output. The initial emission can be
nonempty. Each live one-letter extension appends only the new suffix of its greatest safe prefix. At
the end of a sampled input a separate final flush is allowed, even if that input is also a prefix of
a longer one. Any other safe prefix leaves at least as many letters unflushed on each live
continuation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
word prefixes. Proved here. -/
theorem normalize {A B : Type*} [DecidableEq A] (D : Finset (List A))
    (out : List A → List B) :
    ∃ emit : List A → List B,
      (∀ h,(live D h).Nonempty → Safe D out h (emit h) ∧ ∀ v,Safe D out h v → v <+: emit h) ∧
      (∀ h s,(live D (h++s)).Nonempty → emit h <+: emit (h++s)) ∧
      ∃ (edge : List A → A → List B) (flush : List A → List B),
        (∀ h a,(live D (h++[a])).Nonempty → emit h++edge h a=emit (h++[a])) ∧
        (∀ u ∈ D,emit u++flush u=out u) ∧
        ∀ h u,u ∈ live D h → ∀ v,Safe D out h v →
          ((out u).drop (emit h).length).length≤((out u).drop v.length).length := by
  classical
  have chain {v w u : List B} (a : v <+: u) (b : w <+: u) (le : v.length≤w.length) : v <+: w := by
    have e := List.prefix_iff_eq_take.mp a; have f := List.prefix_iff_eq_take.mp b
    apply List.prefix_iff_eq_take.mpr; conv_rhs => rw [f,List.take_take,Nat.min_eq_left le]
    exact e
  have chooseAt (h : List A) : ∃ e,(live D h).Nonempty →
      Safe D out h e ∧ ∀ v,Safe D out h v → v <+: e := by
    by_cases non : (live D h).Nonempty; swap; · exact ⟨[],fun hh => (non hh).elim⟩
    obtain ⟨u,um⟩ := non
    let S := (out u).inits.toFinset.filter (Safe D out h)
    have ez : [] ∈ S := by simp [S,Safe]
    obtain ⟨w,wm,great⟩ := exists_max_image S List.length ⟨[],ez⟩
    obtain ⟨pref,safe⟩ := mem_filter.mp wm; refine ⟨w,fun _ => ⟨safe,?_⟩⟩; intro v sv
    apply chain (sv u um) (safe u um); exact great v (mem_filter.mpr ⟨by simpa using sv u um,sv⟩)
  choose emit good using chooseAt
  have nested (h s : List A) : live D (h++s) ⊆ live D h := by
    intro u m; obtain ⟨d,p⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨d,(List.prefix_append h s).trans p⟩
  have mono (h s) (non : (live D (h++s)).Nonempty) : emit h <+: emit (h++s) := by
    apply (good _ non).2; intro u m; exact (good _ (non.mono (nested ..))).1 _ (nested h s m)
  refine ⟨emit,good,mono,fun h a => (emit (h++[a])).drop (emit h).length,
    fun u => (out u).drop (emit u).length,?_,?_,?_⟩
  · intro h a non; exact List.prefix_iff_eq_append.mp (mono h [a] non)
  · intro u d; have m : u ∈ live D u := by simp [live,d]
    exact List.prefix_iff_eq_append.mp ((good _ ⟨u,m⟩).1 u m)
  · intro h u um v sv; have le := ((good h ⟨u,um⟩).2 v sv).length_le; simp; omega

end StreamPrefix
