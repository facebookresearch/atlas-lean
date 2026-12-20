/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping
import Mathlib.Tactic

/-! # Bounded positive steps in context-free length spectra -/

@[expose] public section
namespace LengthRays

/-- **An arithmetic ray of lengths through every sufficiently long word.**
For a context-free language choose a single positive bound $p$. For each word $w$ of
length at least $p$ in that language, some $d$ between one and $p$ and one sequence of
accepted words realize all lengths $|w|+kd$. The initial word itself is $w$; the step $d$
can vary with the word but not with $k$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 3, Exercise 3.12, p. 136, and §3.8.1, pp. 125–128 (proof of the pumping lemma),
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
one longer word; repeated use of one pumping split gives the ray. -/
theorem ray {A : Type*} {L : Language A} (h : L.IsContextFree) :
    ∃ p > 0, ∀ w ∈ L, p ≤ w.length → ∃ d ∈ Set.Icc 1 p, ∃ ws : Nat → List A,
      ws 0 = w ∧ ∀ k, ws k ∈ L ∧ (ws k).length = w.length+k*d := by
  obtain ⟨p,hp,split⟩ := Cslib.Language.IsContextFree.pumping h
  refine ⟨p,hp,?_⟩; intro w hw len
  obtain ⟨u,v,x,y,z,ew,ne,bd,all⟩ := split w hw len
  refine ⟨v.length+y.length,⟨?_,?_⟩,fun k => u ++ (List.replicate (k+1) v).flatten ++ x ++
    (List.replicate (k+1) y).flatten ++ z,?_,?_⟩
  · have pos := List.length_pos_iff.mpr ne; simp at pos; omega
  · simp at bd; omega
  · simpa using ew.symm
  · intro k; refine ⟨all (k+1),?_⟩; rw [ew]; simp; ring

/-- **Every later window of bounded width contains an accepted length.**
For every context-free language $L$ there is a positive integer $p$, depending only on $L$,
such that for every word $w\in L$ with $|w|\ge p$ and every $t\in\mathbb N$ with $t\ge|w|$,
some word $v\in L$ satisfies $t<|v|\le t+p$. Taking $t=|w|$ gives the one-step conclusion,
including when the language has no sufficiently long words.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 3, Exercise 3.12, p. 136, and §3.8.1, pp. 125–128 (proof of the pumping lemma),
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The one-step
statement is requested; the window form follows here from the fixed ray. -/
theorem windows {A : Type*} {L : Language A} (h : L.IsContextFree) :
    ∃ p > 0, ∀ w ∈ L, p ≤ w.length → ∀ t ≥ w.length,
      ∃ v ∈ L, t < v.length ∧ v.length ≤ t+p := by
  obtain ⟨p,hp,hr⟩ := ray h; refine ⟨p,hp,?_⟩; intro w hw hl t ht
  obtain ⟨d,hd,ws,_,ok⟩ := hr w hw hl
  have dp : 0 < d := hd.1; have bound := hd.2
  let k := (t-w.length)/d
  have low := Nat.div_mul_le_self (t-w.length) d
  have high := Nat.mod_lt (t-w.length) dp
  have eq := Nat.mod_add_div (t-w.length) d
  obtain ⟨mem,len⟩ := ok (k+1); refine ⟨_,mem,?_⟩
  rw [len,Nat.add_mul,Nat.one_mul]; dsimp [k]; rw [Nat.mul_comm d] at eq; omega

end LengthRays
