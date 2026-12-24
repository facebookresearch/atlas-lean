/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Root-specific normalization of weighted binary parses -/

@[expose] public section
namespace ParseGrowth

/-- **A typed parse terminates at any type and uses only supported binary productions.**
Each fork has an ordered pair of children. The support says which child types the indicated
parent can produce. The root type is retained when comparing different parses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parses. The typed production model is local. Defined here. -/
inductive Tree {I : Type*} (E : I → I → I → Prop) : I → Type _
  | leaf (i : I) : Tree E i
  | fork {i j k : I} (ok : E i j k) (l : Tree E j) (r : Tree E k) : Tree E i

/-- **The fork register is one less than the number of leaves in a full binary parse.**
A terminal has zero forks. Joining two parses contributes one more fork in addition to those
already present in each child, regardless of its type or weight.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary shape sizes. The fork register is local. Defined here. -/
def forks {I : Type*} {E : I → I → I → Prop} {i : I} : Tree E i → ℕ
  | .leaf _ => 0
  | .fork _ l r => forks l + forks r + 1

/-- **The log likelihood ratio of a full parse adds its terminal and production changes.**
Real terminal and fork entries are logarithms of the ratios of the two positive weight
tables. Every terminal and every occurrence of an ordered production contributes once. These
are raw weights before conditioning on the root and the observed size.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse productions. The two-model score is local. Defined here. -/
def score {I : Type*} {E : I → I → I → Prop} (t : I → ℝ) (b : I → I → I → ℝ) {i : I} : Tree E i → ℝ
  | .leaf x => t x
  | .fork (i:=x) (j:=y) (k:=z) _ l r => b x y z + score t b l + score t b r

/-- **An invisible size has one unobserved log scale per root.**
The fork count is fixed, so each observed full parse has exactly one more leaf than that count.
Two positive weighted models agree after root-specific conditioning precisely when the log
likelihood ratio is the same for any two such parses with the same root. No normalizing
constant or terminal observation at a different size is supplied.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies complete parses. The conditioning equivalence is local. Defined here. -/
def invisible {I : Type*} (E : I → I → I → Prop) (t : I → ℝ) (b : I → I → I → ℝ) (n : ℕ) :=
  ∀ i (p q : Tree E i), forks p = n → forks q = n → score t b p = score t b q

private def twig {I : Type*} {E : I → I → I → Prop} {i j k} (h : E i j k) : Tree E i :=
  .fork h (.leaf j) (.leaf k)

private theorem peel {I : Type*} (E : I → I → I → Prop) (t : I → ℝ) (b : I → I → I → ℝ)
    (incoming : ∀ i, ∃ x y, E x i y ∨ E x y i) (n : ℕ) (flat : invisible E t b (n + 1)) :
    invisible E t b n := by
  intro i p q cp cq; obtain ⟨x,y,h|h⟩:=incoming i
  · have z:=flat x (.fork h p (.leaf y)) (.fork h q (.leaf y))
      (by simp [forks,cp]) (by simp [forks,cq])
    simp only [score] at z; linarith
  · have z:=flat x (.fork h (.leaf y) p) (.fork h (.leaf y) q)
      (by simp [forks,cp]) (by simp [forks,cq])
    simp only [score] at z; linarith

private theorem growth {I : Type*} (E : I → I → I → Prop) (t : I → ℝ) (b : I → I → I → ℝ)
    (out : ∀ i, ∃ j k, E i j k) (inc : ∀ i, ∃ x y, E x i y ∨ E x y i)
    (f1 : invisible E t b 1) (f2 : invisible E t b 2) (f3 : invisible E t b 3) :
    ∃ g : I → ℝ, ∀ i j k, E i j k →
      b i j k + t j + t k - t i = g i ∧ g j = g i ∧ g k = g i := by
  classical
  choose L R yes using out; let g:=fun i => b i (L i) (R i)+t (L i)+t (R i)-t i
  have gain i j k (h : E i j k) : b i j k+t j+t k-t i = g i := by
    have e:=f1 i (twig h) (twig (yes i)) rfl rfl; simpa [g,twig,score] using congrArg (·-t i) e
  have siblings {i j k} (h : E i j k) : g j=g k := by
    have e:=f2 i (.fork h (twig (yes j)) (.leaf k)) (.fork h (.leaf j) (twig (yes k))) rfl rfl
    dsimp [score,twig] at e; dsimp [g]; linarith
  have belowLeft {o i s j k} (root : E o i s) (h : E i j k) : g j=g s := by
    let A : Tree E o := .fork root (.fork h (twig (yes j)) (.leaf k)) (.leaf s)
    let B : Tree E o := .fork root (twig h) (twig (yes s))
    have e:=f3 o A B rfl rfl; dsimp [A,B,twig,score] at e; dsimp [g]; linarith
  have belowRight {o i s j k} (root : E o s i) (h : E i j k) : g j=g s := by
    let A : Tree E o := .fork root (.leaf s) (.fork h (twig (yes j)) (.leaf k))
    let B : Tree E o := .fork root (twig (yes s)) (twig h)
    have e:=f3 o A B rfl rfl; dsimp [A,B,twig,score] at e; dsimp [g]; linarith
  refine ⟨g,fun i j k h => ?_⟩; have ji : g j=g i := by
    obtain ⟨o,s,left|right⟩:=inc i
    · exact (belowLeft left h).trans (siblings left).symm
    · exact (belowRight right h).trans (siblings right)
  exact ⟨gain i j k h,ji,(siblings h).symm.trans ji⟩

/-- **One observed size of at least four leaves fixes all invisible rule-weight changes.**
Every type can terminate, has an outgoing ordered binary rule and occurs as a child of some
supported rule. The two positive weight systems have this same support, and their terminal
and fork log weight ratios are real. For every root, observe complete parses at one fixed
size of at least four leaves, without knowing that root's normalization. The observations
agree precisely when expanding a terminal has a single log gain for each parent type and
that gain agrees with both child types on every supported rule. In this case the log ratio
of any parse is its root terminal ratio plus its fork count times the common local gain.
In particular agreement holds at every size, without irreducibility or a self-copy rule.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary parses. The single-size rule calibration is local. Proved here. -/
theorem calibrate {I : Type*} (E : I → I → I → Prop) (t : I → ℝ) (b : I → I → I → ℝ)
    (out : ∀ i, ∃ j k, E i j k) (inc : ∀ i, ∃ x y, E x i y ∨ E x y i)
    (n : ℕ) (large : 3 ≤ n) :
    invisible E t b n ↔ ∃ g : I → ℝ,
      (∀ i j k, E i j k → b i j k + t j + t k - t i = g i ∧ g j = g i ∧ g k = g i) ∧
      ∀ i (p : Tree E i), score t b p = t i + (forks p : ℝ)*g i := by
  constructor
  · intro obs
    have down k d : invisible E t b (k+d) → invisible E t b k := by
      induction d with | zero => exact id | succ d ih => exact fun v => ih (peel _ _ _ inc _ v)
    have flat k (le : k ≤ n) : invisible E t b k := by
      obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le; exact down _ _ obs
    obtain ⟨g,G⟩:=growth E t b out inc (flat _ (by omega)) (flat _ (by omega)) (flat _ large)
    refine ⟨g,G,?_⟩; intro i p; induction p with
    | leaf => simp [score,forks]
    | @fork i j k h l r il ir =>
      obtain ⟨v,w,z⟩:=G _ _ _ h
      simp only [score,forks,il,ir,Nat.cast_add,Nat.cast_one,w,z]; linarith
  · rintro ⟨g,_,all⟩ i p q a c; rw [all,all,a,c]

end ParseGrowth
