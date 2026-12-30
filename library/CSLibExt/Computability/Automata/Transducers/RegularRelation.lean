/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Regular relations

A relation between words is regular, or synchronized rational, if a finite automaton reading the
words letter by letter in parallel, after padding the shorter ones with a blank, accepts exactly
its tuples. A relation is recognizable if it is a finite union of products of regular languages.

## Main definitions

* `Cslib.Automata.convolution`: the convolution of finitely many words.
* `Cslib.Automata.IsRegularRelation`: regular relations.
* `Cslib.Automata.IsRecognizableRelation`: recognizable relations.
-/

public section

namespace Cslib.Automata

variable {α : Type*}

/-- **Convolution of words.** Let $\Sigma$ be an alphabet and $\bot \notin \Sigma$ a padding
symbol; here a letter $a$ of $\Sigma$ is `some a` and $\bot$ is `none`, so `Option α` is
$\Sigma_\bot = \Sigma \cup \{\bot\}$. For words $w_1, \dots, w_n$ over $\Sigma$ let
$\ell = \max_i |w_i|$. Their convolution $w_1 \otimes \cdots \otimes w_n$ is the word of length
$\ell$ over $\Sigma_\bot^n$ whose $k$-th letter is $(a_1, \dots, a_n)$, where $a_i$ is the $k$-th
letter of $w_i$ if $|w_i| \ge k$ and $a_i = \bot$ otherwise.

Source: introduced here for any alphabet and any $n$; [P. Barceló, D. Figueira and L. Libkin,
*Graph logics with rational relations* (Section 2, numbered as in
arXiv:1304.4150v2)][barcelo2013graph] define it for a finite alphabet and $n \ge 1$
(not read; unverified). -/
def convolution {n : ℕ} (w : Fin n → List α) : List (Fin n → Option α) :=
  List.ofFn fun k : Fin (Finset.univ.sup fun i ↦ (w i).length) ↦ fun i ↦ (w i)[k.val]?

/-- **Regular relation.** A relation $R \subseteq (\Sigma^*)^n$ is a regular $n$-ary relation if
some finite automaton over the alphabet $\Sigma_\bot^n$ accepts exactly the language
$\{w_1 \otimes \cdots \otimes w_n : (w_1, \dots, w_n) \in R\}$ of the convolutions of its tuples.
The class of regular $n$-ary relations is written $\mathrm{REG}_n$.

Source: introduced here for any alphabet and any $n$; [P. Barceló, D. Figueira and L. Libkin,
*Graph logics with rational relations* (Section 2, numbered as in
arXiv:1304.4150v2)][barcelo2013graph] define it for a finite alphabet and $n \ge 1$
(not read; unverified). -/
def IsRegularRelation {n : ℕ} (R : Set (Fin n → List α)) : Prop :=
  Language.IsRegular (T := Fin n → Option α) (convolution '' R)

/-- **Recognizable relation.** A relation $R \subseteq (\Sigma^*)^n$ is recognizable if it is a
finite union of products $L_1 \times \cdots \times L_n$ of regular languages over $\Sigma$.

Source: introduced here for any alphabet and any $n$; [P. Barceló, D. Figueira and L. Libkin,
*Graph logics with rational relations* (Section 2, numbered as in
arXiv:1304.4150v2)][barcelo2013graph] define it for a finite alphabet and $n \ge 1$
(not read; unverified). -/
def IsRecognizableRelation {n : ℕ} (R : Set (Fin n → List α)) : Prop :=
  ∃ (m : ℕ) (L : Fin m → Fin n → Language α), (∀ j i, (L j i).IsRegular) ∧
    R = ⋃ j, {w | ∀ i, w i ∈ L j i}

end Cslib.Automata
