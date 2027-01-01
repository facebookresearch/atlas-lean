/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.RationalRelation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace Cslib.Automata

/-- **Word and tree shapes.** Write $[n]=\{i\in\mathbb N:i<n\}$. A word has one shape
for each length $n$. A tree has no shape of size zero. A tree shape of size $k+1$ is a
nondecreasing map $p:[k]\to[k+1]$ with $p(j)\le j$: the root is $0$, the parent of
$j+1$ is $p(j)$, and children are ordered by increasing index. This numbers the nodes
in breadth-first, left-to-right order and imposes no fixed bound on the number of children. -/
abbrev InputShape : Bool → Nat → Type
  | false => fun _ => Unit
  | true => fun
      | 0 => Empty
      | k + 1 => {p : Fin k → Fin (k + 1) // Monotone p ∧ ∀ j, (p j).val ≤ j.val}

/-- **Regular languages of word or tree labelings.** Over a finite alphabet $A$, a word
language is regular if a fixed finite word-labelled transducer with empty output alphabet
admits the empty output exactly on the words in the language. A tree language is regular
if there are finitely many states, a set of final states, and regular word languages
$H_{a,q}$ of child-state sequences such that a tree belongs to the language exactly when
it has a run with final root state and, at every node with label $a$ and state $q$, the
sequence of child states lies in $H_{a,q}$ in sibling order. Finiteness of $A$ makes
this a finite family of horizontal languages. -/
def IsRegularLabelLanguage (A : Type*) [_hA : Finite A] :
    (isTree : Bool) → ((n : Nat) → InputShape isTree n → (Fin n → A) → Prop) → Prop
  | false, K =>
      ∃ q : Nat, ∃ T : WordTransducer (Fin q) A (Fin 0),
        ∀ (n : Nat) (a : Fin n → A), K n () a ↔
          (1 : FreeMonoid (Fin 0)) ∈ T.realized (FreeMonoid.ofList (List.ofFn a))
  | true, K =>
      ∃ q h : Nat, ∃ F : Set (Fin q),
        ∃ H : A → Fin q → WordTransducer (Fin h) (Fin q) (Fin 0),
          ∀ (k : Nat) (sh : InputShape true (k + 1)) (a : Fin (k + 1) → A),
            K (k + 1) sh a ↔
              ∃ r : Fin (k + 1) → Fin q, r 0 ∈ F ∧
                ∀ v : Fin (k + 1),
                  let children := (List.ofFn (fun j : Fin k => j)).filter
                    (fun j => sh.1 j == v)
                  (1 : FreeMonoid (Fin 0)) ∈
                    (H (a v) (r v)).realized
                      (FreeMonoid.ofList (children.map (fun j => r j.succ)))

end Cslib.Automata
