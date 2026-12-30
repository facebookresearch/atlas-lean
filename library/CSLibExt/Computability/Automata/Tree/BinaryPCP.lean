/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.BottomUp
public import CSLibExt.Computability.Decidability.PCP

/-! # Tree certificates for binary Post correspondence -/

@[expose] public section

namespace Cslib.Automata.BinaryPCP

open Decidability.Post (Domino)
open Unification.FirstOrderTerms (Symbol)

namespace Internal

inductive Letter : ℕ → Type where
  | zero : Letter 0
  | bit (b : Bool) : Letter 1
  | fork : Letter 3

abbrev signature : FirstOrder.Language where
  Functions := Letter
  Relations := fun _ ↦ Empty

instance finiteSymbols : Finite (Symbol signature) := by
  let symbols : Fin 4 → Symbol signature :=
    ![⟨0, Letter.zero⟩, ⟨1, Letter.bit false⟩, ⟨1, Letter.bit true⟩, ⟨3, Letter.fork⟩]
  apply Finite.of_surjective symbols
  rintro ⟨n, f⟩
  change Letter n at f
  cases f with
  | zero => exact ⟨0, rfl⟩
  | bit b =>
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  | fork => exact ⟨3, rfl⟩

abbrev Tree := signature.Term Empty

def zero : Tree := .func Letter.zero Fin.elim0

def node (x y z : Tree) : Tree := .func Letter.fork ![x, y, z]

def wrap : List Bool → Tree → Tree
  | [], t => t
  | b :: w, t => .func (Letter.bit b) fun _ ↦ wrap w t

def extend (d : Domino Bool) (x y z : Tree) : Tree :=
  node (wrap d.1 x) (node x y z) (wrap d.2 z)

inductive Chain (P : List (Domino Bool)) : Tree → Prop where
  | base : Chain P (node zero zero zero)
  | step (i : Fin P.length) {x y z : Tree} :
      Chain P (node x y z) → Chain P (extend P[i] x y z)

-- Convert a zero-based path to a valid position, rejecting any out-of-range child.
def position? : List ℕ → (t : Tree) → Option (GroundTreePosition t)
  | [], _ => some .root
  | _ :: _, .var x => nomatch x
  | i :: p, .func (l := n) _ ts =>
    if hi : i < n then (position? p (ts ⟨i, hi⟩)).map (.child ⟨i, hi⟩) else none

def subterm {t : Tree} : GroundTreePosition t → Tree
  | .root => t
  | .child _ p => subterm p

def lookup (t : Tree) (p : List ℕ) : Option Tree := (position? p t).map subterm

private theorem lookup_child {n : ℕ} (f : Letter n) (ts : Fin n → Tree) (i : ℕ)
    (hi : i < n) (p : List ℕ) : lookup (.func f ts) (i :: p) = lookup (ts ⟨i, hi⟩) p := by
  simp only [lookup, position?, dite_eq_left hi, Option.map_map, Function.comp_def, subterm]

private theorem lookup_wrap (w : List Bool) (x : Tree) :
    lookup (wrap w x) (List.replicate w.length 0) = some x := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, List.replicate_succ, wrap, lookup_child _ _ 0 (by decide)]
    exact ih

-- The page's paths 1·1^m, 21, 3·1^n and 23 are written here with zero-based indices.
theorem step_paths (d : Domino Bool) (x y z : Tree) :
    let t := extend d x y z
    lookup t (0 :: List.replicate d.1.length 0) = lookup t [1, 0] ∧
    lookup t (2 :: List.replicate d.2.length 0) = lookup t [1, 2] := by
  dsimp only [extend, node]
  constructor
  · rw [lookup_child _ _ 0 (by decide)]
    exact lookup_wrap d.1 x
  · rw [lookup_child _ _ 2 (by decide)]
    exact lookup_wrap d.2 z

end Internal

open Internal

/-- A tree certificate for a finite list $P$ of binary dominoes is a nonbase chain whose
first and third children agree. Chains start at $h(0,0,0)$ and may extend $s=h(x,y,z)$
to $h(u_i(x),s,v_i(z))$ for any index $i$ of $P$, with repetitions allowed. Each bit
wraps its argument in a unary symbol ($a$ for false, $b$ for true), first bit outermost;
the empty word leaves it unchanged. In each extension the paths $1\,1^{|u_i|}$ and $21$
reach $x$, and $3\,1^{|v_i|}$ and $23$ reach $z$ (one-based notation). The base itself
is excluded even though its outer children agree.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison
and M. Tommasi, *Tree Automata Techniques and Applications*, 18 November 2008 edition,
HAL hal-03367725v1, Chapter 4, §4.2.1, pp. 114–115, and §4.2.3, proof of Theorem 4.2.10,
pp. 120–121, including Figure 4.2. -/
def IsCertificate (P : List (Domino Bool)) (t : Tree) : Prop :=
  Chain P t ∧ t ≠ node zero zero zero ∧ ∃ s, lookup t [0] = some s ∧ lookup t [2] = some s

end Cslib.Automata.BinaryPCP
