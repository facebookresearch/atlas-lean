/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Graph representatives of group automorphisms

A marking identifies a group with the loops at a vertex of a finite connected graph, modulo
free reduction. We use words in oriented edges, with `true` for the chosen orientation. In
particular, multiple edges, loops and empty edge images are allowed. An edge image need not
be reduced. We record the induced action up to a single conjugation in the free group on the
edges, so the vertex map need not fix the base vertex.

The path and weight calculations below are used to pass from a train-track condition on edge
images to a lower bound on the cyclically reduced lengths of iterates of one element.
-/

/-- **Edge path in a graph.** Let $X$ and $V$ be sets of edges and vertices, and let $ι, τ$
assign each edge its initial and terminal vertices. A word in oriented edges is a path from $u$
to $v$ if it starts at $u$, ends at $v$ and each edge starts where the preceding one ends.
A forward edge goes from $ι(x)$ to $τ(x)$, and a reverse edge in the opposite direction.
The empty word is a path exactly when $u = v$. No reduction is required. -/
@[expose] public def FreeGroup.IsEdgePath {V X : Type} (ι τ : X → V) :
    V → List (X × Bool) → V → Prop
  | u, [], v => u = v
  | u, (x, true) :: l, v => u = ι x ∧ IsEdgePath ι τ (τ x) l v
  | u, (x, false) :: l, v => u = τ x ∧ IsEdgePath ι τ (ι x) l v

open FreeGroup (IsEdgePath)

/-- **Graph representative of an automorphism.** Let $φ$ be an automorphism of a group $G$.
A representative consists of a finite connected graph with vertex set $V$, edge set $X$ and
chosen orientations, a vertex map $F$, and a substitution $f$ taking each edge to a path
between the images of its endpoints. A path is a word in oriented edges with each edge starting
where the preceding one ends. Paths may be empty and need not be reduced. The data also
include a vertex $o$, an injective homomorphism $j$ from $G$ to the free group on $X$ whose
image consists exactly of the loops at $o$ modulo free reduction, and an element $c$ of that
free group. The endomorphism $f_*$ induced by substitution satisfies
$f_*(j(g)) = c j(φ(g)) c^{-1}$ for every $g$ in $G$.

See also M. Bestvina and M. Handel, Train tracks and automorphisms of free groups, Ann. of Math. 135
(1992). -/
public structure FreeGroup.GraphRepresentative {G : Type} [Group G] (φ : MulAut G) where
  V : Type
  X : Type
  finV : Fintype V
  decV : DecidableEq V
  finX : Fintype X
  decX : DecidableEq X
  ι : X → V
  τ : X → V
  f : X → List (X × Bool)
  F : V → V
  walk : ∀ x, IsEdgePath ι τ (F (ι x)) (f x) (F (τ x))
  j : G →* FreeGroup X
  inj : Function.Injective j
  o : V
  based : ∀ g, IsEdgePath ι τ o (j g).toWord o
  c : FreeGroup X
  equi : ∀ g, (FreeGroup.lift fun x => FreeGroup.mk (f x)) (j g) = c * j (φ g) * c⁻¹
  conn : ∀ v, ∃ p, IsEdgePath ι τ o p v
  surj : ∀ p, IsEdgePath ι τ o p o → ∃ g, j g = FreeGroup.mk p

attribute [instance] FreeGroup.GraphRepresentative.finV FreeGroup.GraphRepresentative.decV
  FreeGroup.GraphRepresentative.finX FreeGroup.GraphRepresentative.decX

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

-- The word of a signed letter under a letter-to-word map.
@[expose, nolint docBlame]
public def dirWord {X Y : Type} (g : X → List (Y × Bool)) (a : X × Bool) :
    List (Y × Bool) :=
  if a.2 then g a.1 else FreeGroup.invRev (g a.1)

-- The homomorphism of free groups given by a map from letters to words.
@[expose, nolint docBlame]
public def wordHom {X Y : Type} (g : X → List (Y × Bool)) : FreeGroup X →* FreeGroup Y :=
  FreeGroup.lift fun i => FreeGroup.mk (g i)

-- The word of a signed letter represents the image of the letter.
public theorem dirWord_mk {X Y : Type} (g : X → List (Y × Bool)) (a : X × Bool) :
    FreeGroup.mk (dirWord g a) = wordHom g (FreeGroup.mk [a]) := by
  rcases a with ⟨x, _ | _⟩
  · rw [FreeGroup.mk_eq_inv_of, map_inv]
    simp [dirWord, wordHom, FreeGroup.inv_mk]
  · rw [FreeGroup.mk_eq_of]
    simp [dirWord, wordHom]

-- Replacing the letters of a word by their words represents the image of the word.
public theorem wordHom_mk {X Y : Type} (g : X → List (Y × Bool)) (l : List (X × Bool)) :
    FreeGroup.mk (l.flatMap (dirWord g)) = wordHom g (FreeGroup.mk l) := by
  induction l with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a l ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, dirWord_mk, ← map_mul, FreeGroup.mul_mk]
    rfl

variable {V V' X Y : Type}

section Walks

variable {ι τ : X → V} {ι' τ' : Y → V'}

-- Edge paths can be composed.
public theorem walk_append {u v w : V} {l l' : List (X × Bool)} (h : IsEdgePath ι τ u l v)
    (h' : IsEdgePath ι τ v l' w) : IsEdgePath ι τ u (l ++ l') w := by
  induction l generalizing u with
  | nil => rw [show u = v from h]; exact h'
  | cons a l ih =>
    rcases a with ⟨x, _ | _⟩ <;> exact ⟨h.1, ih h.2⟩

-- An edge path along a concatenation splits into two edge paths.
public theorem walk_split {u w : V} {l l' : List (X × Bool)} (h : IsEdgePath ι τ u (l ++ l') w) :
    ∃ v, IsEdgePath ι τ u l v ∧ IsEdgePath ι τ v l' w := by
  induction l generalizing u with
  | nil => exact ⟨u, rfl, h⟩
  | cons a l ih =>
    rcases a with ⟨x, _ | _⟩ <;>
    · obtain ⟨v, hv, hv'⟩ := ih h.2
      exact ⟨v, ⟨h.1, hv⟩, hv'⟩

-- The inverse of an edge path is an edge path.
public theorem walk_rev {u v : V} {l : List (X × Bool)} (h : IsEdgePath ι τ u l v) :
    IsEdgePath ι τ v (FreeGroup.invRev l) u := by
  induction l generalizing u with
  | nil => exact Eq.symm (show u = v from h)
  | cons a l ih =>
    rw [FreeGroup.invRev_cons]
    refine walk_append (?_ : IsEdgePath ι τ v (FreeGroup.invRev l) (match a with
      | (x, true) => τ x | (x, false) => ι x)) ?_
    · rcases a with ⟨x, _ | _⟩ <;> exact ih h.2
    · rcases a with ⟨x, _ | _⟩ <;> exact ⟨rfl, h.1.symm⟩

-- A graph map sends edge paths to edge paths.
public theorem walk_map {g : X → List (Y × Bool)} {π : V → V'}
    (hg : ∀ x, IsEdgePath ι' τ' (π (ι x)) (g x) (π (τ x))) {u v : V} {l : List (X × Bool)}
    (h : IsEdgePath ι τ u l v) : IsEdgePath ι' τ' (π u) (l.flatMap (dirWord g)) (π v) := by
  induction l generalizing u with
  | nil => exact congrArg π (show u = v from h)
  | cons a l ih =>
    rw [List.flatMap_cons]
    rcases a with ⟨x, _ | _⟩
    · rw [show u = τ x from h.1]; exact walk_append (walk_rev (hg x)) (ih h.2)
    · rw [show u = ι x from h.1]; exact walk_append (hg x) (ih h.2)

end Walks

section Lengths

variable [DecidableEq X] {w : X → ℝ}

-- The weight of a word.
@[expose, nolint docBlame]
public def wt (w : X → ℝ) (l : List (X × Bool)) : ℝ := (l.map fun a => w a.1).sum

-- The weight of the reduced word of an element.
@[expose, nolint docBlame] public def len (w : X → ℝ) (x : FreeGroup X) : ℝ := wt w x.toWord

omit [DecidableEq X] in
-- The weight of a concatenation.
public theorem wt_append (l l' : List (X × Bool)) : wt w (l ++ l') = wt w l + wt w l' := by
  simp [wt]

omit [DecidableEq X] in
-- The weight of a word with its first letter split off.
public theorem wt_cons (a : X × Bool) (l : List (X × Bool)) : wt w (a :: l) = w a.1 + wt w l := by
  simp [wt]

omit [DecidableEq X] in
-- A word and its inverse have the same weight.
public theorem wt_invRev (l : List (X × Bool)) : wt w (FreeGroup.invRev l) = wt w l := by
  simp [wt, FreeGroup.invRev, List.map_reverse, List.sum_reverse, Function.comp_def]

omit [DecidableEq X] in
-- A word has nonnegative weight if all letter weights are nonnegative.
public theorem wt_nonneg (hw : ∀ x, 0 ≤ w x) (l : List (X × Bool)) : 0 ≤ wt w l :=
  List.sum_nonneg (by simpa using fun a _ => hw a)

omit [DecidableEq X] in
/- With nonnegative letter weights, passing to a sublist cannot increase the weight. -/
private theorem wt_sublist (hw : ∀ x, 0 ≤ w x) {l l' : List (X × Bool)} (h : l.Sublist l') :
    wt w l ≤ wt w l' := by
  exact (h.map fun a => w a.1).sum_le_sum (by simpa using fun a _ => hw a)

-- The weight of elements is subadditive for nonnegative letter weights.
public theorem len_mul_le (hw : ∀ x, 0 ≤ w x) (x y : FreeGroup X) :
    len w (x * y) ≤ len w x + len w y := by
  rw [len, len, len, ← wt_append]
  exact wt_sublist hw (FreeGroup.toWord_mul_sublist x y)

-- An element and its inverse have the same weight.
public theorem len_inv (x : FreeGroup X) : len w x⁻¹ = len w x := by
  rw [len, len, FreeGroup.toWord_inv, wt_invRev]

end Lengths

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal
