/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.Tactic

/-! # The two ordered triangles in the diagonal square for the Klein bottle -/

@[expose] public section

open CategoryTheory Function
open scoped Simplicial

namespace KleinDiagonal

inductive Edge | a | b | c deriving DecidableEq
inductive Triangle | upper | lower deriving DecidableEq

def Cell : ℕ → Type
  | 0 => Unit
  | 1 => Edge
  | 2 => Triangle
  | _ + 3 => Empty

-- The diagonal is oriented from bottom left to top right in both triangles. Upper order:
-- bottom left, top left, top right. Lower order: bottom left, top right, bottom right.
def sides : Triangle → Fin 3 → Edge
  | .upper => ![.b, .c, .a]
  | .lower => ![.a, .b, .c]

def missing (e : Fin 2 ↪o Fin 3) : Fin 3 :=
  if e 0 = 1 then 0 else if e 1 = 2 then 1 else 2

private lemma missing_skip (j : Fin 3) : missing (Fin.succAboveOrderEmb j) = j := by
  fin_cases j <;> decide

private lemma small {p q : ℕ} (e : Fin (p + 1) ↪o Fin (q + 1)) : p ≤ q := by
  simpa using Fintype.card_le_of_injective _ e.injective

private lemma same {k : ℕ} (e : Fin k ↪o Fin k) : e = .refl _ :=
  RelEmbedding.ext (congrFun e.strictMono.eq_id)

def restrict : {p q : ℕ} → (Fin (p + 1) ↪o Fin (q + 1)) → Cell q → Cell p
  | 0, _, _, _ => ()
  | 1, 0, e, _ => False.elim (by have := small e; omega)
  | 1, 1, _, x => x
  | 1, 2, e, x => sides x (missing e)
  | 1, _ + 3, _, x => nomatch x
  | 2, 0, e, _ => False.elim (by have := small e; omega)
  | 2, 1, e, _ => False.elim (by have := small e; omega)
  | 2, 2, _, x => x
  | 2, _ + 3, _, x => nomatch x
  | _ + 3, 0, e, _ => False.elim (by have := small e; omega)
  | _ + 3, 1, e, _ => False.elim (by have := small e; omega)
  | _ + 3, 2, e, _ => False.elim (by have := small e; omega)
  | _ + 3, _ + 3, _, x => nomatch x

lemma restrict_id {k : ℕ} (x : Cell k) : restrict (.refl _) x = x := by
  match k with
  | 0 | 1 | 2 => rfl
  | _ + 3 => exact nomatch x

lemma restrict_comp {i j k : ℕ} (e : Fin (i + 1) ↪o Fin (j + 1))
    (f : Fin (j + 1) ↪o Fin (k + 1)) (x : Cell k) :
    restrict (e.trans f) x = restrict e (restrict f x) := by
  have he := small e
  have hf := small f
  match k with
  | 0 | 1 | 2 =>
    interval_cases j <;> interval_cases i <;> first
      | rfl
      | rw [same e]; rfl
      | rw [same f]; rfl
  | _ + 3 => exact nomatch x

def diagram : SemiSimplicialObject Type where
  obj k := Cell k.unop.len
  map f := ↾(restrict (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := by apply ConcreteCategory.hom_ext; intro x; exact restrict_id x
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro x
    change restrict (SemiSimplexCategory.homEquiv (f ≫ g).unop) x = _
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]; exact restrict_comp _ _ x

/-- **The two triangles of the diagonal Klein square have different ordered face lists.**

Label the vertical edge $a$, the horizontal edge $b$, and the diagonal $c$. In the order
of omitted vertices, the upper triangle has faces $(b,c,a)$ and the lower triangle has
faces $(a,b,c)$. In particular the diagonal occupies different positions in the two lists.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 5, printed p. 131, with the diagram on printed p. 102. -/
lemma triangle_face (t : Triangle) (j : Fin 3) :
    diagram.δ j t = sides t j := by
  change sides t (missing (Fin.succAboveOrderEmb j)) = _
  rw [missing_skip]

lemma edge_end (e : Edge) (j : Fin 2) : diagram.δ j e = () := rfl

instance high (k : ℕ) : IsEmpty (Cell (k + 3)) := inferInstanceAs (IsEmpty Empty)

end KleinDiagonal
