/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Basic.Finite.Defs

/-!
# Directed figures and decipherable directed figure codes

A directed figure over an alphabet is a finite labelled subset of the grid `ℤ²`, not necessarily
connected, with a start point and an end point. Figures are catenated by translating the second so
that its start point is the end point of the first; the catenation is defined only when the two
domains are then disjoint. Figures are considered up to translation. A code is a finite nonempty
set of nonempty figures. It is uniquely, multiset, set or numerically decipherable when two equal
catenations of its figures always come from equal sequences, multisets, sets or numbers of
figures. It is two-sided when a nonzero nonnegative integer combination of the translation vectors
of its figures vanishes, and one-sided otherwise.

## Main definitions

* `DirectedFigure`: a directed figure, or the empty figure `DirectedFigure.empty`.
* `DirectedFigure.translationVector`: the vector from the start point to the end point.
* `DirectedFigure.IsTranslate`, `DirectedFigure.translationSetoid`: translation, and equality up to
  translation; `DirectedFigure.UpToTranslation` is the type of figures up to translation.
* `DirectedFigure.cat`, `DirectedFigure.catList`: catenation and catenation of a sequence.
* `DirectedFigure.IsCode`: codes.
* `DirectedFigure.IsUDCode`, `DirectedFigure.IsMSDCode`, `DirectedFigure.IsSDCode`,
  `DirectedFigure.IsNDCode`: uniquely, multiset, set and numerically decipherable codes.
* `DirectedFigure.IsTwoSided`, `DirectedFigure.IsOneSided`: two-sided and one-sided codes.

## Implementation notes

* A labelling `ℓ : D → α` of the domain `D` is stored as `label : ℤ × ℤ → Option α`, equal to
  `some (ℓ p)` at `p ∈ D` and to `none` elsewhere. The finite set `D` is stored as well, as the
  set of points where `label` is not `none`.
* The page and source fix a finite nonempty alphabet. The public types retain both assumptions,
  though neither is used to compute translations or catenations.
* The catenation of a sequence `x₁, …, x_k` with `k ≥ 1` is bracketed to the right,
  `x₁ ∘ (x₂ ∘ (⋯ ∘ x_k))`. The source notes that catenation is associative.

## References

* W. Moczurad, *Decidability of multiset, set and numerically decipherable directed figure
  codes*, Discrete Mathematics and Theoretical Computer Science 19(1) (2017), paper 11,
  doi:10.23638/DMTCS-19-1-11; read in arXiv:1604.02167v3: Section 2, Definitions 1 and 2, and
  Section 3, Definitions 4 and 6–9.
* Directed figures and their catenation go back to M. Kolarz and W. Moczurad, *Directed figure
  codes are decidable*, Discrete Mathematics and Theoretical Computer Science 11(2) (2009),
  1–14, as cited in Definitions 1 and 2 of the source above.
-/

@[expose] public section

namespace Cslib

/-- **Directed figure.** A directed figure over the alphabet `α` is a quadruple `(D, b, e, ℓ)` of
a finite nonempty domain `D ⊆ ℤ²`, a start point `b ∈ ℤ²`, an end point `e ∈ ℤ²` and a labelling
`ℓ : D → α`; the start and end points need not lie in `D`. The one value with an empty domain is
the empty figure `ε = (∅, (0, 0), (0, 0), {})`, `DirectedFigure.empty` (see
`DirectedFigure.domain_eq_empty_iff`). The labelling is stored as `label`, which is `some (ℓ p)`
at a point `p ∈ D` and `none` elsewhere. Equality of directed figures up to translation is
`DirectedFigure.translationSetoid`. The finite and nonempty alphabet assumptions are those of
the page and source; the figure's data and operations do not inspect them.
Source: W. Moczurad, *Decidability of multiset, set and numerically decipherable directed figure
codes*, DMTCS 19(1) (2017), paper 11, doi:10.23638/DMTCS-19-1-11 (arXiv:1604.02167v3),
Definition 1, after M. Kolarz and W. Moczurad, DMTCS 11(2) (2009). -/
@[ext]
structure DirectedFigure (α : Type*) [Finite α] [Nonempty α] where
  /-- The labelling: `some a` at a point of the domain labelled `a`, and `none` elsewhere. -/
  label : ℤ × ℤ → Option α
  /-- The domain `D`, the finite set of labelled points. -/
  domain : Finset (ℤ × ℤ)
  /-- A point lies in the domain exactly when it carries a label. -/
  mem_domain_iff : ∀ p, p ∈ domain ↔ label p ≠ none
  /-- The start point `b`. -/
  startPoint : ℤ × ℤ
  /-- The end point `e`. -/
  endPoint : ℤ × ℤ
  /-- The domain is nonempty, except for the empty figure, whose start and end points are
  `(0, 0)`. -/
  domain_nonempty_or : domain.Nonempty ∨ (startPoint = 0 ∧ endPoint = 0)

namespace DirectedFigure

variable {α : Type*} [Finite α] [Nonempty α]

/-- **The empty figure.** The directed figure `ε = (∅, (0, 0), (0, 0), {})`, with empty domain
and labelling, start point `(0, 0)` and end point `(0, 0)`.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 1. -/
def empty : DirectedFigure α where
  label _ := none
  domain := ∅
  mem_domain_iff _ := by simp
  startPoint := 0
  endPoint := 0
  domain_nonempty_or := Or.inr ⟨rfl, rfl⟩

/-- A directed figure has an empty domain exactly when it is the empty figure `ε`. -/
theorem domain_eq_empty_iff {f : DirectedFigure α} : f.domain = ∅ ↔ f = empty := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hl : f.label = fun _ => none := funext fun p => by
    by_contra hp
    simpa [h] using (f.mem_domain_iff p).2 hp
  rcases f.domain_nonempty_or with hn | ⟨hs, he⟩
  · simp [h] at hn
  · exact DirectedFigure.ext hl h hs he

/-- **Translation vector.** The translation vector `tran(f) = e - b` of a directed figure `f`
with start point `b` and end point `e`.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 1. -/
def translationVector (f : DirectedFigure α) : ℤ × ℤ :=
  f.endPoint - f.startPoint

/-- **Translate of a directed figure.** `IsTranslate u x y` says that translating every component
of `x` by the vector `u ∈ ℤ²` gives `y`: for every point `p`, the point `p + u` carries in `y`
the label that `p` carries in `x` (none if `p` is outside the domain of `x`), and the start and
end points of `y` are those of `x` plus `u`.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Section 2, the
equality of directed figures after Definition 1. -/
def IsTranslate (u : ℤ × ℤ) (x y : DirectedFigure α) : Prop :=
  (∀ p, y.label (p + u) = x.label p) ∧ y.startPoint = x.startPoint + u ∧
    y.endPoint = x.endPoint + u

/-- **Equality up to translation.** Two directed figures `x` and `y` are equal up to translation,
`x ≈ y`, when translating every component of `x` by some vector `u ∈ ℤ²` gives `y`
(`IsTranslate u x y`). The source considers directed figures only up to this equality.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Section 2, after
Definition 1. -/
instance translationSetoid : Setoid (DirectedFigure α) where
  r x y := ∃ u, IsTranslate u x y
  iseqv := by
    refine ⟨fun x => ⟨0, fun p => by simp, by simp, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨u, hl, hs, he⟩
      refine ⟨-u, fun p => ?_, by rw [hs, add_neg_cancel_right], by rw [he, add_neg_cancel_right]⟩
      simpa using (hl (p + -u)).symm
    · rintro x y z ⟨u, hl, hs, he⟩ ⟨v, hl', hs', he'⟩
      refine ⟨u + v, fun p => ?_, by rw [hs', hs, add_assoc], by rw [he', he, add_assoc]⟩
      rw [← add_assoc, hl', hl]

/-- **Directed figures up to translation.** The quotient of `DirectedFigure α` by equality up to
translation (`translationSetoid`); `⟦x⟧` is the class of the figure `x`. -/
abbrev UpToTranslation (α : Type*) [Finite α] [Nonempty α] :=
  Quotient (translationSetoid (α := α))

/-- **Translation vector up to translation.** The translation vector `e - b` of any figure of the
class; translating a figure does not change it. -/
def UpToTranslation.translationVector : UpToTranslation α → ℤ × ℤ :=
  Quotient.lift DirectedFigure.translationVector fun _ _ ⟨_, _, hs, he⟩ => by
    simp only [DirectedFigure.translationVector, hs, he, add_sub_add_right_eq_sub]

/-- **Catenation of directed figures.** For directed figures `x` and `y`, let `y'` be `y`
translated by the vector `e_x - b_y`, so that its start point is the end point `e_x` of `x`. If the
domain of `x` and the domain of `y'` are disjoint, the catenation `x ∘ y` (`cat x y = some _`) is
the figure with domain the union of the two, start point the start point of `x`, end point the end
point of `y'`, and the labels of `x` on its domain and of `y'` on its domain. If the two domains
meet, the catenation is undefined (`cat x y = none`).
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 2, after
M. Kolarz and W. Moczurad, DMTCS 11(2) (2009). -/
def cat (x y : DirectedFigure α) : Option (DirectedFigure α) :=
  if Disjoint x.domain (y.domain.map (Equiv.addRight (x.endPoint - y.startPoint)).toEmbedding) then
    some
      { label := fun p => (x.label p).or (y.label (p - (x.endPoint - y.startPoint)))
        domain :=
          x.domain ∪ y.domain.map (Equiv.addRight (x.endPoint - y.startPoint)).toEmbedding
        mem_domain_iff := fun p => by
          simp only [Finset.mem_union, Finset.mem_map_equiv, Equiv.addRight_symm_apply,
            ← sub_eq_add_neg, x.mem_domain_iff, y.mem_domain_iff, ne_eq, Option.or_eq_none_iff,
            not_and_or]
        startPoint := x.startPoint
        endPoint := y.endPoint + (x.endPoint - y.startPoint)
        domain_nonempty_or := by
          rcases x.domain_nonempty_or with hx | ⟨hxb, hxe⟩
          · exact Or.inl (hx.mono Finset.subset_union_left)
          · rcases y.domain_nonempty_or with hy | ⟨hyb, hye⟩
            · exact Or.inl ((hy.map).mono Finset.subset_union_right)
            · exact Or.inr ⟨hxb, by simp [hxe, hyb, hye]⟩ }
  else none

/-- **Catenation of a sequence of directed figures.** For `k ≥ 1`, `catList [x₁, …, x_k]` is the
catenation `x₁ ∘ (x₂ ∘ (⋯ ∘ x_k))`, undefined (`none`) as soon as one of the catenations is; the
empty sequence gives the empty figure.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Section 2 (catenation
is associative) and Definition 4. -/
def catList : List (DirectedFigure α) → Option (DirectedFigure α)
  | [] => some empty
  | [x] => some x
  | x :: xs => (catList xs).bind (cat x)

/-- **Code of directed figures.** A finite set `X` of directed figures up to translation is a code
when it is nonempty and every figure in it is nonempty, that is, has a nonempty domain.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Section 3. -/
def IsCode (X : Finset (UpToTranslation α)) : Prop :=
  X.Nonempty ∧ ∀ x : DirectedFigure α, ⟦x⟧ ∈ X → x.domain.Nonempty

/-- **Two factorizations of one figure.** For a finite set `X` of directed figures up to
translation, `EqualCatenations X xs ys` says that `xs = [x₁, …, x_k]` and `ys = [y₁, …, y_l]` are
nonempty sequences of figures in `X` (`k, l ≥ 1`) whose catenations `x₁ ∘ ⋯ ∘ x_k` and
`y₁ ∘ ⋯ ∘ y_l` are both defined and equal up to translation.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definitions 4 and
6–8. -/
def EqualCatenations (X : Finset (UpToTranslation α)) (xs ys : List (DirectedFigure α)) :
    Prop :=
  xs ≠ [] ∧ ys ≠ [] ∧ (∀ x ∈ xs, ⟦x⟧ ∈ X) ∧ (∀ y ∈ ys, ⟦y⟧ ∈ X) ∧
    ∃ f g, catList xs = some f ∧ catList ys = some g ∧ (⟦f⟧ : UpToTranslation α) = ⟦g⟧

/-- **Uniquely decipherable code.** A code `X` is uniquely decipherable (UD) when for any figures
`x₁, …, x_k, y₁, …, y_l` in `X` (`k, l ≥ 1`) the equality `x₁ ∘ ⋯ ∘ x_k = y₁ ∘ ⋯ ∘ y_l` of
defined catenations forces `k = l` and `xᵢ = yᵢ` for every `i`, figures being equal up to
translation.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 4. -/
def IsUDCode (X : Finset (UpToTranslation α)) : Prop :=
  IsCode X ∧ ∀ xs ys, EqualCatenations X xs ys →
    xs.map (fun x => (⟦x⟧ : UpToTranslation α)) = ys.map (fun y => ⟦y⟧)

/-- **Multiset decipherable code.** A code `X` is multiset decipherable (MSD) when for any figures
`x₁, …, x_k, y₁, …, y_l` in `X` (`k, l ≥ 1`) the equality `x₁ ∘ ⋯ ∘ x_k = y₁ ∘ ⋯ ∘ y_l` of
defined catenations forces the multisets `{{x₁, …, x_k}}` and `{{y₁, …, y_l}}` of figures up to
translation to be equal.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 6. -/
def IsMSDCode (X : Finset (UpToTranslation α)) : Prop :=
  IsCode X ∧ ∀ xs ys, EqualCatenations X xs ys →
    (xs.map (fun x => (⟦x⟧ : UpToTranslation α)) : Multiset (UpToTranslation α)) =
      (ys.map (fun y => (⟦y⟧ : UpToTranslation α)) : Multiset (UpToTranslation α))

/-- **Set decipherable code.** A code `X` is set decipherable (SD) when for any figures
`x₁, …, x_k, y₁, …, y_l` in `X` (`k, l ≥ 1`) the equality `x₁ ∘ ⋯ ∘ x_k = y₁ ∘ ⋯ ∘ y_l` of
defined catenations forces the sets `{x₁, …, x_k}` and `{y₁, …, y_l}` of figures up to translation
to be equal.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 7. -/
def IsSDCode (X : Finset (UpToTranslation α)) : Prop :=
  IsCode X ∧ ∀ xs ys, EqualCatenations X xs ys →
    {c | c ∈ xs.map (fun x => (⟦x⟧ : UpToTranslation α))} = {c | c ∈ ys.map (fun y => ⟦y⟧)}

/-- **Numerically decipherable code.** A code `X` is numerically decipherable (ND) when for any
figures `x₁, …, x_k, y₁, …, y_l` in `X` (`k, l ≥ 1`) the equality `x₁ ∘ ⋯ ∘ x_k = y₁ ∘ ⋯ ∘ y_l`
of defined catenations forces `k = l`.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 8. -/
def IsNDCode (X : Finset (UpToTranslation α)) : Prop :=
  IsCode X ∧ ∀ xs ys, EqualCatenations X xs ys → xs.length = ys.length

/-- The translation vectors of `X` have a zero sum with natural-number coefficients, at least
one of which is nonzero on `X`. This algebraic condition alone does not require `IsCode X`. -/
def HasNontrivialZeroCombination (X : Finset (UpToTranslation α)) : Prop :=
  ∃ c : UpToTranslation α → ℕ, (∃ x ∈ X, c x ≠ 0) ∧ ∑ x ∈ X, c x • x.translationVector = 0

/-- **Two-sided code.** A code `X = {x₁, …, x_n}` of directed figures up to translation is
two-sided when some nonnegative integers `α₁, …, α_n`, not all zero, satisfy
`∑ᵢ αᵢ tran(xᵢ) = (0, 0)`; the coefficients are the values on `X` of a function to `ℕ`.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 9. -/
def IsTwoSided (X : Finset (UpToTranslation α)) : Prop :=
  IsCode X ∧ HasNontrivialZeroCombination X

/-- **One-sided code.** A code of directed figures up to translation is one-sided when no
nonnegative integers, not all zero, combine the translation vectors of its figures into `(0, 0)`.
Source: W. Moczurad, DMTCS 19(1) (2017), paper 11 (arXiv:1604.02167v3), Definition 9. -/
def IsOneSided (X : Finset (UpToTranslation α)) : Prop :=
  IsCode X ∧ ¬ HasNontrivialZeroCombination X

end DirectedFigure

end Cslib
