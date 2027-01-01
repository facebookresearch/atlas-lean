/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.CategoryTheory.HomCongr

/-!
# Endpoint-preserving replacement of paths by paths in a subspace

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Exercise 13, printed p. 39.
-/

public noncomputable section

open CategoryTheory Function

namespace FundamentalGroupoid

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {o a b : X}

private abbrev asPathIso {x y : X} (p : Path x y) : mk x ≅ mk y :=
  (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk p)

/-- **Closing a path class by specified paths to its endpoints.**
Fix paths $l:o\to a$ and $r:o\to b$. Traversing $l$, a path from $a$ to $b$, and then
$r$ in reverse gives a bijection from endpoint-fixed path classes to the fundamental
group at $o$. The choices of $l$ and $r$ are part of the bijection.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Proposition 1.5, p. 28, for change of basepoint with a
single connecting path, and Exercise 13, p. 39, for the subspace replacement problem.
The two-path bijection is derived here. -/
def closePathEquiv (l : Path o a) (r : Path o b) :
    Path.Homotopic.Quotient a b ≃ FundamentalGroup X o :=
  ((asPathIso l).symm.homCongr (asPathIso r).symm).trans End.homEquiv.symm

lemma closePathEquiv_mk (l : Path o a) (r : Path o b) (p : Path a b) :
    closePathEquiv l r (.mk p) = .of (.mk (l.trans (p.trans r.symm))) := by rfl

/-- **Closing a path class commutes with a continuous map.**
Applying the induced fundamental-group map to a closed-up path class gives the same loop
class as mapping the path and both chosen connecting paths first and then closing up.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 15, p. 39, poses naturality for the change of
basepoint along a single path. The formula with two connecting paths is derived here. -/
lemma closePathEquiv_map (f : C(X, Y)) (l : Path o a) (r : Path o b)
    (P : Path.Homotopic.Quotient a b) :
    FundamentalGroup.map f o (closePathEquiv l r P) =
      closePathEquiv (l.map f.continuous) (r.map f.continuous) (P.map f) := by
  apply End.ext
  exact (map f).map_homCongr (asPathIso l).symm (asPathIso r).symm P

/-- **The obstruction to replacing an individual endpoint-marked path.**
Let $f:X\to Y$ be continuous and choose paths $l:o\to a$ and $r:o\to b$ in $X$.
A path $v:f(a)\to f(b)$ is homotopic relative to its endpoints to $f$ applied to a path
from $a$ to $b$ exactly when the loop obtained by traversing $f l$, then $v$, then $f r$
in reverse represents an element of the image of the induced fundamental-group map at $o$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 13, p. 39, poses the surjectivity criterion for
subspace inclusions. The individual-path image test for arbitrary maps is derived here. -/
theorem exists_replacement_iff_mem_range (f : C(X, Y)) (l : Path o a) (r : Path o b)
    (v : Path (f a) (f b)) :
    (∃ u : Path a b, v.Homotopic (u.map f.continuous)) ↔
      closePathEquiv (l.map f.continuous) (r.map f.continuous) (.mk v) ∈
        (FundamentalGroup.map f o).range := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨closePathEquiv l r (.mk u), (closePathEquiv_map f l r _).trans
      (congrArg _ (Path.Homotopic.Quotient.eq.mpr hu.symm))⟩
  · rintro ⟨g, hg⟩
    obtain ⟨u, hu⟩ := Path.Homotopic.Quotient.mk_surjective ((closePathEquiv l r).symm g)
    have he := (congrArg (closePathEquiv l r) hu).trans ((closePathEquiv l r).apply_symm_apply g)
    rw [← he, closePathEquiv_map] at hg
    exact ⟨u, Path.Homotopic.Quotient.eq.mp ((closePathEquiv _ _).injective hg).symm⟩

/-- **The ambiguity of an endpoint-fixed replacement is the fundamental-group kernel.**
Fix paths from $o$ to $a$ and $b$ and one source path class $U:a\to b$. The source classes
with the same image as $U$ under a continuous map $f$ are in bijection with the kernel of
$f_*$ at $o$. The bijection sends the chosen class $U$ to the identity element.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 13, p. 39, asks about existence of replacements.
This description of a nonempty fiber of replacement classes is derived here. -/
def replacementFiberEquivKer (f : C(X, Y)) (l : Path o a) (r : Path o b)
    (U : Path.Homotopic.Quotient a b) :
    {V : Path.Homotopic.Quotient a b // V.map f = U.map f} ≃ (FundamentalGroup.map f o).ker := by
  let h := FundamentalGroup.map f o
  let c := closePathEquiv l r
  refine ((closePathEquiv l r).subtypeEquiv (q := fun g => g ∈ h ⁻¹' {h (c U)}) ?_).trans
    (h.fiberEquivKer (c U))
  intro V
  change V.map f = U.map f ↔ h (c V) = h (c U)
  rw [show h (c V) = _ from closePathEquiv_map f l r V,
    show h (c U) = _ from closePathEquiv_map f l r U, (closePathEquiv _ _).injective.eq_iff]

lemma replacementFiberEquivKer_apply (f : C(X, Y)) (l : Path o a) (r : Path o b)
    (U : Path.Homotopic.Quotient a b) (V) :
    (replacementFiberEquivKer f l r U V).val =
      (closePathEquiv l r U)⁻¹ * closePathEquiv l r V.val := by rfl

@[simp] lemma replacementFiberEquivKer_self (f : C(X, Y)) (l : Path o a) (r : Path o b)
    (U : Path.Homotopic.Quotient a b) : replacementFiberEquivKer f l r U ⟨U, rfl⟩ = 1 := by
  apply Subtype.ext; rw [replacementFiberEquivKer_apply]; exact inv_mul_cancel _

/-- **Surjectivity at one basepoint tests replacement of paths with arbitrary endpoints.**
For a continuous map $f$ from a path-connected space, surjectivity of the induced
fundamental-group map at $o$ is equivalent to the following condition: for every pair
$a,b$ in the source, every path from $f(a)$ to $f(b)$ is endpoint-fixed homotopic to the
image of a path from $a$ to $b$. No connectedness assumption on the target is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 13, p. 39, poses this criterion for the inclusion
of a path-connected subspace. The arbitrary continuous map version is derived here. -/
theorem surjective_iff_endpoint_replacement [PathConnectedSpace X] (f : C(X, Y)) (o : X) :
    Surjective (FundamentalGroup.map f o) ↔ ∀ a b : X, ∀ v : Path (f a) (f b),
      ∃ u : Path a b, v.Homotopic (u.map f.continuous) := by
  refine ⟨fun hs a b v => (exists_replacement_iff_mem_range f (PathConnectedSpace.somePath o a)
    (PathConnectedSpace.somePath o b) v).mpr (hs _), ?_⟩
  intro h g
  obtain ⟨γ, he⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨u, hu⟩ := h o o γ
  exact ⟨.of (.mk u), End.ext ((Path.Homotopic.Quotient.eq.mpr hu.symm).trans he)⟩

/-- **Pushing paths into a subspace detects surjectivity on the fundamental group.**
For a path-connected subspace $A$ of $X$ and a point $o$ of $A$, surjectivity of the map that the
inclusion induces on fundamental groups at $o$ means: each class of paths in $X$ between two
points of $A$, up to homotopy fixing both ends, has a representative lying wholly in $A$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.1, Exercise 13, p. 39. -/
theorem surjective_subtype_iff_endpoint_replacement (A : Set X) [PathConnectedSpace A] (o : A) :
    Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) o) ↔
      ∀ a b : A, ∀ v : Path a.val b.val, ∃ u : Path a b,
        v.Homotopic (u.map continuous_subtype_val) :=
  surjective_iff_endpoint_replacement _ o

end FundamentalGroupoid
